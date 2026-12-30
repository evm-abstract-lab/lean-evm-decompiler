import Batteries.Tactic.OpenPrivate
import EvmLang.Check

/-!
Specialize the static checker at frequent primitive signatures. Each
`Checked` result carries equality to the corresponding language function.
The fast paths are opt-in and do not change the language checker.
-/
namespace Decompiler.High.FastCheck
open EvmLang EvmLang.High
open private EvmLang.High.inferArgs from EvmLang.Check

private abbrev Checked {α : Type} (expected : α) := {v : α // v = expected}

/-- An empty native output means Never. It must still be rejected in a
    pure context, and the pure signature lookup must have failed first. -/
@[inline] private def effect {enabled : Bool} {name : String} (args results : List Ty)
    (absent : pureTypes name [] = none) (types : nativeSignature name = some (args,results)) :
    Checked (signature enabled name []) :=
  ⟨if enabled then some (args,results) else none,by
    unfold signature
    rw [absent,types]
    cases enabled <;> rfl⟩

private def effects (enabled : Bool) : (name : String) → Checked (signature enabled name [])
  | "return" | "revert" => effect [.bytes] [] rfl rfl
  | "stop" | "invalid" | "evm.bad_jump" | "evm.bad_branch" => effect [] [] rfl rfl
  | "evm.calldata" | "evm.code" | "evm.returndata" => effect [] [.bytes] rfl rfl
  | "evm.calldatasize" | "evm.returndatasize" | "evm.gas" | "evm.callvalue"
  | "evm.caller" | "evm.address" | "evm.timestamp" | "resource.paid_words" =>
    effect [] [.number] rfl rfl
  | "evm.calldataload" | "abi.head" | "evm.sload" | "evm.tload"
  | "evm.extcodesize" | "evm.extcodehash" | "evm.balance" =>
    effect [.number] [.number] rfl rfl
  | "abi.element" | "abi.field" => effect [.number,.number] [.number] rfl rfl
  | "evm.sstore" | "evm.tstore" => effect [.number,.number] [.unit] rfl rfl
  | "evm.call_into" | "evm.callcode_into" =>
    effect [.number,.number,.number,.view,.view] [.boolean,.bytes] rfl rfl
  | "evm.staticcall_into" | "evm.delegatecall_into" =>
    effect [.number,.number,.view,.view] [.boolean,.bytes] rfl rfl
  | "evm.emit0" => effect [.view] [.unit] rfl rfl
  | "evm.emit1" => effect [.view,.number] [.unit] rfl rfl
  | "evm.emit2" => effect [.view,.number,.number] [.unit] rfl rfl
  | "evm.emit3" => effect [.view,.number,.number,.number] [.unit] rfl rfl
  | "evm.emit4" => effect [.view,.number,.number,.number,.number] [.unit] rfl rfl
  | "evm.stack_underflow" => effect [.number] [] rfl rfl
  | name => ⟨signature enabled name [],rfl⟩

private def fieldless (enabled : Bool) : (name : String) → Checked (signature enabled name [])
  | "+" | "-" => ⟨some ([.number,.number],[.number]),rfl⟩
  | "slice_zero_padded" | "slice" | "with_byte" => ⟨some ([.bytes,.number,.number],[.bytes]),rfl⟩
  | "overlay" => ⟨some ([.bytes,.number,.bytes],[.bytes]),rfl⟩
  | "!=" | "==" | "<" | ">=" | ">" | "<=" => ⟨some ([.number,.number],[.boolean]),rfl⟩
  | "<<" | ">>" | "*" | "/" | "%" | "&" | "|" | "^" | "evm.exp" | "evm.byte"
  | "slot.mapping" | "slot.array" => ⟨some ([.number,.number],[.number]),rfl⟩
  | "buffer.view" => ⟨some ([.number,.number],[.view]),rfl⟩
  | "bool.word" => ⟨some ([.boolean],[.number]),rfl⟩
  | "!" => ⟨some ([.boolean],[.boolean]),rfl⟩
  | "evm.keccak256" => ⟨some ([.bytes],[.bytes]),rfl⟩
  | "evm.iszero" | "evm.not" | "abi.ceil32" | "abi.dynamic_size" | "storage.bytes_length" =>
    ⟨some ([.number],[.number]),rfl⟩
  | "abi.error_words_window" | "abi.error_copy_window" =>
    ⟨some ([.bytes,.number,.bytes,.number,.number],[.bytes]),rfl⟩
  | "bytes.zeros" => ⟨some ([.number],[.bytes]),rfl⟩
  | "byte_at" => ⟨some ([.bytes,.number],[.number]),rfl⟩
  | name => effects enabled name

/-- Match complete field lists first, so packing and casts skip the table
    of fieldless operations. Unlisted pairs keep the full language lookup,
    including layout label expansion and rejection of invalid signatures. -/
private def specialize (enabled : Bool) :
    (fs : List Field) → (name : String) → Checked (signature enabled name fs)
  | [],name => fieldless enabled name
  | [.uint 256], "unpack_bytes" | [.uint 8], "unpack_bytes" => ⟨some ([.bytes],[.number]),rfl⟩
  | [.uint 256], "pack_bytes" | [.uint 8], "pack_bytes" => ⟨some ([.number],[.bytes]),rfl⟩
  | [.address], "cast" | [.uint 160], "cast" | [.uint 112], "cast" | [.uint 224], "cast" =>
    ⟨some ([.number],[.number]),rfl⟩
  | fs,name => ⟨signature enabled name fs,rfl⟩

-- Use the checker's equations as the executable code. After unfolding one
-- node, rewrite its child calls and signature lookup with their certified
-- values. The remaining expression is exactly the value to return.
mutual
private def check (c : Context) (e : Expr) : Checked (EvmLang.High.infer c e) := by
  cases e <;> rw [EvmLang.High.infer]
  all_goals
    simp only [Checked, ← (check _ _).property, ← (checkArgs _ _).property,
      ← (specialize _ _ _).property]
    exact ⟨_,rfl⟩
termination_by structural e

private def checkArgs (c : Context) (es : List Expr) : Checked (EvmLang.High.inferArgs c es) := by
  cases es <;> rw [EvmLang.High.inferArgs]
  all_goals
    simp only [Checked, ← (check _ _).property, ← (checkArgs _ _).property]
    exact ⟨_,rfl⟩
termination_by structural es
end

/-- Infer the complete result tuple, including Never, or reject the expression. -/
def infer (c : Context) (e : Expr) : Option (List Ty) := (check c e).val

theorem infer_eq (c : Context) (e : Expr) : infer c e = EvmLang.High.infer c e :=
  (check c e).property

private def checkDecls (sigs : Signatures) (fs : List Func) : Checked (declarations sigs fs) := by
  cases fs <;> rw [declarations]
  all_goals
    simp only [Checked, ← infer_eq, ← (checkDecls _ _).property]
    exact ⟨_,rfl⟩
termination_by structural fs

private def checkDocument (d : Document) : Checked d.valid := by
  rw [Document.valid]
  simp only [← (checkDecls _ _).property, ← infer_eq]
  exact ⟨_,rfl⟩

/-- Use the specialized inference for declarations and the message body. -/
def valid (d : Document) : Bool := (checkDocument d).val

theorem valid_eq (d : Document) : valid d = d.valid := (checkDocument d).property

end Decompiler.High.FastCheck
