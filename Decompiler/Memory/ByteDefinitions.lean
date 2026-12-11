import Decompiler.Memory.ByteValue
import Decompiler.Graph

namespace Decompiler.MemoryBytes.ByteDefinitions

/-- Only the published namespaces are inputs to this last check. A context's
    private saved values do not define a name in the final physical reading. -/
structure Published where
  consumers : List (Nat × Value) := []
  loads : List (Nat × Value) := []
  captures : List (Nat × Value) := []
  /-- Call site, actual source output offset, actual source output capacity. -/
  calls : List (Nat × Expr × Expr) := []
  returnDataSizes : List (Nat × Nat) := []

def Published.roots (published : Published) : List (Nat × Value) :=
  published.consumers ++ published.loads ++ published.captures

def Published.values (published : Published) : List (Option Nat × Value) :=
  (published.consumers ++ published.loads).map (fun (_,value) => (none,value)) ++
  published.captures.map (fun (site,value) => (some site,value))

def Published.definesSaved (published : Published) (site : Nat) : Bool :=
  published.captures.any (fun capture => capture.1 == site)

def Published.definesCall (published : Published) (site : Nat) : Bool :=
  published.calls.any (fun call => call.1 == site)

/-- Check every capture RHS as well as all consumers/loads. Thus following
    another saved definition cannot escape this same closure condition. This
    check does not equate separate dynamic versions or assert domination. -/
def savedClosed (published : Published) : Bool :=
  published.roots.all (fun (_,value) => value.savedSites.all published.definesSaved)

/-- A source RETURNDATACOPY may sample the live return buffer at its own
    capture checkpoint, including before any CALL. Every other return-buffer
    reference must name an explicitly published immutable call result. No
    source-PC ordering is used to choose an earlier call or a dynamic version. -/
def requiredCalls (source : ByteArray) (owner : Option Nat) : Value → List Nat
  | .source .returndata site _ _ =>
      if owner == some site && source[site]? == some 0x3e then [] else [site]
  | .returnedPrefix site _ => [site]
  | .concat left right | .select _ left right =>
      requiredCalls source owner left ++ requiredCalls source owner right
  | .slice value _ _ | .imageSlice value _ _ => requiredCalls source owner value
  | .imageWrite previous _ _ value =>
      requiredCalls source owner previous ++ requiredCalls source owner value
  | _ => []

def callsClosed (source : ByteArray) (published : Published) : Bool :=
  published.values.all fun (owner,value) =>
    (requiredCalls source owner value).all published.definesCall

def sourceRows (lines : Array SSA.Line) : Std.HashMap Nat SSA.Line :=
  Std.HashMap.ofList (lines.toList.map (fun row => (row.pc,row)))

/-- A call binding is attached to an actual CALL-family source row and its
    unchanged output operands. A capacity remains a capacity; this check does
    not reinterpret it as the actual returned length or a definite overwrite. -/
def validCall (source : ByteArray) (rows : Std.HashMap Nat SSA.Line)
    (call : Nat × Expr × Expr) : Bool :=
  match rows[call.1]? with
  | none => false
  | some row =>
    row.pc == call.1 && source[call.1]? == some row.instruction.opcode &&
    match Graph.callOutputIndex? row.instruction.opcode with
    | none => false
    | some index =>
      decide ((row.inputs[index]?).map Expr.ref = some call.2.1) &&
      decide ((row.inputs[index+1]?).map Expr.ref = some call.2.2)

def validSize (source : ByteArray) (rows : Std.HashMap Nat SSA.Line)
    (published : Published) (sample : Nat × Nat) : Bool :=
  source[sample.1]? == some 0x3d &&
  (rows[sample.1]?).any (fun row =>
    row.pc == sample.1 && row.instruction.opcode == 0x3d && row.output.isSome) &&
  published.definesCall sample.2

def metadataValid (source : ByteArray) (lines : Array SSA.Line) (published : Published) : Bool :=
  let rows := sourceRows lines
  published.captures.all (fun capture =>
    (rows[capture.1]?).any (fun row =>
      row.pc == capture.1 && source[capture.1]? == some row.instruction.opcode)) &&
  published.calls.all (validCall source rows) &&
  published.returnDataSizes.all (validSize source rows published)

/-- A final namespace/dependency check after all context merges, value
    normalization and capture pruning. Use the same check for contextual and
    physical fallback plans. It deliberately does not replace path-sensitive
    availability, snapshot-lifetime, source-semantics or region-phi proofs. -/
def definitionsClosed (source : ByteArray) (lines : Array SSA.Line) (published : Published) : Bool :=
  savedClosed published && callsClosed source published && metadataValid source lines published

end Decompiler.MemoryBytes.ByteDefinitions
