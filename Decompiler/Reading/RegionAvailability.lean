import Decompiler.CertifiedCache
import Decompiler.Memory.ByteFlow
import Decompiler.Reading.RegionBytes
import Decompiler.Reading.ValueAvailability

namespace Decompiler.Reading.RegionAvailability

open EvmSemantics MemoryBytes

/-- The original post-instruction edge permission check. Its inputs are the
    completed-call table and the entire edge argument, including path facts,
    still-current entry scopes and independently bound region versions.
    Scalar substitutions and printing names are not inputs to this check. -/
def edge (calls : Std.HashMap Nat CallResultPlan) (argument : RegionEdgeValue) : Bool :=
  let permits := fun facts property => AvailablePath.permits facts argument.paths property
  let sample := fun facts producer => permits facts (fun path => path.samples.contains producer)
  let rec scalar (facts : List Fact) : Expr → Bool
    | .lit _ => true
    | .ref (.word producer) | .sampledHash producer => sample facts producer
    | .ref (.entry block _) => argument.entries.contains block
    | .sampledUnary producer _ _ => sample facts producer
    | .unary _ a => scalar facts a
    | .binary _ a b => scalar facts a && scalar facts b
    | .ternary _ a b c => scalar facts a && scalar facts b && scalar facts c
  let capture := fun facts producer => permits facts (fun path => path.captures.contains producer)
  let source := fun facts producer =>
    if calls.contains producer then sample facts producer else producer == argument.source
  ValueAvailability.check scalar capture source
    (fun facts reference => argument.regions.contains reference ||
      permits facts (fun path => path.regions.contains reference)) argument.facts argument.value

/-- Every original interface gate remains explicit. Supplying the edge
    callback separately lets a certified table share repeated edge queries
    without changing the order, conjunctions or failure cases of this check. -/
def interfacesWith (rows : Std.HashMap Nat SSA.Line) (content : FlowPlan)
    (available : RegionEdgeValue → Bool) : Bool :=
  let phis := content.regionPhis
  let defined := fun reference => phis.any (·.slot.reference == reference)
  let use := fun pc (value : Value) =>
    value.regionRefs.all defined &&
      ValueAvailability.check (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
        (fun facts reference => (content.availableRegions.getD pc []).contains reference ||
          AvailablePath.permits facts (content.availablePaths.getD pc [])
            (fun path => path.regions.contains reference)) (content.commonFacts.getD pc []) value
  (phis.map (·.slot.reference.header)).eraseDups.all
    (fun header => rows.contains header && (RegionBytes.group header phis).isSome) &&
    phis.all (fun phi => phi.incoming.all fun argument =>
      rows.contains argument.source && available argument && argument.value.regionRefs.all defined) &&
    content.captures.toList.all (fun (pc,value) => use pc value) &&
    content.loads.toList.all (fun (pc,value) => use pc value) &&
    content.consumers.toList.all (fun (pc,value) => use pc value)

def interfaces (rows : Std.HashMap Nat SSA.Line) (content : FlowPlan) : Bool :=
  interfacesWith rows content (edge content.callResults)

private abbrev EdgeEntry (calls : Std.HashMap Nat CallResultPlan) :=
  CertifiedCache.Entry (edge calls)

/-- A physical source PC only narrows the candidate list. A hit still needs
    equality of the complete argument, and a miss performs the old check.
    Rebound scopes, changed guards and a different region version cannot
    borrow an earlier edge's permission. -/
private def lookupEntries (calls : Std.HashMap Nat CallResultPlan) (argument : RegionEdgeValue) :
    List (EdgeEntry calls) → Bool
  | [] => edge calls argument
  | cached :: remaining =>
    if cached.input = argument then cached.result else lookupEntries calls argument remaining

private theorem lookupEntries_eq (calls : Std.HashMap Nat CallResultPlan)
    (argument : RegionEdgeValue) (entries : List (EdgeEntry calls)) :
    lookupEntries calls argument entries = edge calls argument := by
  induction entries with
  | nil => rfl
  | cons cached remaining ih =>
    unfold lookupEntries
    split
    · rename_i same
      rw [cached.correct,same]
    · exact ih

/-- Only immutable source metadata participates in this certificate. A View
    changing its source rows or content table must construct a new cache;
    ordinary finalizer rounds can reuse both successful and refused checks. -/
structure Cache (rows : Std.HashMap Nat SSA.Line) (content : FlowPlan) where
  entries : Std.HashMap Nat (List (EdgeEntry content.callResults))
  accepted : Bool
  correct : accepted = interfaces rows content

def Cache.lookup {rows : Std.HashMap Nat SSA.Line} {content : FlowPlan}
    (cached : Cache rows content) (argument : RegionEdgeValue) : Bool :=
  lookupEntries content.callResults argument (cached.entries.getD argument.source [])

theorem Cache.lookup_eq {rows : Std.HashMap Nat SSA.Line} {content : FlowPlan}
    (cached : Cache rows content) (argument : RegionEdgeValue) :
    cached.lookup argument = edge content.callResults argument :=
  lookupEntries_eq content.callResults argument _

def compute (rows : Std.HashMap Nat SSA.Line) (content : FlowPlan) : Cache rows content :=
  let entries := (content.regionPhis.flatMap (·.incoming)).foldl (fun entries argument =>
    entries.insert argument.source
      (CertifiedCache.capture (edge content.callResults) argument :: entries.getD argument.source []))
    ({} : Std.HashMap Nat (List (EdgeEntry content.callResults)))
  let available := fun argument =>
    lookupEntries content.callResults argument (entries.getD argument.source [])
  {entries
   accepted := interfacesWith rows content available
   correct := by
     have same : available = edge content.callResults := funext fun argument =>
       lookupEntries_eq content.callResults argument _
     rw [same]
     rfl}

end Decompiler.Reading.RegionAvailability
