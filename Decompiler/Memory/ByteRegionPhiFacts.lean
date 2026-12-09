import Decompiler.Memory.ByteRegionPhi
import Decompiler.Memory.ByteRegionFacts

namespace Decompiler.MemoryBytes.ByteRegionPhi

open EvmSemantics

def Frozen.Holds (memory : ByteArray) (frozen : Frozen) : Prop :=
  frozen.bytes.size = frozen.width.toNat ∧
    (Sequence.ofBytes frozen.bytes).InMemory memory frozen.address.toNat

def Unique : List Frozen → Prop
  | [] => True
  | frozen :: rest =>
      (∀ other ∈ rest, other.target.reference ≠ frozen.target.reference) ∧ Unique rest

theorem capture_sound {before : Environment} {incoming : Incoming} {frozen : Frozen}
    {memory : ByteArray} (known : incoming.source.Holds before memory)
    (accepted : capture before incoming = some frozen) : frozen.Holds memory := by
  obtain ⟨address,width,hp,hn,sequence,computed,extent,contents⟩ := known
  have same : frozen = ⟨incoming.target,address,width,sequence.toBytes⟩ := by
    apply Option.some.inj
    simpa [capture,hp,hn,computed,extent] using accepted.symm
  rw [same]
  refine ⟨by simpa [Frozen.Holds] using extent,?_⟩
  intro i inside
  have eq := Sequence.materialized_equivalent sequence
  rw [eq.2]
  exact contents i (eq.1 ▸ inside)

theorem capture_target {before : Environment} {incoming : Incoming} {frozen : Frozen}
    (accepted : capture before incoming = some frozen) : frozen.target = incoming.target := by
  unfold capture at accepted
  cases hp : incoming.source.start.eval before.words with
  | none => simp [hp] at accepted
  | some p =>
    cases hn : incoming.source.size.eval before.words with
    | none => simp [hp,hn] at accepted
    | some n =>
      cases hv : incoming.source.value.eval before with
      | none => simp [hp,hn,hv] at accepted
      | some value =>
        by_cases exactSize : value.size = n.toNat
        · have same : frozen = ⟨incoming.target,p,n,value.toBytes⟩ := by
            apply Option.some.inj
            simpa [hp,hn,hv,exactSize] using accepted.symm
          rw [same]
        · simp [hp,hn,hv,exactSize] at accepted

theorem captureAll_cons {before : Environment} {incoming : Incoming}
    {rest : List Incoming} {result : List Frozen}
    (accepted : captureAll before (incoming :: rest) = some result) :
    ∃ frozen remaining, capture before incoming = some frozen ∧
      captureAll before rest = some remaining ∧
      (∀ other ∈ remaining, other.target.reference ≠ frozen.target.reference) ∧
      result = frozen :: remaining := by
  cases hc : capture before incoming with
  | none => simp [captureAll,hc] at accepted
  | some frozen =>
    cases hr : captureAll before rest with
    | none => simp [captureAll,hc,hr] at accepted
    | some remaining =>
      have parts : (∀ other ∈ remaining, other.target.reference ≠ frozen.target.reference) ∧
          result = frozen :: remaining := by
        simpa [captureAll,hc,hr] using accepted.symm
      exact ⟨frozen,remaining,rfl,rfl,parts.1,parts.2⟩

theorem captureAll_unique {before : Environment} {incoming : List Incoming}
    {result : List Frozen} (accepted : captureAll before incoming = some result) :
    Unique result := by
  induction incoming generalizing result with
  | nil =>
    have empty : result = [] := by simpa [captureAll] using accepted.symm
    rw [empty]
    trivial
  | cons first rest ih =>
    obtain ⟨frozen,remaining,hc,hr,distinct,rfl⟩ := captureAll_cons accepted
    exact ⟨distinct,ih hr⟩

theorem captureAll_sources {before : Environment} {incoming : List Incoming}
    {result : List Frozen} (accepted : captureAll before incoming = some result) :
    ∀ frozen ∈ result, ∃ source ∈ incoming, capture before source = some frozen := by
  induction incoming generalizing result with
  | nil => simp [captureAll] at accepted; simp [accepted]
  | cons first rest ih =>
    obtain ⟨frozen,remaining,hc,hr,_,rfl⟩ := captureAll_cons accepted
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨first,List.mem_cons_self,hc⟩
    · obtain ⟨source,member,computed⟩ := ih hr item member
      exact ⟨source,List.mem_cons_of_mem first member,computed⟩

theorem captureAll_targets {before : Environment} {incoming : List Incoming}
    {result : List Frozen} (accepted : captureAll before incoming = some result) :
    ∀ source ∈ incoming, ∃ frozen ∈ result, frozen.target = source.target := by
  induction incoming generalizing result with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨frozen,remaining,hc,hr,_,rfl⟩ := captureAll_cons accepted
    intro source member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨frozen,List.mem_cons_self,capture_target hc⟩
    · obtain ⟨item,member,same⟩ := ih hr source member
      exact ⟨item,List.mem_cons_of_mem frozen member,same⟩

theorem lookup_miss {reference : RegionRef} {frozen : List Frozen}
    (absent : ∀ item ∈ frozen, item.target.reference ≠ reference) :
    lookup reference frozen = none := by
  induction frozen with
  | nil => rfl
  | cons item rest ih =>
    have different := absent item List.mem_cons_self
    have later : ∀ other ∈ rest, other.target.reference ≠ reference := by
      intro other member
      exact absent other (List.mem_cons_of_mem item member)
    simp [lookup,different,ih later]

theorem lookup_member {frozen : List Frozen} (unique : Unique frozen)
    {item : Frozen} (member : item ∈ frozen) :
    lookup item.target.reference frozen = some item := by
  induction frozen with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · simp [lookup]
    · have different := unique.1 item member
      have opposite : first.target.reference ≠ item.target.reference := Ne.symm different
      simp [lookup,opposite,ih unique.2 member]

theorem install_untouched (before after : Environment) {frozen : List Frozen}
    {reference : RegionRef}
    (absent : ∀ item ∈ frozen, item.target.reference ≠ reference) :
    (install before after frozen).regionVersions reference = before.regionVersions reference := by
  simp [install,lookup_miss absent]

theorem install_bound (before after : Environment) {frozen : List Frozen}
    (unique : Unique frozen) {item : Frozen} (member : item ∈ frozen) :
    (install before after frozen).regionVersions item.target.reference = item.bytes := by
  simp [install,lookup_member unique member]

/-- Header scalar substitution may change names and values outside these
    coordinates. Only actual evaluated coordinate agreement is used. -/
theorem install_sound {before after : Environment} {frozen : List Frozen}
    (unique : Unique frozen) {item : Frozen} (member : item ∈ frozen)
    {memory : ByteArray} (known : item.Holds memory)
    (checked : item.matches after = true) :
    item.target.segment.Holds (install before after frozen) memory := by
  simp only [Frozen.matches,Bool.and_eq_true,beq_iff_eq] at checked
  have hp := checked.1
  have hn := checked.2
  refine ⟨item.address,item.width,hp,hn,
    (Sequence.ofBytes item.bytes).slice 0 item.width.toNat,?_,rfl,?_⟩
  · have binding := install_bound before after unique member
    change (Value.region item.target.reference item.target.size).eval (install before after frozen) = _
    rw [Value.region_eval (env := install before after frozen) (by exact hn),binding]
  · intro i inside
    change i < item.width.toNat at inside
    rw [Sequence.slice_at inside,Nat.zero_add]
    exact known.2 i (by simpa only [Sequence.ofBytes,known.1] using inside)

/-- The actual transfer checker turns complete predecessor regions into
    truthful successor parameters. No old region value is evaluated after
    installing any new version, so induction can reuse this statement on
    every traversal of an ordinary loop. -/
theorem transfer_sound {before after result : Environment} {incoming : List Incoming}
    {memory : ByteArray} (known : ∀ source ∈ incoming, source.source.Holds before memory)
    (accepted : transfer before after incoming = some result) :
    ∀ source ∈ incoming, source.target.segment.Holds result memory := by
  cases hc : captureAll before incoming with
  | none => simp [transfer,hc] at accepted
  | some frozen =>
    have parts : (∀ item ∈ frozen, item.matches after = true) ∧
        result = install before after frozen := by
      simpa [transfer,hc] using accepted.symm
    rw [parts.2]
    intro source member
    obtain ⟨item,itemMember,target⟩ := captureAll_targets hc source member
    obtain ⟨actual,actualMember,computed⟩ := captureAll_sources hc item itemMember
    rw [← target]
    exact install_sound (captureAll_unique hc) itemMember
      (capture_sound (known actual actualMember) computed)
      (parts.1 item itemMember)

theorem transfer_untouched {before after result : Environment} {incoming : List Incoming}
    {reference : RegionRef}
    (absent : ∀ source ∈ incoming, source.target.reference ≠ reference)
    (accepted : transfer before after incoming = some result) :
    result.regionVersions reference = before.regionVersions reference := by
  cases hc : captureAll before incoming with
  | none => simp [transfer,hc] at accepted
  | some frozen =>
    have parts : (∀ item ∈ frozen, item.matches after = true) ∧
        result = install before after frozen := by
      simpa [transfer,hc] using accepted.symm
    rw [parts.2]
    apply install_untouched
    intro item member
    obtain ⟨source,sourceMember,computed⟩ := captureAll_sources hc item member
    rw [capture_target computed]
    exact absent source sourceMember

end Decompiler.MemoryBytes.ByteRegionPhi
