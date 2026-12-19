import WideSharedBlockAssembly
import G29Block01RosterReadback
import Mathlib.Data.List.Nodup

namespace RectangularH3.External.G29
open RectangularH3.Packet
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 2200000

def exp01 (i : Fin 608) : Nat := i.val+1

theorem exp01_pos (i : Fin 608) : 0 < exp01 i := Nat.succ_pos i.val

def third01 (ks : List Nat) : Coords 75 :=
  fun k => if k.val ∈ ks then 1 else 0

theorem third01_single (k : Fin 75) : third01 [k.val] = axis k := by
  funext q
  simp only [third01,axis,List.mem_singleton]
  by_cases h : k = q
  · subst q
    simp
  · have h' : q.val ≠ k.val := fun e => h ((Fin.ext e).symm)
    simp [h,h']

def centreKeys01 : List (Nat × List Nat) :=
  starRoster01.map fun (g,w,d) => (endExclusive g-(w+1),d)

theorem centreKeys01_unique : (centreKeys01.map Prod.fst).Nodup := by
  decide +kernel

/-- Outside the Block01 roster the local perturbation is zero; for every
selected star, its active entry is proved to exist and to be unique. -/
def localP01 : ListOf 608 75 := by
  classical
  exact fun i =>
    if h : ∃ ds, (i.val,ds) ∈ centreKeys01 then
      third01 (Classical.choose h)
    else 0

theorem localP01_of_key {i : Fin 608} {ds : List Nat}
    (h : (i.val,ds) ∈ centreKeys01) : localP01 i = third01 ds := by
  let hex : ∃ qs, (i.val,qs) ∈ centreKeys01 := ⟨ds,h⟩
  have hh : (i.val,Classical.choose hex) = (i.val,ds) :=
    List.inj_on_of_nodup_map centreKeys01_unique (Classical.choose_spec hex) h rfl
  have hds : Classical.choose hex = ds := congrArg Prod.snd hh
  simpa [localP01,hex] using congrArg third01 hds

theorem selectedPoint01_bounds (j : Fin 2208) :
    (selectedPoint01 j).1 < 608 ∧ (selectedPoint01 j).2.1 < 608 := by
  obtain ⟨u,v,hu,hv,_⟩ := validatePoint01_readback (selectedPoint01_valid j)
  exact ⟨hu ▸ u.isLt,hv ▸ v.isLt⟩

def pointRow01 (j : Fin 2208) : WideRow 608 25 47 75 :=
  let s := selectedPoint01 j
  ((.inl ⟨s.1,(selectedPoint01_bounds j).1⟩,
    .inl ⟨s.2.1,(selectedPoint01_bounds j).2⟩),third01 s.2.2)

def axisLift01 (k : Fin 2) : Fin 75 := ⟨k.val, by have := k.isLt; omega⟩

def ownerLift01 (k : Fin 2) : Fin 608 := ⟨k.val, by have := k.isLt; omega⟩

theorem owner_ownerLift01 (k : Fin 2) : owner (ownerLift01 k) = axisLift01 k := by
  have hh : ∀ k : Fin 2, owner (ownerLift01 k) = axisLift01 k := by decide +kernel
  exact hh k

abbrev Arm01 := (Fin 2 × Fin 47) ⊕ (Fin 2 × Fin 24)
abbrev J01 := Arm01 ⊕ Fin 2208

def armRow01 : Arm01 → WideRow 608 25 47 75
  | .inl (k,v) => ((.inl (ownerLift01 k),.inr v),axis (owner (ownerLift01 k)))
  | .inr (k,u) => ((.inr u.succ,.inl (ownerLift01 k)),axis (owner (ownerLift01 k)))

def rows01 : J01 → WideRow 608 25 47 75 := Sum.elim armRow01 pointRow01

theorem pointRow01_allowed (j : Fin 2208) :
    WideBlockAllowed owner localP01 exp01 (pointRow01 j) := by
  obtain ⟨i,k,hi,hk,h⟩ := validatePoint01_readback (selectedPoint01_valid j)
  have ee : pointRow01 j = ((.inl i,.inl k),third01 (selectedPoint01 j).2.2) := by
    dsimp only [pointRow01]
    have h₁ : (⟨(selectedPoint01 j).1,(selectedPoint01_bounds j).1⟩ : Fin 608) = i :=
      Fin.ext hi.symm
    have h₂ : (⟨(selectedPoint01 j).2.1,(selectedPoint01_bounds j).2⟩ : Fin 608) = k :=
      Fin.ext hk.symm
    rw [h₁,h₂]
  rw [ee]
  rcases h with ⟨rfl,h0|h1⟩ | ⟨hne,ho,_,g,w,d,hm,hd,hmin,_,_⟩
  · rw [h0,← show (0 : Fin 75).val = 0 by rfl,third01_single]
    exact WideBlockAllowed.radial 0 i
  · rw [h1,← show (1 : Fin 75).val = 1 by rfl,third01_single]
    exact WideBlockAllowed.radial 1 i
  · have mem : (endExclusive g-(w+1),d) ∈ centreKeys01 := List.mem_map.mpr
      ⟨(g,w,d),hm,rfl⟩
    by_cases lt : i < k
    · have hv : i.val ≤ k.val := Nat.le_of_lt lt
      rw [Nat.min_eq_left hv] at hmin
      have hp := localP01_of_key (i := i) (hmin.symm ▸ mem)
      rw [hd,← hp]
      exact WideBlockAllowed.cross i k ho (Nat.add_lt_add_right lt 1)
    · have lt' : k < i := lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm hne)
      have hv : k.val ≤ i.val := Nat.le_of_lt lt'
      rw [Nat.min_eq_right hv] at hmin
      have hp := localP01_of_key (i := k) (hmin.symm ▸ mem)
      rw [hd,← hp]
      exact WideBlockAllowed.transpose k i ho.symm (Nat.add_lt_add_right lt' 1)

theorem rows01_allowed (j : J01) : WideBlockAllowed owner localP01 exp01 (rows01 j) := by
  rcases j with (⟨k,v⟩|⟨k,u⟩)|j
  · exact WideBlockAllowed.second (ownerLift01 k) v
  · exact WideBlockAllowed.first (ownerLift01 k) u.succ
  · exact pointRow01_allowed j

theorem rows01_support (j : J01) (k : Fin 75) (hk : classify k ≠ 0) :
    (rows01 j).2 k = 0 := by
  have hnot₀ : k.val ≠ 0 := fun h => hk ((classify_eq_zero_iff k).2 (.inl h))
  have hnot₁ : k.val ≠ 1 := fun h => hk ((classify_eq_zero_iff k).2 (.inr h))
  rcases j with (⟨z,v⟩|⟨z,u⟩)|j
  · have hh : classify (axisLift01 z) = 0 := by
      apply (classify_eq_zero_iff _).2
      have := z.isLt
      change z.val = 0 ∨ z.val = 1
      omega
    have hne : axisLift01 z ≠ k := fun h => hk (h ▸ hh)
    change axis (owner (ownerLift01 z)) k = 0
    simp [owner_ownerLift01,axis,hne]
  · have hh : classify (axisLift01 z) = 0 := by
      apply (classify_eq_zero_iff _).2
      have := z.isLt
      change z.val = 0 ∨ z.val = 1
      omega
    have hne : axisLift01 z ≠ k := fun h => hk (h ▸ hh)
    change axis (owner (ownerLift01 z)) k = 0
    simp [owner_ownerLift01,axis,hne]
  · obtain ⟨i,v,_,_,h⟩ := validatePoint01_readback (selectedPoint01_valid j)
    have hh := h.elim (fun a => a.2.elim Or.inl (fun b => Or.inr (Or.inl b)))
      (fun b => b.2.2.1)
    change third01 (selectedPoint01 j).2.2 k = 0
    rcases hh with h|h|h <;> simp [third01,h,hnot₀,hnot₁]

#print axioms rows01_allowed
#print axioms rows01_support
end
end RectangularH3.External.G29
