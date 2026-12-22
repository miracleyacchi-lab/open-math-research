import ThirdG8ActualAffineMargin0203
import Mathlib.Algebra.BigOperators.Fin
import ThirdG9StepBChronologicalRead0945
import ThirdG9StepBSpecialStock0945

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

private theorem g8_native_mass_ofFn1034 (n : ℕ) (flags : Fin n → Bool) :
    g8OneWayStarMass0203 (List.ofFn flags) =
      ∑ i : Fin n, if flags i then n-i.val-1 else 0 := by
  induction n with
  | zero => simp [g8OneWayStarMass0203]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    simp only [g8OneWayStarMass0203,List.length_ofFn,Fin.val_zero,Nat.sub_zero,
      Nat.add_sub_cancel,Fin.val_succ,Nat.add_sub_add_right]
    rw [ih (fun i => flags i.succ)]
    omega

/-- For a retained intact t-donor, the G8 flags of an actual Step B
selection read back the exact sum of native star weights. The source
marks are retained original labels, not a new list chosen for hPay. -/
theorem g9_native_t_fibre_mass1034 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t)
    (S : Finset (Fin R)) (d : Fin v) (hOld : ∀ j, g9_native_t_labels0453 hR d j∈S)
    (part : ℕ → Fin c)
    (hRead : ∀ x : Fin S.card, part x.val=
      g9NativePhysicalOwners0331 hR hc
        (g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S x).val)
    (chosen : Finset (Fin R)) :
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let o := g9_native_t_donor0453 hc d
    let sel := fun j : ℕ => ∃ i : Fin S.card, i.val=j ∧ (ord i).val∈chosen
    g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel o) =
      ∑ j : Fin t, if g9_native_t_labels0453 hR d j∈chosen then
        g9NativeTwoSizeWeight0945 hR hc (g9_native_t_labels0453 hR d j) else 0 := by
  classical
  dsimp only
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let o := g9_native_t_donor0453 hc d
  let sel := fun j : ℕ => ∃ i : Fin S.card, i.val=j ∧ (ord i).val∈chosen
  let n := g8LiteralFibreLength0245 S.card part o
  obtain ⟨hn,hLiteral⟩ := g9_native_t_fibre_read0945 hR hc d S hOld part hRead
  rw [g8ActualFibreSelections0134]
  change g8OneWayStarMass0203 (List.ofFn (fun i : Fin n =>
    @decide (sel (((g8FibreOrder0134 (s:=S.card) part o) i).val.val)) (Classical.propDecidable _))) = _
  rw [g8_native_mass_ofFn1034]
  apply Fintype.sum_equiv (finCongr hn).symm
  intro i
  let j := (finCongr hn).symm i
  have hi : Fin.cast hn j=i := by
    exact (finCongr hn).apply_symm_apply i
  let f (k : Fin n) : Fin R := (ord ((g8FibreOrder0134 (s:=S.card) part o) k).val).val
  have hR' : f i = g9_native_t_labels0453 hR d j := (congrArg f hi.symm).trans (hLiteral j)
  have he : sel (((g8FibreOrder0134 (s:=S.card) part o) i).val.val) ↔
      g9_native_t_labels0453 hR d j∈chosen := by
    constructor
    · rintro ⟨k,hk,hm⟩
      have hj : k=((g8FibreOrder0134 (s:=S.card) part o) i).val := Fin.ext hk
      have hm' : f i ∈ chosen := Eq.mp (congrArg (fun k : Fin S.card => (ord k).val ∈ chosen) hj) hm
      exact Eq.mp (congrArg (fun k : Fin R => k ∈ chosen) hR') hm'
    · intro h
      refine ⟨(g8FibreOrder0134 (s:=S.card) part o i).val,rfl,?_⟩
      exact Eq.mpr (congrArg (fun k : Fin R => k ∈ chosen) hR') h
  have hWh : g9NativeWeightLabel0922 hR ht d (t-1-j.val)=g9_native_t_labels0453 hR d j := by
    unfold g9NativeWeightLabel0922
    congr 1
    apply Fin.ext
    change t-1-(t-1-j.val)=j.val
    have := j.isLt
    omega
  have hw := g9_native_donor_two_size_weight0945 hR hc ht d (w:=t-1-j.val) (by omega)
  rw [hWh] at hw
  have hji : i.val=j.val := (congrArg Fin.val hi).symm
  change (if @decide (sel (((g8FibreOrder0134 (s:=S.card) part o) i).val.val)) (Classical.propDecidable _) then
    n-i.val-1 else 0) = (if g9_native_t_labels0453 hR d j∈chosen then
      g9NativeTwoSizeWeight0945 hR hc (g9_native_t_labels0453 hR d j) else 0)
  rw [hw,hji]
  have hEq : n-j.val-1=t-1-j.val := by change t=n at hn; omega
  rw [hEq]
  by_cases h : g9_native_t_labels0453 hR d j∈chosen
  · simp [h,he.mpr h]
  · have hh := fun hp => h (he.mp hp)
    exact by simp [h, show ¬ sel (((g8FibreOrder0134 (s:=S.card) part o) i).val.val) from hh]

end
end RectangularH3.ThirdG9
