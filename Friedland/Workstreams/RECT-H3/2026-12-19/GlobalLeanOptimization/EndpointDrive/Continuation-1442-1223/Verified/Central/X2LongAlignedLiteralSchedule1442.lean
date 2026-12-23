import X2LongPrimaryLiteralRead1442
import Mathlib.Algebra.BigOperators.Intervals

namespace RectangularH3.X2
open scoped BigOperators
open Module

/-- Pair a real literal receiver column against its coordinate conormal. -/
def longPair1442 {K l : ℕ} (X : Fin K × Fin l → ℂ) :
    (Fin K × Fin l → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun v => ∑ ij,X ij * v ij
    map_add' := fun v w=>by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := fun c v=>by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      ring }

def longAxisBasis1442 {K : ℕ} (s : ℕ) (i : Fin K) : ℂ :=
  if s=i.val then 1 else 0

def longAxisPad1442 {K l : ℕ} (X : Fin K × Fin l→ℂ) (s : ℕ) (j : Fin l) : ℂ :=
  if h:s<K then X (⟨s,h⟩,j) else 0

theorem long_pair_axis1442 {K l : ℕ} (X : Fin K × Fin l→ℂ) (s : ℕ) (z : Fin l→ℂ) :
    longPair1442 X (fun ij=>longAxisBasis1442 s ij.1 * z ij.2) =
      ∑ j,longAxisPad1442 X s j * z j := by
  classical
  change (∑ ij : Fin K × Fin l,X ij * (longAxisBasis1442 s ij.1 * z ij.2)) = _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : s<K
  · let i : Fin K := ⟨s,hs⟩
    rw [Finset.sum_eq_single i]
    · simp [longAxisBasis1442,longAxisPad1442,hs,i]
    · intro x _ hx
      have hne : s≠x.val := fun hh=>hx (Fin.ext hh.symm)
      simp [longAxisBasis1442,hne]
    · simp
  · simp only [longAxisPad1442,dif_neg hs,zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hne : s≠i.val := fun hh=>hs (hh ▸ i.isLt)
    simp [longAxisBasis1442,hne]

/-- V24 §8.38, aligned P=q*l. Reserve w (positive, ≤q) coordinates of the
ordinary last interval first, followed by m disjoint complete q-coordinate
difference blocks. This is an actual basic-only coefficient schedule with
all real original differences plus ordinary shears. There is no eta
specialization in this aligned branch. -/
theorem x2_long_aligned_literal_schedule1442
    {p e l q w m : ℕ} (hq : 0<q) (hw : 0<w) (_hwq : w≤q)
    (hK : w+m*q≤p)
    (sl : Fin p⊕Fin e→ℂ) (hs : Function.Injective sl)
    (z : Fin p⊕Fin e→Fin l→ℂ) :
    let K:=w+m*q
    ∃ A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l),
      ∃ coeff : ℕ→ℂ, ∃ W : Fin m→Fin p→ℂ,
      A.slope=sl ∧ A.speed=(fun h=>sl h^q) ∧ A.z=z ∧
      A.y=(fun h=>∑ i : Fin p,basicHorner0203 coeff p i (sl h) • longAxisBasis1442 i.val) ∧
      LinearIndependent ℂ W ∧ (∀ a,∑ j,W a j=0) ∧
      ∀ X : Fin K × Fin l→ℂ,
        (∀ h,longPair1442 X (ordinary0134 A h)=0) →
        (∀ a h,longPair1442 X (primaryDifference0134 A h (W a))=0) →
        ∀ (a : Fin m) h,
          (∑ s ∈ Finset.range q,(sl h)^s *
            (∑ j,longAxisPad1442 X (w+a.val*q+s) j * z h j))=0 := by
  classical
  intro K
  let exv (a : Fin m) := w+(a.val+1)*q-1
  have hexlt (a : Fin m) : exv a < p := by
    have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_eq_add_one] at h
    dsimp [exv]
    omega
  have hexmon : StrictMono exv := by
    intro a b hab
    have hab' : a.val+1<b.val+1 := by omega
    have h := Nat.mul_lt_mul_of_pos_right hab' hq
    dsimp [exv]
    omega
  let exp : Fin m↪Fin (Fintype.card (Fin p)) :=
    ⟨fun a=>⟨exv a,by simpa using hexlt a⟩,fun a b h=>hexmon.injective (congrArg Fin.val h)⟩
  have hpos (a : Fin m) : 0<(exp a).val := by
    have h := Nat.mul_le_mul_right q (show 1≤a.val+1 by omega)
    change 0<w+(a.val+1)*q-1
    omega
  have hdeg (a : Fin m) : q-1≤(exp a).val := by
    have h := Nat.mul_le_mul_right q (show 1≤a.val+1 by omega)
    change q-1≤w+(a.val+1)*q-1
    omega
  obtain ⟨coeff,W,hLI,hMass,hRead⟩ :=
    x2_long_primary_literal_read1442 (I:=Fin K) (J:=Fin l) sl hs q exp hpos hdeg
  let c : ℕ→Fin K→ℂ := fun n=>longAxisBasis1442 n
  let Y : Fin p⊕Fin e→Fin K→ℂ := fun h=>∑ i : Fin p,basicHorner0203 coeff p i (sl h) • c i.val
  let A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l) := ⟨sl,fun h=>sl h^q,Y,z⟩
  refine ⟨A,coeff,W,rfl,rfl,rfl,rfl,hLI,hMass,?_⟩
  intro X hOrd hDiff a h
  let α := ∑ j : Fin p, if sl (.inl j)=sl h then
    W a j*((q:ℂ)*(sl h)^(q-1)) else 0
  have hV : primaryDifference0134 A h (W a) + α • ordinary0134 A h =
    ∑ s ∈ Finset.range q,(sl h)^(q-1-s) •
      (fun ij : Fin K×Fin l=>c ((exp a).val-s) ij.1 * z h ij.2) := by
    funext ij
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    have hYeq : (fun h : Fin p⊕Fin e =>
      ∑ i : Fin (Fintype.card (Fin p)),basicHorner0203 coeff (Fintype.card (Fin p)) i (sl h) • c i.val)=Y := by
      funext h
      exact congrArg (fun n : ℕ=>∑ i : Fin n,basicHorner0203 coeff n i (sl h) • c i.val)
        (Fintype.card_fin p)
    have hv := hRead c z a h ij
    rw [hYeq] at hv
    simpa only [A,α,Finset.sum_mul,mul_assoc] using hv
  have hPair := congrArg (longPair1442 X) hV
  simp only [map_add,map_smul,map_sum,hOrd h,hDiff a h,smul_eq_mul,mul_zero,add_zero] at hPair
  simp only [c,long_pair_axis1442] at hPair
  have hsum : (∑ s ∈ Finset.range q,(sl h)^(q-1-s) *
    (∑ j,longAxisPad1442 X ((exp a).val-s) j * z h j))=0 := hPair.symm
  rw [← Finset.sum_range_reflect] at hsum
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro s hs'
  have hs'' := Finset.mem_range.mp hs'
  have h1 : q-1-(q-1-s)=s := by omega
  have h2 : (exp a).val-(q-1-s)=w+a.val*q+s := by
    change w+(a.val+1)*q-1-(q-1-s)=w+a.val*q+s
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [h1,h2]

#print axioms long_pair_axis1442
#print axioms x2_long_aligned_literal_schedule1442
end RectangularH3.X2
