import X2LongPhysicalMoments1237
import X2LiteralDonor0134
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.X2
open scoped BigOperators
open Module

/-- V24 §§8.28,8.38: the very same basic-knot extraction coefficients
are independent, have zero mass, and read the long ideal row as a
literal original difference column plus its allowed ordinary shear.
The extra labels occur only as evaluation points. This supplies the
actual input to the interval rank proof, not the ideal rank bound. -/
theorem x2_long_primary_literal_read1442
    {k B E I J D : Type*} [Field k] [DecidableEq k] [Fintype B] [Fintype D]
    (sl : B⊕E→k) (hs : Function.Injective sl) (u : ℕ)
    (exp : D↪Fin (Fintype.card B))
    (hpos : ∀ a,0<(exp a).val) (hdeg : ∀ a,u-1≤(exp a).val) :
    ∃ coeff : ℕ→k, ∃ W : D→B→k,
      LinearIndependent k W ∧ (∀ a,∑ j,W a j=0) ∧
      ∀ (c : ℕ→I→k) (z : B⊕E→J→k),
        let Y := fun h : B⊕E => ∑ i : Fin (Fintype.card B),
          basicHorner0203 coeff (Fintype.card B) i (sl h) • c i.val
        let A : LiteralDonor0134 k B E I J := ⟨sl,(fun h=>sl h^u),Y,z⟩
        ∀ a h ij,
          primaryDifference0134 A h (W a) ij +
            (∑ j : B, if sl (.inl j)=sl h then
              W a j * ((u:k) * (sl h)^(u-1)) else 0) * ordinary0134 A h ij
            = (∑ l ∈ Finset.range u, (sl h)^(u-1-l) * c ((exp a).val-l) ij.1) * z h ij.2 := by
  classical
  obtain ⟨coeff,W₀,hW₀⟩ := long_actual_horner_ratio1237 (V:=k) (sl ∘ Sum.inl)
    (hs.comp Sum.inl_injective)
  let W := W₀ ∘ exp
  let test (a : D) (j : B) := basicHorner0203 coeff (Fintype.card B) (exp a) (sl (.inl j))
  let read : (B→k)→ₗ[k](D→k) :=
    { toFun := fun w a=>∑ j,w j*test a j
      map_add' := fun x y=>by
        funext a
        simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := fun c x=>by
        funext a
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum] }
  have hTest (a b : D) : read (W a) b = if a=b then 1 else 0 := by
    let c : ℕ→k := fun n=>if n=(exp b).val then 1 else 0
    have hh := (hW₀ (exp a) (hpos a)).2 1 (by omega) c 0
    change (∑ j : B, (W a j * longPowerRatio1237 1 (sl (.inl j)) 0) •
      (∑ i : Fin (Fintype.card B), basicHorner0203 coeff (Fintype.card B) i (sl (.inl j)) • c i.val)) =
      (∑ l ∈ Finset.range 1, (0:k)^(1-1-l) • c ((exp a).val-l)) at hh
    simp [longPowerRatio1237] at hh
    have hY (j : B) : (∑ i : Fin (Fintype.card B),basicHorner0203 coeff (Fintype.card B) i
        (sl (.inl j))*c i.val)=test b j := by
      rw [Finset.sum_eq_single (exp b)]
      · simp [c,test]
      · intro i _ hi
        have hn : i.val≠(exp b).val := fun h=>hi (Fin.ext h)
        simp [c,hn]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    have hh' : read (W a) b=c (exp a).val := by
      simp only [hY] at hh
      exact hh
    rw [hh']
    by_cases h : a=b
    · subst b
      simp [c]
    · have hn : (exp a).val≠(exp b).val := fun he=>h (exp.injective (Fin.ext he))
      simp [c,h,hn]
  have he : (read ∘ W) = Pi.basisFun k D := by
    funext a b
    rw [Function.comp_apply,hTest]
    by_cases h : a=b <;> simp [Pi.basisFun_apply,h,eq_comm]
  have hLI : LinearIndependent k W := by
    apply LinearIndependent.of_comp read
    rw [he]
    exact (Pi.basisFun k D).linearIndependent
  refine ⟨coeff,W,hLI,fun a=>(hW₀ (exp a) (hpos a)).1,?_⟩
  intro c z Y A a h ij
  have hm := (hW₀ (exp a) (hpos a)).2 u (hdeg a) (fun n=>c n ij.1) (sl h)
  change (∑ j : B,(W a j*longPowerRatio1237 u (sl (.inl j)) (sl h)) •
    (∑ i : Fin (Fintype.card B),basicHorner0203 coeff (Fintype.card B) i (sl (.inl j)) • c i.val ij.1)) =
      (∑ l ∈ Finset.range u,(sl h)^(u-1-l) • c ((exp a).val-l) ij.1) at hm
  simp only [smul_eq_mul] at hm
  have hy (j : B) : Y (.inl j) ij.1 =
      ∑ i : Fin (Fintype.card B),basicHorner0203 coeff (Fintype.card B) i (sl (.inl j))*c i.val ij.1 := by
    simp [Y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [←hy] at hm
  have hcorr (j : B) :
      W a j*((sl (.inl j)^u-sl h^u)/(sl (.inl j)-sl h))*Y (.inl j) ij.1 +
        (if sl (.inl j)=sl h then W a j*((u:k)*sl h^(u-1)) else 0)*Y h ij.1 =
      (W a j*longPowerRatio1237 u (sl (.inl j)) (sl h))*Y (.inl j) ij.1 := by
    rw [long_power_ratio_read1237]
    by_cases hj : sl (.inl j)=sl h
    · have hj' : Sum.inl j=h := hs hj
      rw [hj',if_pos rfl]
      simp
    · simp only [if_neg hj,zero_mul,add_zero]
  have hread := congrArg (fun t : k=>t*z h ij.2) hm
  change ((∑ j : B,(W a j*longPowerRatio1237 u (sl (.inl j)) (sl h))*Y (.inl j) ij.1) * z h ij.2) = _ at hread
  simp only [primaryDifference0134,ordinary0134,A]
  calc
    _ = ((∑ j : B,W a j*((sl (.inl j)^u-sl h^u)/(sl (.inl j)-sl h))*Y (.inl j) ij.1) +
        (∑ j : B, if sl (.inl j)=sl h then W a j*((u:k)*sl h^(u-1)) else 0)*Y h ij.1)*z h ij.2 := by ring
    _ = (∑ j : B, (W a j*((sl (.inl j)^u-sl h^u)/(sl (.inl j)-sl h))*Y (.inl j) ij.1 +
        (if sl (.inl j)=sl h then W a j*((u:k)*sl h^(u-1)) else 0)*Y h ij.1))*z h ij.2 := by
          rw [Finset.sum_mul,←Finset.sum_add_distrib]
    _ = (∑ j : B,(W a j*longPowerRatio1237 u (sl (.inl j)) (sl h))*Y (.inl j) ij.1)*z h ij.2 :=
        congrArg (fun t:k=>t*z h ij.2) (Finset.sum_congr rfl (fun j _=>hcorr j))
    _ = _ := hread

#print axioms x2_long_primary_literal_read1442
end RectangularH3.X2
