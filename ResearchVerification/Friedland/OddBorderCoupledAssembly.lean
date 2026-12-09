import ResearchVerification.Friedland.OddBorderPairAssembly

/-! A uniform detector of the distinguished coordinate by groups
of at most four slices. Missing slice slots are padded with zero
covectors, not with extra rank-one points. -/

namespace ResearchVerification.Friedland.OddBorderCoupledAssembly

open scoped BigOperators
open OddBorderFreeCoordinates

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def groupX (e : I → G × Fin 4) (g : G) (i : I) : ℂ :=
  if (e i).1=g then 1 else 0

def push (e : I → G × Fin 4) (f : I → ℂ) (g : G) (k : Fin 4) : ℂ :=
  ∑ i, if e i=(g,k) then f i else 0

omit [DecidableEq I] [Fintype G] in
theorem moment_push (e : I → G × Fin 4) (f : I → ℂ)
    (g : G) (w : Fin 4 → ℂ) :
    (∑ k, w k*push e f g k)=
      ∑ i, groupX e g i*(w (e i).2*f i) := by
  simp only [push,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hg : (e i).1=g
  · have H (k : Fin 4) : (e i)=(g,k) ↔ (e i).2=k := by
      constructor
      · exact fun h => congrArg Prod.snd h
      · intro h
        exact Prod.ext hg h
    simp [H,groupX,hg,mul_ite]
  · have H (k : Fin 4) : e i≠(g,k) := fun h => hg (congrArg Prod.fst h)
    simp [H,groupX,hg]

omit [Fintype G] in
theorem push_eq (e : I → G × Fin 4) (he : Function.Injective e)
    (f : I → ℂ) (i : I) : push e f (e i).1 (e i).2=f i := by
  simp [push,Prod.mk.eta,he.eq_iff]

omit [Fintype G] in
/-- The actual old points supported on at most four slices and the
single distinguished long coordinate eliminate both coupled covectors. -/
theorem grouped_star_zero (e : I → G × Fin 4) (he : Function.Injective e)
    (T : G → Fin 4 → ℝ) (hpos : ∀ g k, 0<T g k)
    (hinj : ∀ g, Function.Injective (T g))
    (p q : I → ℂ)
    (hrel : ∀ i, p i=((T (e i).1 (e i).2:ℂ)^3)*q i)
    (h0 : ∀ g, (∑ i,groupX e g i*p i)=0)
    (h1 : ∀ g, (∑ i,(T (e i).1 (e i).2:ℂ)*groupX e g i*p i)=0)
    (h2 : ∀ g, (∑ i,groupX e g i*q i)=0)
    (h3 : ∀ g, (∑ i,(T (e i).1 (e i).2:ℂ)^2*groupX e g i*q i)=0) :
    p=0 ∧ q=0 := by
  have hpush (g : G) : push e q g=0 := by
    apply four_moments_zero (T g) (push e q g) (hpos g) (hinj g)
    · have H := moment_push e q g (fun _ => 1)
      simp only [one_mul] at H
      exact H.trans (h2 g)
    · rw [moment_push]
      calc
        _ = ∑ i,(T (e i).1 (e i).2:ℂ)^2*groupX e g i*q i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hh : (e i).1=g <;> simp [groupX,hh]
        _ = 0 := h3 g
    · rw [moment_push]
      calc
        _ = ∑ i,groupX e g i*p i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrel]
          by_cases hh : (e i).1=g <;> simp [groupX,hh]
        _ = 0 := h0 g
    · rw [moment_push]
      calc
        _ = ∑ i,(T (e i).1 (e i).2:ℂ)*groupX e g i*p i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrel]
          by_cases hh : (e i).1=g
          · simp only [groupX,hh,if_true,mul_one,one_mul]
            ring
          · simp [groupX,hh]
        _ = 0 := h1 g
  have hq : q=0 := by
    funext i
    rw [← push_eq e he q i,hpush]
    rfl
  refine ⟨?_,hq⟩
  funext i
  rw [hrel,hq]
  simp

#print axioms grouped_star_zero

end ResearchVerification.Friedland.OddBorderCoupledAssembly
