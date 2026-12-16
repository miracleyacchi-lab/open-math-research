import EchoForestCoeffs39
import EchoForestRead39
import EchoForestSystem39

/-! Uniform, exact common-denominator clearing for a designated mixed
equation over the complex field; no modular division is necessary. -/
namespace RectangularH3.Wide29.Forest39.Raster.Sheet
noncomputable section
variable {j t k q n den : ℕ} [NeZero q] [NeZero t] [NeZero k]
    {B : Sheet j t k q n}

omit [NeZero t] [NeZero k] in
theorem count_eq (ok : B.clear den=true) (r : Fin j) (z : Bool) (h : Fin k) :
    (den : ℂ)=((den/B.test r.val r.val z h.val : ℕ) : ℂ)*
      B.frame.value r (.inl (r,z)) h := by
  have e := read (bits (read ok r) z) h
  rw [←test_eq,←Nat.cast_mul,e]

theorem multi_eq (a : B.basic) (ok : B.clear den=true)
    (r m : Fin j) (z : Bool) (i : Fin n) :
    (B.multi den r.val m.val z i.val : ℂ)=
      (polarity z*(den : ℂ))*cross B.frame B.address r m z i := by
  rw [multi,tally_eq,Nat.cast_sum,cross,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Nat.cast_mul,Nat.cast_mul,star_eq a,test_eq,count_eq ok r z h]
  let c := B.frame.value r (.inl (r,z)) h
  have e := B.score_ne r (.inl (r,z)) h
  symm
  calc
    _ = polarity z*(↑(den/B.test r.val r.val z h.val : ℕ))*
        (num B.frame B.address r z h i/c*c)*B.frame.value m (.inl (r,z)) h := by
          unfold c
          ring
    _ = _ := by rw [div_mul_cancel₀ _ e];ring

omit [NeZero q] in
theorem corner_eq (B : Sheet j t k q n) (e : Fin t) (i : Fin n) :
    (B.corner e.val i.val : ℂ)=extraAt B.address e 0 i := by
  have w : B.idx i.val=e.val ∧ B.pos i.val=0 ↔ B.address i=(e,0) := by
    constructor
    · intro h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    intro h
    exact ⟨congrArg (fun u => u.1.val) h,congrArg (fun u => u.2.val) h⟩
  rw [corner,extraAt]
  by_cases h : B.address i=(e,0)
  · rw [if_pos (w.mpr h),if_pos h,Nat.cast_one]
  rw [if_neg (mt w.mp h),if_neg h,Nat.cast_zero]

omit [NeZero t] [NeZero k] [NeZero q] in
theorem row_map {f g : ℕ → ℕ} {m : ℂ} {b : Fin n → ℂ}
    (ok : run n (fun i => f i=g i)=true)
    (val : ∀ i : Fin n, (g i.val : ℂ)=m*b i) :
    LiftRow (liftRow f) b := by
  refine ⟨m,?_⟩
  intro i
  rw [liftRow,Int.cast_natCast,read ok i,val]

#print axioms multi_eq
#print axioms corner_eq
#print axioms row_map
end
end RectangularH3.Wide29.Forest39.Raster.Sheet
