import QuotientSound
import PackedReduced
import FastRows
namespace RectangularH3.QuotientBinary
open Binary (bit val bit_zero bit_xor bit_accum coeff)
open scoped BigOperators

theorem bit_one_if (x : Bool) : bit (if x then 1 else 0) 0 = val x := by
  cases x <;> rfl

theorem proj_uc {D : Reduced} {a b e r : Nat} (h : checkParts D a b e r = true)
    (q : Fin e) (t : Fin r) (i : Fin a) :
    bit (D.uc.at (q.val*r+t.val)) i =
      ∑ j : Fin b, bit (D.d.proj.at q) (i.val*b+j.val) * val (coeff D.d.y b t j) := by
  rw [bit,← bit_one_if,← checkedU h q t i,pu,bit_accum]
  apply Finset.sum_congr rfl
  intro j _
  rw [bit_one_if]
  cases h₁ : (D.d.proj.at q).testBit (i.val*b+j.val) <;>
    cases h₂ : coeff D.d.y b t j <;> simp [bit,val,h₁]

theorem proj_vc {D : Reduced} {a b e r : Nat} (h : checkParts D a b e r = true)
    (q : Fin e) (t : Fin r) (j : Fin b) :
    bit (D.vc.at (q.val*r+t.val)) j =
      ∑ i : Fin a, bit (D.d.proj.at q) (i.val*b+j.val) * val (coeff D.d.x a t i) := by
  rw [bit,← bit_one_if,← checkedV h q t j,pv,bit_accum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bit_one_if]
  cases h₁ : (D.d.proj.at q).testBit (i.val*b+j.val) <;>
    cases h₂ : coeff D.d.x a t i <;> simp [bit,val,h₁]

theorem bit_if_zero (p : Bool) (w l : Nat) :
    bit (if p then w else 0) l = val p * bit w l := by
  cases p <;> simp [val,bit_zero]

theorem val_testBit (n l : Nat) : val (n.testBit l) = bit n l := rfl

theorem bit_reduced {D : Reduced} {a b c e r : Nat}
    (h : checkParts D a b e r = true) (q : Fin e) (k : Fin c) (l : Nat) :
    bit (reducedRow D a b c r q k) l = bit (projRow D.d a b c r q k) l := by
  rw [reducedRow,bit_accum,bit_projRow]
  simp only [bit_if_zero,bit_xor,bit_accum,val_testBit]
  simp_rw [proj_uc h q,proj_vc h q]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin a))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin b)))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring
  · simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin b))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin a))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin b))) (t := (Finset.univ : Finset (Fin a)))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem checked_reduced_output {D : Reduced} {a b c e r : Nat}
    (h : checkParts D a b e r = true) (hm : checkReduced D a b c e r = true) :
    checkProj D.d a b c e r = true := by
  unfold checkProj
  apply FastBinary.checkRange_complete
  intro q hq
  apply FastBinary.checkRange_complete
  intro k hk
  apply beq_iff_eq.mpr
  have he (l : Nat) := (bit_reduced (c := c) h ⟨q,hq⟩ ⟨k,hk⟩ l).symm.trans
    (congrArg (fun v => bit v l) (checkedReduced hm ⟨q,hq⟩ ⟨k,hk⟩))
  apply Nat.eq_of_testBit_eq
  intro l
  have hh := he l
  unfold bit val at hh
  generalize h₁ : (projRow D.d a b c r q k).testBit l = p at hh ⊢
  generalize h₂ : (2^(q*c+k)).testBit l = u at hh ⊢
  cases p <;> cases u <;> first | rfl | contradiction

theorem reduced_grid {D : Reduced} {a b c e r : Nat} (hpos : 0 < a*b*c)
    (ho : checkOld D.d a b e r = true) (hp : checkParts D a b e r = true)
    (hm : checkReduced D a b c e r = true) : GridSpan a b c r :=
  quotient_grid hpos ho (checked_reduced_output hp hm)

#print axioms reduced_grid
end RectangularH3.QuotientBinary

