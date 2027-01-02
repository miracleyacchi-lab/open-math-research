import U2Next
namespace RectangularH3.U2Jan.Next
open Boundary CentralRate Submission
set_option maxHeartbeats 17000000
set_option maxRecDepth 45000
set_option Elab.async false
theorem missed5 : ∀ d : Fin 288, ¬Shifted.PairOK 5 2001 667 d.val := by decide +kernel
theorem missed6 : ∀ d : Fin 288, ¬Shifted.PairOK 6 2001 667 d.val := by decide +kernel

theorem five_left : Outer 5 2001 667 ∧ Low 5 2001 667 ∧ Unpaid 5 2001 667 := by
  have w := LowLayout.strict_test.1.1
  refine ⟨⟨w.core,by unfold Edge;dsimp only;decide +kernel,⟨by decide +kernel,?_⟩,by decide⟩,
    ⟨w.frac,LowLayout.local73 w⟩,⟨.inl ⟨rfl,?_⟩,?_⟩⟩
  · rintro ⟨_,_,t,eq,h⟩
    rcases h with ⟨h,_⟩|⟨_,_,h,_⟩|⟨h,_⟩ <;>omega
  · rw [←LowLayout.expect (by decide)];decide +kernel
  intro d hd
  exact missed5 ⟨d,hd.trans_lt (by decide +kernel)⟩

theorem six_left : Outer 6 2001 667 ∧ Low 6 2001 667 ∧ Unpaid 6 2001 667 := by
  have w := LowLayout.strict_test.2.1
  refine ⟨⟨w.core,by unfold Edge;dsimp only;decide +kernel,⟨by decide +kernel,?_⟩,by decide⟩,
    ⟨w.frac,LowLayout.local73 w⟩,⟨.inr ⟨rfl,?_⟩,?_⟩⟩
  · rintro ⟨_,_,t,eq,h⟩
    rcases h with ⟨h,_⟩|⟨_,_,h,_⟩|⟨h,_⟩ <;>omega
  · rw [←LowLayout.expect (by decide)];decide +kernel
  intro d hd
  exact missed6 ⟨d,hd.trans_lt (by decide +kernel)⟩

#print axioms five_left
#print axioms six_left
end RectangularH3.U2Jan.Next
