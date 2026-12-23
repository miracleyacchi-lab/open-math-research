import EvenDivisorNormalPrefix1442
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial
open RectangularH3.Contact
open scoped BigOperators Matrix
noncomputable section

def prefixSolution1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (z:Fin N→Fin l→ℂ) (y:Fin N→Fin B→ℂ) (j:ℕ) :
    Submodule ℂ (Form1442 l k) :=
  (LinearMap.ker (prefixNormalMap1442 D P Q z y j)).map D.subtype

theorem prefixSolution_mem1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (z:Fin N→Fin l→ℂ) (y:Fin N→Fin B→ℂ) (j:ℕ) (F:Form1442 l k) :
    F∈prefixSolution1442 D P Q z y j ↔ F∈D ∧
      ∀ i:Fin N,i.val<j→dotProduct (F (z i)) (P (y i))=0 ∧ dotProduct (F (z i)) (Q (y i))=0 := by
  constructor
  · rintro ⟨G,hG,rfl⟩
    refine ⟨G.property,?_⟩
    intro i hi
    have h:=LinearMap.mem_ker.mp hG
    have h0:=congrFun h (i,0)
    have h1:=congrFun h (i,1)
    constructor
    · change (if i.val<j then dotProduct (G.val (z i)) (if (0:Fin 2)=0 then P (y i) else Q (y i)) else 0)=0 at h0
      change dotProduct (G.val (z i)) (P (y i))=0
      simpa [hi] using h0
    · change (if i.val<j then dotProduct (G.val (z i)) (if (1:Fin 2)=0 then P (y i) else Q (y i)) else 0)=0 at h1
      change dotProduct (G.val (z i)) (Q (y i))=0
      simpa [hi] using h1
  · rintro ⟨hF,hF0⟩
    refine ⟨⟨F,hF⟩,?_ ,rfl⟩
    change prefixNormalMap1442 D P Q z y j ⟨F,hF⟩=0
    funext r
    change (if r.1.val<j then dotProduct (F (z r.1))
      (if r.2=0 then P (y r.1) else Q (y r.1)) else 0)=0
    by_cases h:r.1.val<j
    · rw [if_pos h]
      split_ifs with h0
      · exact (hF0 r.1 h).1
      · exact (hF0 r.1 h).2
    · rw [if_neg h]

#print axioms prefixSolution_mem1442
end
end RectangularH3.EvenDivisor
