import CoreFanLiteralLowCommon306
import CoreFanLowTransverse287
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ}

theorem literal_contact_relabel307
    (f : Fiber293 a b c → P302 a b c r) (x : Arm293 a b c r → ℂ)
    (e : Equiv.Perm (Fin r))
    (hf : ∀ j, eval (x ∘ relabel287 e) (f j) = eval x (f j)) :
    actualContactSum302 f (x ∘ relabel287 e) = actualContactSum302 f x := by
  have pair (i : Fin r) : (pairPoly300 (c:=c) i).map (eval (x ∘ relabel287 e)) =
      (pairPoly300 (c:=c) (e i)).map (eval x) := by
    ext p j
    cases j <;> simp [pairPoly300,Matrix.map_apply,apply_ite (eval _),relabel287]
  have test (i : Fin r) : (contactTests300 i f).map (eval (x ∘ relabel287 e)) =
      (contactTests300 (e i) f).map (eval x) := by
    unfold contactTests300
    rw [Matrix.map_mul,Matrix.map_mul,pair]
    congr 1
    ext k p
    exact hf (p,k)
  have hess (i : Fin r) : (hessianPoly300 i f).map (eval (x ∘ relabel287 e)) =
      (hessianPoly300 (e i) f).map (eval x) := by
    ext p q
    cases p <;> cases q <;> simp only [hessianPoly300,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,map_zero,eval_X,hf] <;> rfl
  have border (i : Fin r) : (literalBorder300 i f).map (eval (x ∘ relabel287 e)) =
      (literalBorder300 (e i) f).map (eval x) := by
    rw [literal_border_eval300,literal_border_eval300,test,hess]
  have image (i : Fin r) : (contactImagePoly300 (c:=c) i).map (eval (x ∘ relabel287 e)) =
      (contactImagePoly300 (c:=c) (e i)).map (eval x) := by
    ext p j
    cases j with
    | inl j => exact congrFun (congrFun (pair i) p) j
    | inr j => rfl
  have rad : literalRadial302 (x ∘ relabel287 e) = literalRadial302 x ∘ e := rfl
  unfold actualContactSum302
  simp_rw [border,image,rad, Set.range_comp]
  have h : Set.range (fun i : Fin r => ((ker ((literalBorder300 i f).map (eval x)).mulVecLin).map
        ((contactImagePoly300 i).map (eval x)).mulVecLin)) =
      Set.range (fun i : Fin r => ((ker ((literalBorder300 (e i) f).map (eval x)).mulVecLin).map
        ((contactImagePoly300 (e i)).map (eval x)).mulVecLin)) := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e.symm j, by simp only [e.apply_symm_apply]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e j,rfl⟩
  rw [iSup, iSup, ← h, e.surjective.range_eq,Set.image_univ]

theorem literal_low_shadow_relabel307
    (f : Fiber293 a b c → P302 a b c r) (x : Arm293 a b c r → ℂ)
    (e : Equiv.Perm (Fin r))
    (hf : ∀ j, eval (x ∘ relabel287 e) (f j) = eval x (f j))
    (i : Fin r) :
    ((actualContactSum302 f (x ∘ relabel287 e)).comap
        ((pairPoly300 i).map (eval (x ∘ relabel287 e))).mulVecLin).map
          ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval (x ∘ relabel287 e))).mulVecLin =
    ((actualContactSum302 f x).comap ((pairPoly300 (e i)).map (eval x)).mulVecLin).map
          ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval x)).mulVecLin := by
  rw [literal_contact_relabel307 f x e hf]
  congr 2
  · ext p j
    cases j <;> simp [pairSecond301,Matrix.map_apply,apply_ite (eval _)]
  · ext p j
    cases p <;> simp [pairPoly300,Matrix.map_apply,apply_ite (eval _),relabel287]

#print axioms literal_contact_relabel307
#print axioms literal_low_shadow_relabel307
end
end RectangularH3.FortyEight.SmallWide
