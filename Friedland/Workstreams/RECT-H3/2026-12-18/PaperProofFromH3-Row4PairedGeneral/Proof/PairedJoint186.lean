import SplitSeatAssembly160
import SplitHeadGate159

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160
noncomputable section

variable {I : Type*} {k c e r b : ℕ}

def pairedJoint (G : Matrix (Fin c) (Fin e) (MvPolynomial (RawVar r c) ℂ))
    (M : I → Matrix (Fin k) (Fin k) (MvPolynomial (RawVar r b) ℂ)) (label : I → Fin k → Fin r) :
    Matrix (Fin k × Fin e) (I × Fin k) (MvPolynomial (RawVar r b ⊕ RawVar r c) ℂ) :=
  fun i j => rename (Sum.inl : RawVar r b → RawVar r b ⊕ RawVar r c) (M j.1 i.1 j.2) *
    rename Sum.inr (vecMul (rawPoly (b:=c) (label j.1 j.2)) G i.2)

theorem paired_joint_col (G : Matrix (Fin c) (Fin e) (MvPolynomial (RawVar r c) ℂ))
    (M : I → Matrix (Fin k) (Fin k) (MvPolynomial (RawVar r b) ℂ)) (label : I → Fin k → Fin r)
    (x : RawVar r b → ℂ) (q : RawVar r c → ℂ) (j : I × Fin k) :
    ((pairedJoint G M label).map (eval (Sum.elim x q))).col j =
      pair (((M j.1).map (eval x)).col j.2)
        (vecMul ((fun l => q (label j.1 j.2,l))) (G.map (eval q))) := by
  have h := congrFun (map_vecMul_cleared (I:=Fin c) (J:=Fin e) (eval q)
    (rawPoly (b:=c) (label j.1 j.2)) G)
  funext i
  change eval (Sum.elim x q)
    (rename (Sum.inl : RawVar r b → RawVar r b ⊕ RawVar r c) (M j.1 i.1 j.2) *
     rename Sum.inr (vecMul (rawPoly (b:=c) (label j.1 j.2)) G i.2)) =
    eval x (M j.1 i.1 j.2) *
      vecMul ((fun l => q (label j.1 j.2,l))) (G.map (eval q)) i.2
  simp only [map_mul,eval_rename,show (Sum.elim x q) ∘ Sum.inl=x from rfl,
    show (Sum.elim x q) ∘ Sum.inr=q from rfl]
  have h' := h i.2
  change eval q (vecMul (rawPoly (b:=c) (label j.1 j.2)) G i.2) =
    vecMul (fun l => eval q (rawPoly (b:=c) (label j.1 j.2) l))
      (G.map (eval q)) i.2 at h'
  rw [h']
  congr 2
  funext l
  exact eval_X _

theorem paired_joint_surj [Fintype I] (G : Matrix (Fin c) (Fin e) (MvPolynomial (RawVar r c) ℂ))
    (M : I → Matrix (Fin k) (Fin k) (MvPolynomial (RawVar r b) ℂ)) (label : I → Fin k → Fin r)
    (slotEquiv : I ≃ Fin e) (x : RawVar r b → ℂ) (q : RawVar r c → ℂ)
    (hx : ∀ s, Function.Surjective (((M s).map (eval x)).mulVec))
    (hq : ∀ s j, vecMul ((fun l => q (label s j,l))) (G.map (eval q)) =
      axis (slotEquiv s)) :
    Function.Surjective (((pairedJoint G M label).map (eval (Sum.elim x q))).mulVec) := by
  let A := (pairedJoint G M label).map (eval (Sum.elim x q))
  change Function.Surjective ⇑A.mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  have he : A.col = (fun j : I × Fin k => pair (((M j.1).map (eval x)).col j.2) (axis (slotEquiv j.1))) :=
    funext fun j => (paired_joint_col G M label x q j).trans
      (congrArg (pair (((M j.1).map (eval x)).col j.2)) (hq j.1 j.2))
  rw [he]
  apply span_of_fixed_seat_spans (fun j : I × Fin k => ((M j.1).map (eval x)).col j.2)
    (fun j => slotEquiv j.1)
  intro s
  have heq : span ℂ (Set.range (((M (slotEquiv.symm s)).map (eval x)).col)) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr (hx (slotEquiv.symm s))
  have hle : span ℂ (Set.range (((M (slotEquiv.symm s)).map (eval x)).col)) ≤
      span ℂ (Set.range (fun j : {j : I × Fin k // slotEquiv j.1=s} =>
        ((M j.val.1).map (eval x)).col j.val.2)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨⟨(slotEquiv.symm s,j),slotEquiv.apply_symm_apply s⟩,rfl⟩
  rw [heq] at hle
  exact top_unique hle

#print axioms paired_joint_col
#print axioms paired_joint_surj
end
end RectangularH3.SmallWide.Paired186
