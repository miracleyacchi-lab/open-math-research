import SplitFullThirdSegments163
import SplitSeatAssembly160
import SplitFullChart165
import SplitJointReceivers168

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split154
noncomputable section

abbrev ThirdParams := RawVar 593 118
abbrev JointParams := Params ⊕ ThirdParams
abbrev ThirdFrame (g : Fin 15) := Fin (dThird g) ⊕ Fin (width g) ≃ Fin 118

def commonThirdPoly (g : Fin 15) (T : ThirdFrame g) :
    Matrix (Fin 118) (Fin (width g)) (MvPolynomial ThirdParams ℂ) :=
  polyHead (b:=118) (s:=dThird g) T (markRows (segmentedHead g))

def commonThirdDen (g : Fin 15) (T : ThirdFrame g) : MvPolynomial ThirdParams ℂ :=
  (markedPivot (segmentedHead g) (inPart T)).det

theorem common_third_den_ne (g : Fin 15) (T : ThirdFrame g) : commonThirdDen g T≠0 :=
  markedPivot_nonzero _ _

def commonThirdRaw (q : ThirdParams → ℂ) : ListOf 593 118 := fun i j => q (i,j)

theorem common_third_split (g : Fin 15) (T : ThirdFrame g) (q : ThirdParams → ℂ)
    (hq : eval q (commonThirdDen g T)≠0) :
    QuotientSplit (Centered.AmbientCharge.labelRows (commonThirdRaw q) (segmentedHead g))
      ((commonThirdPoly g T).map (eval q)) := by
  have h := eval_polyHead_split (s:=dThird g) (b:=118) q T (markRows (segmentedHead g)) hq
  have he : (markRows (b:=118) (segmentedHead g)).map (eval q) =
      Centered.AmbientCharge.labelRows (commonThirdRaw q) (segmentedHead g) := by
    funext i j
    change eval q (rawPoly (segmentedHead g i) j)=q (segmentedHead g i,j)
    simp only [rawPoly,eval_X]
  exact (congrArg (fun B : Matrix (Fin (dThird g)) (Fin 118) ℂ =>
    QuotientSplit B ((commonThirdPoly g T).map (eval q))) he).mp h

variable {I : Type*} {k : ℕ}

def commonJointMatrix (g : Fin 15) (T : ThirdFrame g)
    (M : I → Matrix (Fin k) (Fin k) Poly) (label : I → Fin k → Fin 593) :
    Matrix (Fin k × Fin (width g)) (I × Fin k) (MvPolynomial JointParams ℂ) :=
  fun i j => rename Sum.inl (M j.1 i.1 j.2) *
    rename Sum.inr (vecMul (rawPoly (label j.1 j.2)) (commonThirdPoly g T) i.2)

theorem common_joint_col (g : Fin 15) (T : ThirdFrame g)
    (M : I → Matrix (Fin k) (Fin k) Poly) (label : I → Fin k → Fin 593)
    (x : Params → ℂ) (q : ThirdParams → ℂ) (j : I × Fin k) :
    ((commonJointMatrix g T M label).map (eval (Sum.elim x q))).col j =
      pair (((M j.1).map (eval x)).col j.2)
        (vecMul (commonThirdRaw q (label j.1 j.2)) ((commonThirdPoly g T).map (eval q))) := by
  have h := congrFun (map_vecMul_cleared (I:=Fin 118) (J:=Fin (width g)) (eval q)
    (rawPoly (label j.1 j.2)) (commonThirdPoly g T))
  funext i
  change eval (Sum.elim x q)
    (rename Sum.inl (M j.1 i.1 j.2) *
     rename Sum.inr (vecMul (rawPoly (label j.1 j.2)) (commonThirdPoly g T) i.2)) =
    eval x (M j.1 i.1 j.2) *
      vecMul (commonThirdRaw q (label j.1 j.2)) ((commonThirdPoly g T).map (eval q)) i.2
  simp only [map_mul,eval_rename,show (Sum.elim x q) ∘ Sum.inl=x from rfl,
    show (Sum.elim x q) ∘ Sum.inr=q from rfl]
  have h' := h i.2
  change eval q (vecMul (rawPoly (label j.1 j.2)) (commonThirdPoly g T) i.2) =
    vecMul (fun l => eval q (rawPoly (label j.1 j.2) l))
      ((commonThirdPoly g T).map (eval q)) i.2 at h'
  rw [h']
  congr 2
  funext l
  exact eval_X _

theorem common_joint_surj [Fintype I] (g : Fin 15) (T : ThirdFrame g)
    (M : I → Matrix (Fin k) (Fin k) Poly) (label : I → Fin k → Fin 593)
    (e : I ≃ Fin (width g)) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hx : ∀ s, Function.Surjective (((M s).map (eval x)).mulVec))
    (hq : ∀ s j, vecMul (commonThirdRaw q (label s j)) ((commonThirdPoly g T).map (eval q)) =
      axis (e s)) :
    Function.Surjective (((commonJointMatrix g T M label).map (eval (Sum.elim x q))).mulVec) := by
  let A := (commonJointMatrix g T M label).map (eval (Sum.elim x q))
  change Function.Surjective ⇑A.mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  have he : A.col = (fun j : I × Fin k => pair (((M j.1).map (eval x)).col j.2) (axis (e j.1))) :=
    funext fun j => (common_joint_col g T M label x q j).trans
      (congrArg (pair (((M j.1).map (eval x)).col j.2)) (hq j.1 j.2))
  rw [he]
  apply span_of_fixed_seat_spans (fun j : I × Fin k => ((M j.1).map (eval x)).col j.2)
    (fun j => e j.1)
  intro s
  have heq : span ℂ (Set.range (((M (e.symm s)).map (eval x)).col)) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr (hx (e.symm s))
  have hle : span ℂ (Set.range (((M (e.symm s)).map (eval x)).col)) ≤
      span ℂ (Set.range (fun j : {j : I × Fin k // e j.1=s} =>
        ((M j.val.1).map (eval x)).col j.val.2)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨⟨(e.symm s,j),e.apply_symm_apply s⟩,rfl⟩
  rw [heq] at hle
  exact top_unique hle

#print axioms common_third_split
#print axioms common_joint_col
#print axioms common_joint_surj
end
end RectangularH3.SmallWide.Split174
