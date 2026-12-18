import SplitR2Assemble173
import SplitJointReceivers168

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
open RectangularH3.SmallWide.Split169
noncomputable section

abbrev R2ThirdParams := RawVar 593 118
abbrev R2JointParams := Params ⊕ R2ThirdParams
abbrev R2ThirdFrame := Fin 79 ⊕ Fin 39 ≃ Fin 118

def r2ThirdPolyHead (T : R2ThirdFrame) :
    Matrix (Fin 118) (Fin 39) (MvPolynomial R2ThirdParams ℂ) :=
  polyHead (b:=118) (s:=79) T (markRows (segmentedHead 2))

def r2ThirdMark : R2Seat → Fin 27 → Fin 593 :=
  Sum.elim unit2Third r2NestedThird

def r2ThirdRaw (q : R2ThirdParams → ℂ) : ListOf 593 118 := fun i j => q (i,j)

def r2ThirdDen (T : R2ThirdFrame) : MvPolynomial R2ThirdParams ℂ :=
  (markedPivot (segmentedHead 2) (inPart T)).det

theorem r2_third_den_ne (T : R2ThirdFrame) : r2ThirdDen T≠0 :=
  markedPivot_nonzero _ _

theorem r2_third_split_at (T : R2ThirdFrame) (q : R2ThirdParams → ℂ)
    (hq : eval q (r2ThirdDen T)≠0) :
    QuotientSplit (Centered.AmbientCharge.labelRows (r2ThirdRaw q) (segmentedHead 2))
      ((r2ThirdPolyHead T).map (eval q)) := by
  have h := eval_polyHead_split (s:=79) (b:=118) q T (markRows (segmentedHead 2)) hq
  have he : (markRows (b:=118) (segmentedHead 2)).map (eval q) =
      Centered.AmbientCharge.labelRows (r2ThirdRaw q) (segmentedHead 2) := by
    ext i j
    change eval q (rawPoly (segmentedHead 2 i) j)=q (segmentedHead 2 i,j)
    simp only [rawPoly,eval_X]
  exact (congrArg (fun B : Matrix (Fin 79) (Fin 118) ℂ =>
    QuotientSplit B ((r2ThirdPolyHead T).map (eval q))) he).mp h

/-- Joint matrix with actual polynomial third projections, not the
constant coordinate axes used to find a local witness. -/
def r2JointMatrix (D : R2FrozenReceiverFrame) (S : ∀ j,R2FrozenSuccessorFrame j)
    (E : ∀ j,R2FrozenDonorFrame j) (T : R2ThirdFrame) :
    Matrix (Fin 27 × Fin 39) (R2Seat × Fin 27) (MvPolynomial R2JointParams ℂ) :=
  fun i j => rename Sum.inl (r2AllMiddle D S E j.1 i.1 j.2) *
    rename Sum.inr (vecMul (rawPoly (r2ThirdMark j.1 j.2)) (r2ThirdPolyHead T) i.2)

private theorem r2_third_raw_value (q : R2ThirdParams → ℂ) (s : R2Seat) (j : Fin 27) :
    (fun k => eval q (rawPoly (r2ThirdMark s j) k)) = r2ThirdRow (r2ThirdRaw q) s j := by
  rcases s with s|s <;> funext k <;>
    simp only [r2ThirdMark,r2ThirdRow,Sum.elim_inl,Sum.elim_inr,r2ThirdRaw,rawPoly,eval_X]

theorem r2_joint_col (D : R2FrozenReceiverFrame) (S : ∀ j,R2FrozenSuccessorFrame j)
    (E : ∀ j,R2FrozenDonorFrame j) (T : R2ThirdFrame)
    (x : Params → ℂ) (q : R2ThirdParams → ℂ) (j : R2Seat × Fin 27) :
    ((r2JointMatrix D S E T).map (eval (Sum.elim x q))).col j =
      pair (((r2AllMiddle D S E j.1).map (eval x)).col j.2)
        (vecMul (r2ThirdRow (r2ThirdRaw q) j.1 j.2) ((r2ThirdPolyHead T).map (eval q))) := by
  have h := congrFun (map_vecMul_cleared (I:=Fin 118) (J:=Fin 39) (eval q)
    (rawPoly (r2ThirdMark j.1 j.2)) (r2ThirdPolyHead T))
  funext i
  change eval (Sum.elim x q)
    (rename Sum.inl (r2AllMiddle D S E j.1 i.1 j.2) *
     rename Sum.inr (vecMul (rawPoly (r2ThirdMark j.1 j.2)) (r2ThirdPolyHead T) i.2)) =
    eval x (r2AllMiddle D S E j.1 i.1 j.2) *
      vecMul (r2ThirdRow (r2ThirdRaw q) j.1 j.2) ((r2ThirdPolyHead T).map (eval q)) i.2
  simp only [map_mul,eval_rename,show (Sum.elim x q) ∘ Sum.inl=x from rfl,
    show (Sum.elim x q) ∘ Sum.inr=q from rfl]
  have h' := h i.2
  change eval q (vecMul (rawPoly (r2ThirdMark j.1 j.2)) (r2ThirdPolyHead T) i.2) =
    vecMul (fun k => eval q (rawPoly (r2ThirdMark j.1 j.2) k))
      ((r2ThirdPolyHead T).map (eval q)) i.2 at h'
  rw [h',r2_third_raw_value]

theorem r2_joint_local (D : R2FrozenReceiverFrame) (S : ∀ j,R2FrozenSuccessorFrame j)
    (E : ∀ j,R2FrozenDonorFrame j) (T : R2ThirdFrame)
    (hS : ∀ j u v,outPart (S j) u≠outPart D v) :
    ∃ x : Params → ℂ, ∃ q : R2ThirdParams → ℂ,
      Function.Surjective (((r2JointMatrix D S E T).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hs⟩ := r2_projected_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hq,_,_⟩ := r2_full_third_with_units_and_nested T
  refine ⟨x,q,?_⟩
  let A := (r2JointMatrix D S E T).map (eval (Sum.elim x q))
  change Function.Surjective ⇑A.mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  have he : A.col = (fun j : R2Seat × Fin 27 =>
      pair (((r2AllMiddle D S E j.1).map (eval x)).col j.2) (axis (r2SlotsEquiv j.1))) :=
    funext fun j => (r2_joint_col D S E T x q j).trans
      (congrArg (pair (((r2AllMiddle D S E j.1).map (eval x)).col j.2))
        (r2_third_projection (r2ThirdRaw q) ((r2ThirdPolyHead T).map (eval q)) hq j.1 j.2))
  rw [he]
  exact hs

/-- At a later common specialization, a full-rank joint matrix implies
the actual projected span without assuming coordinate third vectors. -/
theorem r2_joint_span (F : Frames) (D : R2FrozenReceiverFrame)
    (E0 : D0) (E14 : D14) (S : ∀ j,R2FrozenSuccessorFrame j)
    (E : ∀ j,R2FrozenDonorFrame j) (T : R2ThirdFrame)
    (x : Params → ℂ) (q : R2ThirdParams → ℂ) (hD : F 2=D)
    (hN : ∀ s j, vecMul (r2NestedLiteralMid E0 E14 F x s j) (r2RecvF D x) =
      ((r2NestedLiteral s (S s) D (E s)).map (eval x)).col j)
    (hr : Function.Surjective (((r2JointMatrix D S E T).map (eval (Sum.elim x q))).mulVec)) :
    span ℂ (Set.range (fun j : R2Seat × Fin 27 =>
      pair (vecMul (r2MidRow E0 E14 F x j.1 j.2) (Hc F x 2))
        (vecMul (r2ThirdRow (r2ThirdRaw q) j.1 j.2) ((r2ThirdPolyHead T).map (eval q)))))=⊤ := by
  let A := (r2JointMatrix D S E T).map (eval (Sum.elim x q))
  have he : A.col = (fun j : R2Seat × Fin 27 =>
      pair (vecMul (r2MidRow E0 E14 F x j.1 j.2) (Hc F x 2))
        (vecMul (r2ThirdRow (r2ThirdRaw q) j.1 j.2) ((r2ThirdPolyHead T).map (eval q)))) :=
    funext fun j => (r2_joint_col D S E T x q j).trans
      (congrArg (fun v : Coords 27 => pair v
        (vecMul (r2ThirdRow (r2ThirdRaw q) j.1 j.2) ((r2ThirdPolyHead T).map (eval q))))
        (r2_middle_projection F D x hD E0 E14 S E hN j.1 j.2).symm)
  have hs : span ℂ (Set.range A.col)=⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hr
  exact (congrArg (fun f : R2Seat × Fin 27 → (Fin 27 × Fin 39 → ℂ) =>
    span ℂ (Set.range f)=⊤) he).mp hs

#print axioms r2_joint_local
#print axioms r2_joint_span
#print axioms r2_third_split_at
end
end RectangularH3.SmallWide.Split171
