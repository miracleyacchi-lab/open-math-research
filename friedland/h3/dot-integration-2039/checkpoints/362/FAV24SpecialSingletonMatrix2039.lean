import FAV24BaselineBoxes2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section

variable {I J K : Type*} [Fintype J] [Fintype K]

/-- Literal column append preserves every actual vector already in the
ordinary physical matrix range. No independent projection is added. -/
theorem range_fromCols_left2039 (A : Matrix I J ℂ) (B : Matrix I K ℂ) {x:I→ℂ}
    (h : x∈A.mulVecLin.range) : x∈(A.fromCols B).mulVecLin.range := by
  obtain ⟨v,hv⟩ := h
  refine ⟨Sum.elim v (fun _=>0),?_⟩
  change (A.fromCols B).mulVec (Sum.elim v (fun _=>0))=x
  rw [Matrix.fromCols_mulVec]
  change A.mulVec v+B.mulVec 0=x
  change A.mulVec v=x at hv
  rw [hv,Matrix.mulVec_zero,add_zero]

variable {a b c r : ℕ} {S : Type*}

/-- Each actual special deleted directed pair contributes its unique
source/eval product at the one assigned leading-color physical axis.
The nonzero determinant scaling is kept separate until a common-open
choice, and the normal cofactor matrix is unchanged. -/
def specialSingletonMatrix2039 {R : Type*} [CommRing R]
    (dest : S→Fin a) (l u : S→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) : Matrix (TensorIndex a b c) S R :=
  fun i q=>if i.1=dest q then Y (l q) i.2.1*Z (u q) i.2.2 else 0

theorem specialSingletonMap2039 {R R' : Type*} [CommRing R] [CommRing R']
    (f : R→+* R') (dest : S→Fin a) (l u : S→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) :
    (specialSingletonMatrix2039 dest l u Y Z).map f=
      specialSingletonMatrix2039 dest l u (fun i j=>f (Y i j)) (fun i j=>f (Z i j)) := by
  ext i q
  rcases i with ⟨i,j,k⟩
  by_cases h:i=dest q <;> simp [specialSingletonMatrix2039,h]

theorem specialSingletonSupport2039 {R : Type*} [CommRing R]
    (dest : S→Fin a) (l u : S→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) :
    ∀g j q,dest q≠g→specialSingletonMatrix2039 dest l u Y Z (g,j) q=0 := by
  intro g j q h
  exact if_neg h.symm

variable [Fintype S]

/-- Actual singleton coefficient from the appended designated deleted
pair, using the same Y,Z and true physical source/eval labels. -/
theorem specialSingletonBox2039
    (A : Matrix (TensorIndex a b c) J ℂ)
    (dest : S→Fin a) (l u : S→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (q : S) :
    Packet.box (Packet.axis (dest q)) (Y (l q)) (Z (u q))∈
      (A.fromCols (specialSingletonMatrix2039 dest l u Y Z)).mulVecLin.range := by
  classical
  let T := A.fromCols (specialSingletonMatrix2039 dest l u Y Z)
  have eq : Packet.box (Packet.axis (dest q)) (Y (l q)) (Z (u q))=fun i=>T i (.inr q) := by
    ext i
    rcases i with ⟨i,j,k⟩
    change (if dest q=i then 1 else 0)*(Y (l q) j*Z (u q) k)=
      if i=dest q then Y (l q) j*Z (u q) k else 0
    by_cases h:i=dest q <;> simp [h,Ne.symm h]
  rw [eq]
  refine ⟨Pi.single (.inr q) 1,?_⟩
  ext i
  simp [Matrix.mulVec,T]

#print axioms range_fromCols_left2039
#print axioms specialSingletonMap2039
#print axioms specialSingletonSupport2039
#print axioms specialSingletonBox2039
end
end RectangularH3.FA2039S
