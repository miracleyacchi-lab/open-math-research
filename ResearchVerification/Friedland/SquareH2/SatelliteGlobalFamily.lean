import ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport

/-! A single polynomial family of the original full tangent arms.
The row and column sectors are those of the square satellite layout.
All allowed factor coordinates are independent variables; coordinates
outside the required support are literal zeros. Each finite witness
will specialize this SAME family, not a freely specified matrix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open scoped BigOperators Classical

abbrev Mark (L : Layout) := Fin (marks L)
abbrev Coord (L : Layout) := Fin (width L)
abbrev Param (L : Layout) (E : ℕ) :=
  (Mark L × (Fin 3 ⊕ (Coord L ⊕ Coord L))) ⊕
    (Fin E × (Coord L ⊕ Coord L))

noncomputable def xp (L : Layout) (E : ℕ) (p : Mark L) (l : Fin 3) :
    MvPolynomial (Param L E) ℂ :=
  X (.inl (p,.inl l))

noncomputable def yp (L : Layout) (E : ℕ) (p : Mark L) (i : Coord L) :
    MvPolynomial (Param L E) ℂ :=
  if Move L (blockOfMark L p) (blockOfCoord L i) then
    X (.inl (p,.inr (.inl i))) else 0

noncomputable def zp (L : Layout) (E : ℕ) (p : Mark L) (i : Coord L) :
    MvPolynomial (Param L E) ℂ :=
  if Move L (blockOfMark L p) (blockOfCoord L i) then
    X (.inl (p,.inr (.inr i))) else 0

noncomputable def up (L : Layout) (E : ℕ) (a : Fin E → Block L)
    (p : Fin E) (i : Coord L) : MvPolynomial (Param L E) ℂ :=
  if Move L (a p) (blockOfCoord L i) then X (.inr (p,.inl i)) else 0

noncomputable def vp (L : Layout) (E : ℕ) (b : Fin E → Block L)
    (p : Fin E) (i : Coord L) : MvPolynomial (Param L E) ℂ :=
  if Move L (b p) (blockOfCoord L i) then X (.inr (p,.inr i)) else 0

noncomputable def matrix (L : Layout) (E : ℕ) (a b : Fin E → Block L) :
    Matrix (Rows L) (Col L E) (MvPolynomial (Param L E) ℂ) :=
  actual L E (xp L E) (yp L E) (zp L E) (up L E a) (vp L E b)

theorem zero_before (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (q : Rows L) (c : Col L E) (H : rowHome L q < colHome L E a b c) :
    matrix L E a b q c=0 := by
  classical
  apply actual_zero_before L E (xp L E) (yp L E) (zp L E)
    (up L E a) (vp L E b) a b
  · intro p i hp
    simp [yp,hp]
  · intro p i hp
    simp [zp,hp]
  · intro p i hp
    simp [up,hp]
  · intro p i hp
    simp [vp,hp]
  · exact H

def pack (L : Layout) (E : ℕ) (x : Mark L → Fin 3 → ℂ)
    (y z : Mark L → Coord L → ℂ) (u v : Fin E → Coord L → ℂ) :
    Param L E → ℂ
  | .inl (p,.inl l) => x p l
  | .inl (p,.inr (.inl i)) => y p i
  | .inl (p,.inr (.inr i)) => z p i
  | .inr (p,.inl i) => u p i
  | .inr (p,.inr i) => v p i

/-- The explicit factor tuple is realized in the shared family if
its nonzero entries satisfy the actual support restrictions. -/
theorem eval_pack (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (x : Mark L → Fin 3 → ℂ) (y z : Mark L → Coord L → ℂ)
    (u v : Fin E → Coord L → ℂ)
    (hy : Supported L y) (hz : Supported L z)
    (hu : ∀ p,ProbeAllowed L (a p) (u p))
    (hv : ∀ p,ProbeAllowed L (b p) (v p)) :
    (matrix L E a b).map (eval (pack L E x y z u v))=
      actual L E x y z u v := by
  classical
  let w := pack L E x y z u v
  have hx' (p : Mark L) (i : Fin 3) : eval w (xp L E p i)=x p i := by
    simp [w,xp,pack]
  have hy' (p : Mark L) (i : Coord L) : eval w (yp L E p i)=y p i := by
    by_cases h : Move L (blockOfMark L p) (blockOfCoord L i)
    · simp [yp,h,w,pack]
    · simp [yp,h,hy p i h]
  have hz' (p : Mark L) (i : Coord L) : eval w (zp L E p i)=z p i := by
    by_cases h : Move L (blockOfMark L p) (blockOfCoord L i)
    · simp [zp,h,w,pack]
    · simp [zp,h,hz p i h]
  have hu' (p : Fin E) (i : Coord L) : eval w (up L E a p i)=u p i := by
    by_cases h : Move L (a p) (blockOfCoord L i)
    · simp [up,h,w,pack]
    · simp [up,h,hu p i h]
  have hv' (p : Fin E) (i : Coord L) : eval w (vp L E b p i)=v p i := by
    by_cases h : Move L (b p) (blockOfCoord L i)
    · simp [vp,h,w,pack]
    · simp [vp,h,hv p i h]
  change (matrix L E a b).map (eval w)=_
  ext q c
  rcases c with ⟨p,l|i|i⟩|⟨p,l⟩
  · by_cases H : l=q.1 <;>
      simp [matrix,actual,ownEntry,Matrix.map_apply,H,hy',hz']
  · by_cases H : i=q.2.1 <;>
      simp [matrix,actual,ownEntry,Matrix.map_apply,H,hx',hz']
  · by_cases H : i=q.2.2 <;>
      simp [matrix,actual,ownEntry,Matrix.map_apply,H,hx',hy']
  · by_cases H : l=q.1 <;>
      simp [matrix,actual,Matrix.map_apply,H,hu',hv']

/-- Every scalar specialization of the common family is an original
mixed tangent matrix with the displayed (possibly supported) factors. -/
theorem eval_matrix (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (w : Param L E → ℂ) :
    (matrix L E a b).map (eval w)=
      actual L E (fun p l => eval w (xp L E p l))
        (fun p i => eval w (yp L E p i)) (fun p i => eval w (zp L E p i))
        (fun p i => eval w (up L E a p i)) (fun p i => eval w (vp L E b p i)) := by
  classical
  ext q c
  rcases c with ⟨p,l|i|i⟩|⟨p,l⟩
  · by_cases H : l=q.1 <;> simp [matrix,actual,ownEntry,Matrix.map_apply,H]
  · by_cases H : i=q.2.1 <;> simp [matrix,actual,ownEntry,Matrix.map_apply,H]
  · by_cases H : i=q.2.2 <;> simp [matrix,actual,ownEntry,Matrix.map_apply,H]
  · by_cases H : l=q.1 <;> simp [matrix,actual,Matrix.map_apply,H]

/-- Extend a local table to actual labels without adding any labels.
All off-image values are zero. The output type can be a function
space, so two independent label axes can be extended successively. -/
noncomputable def extend {A B V : Type} [Zero V] (e : A ↪ B)
    (f : A → V) (b : B) : V :=
  if h : ∃ a,e a=b then f (Classical.choose h) else 0

theorem extend_apply {A B V : Type} [Zero V] (e : A ↪ B)
    (f : A → V) (a : A) : extend e f (e a)=f a := by
  classical
  have h : ∃ j,e j=e a := ⟨a,rfl⟩
  unfold extend
  rw [dif_pos h,e.injective (Classical.choose_spec h)]

theorem extend_zero {A B V : Type} [Zero V] (e : A ↪ B)
    (f : A → V) (b : B) (h : ∀ a,e a=b → f a=0) :
    extend e f b=0 := by
  classical
  unfold extend
  split
  · exact h _ (Classical.choose_spec ‹∃ a,e a=b›)
  · rfl

noncomputable def extend2 {A B C D : Type} (e : A ↪ B) (f : C ↪ D)
    (g : A → C → ℂ) : B → D → ℂ :=
  extend e (fun a => extend f (g a))

theorem extend2_apply {A B C D : Type} (e : A ↪ B) (f : C ↪ D)
    (g : A → C → ℂ) (a : A) (c : C) :
    extend2 e f g (e a) (f c)=g a c := by
  simp only [extend2,extend_apply]

theorem extend2_zero {A B C D : Type} (e : A ↪ B) (f : C ↪ D)
    (g : A → C → ℂ) (b : B) (d : D)
    (h : ∀ a c,e a=b → f c=d → g a c=0) :
    extend2 e f g b d=0 := by
  classical
  by_cases h₁ : ∃ a,e a=b
  · have he : b=e (Classical.choose h₁) := (Classical.choose_spec h₁).symm
    rw [he]
    unfold extend2
    rw [extend_apply]
    apply extend_zero
    intro c hc
    exact h _ c (Classical.choose_spec h₁) hc
  · have he : extend e (fun a => extend f (g a)) b=0 :=
      extend_zero e _ b (fun a ha => (h₁ ⟨a,ha⟩).elim)
    change extend e (fun a => extend f (g a)) b d=0
    rw [he]
    rfl

/-- Lift a local matrix whose rows and columns have a fixed actual
home. This is a submatrix of one common polynomial family. -/
theorem tile_rank_of_entries (L : Layout) (E : ℕ)
    (a b : Fin E → Block L) (i : Fin (sectorCount L))
    {Q U : Type} [Fintype Q] [Fintype U]
    (rr : Q → Rows L) (cc : U → Col L E)
    (hr : ∀ q,rowHome L (rr q)=i)
    (hc : ∀ c,colHome L E a b (cc c)=i)
    (w : Param L E → ℂ) (A : Matrix Q U ℂ)
    (he : ∀ q c,(matrix L E a b).map (eval w) (rr q) (cc c)=A q c) :
    A.rank ≤((tile (matrix L E a b) (rowHome L) (colHome L E a b) i).map (eval w)).rank := by
  classical
  let B := (tile (matrix L E a b) (rowHome L) (colHome L E a b) i).map (eval w)
  let r' (q : Q) : Fiber (rowHome L) i := ⟨rr q,hr q⟩
  let c' (c : U) : Fiber (colHome L E a b) i := ⟨cc c,hc c⟩
  have H : B.submatrix r' c'=A := by
    ext q c
    exact he q c
  rw [← H]
  exact Matrix.rank_submatrix_le B r' c'

/-- Combine independently witnessed rank conditions only after
placing every tile in the common actual family. -/
theorem global_rank (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (k : Fin (sectorCount L) → ℕ)
    (h : ∀ i,∃ w : Param L E → ℂ,
      k i ≤((tile (matrix L E a b) (rowHome L) (colHome L E a b) i).map (eval w)).rank) :
    ∃ w : Param L E → ℂ,(∑ i,k i) ≤((matrix L E a b).map (eval w)).rank :=
  rank_of_homes (matrix L E a b) (rowHome L) (colHome L E a b) k
    (zero_before L E a b) h

#print axioms eval_pack
#print axioms extend2_zero
#print axioms tile_rank_of_entries
#print axioms global_rank

end ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily
