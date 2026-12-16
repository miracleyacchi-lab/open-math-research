import FreeColumns28
import Mathlib.LinearAlgebra.Matrix.Rank
import MarkAvoid35

/-!
Extract a nonsingular k by k submatrix whenever the ordinary matrix
rank is at least k. Its inverse is never used in the polynomial
parameterization. The free block is embedded with pivot slots zero.
-/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
open scoped Matrix Classical
noncomputable section
variable {a b k : ℕ} {R K I : Type} [CommRing R] [Field K]

theorem square_minor33 (A : Matrix (Fin a) (Fin b) ℂ) (hr : k ≤ A.rank) :
    ∃ (e : Fin k ↪ Fin a) (f : Fin k ↪ Fin b), (A.submatrix e f).det ≠ 0 := by
  obtain ⟨f,hf⟩ := choose_columns28 A hr
  let B := A.submatrix id f
  have hB : k ≤ Bᵀ.rank := by
    rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]
    change k ≤ finrank ℂ (Submodule.span ℂ (Set.range (A.col ∘ f)))
    rw [finrank_span_eq_card hf,Fintype.card_fin]
  obtain ⟨e,he⟩ := choose_columns28 Bᵀ hB
  let C := (A.submatrix e f)ᵀ
  have hi : Function.Injective C.mulVecLin := Matrix.mulVec_injective_iff.mpr he
  have hs : Function.Surjective C.mulVec := LinearMap.injective_iff_surjective.mp hi
  obtain ⟨D,hD⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hd : C.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hD
  refine ⟨e,f,?_⟩
  unfold C at hd
  rwa [Matrix.det_transpose] at hd

abbrev Rest33 (f : Fin k ↪ Fin b) := {i // i ∉ Set.range f}

def freeBlock33 (f : Fin k ↪ Fin b) (u : Rest33 f → R) (i : Fin b) :=
  if h : i ∉ Set.range f then u ⟨i,h⟩ else 0

def pivots33 (R : Type) [CommRing R] (f : Fin k ↪ Fin b) : Matrix (Fin b) (Fin k) R :=
  Matrix.of fun i j => if i = f j then 1 else 0

theorem pivot_read33 (f : Fin k ↪ Fin b) (x : Fin b → R) :
    x = freeBlock33 f (fun i => x i.val) + pivots33 R f *ᵥ (x ∘ f) := by
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    simp [freeBlock33,pivots33,Matrix.mulVec,dotProduct,f.injective.eq_iff,ite_mul]
  · have he (j) : i ≠ f j := fun hi => h ⟨j,hi.symm⟩
    simp [freeBlock33,pivots33,Matrix.mulVec,dotProduct,h,he]

theorem pivot_mul33 (B : Matrix (Fin k) (Fin b) R) (f : Fin k ↪ Fin b) :
    B * pivots33 R f = B.submatrix id f := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply,pivots33,mul_ite]

def chartKernel33 (B : Matrix (Fin k) (Fin b) R) (f : Fin k ↪ Fin b)
    (u : Rest33 f → R) : Fin b → R :=
  let C := B.submatrix id f
  C.det • freeBlock33 f u -
    pivots33 R f *ᵥ (C.adjugate *ᵥ (B *ᵥ freeBlock33 f u))

theorem chart_kernel_lift33 (B : Matrix (Fin k) (Fin b) K) (f : Fin k ↪ Fin b)
    (hf : (B.submatrix id f).det ≠ 0) (x : Fin b → K) (hx : B *ᵥ x = 0) :
    ∃ u, chartKernel33 B f u = x := by
  let C := B.submatrix id f
  let y := C.det⁻¹ • x
  let u := fun i : Rest33 f => y i.val
  let w := freeBlock33 f u
  have he : y = w + pivots33 K f *ᵥ (y ∘ f) := pivot_read33 _ _
  have hy : B *ᵥ y = 0 := by unfold y; rw [Matrix.mulVec_smul,hx,smul_zero]
  have hw : B *ᵥ w = -(C *ᵥ (y ∘ f)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [he,Matrix.mulVec_add,Matrix.mulVec_mulVec,pivot_mul33] at hy
    exact hy
  refine ⟨u,?_⟩
  change C.det • w - pivots33 K f *ᵥ (C.adjugate *ᵥ (B *ᵥ w)) = x
  rw [hw,Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_neg,Matrix.mulVec_smul,sub_neg_eq_add,← smul_add,← he]
  exact smul_inv_smul₀ hf x

#print axioms square_minor33
#print axioms pivot_read33
#print axioms pivot_mul33
#print axioms chart_kernel_lift33
end
end RectangularH3.FortyEight

namespace RectangularH3.FortyEight
open Matrix MvPolynomial
open scoped Matrix Classical
noncomputable section
variable {b k : ℕ} {R T : Type} [CommRing R] [CommRing T]

theorem pivot_eval33 (g : R →+* T) (B : Matrix (Fin k) (Fin b) R) (f : Fin k ↪ Fin b)
    (u : Rest33 f → R) :
    g ∘ chartKernel33 B f u = chartKernel33 (B.map g) f (g ∘ u) := by
  let D := B.submatrix id f
  have hd : g D.det = ((B.map g).submatrix id f).det := g.map_det D
  have ha : D.adjugate.map g = ((B.map g).submatrix id f).adjugate := by
    rw [← RingHom.mapMatrix_apply,RingHom.map_adjugate,RingHom.mapMatrix_apply]
    rfl
  have hp : (pivots33 R f).map g = pivots33 T f := by
    apply Matrix.ext
    intro i j
    by_cases h : i = f j <;> simp [pivots33,h]
  have hz : g ∘ freeBlock33 f u = freeBlock33 f (g ∘ u) := by
    funext i
    simp only [Function.comp_apply,freeBlock33]
    split
    · rfl
    · exact map_zero g
  let X := pivots33 R f *ᵥ (D.adjugate *ᵥ (B *ᵥ freeBlock33 f u))
  have hx : g ∘ X = pivots33 T f *ᵥ (((B.map g).submatrix id f).adjugate *ᵥ
      (B.map g *ᵥ freeBlock33 f (g ∘ u))) := by
    unfold X
    rw [map_vector28,map_vector28,map_vector28,hp,ha,hz]
  funext i
  change g (D.det * freeBlock33 f u i - X i) =
    ((B.map g).submatrix id f).det * freeBlock33 f (g ∘ u) i - _
  rw [map_sub,map_mul,hd,show g (freeBlock33 f u i) = _ from congrFun hz i,
    show g (X i) = _ from congrFun hx i]

#print axioms pivot_eval33
end
end RectangularH3.FortyEight

/-! Uniformly avoid the first-arm singularities of arbitrary matrix
pencils, including pencils and point-dependent coefficients chosen
after the marks. No independence among these data is assumed. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial Matrix
open scoped Matrix Classical
noncomputable section
variable {a b K e m r : ℕ}

abbrev Pencil39 (e a b : ℕ) := Fin e × Fin a × Fin b
abbrev Cover39 (K a b : ℕ) := (Fin K ↪ Fin b) × (Fin K ↪ Fin a)
abbrev Free39 (e : ℕ) (p : Cover39 K a b) := Fin e ⊕ Rest33 p.2

def pencilEval39 {R : Type} [CommRing R] (s : Pencil39 e a b → R) (v : Fin e → R) :
    Matrix (Fin b) (Fin a) R := Matrix.of fun j i => ∑ l, v l * s (l,i,j)

def pencilChart39 (e : ℕ) (p : Cover39 K a b) :
    Fin a → MvPolynomial (Pencil39 e a b ⊕ Free39 e p) ℂ :=
  let X₀ := fun t : Pencil39 e a b => (X (.inl t) : MvPolynomial (Pencil39 e a b ⊕ Free39 e p) ℂ)
  let Y₀ := fun i : Fin e => (X (.inr (.inl i)) : MvPolynomial (Pencil39 e a b ⊕ Free39 e p) ℂ)
  chartKernel33 ((pencilEval39 X₀ Y₀).submatrix p.1 id) p.2 (fun j => X (.inr (.inr j)))

def Singular39 (K : ℕ) (s : Pencil39 e a b → ℂ) (x : Fin a → ℂ) : Prop :=
  ∃ v, K ≤ (pencilEval39 s v).rank ∧ pencilEval39 s v *ᵥ x = 0

theorem pencil_eval39 (s : Pencil39 e a b → ℂ) (v : Fin e → ℂ) (p : Cover39 K a b)
    (w : Rest33 p.2 → ℂ) :
    eval (Sum.elim s (Sum.elim v w)) ∘ pencilChart39 e p =
      chartKernel33 ((pencilEval39 s v).submatrix p.1 id) p.2 w := by
  unfold pencilChart39
  rw [pivot_eval33]
  congr 1
  · apply Matrix.ext
    intro i j
    simp [pencilEval39]
  · funext j
    simp

theorem pencil_lift39 (s : Pencil39 e a b → ℂ) (x : Fin a → ℂ) (h : Singular39 K s x) :
    ∃ (p : Cover39 K a b) (u : Free39 e p → ℂ), eval (Sum.elim s u) ∘ pencilChart39 e p = x := by
  obtain ⟨v,hr,hx⟩ := h
  obtain ⟨g,f,hf⟩ := square_minor33 _ hr
  let B := (pencilEval39 s v).submatrix g id
  have hb : B *ᵥ x = 0 := funext fun i => congrFun hx (g i)
  obtain ⟨w,hw⟩ := chart_kernel_lift33 B f hf x hb
  exact ⟨(g,f),Sum.elim v w,(pencil_eval39 s v (g,f) w).trans hw⟩

theorem pencil_generic39 (h : e*(a*b) < m*(K-e)) :
    Contact.Generic (fun z : Fin m × Fin a → ℂ => ∀ s : Pencil39 e a b → ℂ,
      ¬ ∀ i, Singular39 K s (fun j => z (i,j))) := by
  have he : e ≤ K := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at h
    omega
  apply thin_uniform33 (Free39 (K:=K) (a:=a) (b:=b) e) (Singular39 K)
    (pencilChart39 e) pencil_lift39 (q:=K-e)
  · intro p
    have hp : K ≤ a := by simpa using Fintype.card_le_of_injective p.2 p.2.injective
    have hs : Fintype.card (Rest33 p.2) = a-K := by
      change Fintype.card (↥(Set.range p.2)ᶜ) = _
      rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
    rw [Fintype.card_sum,hs,Fintype.card_fin,Fintype.card_fin]
    omega
  · simpa only [Pencil39,Fintype.card_prod,Fintype.card_fin] using h

def PencilAvoid39 (K e m : ℕ) (z : Fin r × Block33 a b → ℂ) : Prop :=
  ∀ (t : Fin m ↪ Fin r) (s : Pencil39 e a b → ℂ),
    ¬ ∀ i, Singular39 K s (fun j => z (t i,.inl j))

theorem pencil_avoid39 (h : e*(a*b) < m*(K-e)) :
    Contact.Generic (PencilAvoid39 (a:=a) (b:=b) (r:=r) K e m) := by
  apply Contact.generic_forall
  intro t
  let ι : Fin m × Fin a → Fin r × Block33 a b := fun x => (t x.1,.inl x.2)
  have hi : Function.Injective ι := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    simpa [ι,t.injective.eq_iff] using he
  obtain ⟨q,hq,hp⟩ := pencil_generic39 h
  refine ⟨rename ι q,?_,?_⟩
  · intro he
    exact hq ((rename_injective _ hi) (by simpa using he))
  · intro z hz
    apply hp (z ∘ ι)
    simpa only [eval_rename] using hz

#print axioms pencil_eval39
#print axioms pencil_lift39
#print axioms pencil_generic39
#print axioms pencil_avoid39
end
end RectangularH3.FortyEight
