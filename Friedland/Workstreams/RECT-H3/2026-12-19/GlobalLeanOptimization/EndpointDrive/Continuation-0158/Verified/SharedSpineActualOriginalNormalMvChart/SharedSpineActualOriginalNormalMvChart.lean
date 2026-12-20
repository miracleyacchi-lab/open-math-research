import SharedSpineSchubertRawPairPivot
import SharedSpineActualMaximalMark

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial Module LinearMap

/-- Actual uncompressed three-arm polynomial normal matrix, over the
same raw coordinate ring as the support and outside minors. -/
noncomputable def originalNormalMvMatrix {Z : Type*} {a b c r : ℕ}
    (x : Fin r → Fin a → MvPolynomial Z ℂ)
    (y : Fin r → Fin b → MvPolynomial Z ℂ)
    (z : Fin r → Fin c → MvPolynomial Z ℂ) :
    Matrix (RawArm a b c r) (RawIndex a b c) (MvPolynomial Z ℂ) :=
  fun (s,o) (i,j,k) =>
    match o with
    | .inl h => if h = i then y s j*z s k else 0
    | .inr (.inl h) => if h = j then x s i*z s k else 0
    | .inr (.inr h) => if h = k then x s i*y s j else 0

theorem originalNormalMvMatrix_eval {Z : Type*} {a b c r : ℕ}
    (x : Fin r → Fin a → MvPolynomial Z ℂ)
    (y : Fin r → Fin b → MvPolynomial Z ℂ)
    (z : Fin r → Fin c → MvPolynomial Z ℂ) (v : Z → ℂ) :
    (originalNormalMvMatrix x y z).map (eval v) =
      originalNormalMatrix (fun s i => eval v (x s i)) (fun s j => eval v (y s j))
        (fun s k => eval v (z s k)) := by
  ext ⟨s,o⟩ ⟨i,j,k⟩
  rcases o with h | h | h
  · by_cases hh : h = i <;> simp [originalNormalMvMatrix,originalNormalMatrix,hh]
  · by_cases hh : h = j <;> simp [originalNormalMvMatrix,originalNormalMatrix,hh]
  · by_cases hh : h = k <;> simp [originalNormalMvMatrix,originalNormalMatrix,hh]

/-- The original normal chart with free coordinates in a prescribed
column ordering. At every base point where the selected original pivot
does not vanish it is onto the actual raw normal kernel, not a new
independent normal-coordinate space. -/
theorem actual_original_normal_polynomial_chart
    {Z : Type} {a b c r : ℕ} {p n q : Type} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype n]
    (x : Fin r → Fin a → MvPolynomial Z ℂ)
    (y : Fin r → Fin b → MvPolynomial Z ℂ)
    (z : Fin r → Fin c → MvPolynomial Z ℂ)
    (er : p ⊕ n ≃ RawArm a b c r) (ec : p ⊕ q ≃ RawIndex a b c)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card p) :
    let A := originalNormalMvMatrix x y z
    let B := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))
    ∃ P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ),
      ∀ v : Z → ℂ, eval v B.det ≠ 0 →
        (∀ u, (A.map (eval v)) *ᵥ ((P.map (eval v)) *ᵥ u) = 0) ∧
        ∀ N, (A.map (eval v)) *ᵥ N = 0 → ∃ u, (P.map (eval v)) *ᵥ u = N := by
  classical
  let A := originalNormalMvMatrix x y z
  let B := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))
  let C := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inr j))
  let D := A.submatrix (fun i => er (.inr i)) (fun j => ec (.inl j))
  let E := A.submatrix (fun i => er (.inr i)) (fun j => ec (.inr j))
  let P₀ := pivotKernelFrame B C
  let P := P₀.submatrix ec.symm (Equiv.refl q)
  refine ⟨P,?_⟩
  intro v hv
  let Aₓ := A.map (eval v)
  have hA : Aₓ = originalNormalMatrix (fun s i => eval v (x s i))
      (fun s j => eval v (y s j)) (fun s k => eval v (z s k)) :=
    originalNormalMvMatrix_eval x y z v
  let Bₓ := B.map (eval v)
  let Cₓ := C.map (eval v)
  let Dₓ := D.map (eval v)
  let Eₓ := E.map (eval v)
  let M := Matrix.fromBlocks Bₓ Cₓ Dₓ Eₓ
  have hm : M = Aₓ.submatrix er ec := by ext (i | i) (j | j) <;> rfl
  have hb : Bₓ.det ≠ 0 := by
    change ((eval v).mapMatrix B).det ≠ 0
    rw [← (eval v).map_det B]
    exact hv
  have hMinor (i : n) (j : q) : (Matrix.fromBlocks Bₓ (fun k (_ : Unit) => Cₓ k j)
      (fun (_ : Unit) k => Dₓ i k) (fun (_ _ : Unit) => Eₓ i j)).det = 0 := by
    let r' : p ⊕ Unit → p ⊕ n := Sum.elim Sum.inl (fun _ => Sum.inr i)
    let c' : p ⊕ Unit → p ⊕ q := Sum.elim Sum.inl (fun _ => Sum.inr j)
    let L := M.submatrix r' c'
    have hL : L = Matrix.fromBlocks Bₓ (fun k (_ : Unit) => Cₓ k j)
        (fun (_ : Unit) k => Dₓ i k) (fun (_ _ : Unit) => Eₓ i j) := by ext (i' | i') (j' | j') <;> rfl
    rw [← hL]
    by_contra hn
    have hf := Matrix.rank_of_det_ne_zero hn
    have hle := Matrix.rank_submatrix_le M r' c'
    have hMax' : M.rank ≤ Fintype.card p := by
      rw [hm,Matrix.rank_submatrix,hA]
      exact hMax _ _ _
    rw [hf,Fintype.card_sum,Fintype.card_unit] at hle
    omega
  have hSchur := all_bordered_adjugate_relation Bₓ Cₓ Dₓ Eₓ hb hMinor
  have hExact : LinearMap.range (P₀.map (eval v)).mulVecLin = LinearMap.ker M.mulVecLin := by
    rw [pivotKernelFrame_map]
    exact pivotKernelFrame_has_exact_range Bₓ Cₓ Dₓ Eₓ hb hSchur
  have hPₓ : P.map (eval v) = (P₀.map (eval v)).submatrix ec.symm (Equiv.refl q) := rfl
  have hMul (u : q → ℂ) : (P.map (eval v)) *ᵥ u =
      ((P₀.map (eval v)) *ᵥ u) ∘ ec.symm := by
    rw [hPₓ,Matrix.submatrix_mulVec_equiv]
    rfl
  have hM (N : RawIndex a b c → ℂ) : M *ᵥ (N ∘ ec) = (Aₓ *ᵥ N) ∘ er := by
    rw [hm,Matrix.submatrix_mulVec_equiv]
    congr 2
    funext i
    dsimp [Function.comp_def]
    rw [ec.apply_symm_apply]
  constructor
  · intro u
    have hu : ((P₀.map (eval v)) *ᵥ u) ∈ LinearMap.ker M.mulVecLin := by
      rw [← hExact]
      exact ⟨u,rfl⟩
    have hU := LinearMap.mem_ker.mp hu
    change M *ᵥ ((P₀.map (eval v)) *ᵥ u) = 0 at hU
    funext i
    obtain ⟨j,rfl⟩ := er.surjective i
    have hz : ((P.map (eval v)) *ᵥ u) ∘ ec = (P₀.map (eval v)) *ᵥ u := by
      rw [hMul]
      funext k
      simp only [Function.comp_apply,ec.symm_apply_apply]
    exact congrFun ((hM ((P.map (eval v)) *ᵥ u)).symm.trans (hz ▸ hU)) j
  · intro N hN
    have hM0 : N ∘ ec ∈ LinearMap.ker M.mulVecLin := by
      apply LinearMap.mem_ker.mpr
      change M *ᵥ (N ∘ ec) = 0
      rw [hM,hN]
      rfl
    rw [← hExact] at hM0
    obtain ⟨u,hu⟩ := hM0
    refine ⟨u,?_⟩
    rw [hMul]
    change (P₀.map (eval v) *ᵥ u) = N ∘ ec at hu
    rw [hu]
    funext i
    simp only [Function.comp_apply,ec.apply_symm_apply]

#print axioms actual_original_normal_polynomial_chart
end RectangularH3.SharedSpine.Literal
