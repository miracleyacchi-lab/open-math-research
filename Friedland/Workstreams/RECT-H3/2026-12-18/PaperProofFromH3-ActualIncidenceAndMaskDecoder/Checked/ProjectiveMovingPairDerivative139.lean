import ProjectiveNonfullContraction133

/-! A literal affine Jacobian line, lifted to one genuine conormal arc.
The theorem is the coefficient form of differentiating the moving-pair
Jacobian against a lift of `w ⊗ e`. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K I V C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype V] [Fintype C]

def conormalMatrix139 {R : Type*} (f : Matrix (V × C) Unit R) : Matrix V C R :=
  Matrix.of fun i j => f (i,j) ()

omit [Infinite K] in
private theorem vec_dot_transpose139 (A : Matrix I (V × C) K)
    (f : (V × C) → K) (u : I → K) :
    u ⬝ᵥ (A *ᵥ f) = (A.transpose *ᵥ u) ⬝ᵥ f := by
  classical
  rw [dotProduct_mulVec]
  congr 1
  funext j
  change (∑ i, u i * A i j) = ∑ i, A i j * u i
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Infinite K] in
private theorem decomposable_pairing139 (g : Matrix (V × C) Unit K)
    (w : V → K) (e : C → K) :
    (fun j : V × C => w j.1 * e j.2) ⬝ᵥ g.col () =
      w ⬝ᵥ ((conormalMatrix139 g) *ᵥ e) := by
  classical
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.mulVec, Matrix.col, Matrix.transpose_apply,
    conormalMatrix139, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem moving_pair_conormal_derivative139
    (A E : Matrix I (V × C) K) (f : Matrix (V × C) Unit K)
    (hA : ∀ t : K, (A+t • E).rank ≤ A.rank)
    (hf : A*f = 0)
    (hSupport : ∀ (t : K) (g : Matrix (V × C) Unit K),
      (A+t • E).rank = A.rank → (A+t • E)*g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (w : V → K) (e : C → K) (u : I → K)
    (he : (conormalMatrix139 f) *ᵥ e = 0)
    (hw : ∀ v : C → K, w ⬝ᵥ ((conormalMatrix139 f) *ᵥ v) = 0)
    (hu : A.transpose *ᵥ u = fun j : V × C => w j.1 * e j.2) :
    (E.transpose *ᵥ u) ⬝ᵥ f.col () = 0 := by
  classical
  have hAlin (t : K) : (A+t • E).mulVecLin = A.mulVecLin+t • E.mulVecLin := by
    apply LinearMap.ext
    intro u
    simp
  have hmaxLin (t : K) :
      finrank K (LinearMap.range (A.mulVecLin + t • E.mulVecLin)) ≤
        finrank K (LinearMap.range A.mulVecLin) := by
    rw [← hAlin, ← Matrix.rank, ← Matrix.rank]
    exact hA t
  have hK : f.col () ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change (A*f).col () = 0
    rw [hf]
    rfl
  obtain ⟨g₀,hg₀⟩ := maximal_line_kernel_into_support133 A.mulVecLin E.mulVecLin
    hmaxLin hK
  let g : Matrix (V × C) Unit K := Matrix.of fun j _ => -g₀ j
  have hg : E*f + A*g = 0 := by
    ext i j
    cases j
    have h := congrFun hg₀ i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col,
      Matrix.transpose_apply, Finset.sum_neg_distrib, Matrix.mul_apply, Matrix.add_apply,
      Matrix.zero_apply, g, Matrix.of_apply, mul_neg] at h ⊢
    rw [← h]
    simp
  obtain ⟨N,d,hd,h0,h1,hArc⟩ := genuine_kernel_arc_of_maximal_line A E f g
    (fun _ => True) (fun t _ => hA t) hf hg
  obtain ⟨p,hp,hlo⟩ := polynomial_arc_rank_at_least (affineLine A E)
  have hGuard : (d*p).eval 0 ≠ 0 := by simp [hd,hp]
  let T := conormalMatrix139 N
  have hAt (t : K) : atParam T t = conormalMatrix139 (atParam N t) := rfl
  have h0' : atParam T 0 = conormalMatrix139 f := by
    rw [hAt, ← coeff_zero_matrix132, h0]
  have h1' : pCoeff 1 T = d.coeff 1 • conormalMatrix139 f + conormalMatrix139 g := by
    rw [show pCoeff 1 T = conormalMatrix139 (pCoeff 1 N) from rfl,h1]
    rfl
  have hBounds (t : K) (ht : (d*p).eval t ≠ 0) : (atParam T t).rank ≤ (atParam T 0).rank := by
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    have hr := hlo t ht.2
    rw [atParam_line', atParam_line',zero_smul,add_zero] at hr
    have hrEq := (hA t).antisymm hr
    have hZero := hArc t trivial ht.1
    rw [Matrix.mul_smul] at hZero
    have hZero' : (A+t • E) * atParam N t = 0 := by
      apply (smul_eq_zero.mp hZero).resolve_left
      exact inv_ne_zero ht.1
    rw [hAt,h0']
    exact hSupport t (atParam N t) hrEq hZero'
  have hRank := polynomial_first_coeff_maps_relations132 T (d*p) hGuard hBounds
  rw [h0',h1'] at hRank
  have he' : e ∈ LinearMap.ker (conormalMatrix139 f).mulVecLin :=
    LinearMap.mem_ker.mpr he
  obtain ⟨v,hv⟩ := hRank he'
  have hv' : (conormalMatrix139 f) *ᵥ v = (conormalMatrix139 g) *ᵥ e := by
    simpa [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, he] using hv
  have hpg : (A.transpose *ᵥ u) ⬝ᵥ g.col () = 0 := by
    rw [hu,decomposable_pairing139, ← hv']
    exact hw v
  have hvec : E *ᵥ f.col () + A *ᵥ g.col () = 0 := by
    funext i
    have hi := congrFun (congrFun hg i) ()
    simpa [Matrix.mulVec, dotProduct, Matrix.col, Matrix.mul_apply] using hi
  have hz : u ⬝ᵥ (E *ᵥ f.col () + A *ᵥ g.col ()) = 0 := by simp [hvec]
  rw [dotProduct_add, vec_dot_transpose139, vec_dot_transpose139, hpg, add_zero] at hz
  exact hz

#print axioms moving_pair_conormal_derivative139
end
end RectangularH3.Projective
