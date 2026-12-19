import CoreFanMotionGaleArc291

/-! Minimal motion prerequisites of the nonfull contact argument.
Reuses the currently verified literal arc and compression lemmas. -/
namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open Matrix LinearMap Module Polynomial RectangularH3.Projective.MotionLift
noncomputable section
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J]

theorem atParam_adj (B : Matrix I I K[X]) (t : K) :
    atParam B.adjugate t = (atParam B t).adjugate :=
  RingHom.map_adjugate (evalRingHom t) _

end
end RectangularH3.FortyEight.SmallWide.ContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D]

private theorem zero_on_regular [Infinite K] (a g : K[X]) (hg : g ≠ 0)
    (h : ∀ t : K, g.eval t ≠ 0 → a.eval t = 0) : a = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_right hg
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_zero]
  by_cases ht : g.eval t = 0
  · rw [ht,mul_zero]
  · rw [h t ht,zero_mul]

omit [Fintype I] [Fintype J] in
private theorem coeff_smul_one132 (d : K[X]) (A : Matrix I J K[X]) :
    pCoeff 1 (d • A) = d.coeff 1 • pCoeff 0 A + d.coeff 0 • pCoeff 1 A := by
  have h : (Finset.antidiagonal 1 : Finset (ℕ×ℕ)) = {(0,1),(1,0)} := by decide
  apply Matrix.ext
  intro i j
  simp [pCoeff,Matrix.smul_apply,smul_eq_mul,Polynomial.coeff_mul,h,add_comm]

private theorem clear_compression_at132 [DecidableEq D] (M : Matrix I J K)
    (P : Matrix D I K) (Q : Matrix J D K)
    (hmax : M.rank ≤ Fintype.card D) (hdet : (P*(M*Q)).det ≠ 0) :
    ((M*Q) * ((P*(M*Q)).adjugate * P))*M = (P*(M*Q)).det • M := by
  classical
  let C₁ := M*Q
  let B := P*C₁
  have hR : LinearMap.range C₁.mulVecLin = LinearMap.range M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      exact ⟨Q.mulVecLin v,by
        change M.mulVecLin (Q.mulVecLin v) = (M*Q).mulVecLin v
        rw [Matrix.mulVecLin_mul,LinearMap.comp_apply]⟩
    · exact hmax.trans <| (rank_of_det_ne_zero hdet).ge.trans (rank_mul_le_right _ _)
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  rw [Matrix.mulVecLin_mul (C₁ * (B.adjugate * P)) M,LinearMap.comp_apply]
  obtain ⟨y,hy⟩ : M.mulVecLin x ∈ LinearMap.range C₁.mulVecLin := by rw [hR]; exact ⟨x,rfl⟩
  change (C₁ * (B.adjugate * P)).mulVecLin (M.mulVecLin x) =
    (B.det • M).mulVecLin x
  rw [← hy]
  have hAC : (C₁ * (B.adjugate * P))*C₁ = B.det • C₁ := by
    calc
      _ = C₁ * (B.adjugate * B) := by simp only [B,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  have hleft := DFunLike.congr_fun (congrArg (fun C : Matrix I D K => C.mulVecLin) hAC) y
  rw [Matrix.mulVecLin_mul,LinearMap.comp_apply] at hleft
  rw [hleft]
  change (B.det • C₁) *ᵥ y = (B.det • M) *ᵥ x
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec]
  exact congrArg (fun u : I → K => B.det • u) hy

/-- For a polynomial matrix of constant maximal rank on the regular open,
the first coefficient maps every relation at the base into the base
column space. It is not necessary to choose a separate arc of relations. -/
theorem polynomial_first_coeff_maps_relations132 [Infinite K]
    (A : Matrix I J K[X]) (g : K[X]) (hg : g.eval 0 ≠ 0)
    (hmax : ∀ t : K, g.eval t ≠ 0 → (atParam A t).rank ≤ (atParam A 0).rank) :
    LinearMap.ker (atParam A 0).mulVecLin ≤
      (LinearMap.range (atParam A 0).mulVecLin).comap (pCoeff 1 A).mulVecLin := by
  classical
  let A₀ := atParam A 0
  obtain ⟨P,Q,hPQ⟩ := range_compression131 A₀
  let C₁ := A*Q.map Polynomial.C
  let B := P.map Polynomial.C * C₁
  let U := B.adjugate*P.map Polynomial.C
  let d := B.det
  have hc (t : K) : atParam C₁ t = (atParam A t)*Q := by
    simp [C₁,atParam_mul,atParam_const]
  have hb (t : K) : atParam B t = P*((atParam A t)*Q) := by
    simp [B,atParam_mul,atParam_const,hc]
  have hd : d.eval 0 = 1 := by
    change B.det.eval 0 = 1
    rw [eval_det,hb,← Matrix.mul_assoc]
    change (P*A₀*Q).det=1
    rw [hPQ,Matrix.det_one]
  have hge : g*d ≠ 0 := fun he => by
    have hz := congrArg (Polynomial.eval 0) he
    simp [Polynomial.eval_mul,hd,hg] at hz
  have heq : (C₁*U)*A = d • A := by
    apply Matrix.ext
    intro i j
    apply sub_eq_zero.mp
    apply zero_on_regular _ (g*d) hge
    intro t ht
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    have hdet : (P*((atParam A t)*Q)).det ≠ 0 := by
      have hdd := ht.2
      change B.det.eval t ≠ 0 at hdd
      rwa [eval_det,hb] at hdd
    have hex := clear_compression_at132 (atParam A t) P Q
      (by simpa only [Fintype.card_fin] using hmax t ht.1) hdet
    have hdE : (P*((atParam A t)*Q)).det = d.eval t := by
      change _ = B.det.eval t
      rw [eval_det,hb]
    rw [hdE] at hex
    have he₁ : atParam ((C₁*U)*A) t =
        ((atParam A t*Q)*((P*(atParam A t*Q)).adjugate*P))*atParam A t := by
      simp [U,atParam_mul,atParam_adj,atParam_const,hc,hb]
    rw [hex] at he₁
    rw [Polynomial.eval_sub,sub_eq_zero]
    have hi := congrFun (congrFun he₁ i) j
    simpa [atParam,smul_eq_mul] using hi
  have he := congrArg (pCoeff 1) heq
  rw [pCoeff_mul_one,coeff_smul_one132,Polynomial.coeff_zero_eq_eval_zero,hd,
    one_smul,coeff_zero_matrix132] at he
  have hc0 : pCoeff 0 (C₁*U) = (A₀*Q)*(atParam U 0) := by
    rw [coeff_zero_matrix132,atParam_mul,hc]
  rw [hc0] at he
  intro x hx
  have hx' := LinearMap.mem_ker.mp hx
  have H := DFunLike.congr_fun (congrArg (fun C : Matrix I J K => C.mulVecLin) he) x
  simp only [Matrix.mulVecLin_add,Matrix.mulVecLin_mul,LinearMap.add_apply,
    LinearMap.comp_apply,hx',map_zero,zero_add] at H
  have hh : (d.coeff 1 • atParam A 0).mulVecLin x = 0 := by
    change (d.coeff 1 • atParam A 0) *ᵥ x = 0
    rw [Matrix.smul_mulVec,show atParam A 0 *ᵥ x = 0 from hx',smul_zero]
  rw [hh,zero_add] at H
  exact ⟨Q.mulVecLin ((atParam U 0).mulVecLin ((pCoeff 1 A).mulVecLin x)),H⟩

end
end RectangularH3.FortyEight.SmallWide.ContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K X Y : Type*} [Field K] [Infinite K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem maximal_line_kernel_into_support133 (T S : X →ₗ[K] Y)
    (hmax : ∀ t : K, finrank K (LinearMap.range (T+t • S)) ≤ finrank K (LinearMap.range T)) :
    LinearMap.ker T ≤ (LinearMap.range T).comap S := by
  classical
  let bx := Module.finBasis K X
  let by₁ := Module.finBasis K Y
  let A := LinearMap.toMatrix bx by₁ T
  let E := LinearMap.toMatrix bx by₁ S
  let F := affineLine A E
  have hF (t : K) : atParam F t = LinearMap.toMatrix bx by₁ (T+t • S) := by
    change atParam (affineLine A E) t = _
    rw [atParam_line',map_add,map_smul]
  have h0 : atParam F 0 = A := by rw [hF,zero_smul,add_zero]
  have h1 : pCoeff 1 F = E := by
    apply Matrix.ext
    intro i j
    simp [F,pCoeff,affineLine,smul_eq_mul]
  have hr (t : K) : (atParam F t).rank = finrank K (LinearMap.range (T+t • S)) := by
    rw [hF,Matrix.rank_eq_finrank_range_toLin _ by₁ bx,Matrix.toLin_toMatrix]
  have hP := polynomial_first_coeff_maps_relations132 F 1 (by simp)
    (fun t _ => by rw [hr t,hr 0,zero_smul,add_zero]; exact hmax t)
  rw [h0,h1] at hP
  intro x hx
  have hx0 : bx.equivFun x ∈ LinearMap.ker A.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    change LinearMap.toMatrix bx by₁ T *ᵥ bx.repr x = 0
    rw [LinearMap.toMatrix_mulVec_repr,LinearMap.mem_ker.mp hx,map_zero]
    rfl
  obtain ⟨u,hu⟩ : E.mulVecLin (bx.equivFun x) ∈ LinearMap.range A.mulVecLin := hP hx0
  let y := bx.equivFun.symm u
  have hy : (⇑(bx.repr y) : Fin (finrank K X) → K) = u := bx.equivFun.apply_symm_apply u
  refine ⟨y,by₁.equivFun.injective ?_⟩
  change (⇑(by₁.repr (T y)) : Fin (finrank K Y) → K) = ⇑(by₁.repr (S x))
  rw [← LinearMap.toMatrix_mulVec_repr bx by₁ T,← LinearMap.toMatrix_mulVec_repr bx by₁ S,hy]
  exact hu



end
end RectangularH3.FortyEight.SmallWide.ContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open RectangularH3.Projective.MotionLift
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
  obtain ⟨p,hp,hlo⟩ := rank_lower_on_pivot291 A E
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
end RectangularH3.FortyEight.SmallWide.ContactMotion340

