import ProjectiveSupportDimension131

/-! On one genuine word arc, a relation among the marks differentiates
into the base support space. This is the fixed proof's Grassmannian
descent, via one cleared rank identity and exact coefficient arithmetic. -/
namespace RectangularH3.Projective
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
theorem coeff_zero_matrix132 (A : Matrix I J K[X]) : pCoeff 0 A = atParam A 0 := by
  apply Matrix.ext
  intro i j
  exact Polynomial.coeff_zero_eq_eval_zero _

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

#print axioms polynomial_first_coeff_maps_relations132
end
end RectangularH3.Projective
