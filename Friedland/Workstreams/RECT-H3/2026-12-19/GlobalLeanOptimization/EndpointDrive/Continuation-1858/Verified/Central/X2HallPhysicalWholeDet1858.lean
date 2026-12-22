import X2HallPhysicalZeroBlocks1818

namespace RectangularH3.X2
open Matrix MvPolynomial

/-- Build the **same** physical determinant and off-zero readback. Each
column already has its native formula on its original receiver menu.
Multiply by the other column denominators, not by η: this preserves
the literal zero specialization. Then take one actual subset of columns
with nonzero determinant, and restrict the actual L to those labels. -/
theorem hall_physical_whole_det1858
    {K G : Type*} [Field K] [Fintype G] [DecidableEq G]
    {I J : G→Type*} [∀ g,Fintype (I g)] [∀ g,Fintype (J g)]
    [∀ g,DecidableEq (I g)] [∀ g,DecidableEq (J g)]
    (dGuard : MvPolynomial (Fin 3) K) (hGuard0 : eval 0 dGuard ≠ 0)
    (dcol : (Σg,J g) → MvPolynomial (Fin 3) K)
    (Mcol : Matrix (Σg,I g) (Σg,J g) (MvPolynomial (Fin 3) K))
    (L : (Fin 3→K) → Matrix (Σg,I g) (Σg,J g) K)
    (L₀ : ∀g, Matrix (I g) (J g) K)
    (hD : ∀ c,eval 0 (dcol c)≠0)
    (hDiag : ∀ g i j,eval 0 (Mcol ⟨g,i⟩ ⟨g,j⟩) = eval 0 (dcol ⟨g,j⟩)*L₀ g i j)
    (hOff : ∀ g k (_h : g≠k) i j, eval 0 (Mcol ⟨g,i⟩ ⟨k,j⟩)=0)
    (hLocal : ∀g, Function.Injective (L₀ g).transpose.mulVec)
    (hRead : ∀ (t : Fin 3→K), (∀ i, t i ≠ 0) → eval t dGuard ≠ 0 → ∀ i c, eval t (dcol c) ≠ 0 →
      eval t (Mcol i c) = eval t (dcol c) * L t i c) :
    let d := dGuard * ∏ c,dcol c
    let R : Matrix (Σg,I g) (Σg,J g) (MvPolynomial (Fin 3) K) := fun i c =>
      Mcol i c * (dGuard * ∏ c' ∈ Finset.univ.erase c,dcol c')
    ∃ pick : (Σg,I g) ↪ (Σg,J g),
      eval 0 (d*(R.submatrix id pick).det)≠0 ∧
      ∀ t, (∀ i,t i≠0) → eval t d ≠ 0 →
        (R.submatrix id pick).map (eval t) = eval t d • (L t).submatrix id pick := by
  intro d R
  have hd0 : eval 0 d ≠ 0 := by
    change eval 0 (dGuard * ∏ c,dcol c)≠0
    rw [map_mul,map_prod]
    exact mul_ne_zero hGuard0 (Finset.prod_ne_zero_iff.mpr fun c _ => hD c)
  have he (t : Fin 3→K) (c : Σg,J g) :
      eval t (dcol c)*eval t (dGuard * ∏ c' ∈ Finset.univ.erase c,dcol c') = eval t d := by
    rw [← map_mul]
    change eval t (dcol c * (dGuard * ∏ c' ∈ Finset.univ.erase c,dcol c')) =
      eval t (dGuard * ∏ c',dcol c')
    rw [mul_left_comm (dcol c),Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  have hk0 (g : G) : Function.Injective (eval 0 d • L₀ g).transpose.mulVec := by
    intro x y hxy
    have he' : eval 0 d • (L₀ g).transpose.mulVec x =
        eval 0 d • (L₀ g).transpose.mulVec y := by
      simpa only [Matrix.transpose_smul,Matrix.smul_mulVec] using hxy
    exact hLocal g ((smul_right_injective _ hd0) he')
  have hk := hall_physical_zero_blocks1818 R (fun g => eval 0 d • L₀ g)
    (fun g i j => by
      change eval 0 (Mcol ⟨g,i⟩ ⟨g,j⟩ * (dGuard * ∏ c' ∈ Finset.univ.erase ⟨g,j⟩,dcol c')) = _
      rw [map_mul,hDiag,Matrix.smul_apply,smul_eq_mul,←he 0 ⟨g,j⟩]
      ring)
    (fun g k hg i j => by
      change eval 0 (Mcol ⟨g,i⟩ ⟨k,j⟩ * (dGuard * ∏ c' ∈ Finset.univ.erase ⟨k,j⟩,dcol c')) = 0
      rw [map_mul,hOff g k hg,zero_mul]) hk0
  obtain ⟨pick, hp⟩ := near_minor_pivot_of_kernel0922 R hk
  refine ⟨pick,by rw [map_mul]; exact mul_ne_zero hd0 hp,?_⟩
  intro t ht hd
  have hg : eval t dGuard ≠ 0 := by
    intro hz
    apply hd
    change eval t (dGuard * ∏ c,dcol c) = 0
    rw [map_mul,hz,zero_mul]
  ext i j
  have hc : eval t (dcol (pick j)) ≠ 0 := fun hz =>
    hd (by rw [←he t (pick j),hz,zero_mul])
  change eval t (Mcol i (pick j) * (dGuard * ∏ c' ∈ Finset.univ.erase (pick j),dcol c')) =
    eval t d * L t i (pick j)
  rw [map_mul,hRead t ht hg i _ hc,← he t (pick j)]
  ring

#print axioms hall_physical_whole_det1858
end RectangularH3.X2
