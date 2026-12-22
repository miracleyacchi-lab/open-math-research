import X2HallPhysicalWholeDet1858
namespace RectangularH3.X2
open Matrix MvPolynomial
open scoped BigOperators
variable {K G : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {I J : G→Type*} [∀g,Fintype (I g)] [∀g,Fintype (J g)]
variable [∀g,DecidableEq (I g)] [∀g,DecidableEq (J g)]

theorem x2_hall_same_row_denominator0258
    (dGuard : MvPolynomial (Fin 3) K) (hGuard0 : eval 0 dGuard ≠ 0)
    (dp : G→(Σg,J g)→MvPolynomial (Fin 3) K)
    (Np : Matrix (Σg,I g) (Σg,J g) (MvPolynomial (Fin 3) K))
    (L : (Fin 3→K)→Matrix (Σg,I g) (Σg,J g) K)
    (L₀ : ∀g, Matrix (I g) (J g) K)
    (hDP : ∀ g c,eval 0 (dp g c)≠0)
    (hDiagRow : ∀ g i j, eval 0 (Np ⟨g,i⟩ ⟨g,j⟩)=eval 0 (dp g ⟨g,j⟩)*L₀ g i j)
    (hOffRow : ∀ g k (_ : g≠k) i j, eval 0 (Np ⟨g,i⟩ ⟨k,j⟩)=0)
    (hLocal : ∀g, Function.Injective (L₀ g).transpose.mulVec)
    (hReadRow : ∀ (t : Fin 3→K), (∀ i,t i≠0)→eval t dGuard≠0→
      ∀ i c, eval t (dp i.1 c)≠0 → eval t (Np i c)= eval t (dp i.1 c)*L t i c) :
    let dcol := fun c=> ∏ g, dp g c
    let Mcol : Matrix (Σg,I g) (Σg,J g) (MvPolynomial (Fin 3) K) := fun i c=>
      Np i c * ∏ g ∈ Finset.univ.erase i.1, dp g c
    let d := dGuard * ∏ c,dcol c
    let R : Matrix (Σg,I g) (Σg,J g) (MvPolynomial (Fin 3) K) := fun i c=>
      Mcol i c * (dGuard * ∏ c'∈Finset.univ.erase c,dcol c')
    ∃ pick : (Σg,I g) ↪ (Σg,J g), eval 0 (d*(R.submatrix id pick).det)≠0 ∧
      ∀ t, (∀ i,t i≠0)→eval t d≠0→
        (R.submatrix id pick).map (eval t)=eval t d • (L t).submatrix id pick := by
  intro dcol Mcol d R
  have he (t : Fin 3→K) (g : G) (c : Σg,J g) :
      eval t (dp g c) * eval t (∏ k ∈ Finset.univ.erase g,dp k c)=eval t (dcol c) := by
    rw [← map_mul]
    change eval t (dp g c * ∏ k ∈ Finset.univ.erase g,dp k c)=eval t (∏ k,dp k c)
    exact congrArg (eval t) (Finset.mul_prod_erase Finset.univ (fun k=>dp k c) (Finset.mem_univ g))
  refine hall_physical_whole_det1858 dGuard hGuard0 dcol Mcol L L₀ ?_ ?_ ?_ hLocal ?_
  · intro c
    change eval 0 (∏ g,dp g c)≠0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun g _=>hDP g c)
  · intro g i j
    change eval 0 (Np ⟨g,i⟩ ⟨g,j⟩ * ∏ k ∈ Finset.univ.erase g,dp k ⟨g,j⟩)=_
    rw [map_mul,hDiagRow,←he 0 g ⟨g,j⟩]
    ring
  · intro g k h i j
    change eval 0 (Np ⟨g,i⟩ ⟨k,j⟩ * ∏ u ∈ Finset.univ.erase g,dp u ⟨k,j⟩)=0
    rw [map_mul,hOffRow g k h,zero_mul]
  · intro t ht hg i c hc
    have hp : eval t (dp i.1 c)≠0 := fun h=>hc (by rw [← he t i.1 c,h,zero_mul])
    change eval t (Np i c * ∏ g ∈ Finset.univ.erase i.1,dp g c)=eval t (dcol c)*L t i c
    rw [map_mul,hReadRow t ht hg i c hp,←he t i.1 c]
    ring
#print axioms x2_hall_same_row_denominator0258
end RectangularH3.X2
