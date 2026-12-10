import ResearchVerification.Friedland.SatelliteTriangularTiles
import ResearchVerification.Friedland.RankPivotSelection
import ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget

/-! Common polynomial specialization and arbitrary-rank triangular
prefix assembly for the existing uniform satellite proof.
A local sector need only supply its actual rank lower bound at one
specialization. Select a genuine minor, multiply the resulting
nonzero polynomials on the common domain, and use the triangular
support on the actual selected columns. The final joint sector
need not fill every row at a short prefix.

This is a conditional assembly interface. The actual embeddings of
all local geometric sectors and their common factors remain to be
connected to the literal full tangent matrix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly

open Matrix MvPolynomial
open scoped BigOperators

theorem select_columns {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (k : ℕ) (hk : k ≤ M.rank) :
    ∃ e : Fin k ↪ J,Function.Injective (M.submatrix id e).mulVec := by
  classical
  obtain ⟨r,e,hdet⟩ := RankPivotSelection.exists_minor M k hk
  have hu : IsUnit (M.submatrix r e) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨e,?_⟩
  intro v w h
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  funext i
  exact congrFun h (r i)

/-- A rank lower bound on a literal polynomial matrix is a
nonempty polynomial open condition. -/
theorem local_rank_open {I J P : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial P ℂ)) (x : P → ℂ)
    (k : ℕ) (hk : k ≤ (M.map (eval x)).rank) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧
      ∀ u : P → ℂ,eval u Q ≠ 0 → k ≤ (M.map (eval u)).rank := by
  classical
  obtain ⟨r,e,hdet⟩ := RankPivotSelection.exists_minor (M.map (eval x)) k hk
  let A := M.submatrix r e
  have he (u : P → ℂ) : eval u A.det=((M.map (eval u)).submatrix r e).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rfl
  refine ⟨A.det,?_,?_⟩
  · intro hz
    apply hdet
    rw [← he x,hz,map_zero]
  · intro u hu
    have hd : ((M.map (eval u)).submatrix r e).det ≠ 0 := by
      rwa [← he u]
    have hr := Matrix.rank_of_det_ne_zero hd
    rw [Fintype.card_fin] at hr
    exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

section
variable {B : Type} [Fintype B] [LinearOrder B]
variable {I U : B → Type} [∀ b,Fintype (I b)] [∀ b,Fintype (U b)]

/-- A block triangular matrix has rank at least the sum of any
actual lower bounds on its diagonal tile ranks. This includes
partially filled and rank-zero diagonal tiles. -/
theorem rank_ge (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (k : B → ℕ)
    (hz : ∀ b d : B,b < d → ∀ (i : I b) (j : U d),M ⟨b,i⟩ ⟨d,j⟩=0)
    (hk : ∀ b,k b ≤ (SatelliteTriangularTiles.diagonalTile M b).rank) :
    (∑ b,k b) ≤ M.rank := by
  classical
  choose e he using fun b => select_columns (SatelliteTriangularTiles.diagonalTile M b)
    (k b) (hk b)
  let N := M.submatrix id (fun a : Σ b,Fin (k b) => ⟨a.1,e a.1 a.2⟩)
  have hN (b d : B) (hbd : b < d) (i : I b) (j : Fin (k d)) :
      N ⟨b,i⟩ ⟨d,j⟩=0 := hz b d hbd i (e d j)
  have hi (b : B) : LinearIndependent ℂ (SatelliteTriangularTiles.diagonalTile N b).col := by
    have H : Function.Injective (SatelliteTriangularTiles.diagonalTile N b).mulVec := he b
    exact Matrix.mulVec_injective_iff.mp H
  have hRank := SatelliteTriangularTiles.rank_eq N hN hi
  simp only [Fintype.card_fin] at hRank
  rw [← hRank]
  exact Matrix.rank_submatrix_le M _ _
end

/-- Arbitrarily many prefixes of one actual polynomial family may
use different selected columns in each sector. Their nonzero
minor requirements coexist on one common specialization of P. -/
theorem common_prefix_rank {T B P : Type} [Fintype T] [Fintype B] [LinearOrder B]
    (I U : T → B → Type) [∀ t b,Fintype (I t b)] [∀ t b,Fintype (U t b)]
    (M : ∀ t,Matrix (Σ b,I t b) (Σ b,U t b) (MvPolynomial P ℂ))
    (k : T → B → ℕ)
    (hz : ∀ t b d,b < d → ∀ (i : I t b) (j : U t d),M t ⟨b,i⟩ ⟨d,j⟩=0)
    (hlocal : ∀ t b,∃ x : P → ℂ,
      k t b ≤ (((M t).submatrix (fun i : I t b => ⟨b,i⟩)
        (fun j : U t b => ⟨b,j⟩)).map (eval x)).rank) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧
      ∀ x : P → ℂ,eval x Q ≠ 0 → ∀ t,(∑ b,k t b) ≤ ((M t).map (eval x)).rank := by
  classical
  let A (t : T) (b : B) :=
    (M t).submatrix (fun i : I t b => ⟨b,i⟩) (fun j : U t b => ⟨b,j⟩)
  choose u hu using hlocal
  choose Q hQ hgood using fun a : T × B =>
    local_rank_open (A a.1 a.2) (u a.1 a.2) (k a.1 a.2) (hu a.1 a.2)
  refine ⟨∏ a,Q a,Finset.prod_ne_zero_iff.mpr (fun a _ => hQ a),?_⟩
  intro x hx t
  rw [map_prod] at hx
  apply rank_ge ((M t).map (eval x)) (k t)
  · intro b d hd i j
    change eval x (M t ⟨b,i⟩ ⟨d,j⟩)=0
    rw [hz t b d hd i j,map_zero]
  · intro b
    exact hgood (t,b) x (Finset.prod_ne_zero_iff.mp hx (t,b) (Finset.mem_univ _))

/-- Exact two-tier prefix allocation. All earlier sectors have
combined corank 3K; only the final joint sector may have a
nonmultiple of three deficit J. The diagonal tile ranks needed
here concern actual shared polynomial matrices. -/
theorem two_tier_prefix_open {T P : Type} [Fintype T]
    (I U : T → Fin 2 → Type) [∀ t b,Fintype (I t b)] [∀ t b,Fintype (U t b)]
    (M : ∀ t,Matrix (Σ b,I t b) (Σ b,U t b) (MvPolynomial P ℂ))
    (E : T → ℕ) (K J : ℕ)
    (hz : ∀ t b d,b < d → ∀ (i : I t b) (j : U t d),M t ⟨b,i⟩ ⟨d,j⟩=0)
    (hlocal : ∀ t b,∃ x : P → ℂ,
      (if b=0 then 3*min (E t) K else min (3*(E t-K)) J) ≤
      (((M t).submatrix (fun i : I t b => ⟨b,i⟩)
        (fun j : U t b => ⟨b,j⟩)).map (eval x)).rank) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧
      ∀ x : P → ℂ,eval x Q ≠ 0 → ∀ t,
        min (3*E t) (3*K+J) ≤ ((M t).map (eval x)).rank := by
  let k (t : T) (b : Fin 2) :=
    if b=0 then 3*min (E t) K else min (3*(E t-K)) J
  obtain ⟨Q,hQ,hgood⟩ := common_prefix_rank I U M k hz hlocal
  refine ⟨Q,hQ,?_⟩
  intro x hx t
  have H := hgood x hx t
  rw [Fin.sum_univ_two] at H
  change 3*min (E t) K+min (3*(E t-K)) J ≤ _ at H
  rw [← SatelliteSectorBudget.prefix_capacity] at H
  exact H

#print axioms select_columns
#print axioms local_rank_open
#print axioms rank_ge
#print axioms common_prefix_rank
#print axioms two_tier_prefix_open

end ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly
