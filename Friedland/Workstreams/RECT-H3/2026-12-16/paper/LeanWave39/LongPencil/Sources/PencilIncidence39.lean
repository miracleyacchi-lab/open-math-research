import PivotMinor33
import PolarRank38
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import FlagAssembly34

/-! The one-arm incidence is all of the quotient, uniformly for
the postselected full-spark matrix, if the pencil chart test holds. -/
namespace RectangularH3.FortyEight
open Module Matrix
open scoped Matrix
noncomputable section
variable {a b e r N m K : ℕ}

theorem active_rows39 (A : Matrix (Fin N) (Fin e) ℂ)
    (hA : ∀ t, minorDet A t ≠ 0) (_he : 0<e) (he' : e≤N)
    (y : Fin e → ℂ) (hy : y ≠ 0) :
    ∃ t : Fin (N-e+1) ↪ Fin N, ∀ i, (A *ᵥ y) (t i) ≠ 0 := by
  classical
  let I := Finset.univ.filter (fun j => (A *ᵥ y) j = 0)
  have hi : I.card < e := by
    by_contra! hn
    let t := (Fin.castLEEmb hn).trans (enumerate34 I)
    apply hy
    apply Matrix.eq_zero_of_mulVec_eq_zero (M:=A.submatrix t id) (hA t)
    funext l
    exact (Finset.mem_filter.mp (show t l ∈ I from enumerate_mem34 _ _)).2
  have hm : N-e+1 ≤ Iᶜ.card := by rw [Finset.card_compl,Fintype.card_fin];omega
  let t := (Fin.castLEEmb hm).trans (enumerate34 Iᶜ)
  refine ⟨t,fun i h => ?_⟩
  exact (Finset.mem_compl.mp (show t i ∈ Iᶜ from enumerate_mem34 _ _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

variable (S : Submodule ℂ (Pair31 a b)) (F : (Fin e → (Pair31 a b ⧸ S)) →ₗ[ℂ] ℂ)

def weighted39 (v : Fin e → ℂ) : Pair31 a b →ₗ[ℂ] ℂ :=
  F.comp (LinearMap.pi fun j => v j • S.mkQ)

def weights39 (x : Pair31 a b) (j : Fin e) := F (Pi.single j (S.mkQ x))

theorem weight_sum39 (v : Fin e → ℂ) (x : Pair31 a b) :
    weighted39 S F v x = ∑ j, v j * weights39 S F x j := by
  have he : (fun j => v j • S.mkQ x) = ∑ j, v j • Pi.single j (S.mkQ x) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  change F (fun j => v j • S.mkQ x) = _
  rw [he,map_sum]
  simp [weights39]

theorem weights_exist39 (hf : F ≠ 0) : ∃ x, weights39 S F x ≠ 0 := by
  by_contra! hn
  apply hf
  apply LinearMap.ext
  intro y
  have he : y = ∑ j, Pi.single j (y j) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨x,hx⟩ := Submodule.mkQ_surjective S (y j)
  rw [← hx]
  exact congrFun (hn x) j

def coeffPencil39 : Pencil39 e a b → ℂ :=
  fun p => weights39 S F (unit38 p.2.1 p.2.2) p.1

theorem matrix_pencil39 (v : Fin e → ℂ) :
    pencilEval39 (coeffPencil39 S F) v = (Matrix.of (array38 (weighted39 S F v)))ᵀ := by
  apply Matrix.ext
  intro j i
  exact (weight_sum39 S F v (unit38 i j)).symm

theorem pencil_label39 (z : Marks25 r a b → ℂ) (hz : PolarMark38 z)
    (hK : ∀ t≤a, r < t*b+(a-t)*t → K≤t)
    (hS : ∀ i, Radial25 z i ∈ S)
    (v : Fin e → ℂ) (hv : weighted39 S F v ≠ 0) (x : Fin a → ℂ)
    (h : ∀ j : Fin b, weighted39 S F v (Pi.single j x)=0) :
    Singular39 K (coeffPencil39 S F) x := by
  have hR (i) : weighted39 S F v (Radial25 z i)=0 := by
    have he : S.mkQ (Radial25 z i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hS i)
    change F (fun j => v j • S.mkQ (Radial25 z i)) = 0
    simp only [he,smul_zero]
    exact map_zero F
  refine ⟨v,?_,?_⟩
  · rw [matrix_pencil39,Matrix.rank_transpose,Matrix.rank_eq_finrank_span_row]
    apply hK _ _ (array_cost38 _ hv z hz hR)
    exact le_trans (finrank_range_le_card _) (Fintype.card_fin _).le
  · rw [matrix_pencil39]
    funext j
    exact (array_single38 (weighted39 S F v) j x).symm.trans (h j)

theorem full_pencil39 (z : Marks25 r a b → ℂ) (hz : PolarMark38 z)
    (hp : PencilAvoid39 K e (N-e+1) z) (hK : ∀ t≤a, r < t*b+(a-t)*t → K≤t)
    (hS : ∀ i, Radial25 z i ∈ S)
    (out : Fin N ↪ Fin r) (A : Matrix (Fin N) (Fin e) ℂ)
    (hA : ∀ t, minorDet A t ≠ 0) (he : 0<e) (he' : e≤N) :
    incidence S (fun j i => z (out j,.inl i)) A = ⊤ := by
  classical
  let x := fun j i => z (out j,.inl i)
  let I := incidence S x A
  by_contra hn
  obtain ⟨y,_,hy⟩ := Set.not_subset.mp (show ¬ (⊤ : Set (Fin e → (Pair31 a b ⧸ S))) ⊆ I from
    fun h => hn (top_unique h))
  obtain ⟨G,hG,hGI⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p:=I) (x:=y) hy inferInstance
  have hf : G ≠ 0 := fun h => hG (by rw [h];rfl)
  obtain ⟨p,hp'⟩ := weights_exist39 S G hf
  obtain ⟨t,ht⟩ := active_rows39 A hA he he' _ hp'
  apply hp (t.trans out) (coeffPencil39 S G)
  intro l
  have hv : weighted39 S G (A (t l)) ≠ 0 := by
    intro h
    apply ht l
    exact (weight_sum39 S G (A (t l)) p).symm.trans (LinearMap.congr_fun h p)
  refine pencil_label39 S G z hz hK hS (A (t l)) hv _ ?_
  intro j
  have hi : weighted39 S G (A (t l)) (Pi.single j (x (t l))) ∈ I.map G :=
    ⟨_,Submodule.subset_span (Set.mem_range_self (j,t l)),rfl⟩
  rwa [hGI,Submodule.mem_bot] at hi

#print axioms active_rows39
#print axioms weight_sum39
#print axioms weights_exist39
#print axioms matrix_pencil39
#print axioms pencil_label39
#print axioms full_pencil39
end
end RectangularH3.FortyEight
