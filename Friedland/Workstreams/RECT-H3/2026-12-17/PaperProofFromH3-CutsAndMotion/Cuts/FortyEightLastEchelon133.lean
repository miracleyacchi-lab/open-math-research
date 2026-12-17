import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Last-pivot echelon families for arbitrary subspaces of the actual
finite coordinate space. No generic choice of the subspace is needed. -/
namespace RectangularH3.FortyEight
open Module

noncomputable section
variable {K : Type*} [Field K]

def padLastZero133 (n : ℕ) : (Fin n → K) →ₗ[K] (Fin (n+1) → K) where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem padLast_cast133 {n : ℕ} (x : Fin n → K) (i : Fin n) :
    padLastZero133 n x i.castSucc = x i := by
  change Fin.snoc (α := fun _ : Fin (n+1) => K) x 0 i.castSucc = x i
  rw [Fin.snoc_castSucc]
theorem padLast_last133 {n : ℕ} (x : Fin n → K) :
    padLastZero133 n x (Fin.last n) = 0 := by
  change Fin.snoc (α := fun _ : Fin (n+1) => K) x 0 (Fin.last n) = 0
  rw [Fin.snoc_last]

def lastOn133 {n : ℕ} (U : Submodule K (Fin (n+1) → K)) : U →ₗ[K] K :=
  (LinearMap.proj (R := K) (φ := fun _ : Fin (n+1) => K) (Fin.last n)).comp U.subtype

def tailKernelMap133 {n : ℕ} (U : Submodule K (Fin (n+1) → K)) :
    U.comap (padLastZero133 n) →ₗ[K] LinearMap.ker (lastOn133 U) :=
  (((padLastZero133 n).comp (U.comap (padLastZero133 n)).subtype).codRestrict U
      (fun u => u.property)).codRestrict (lastOn133 U).ker
      (fun u => LinearMap.mem_ker.mpr (padLast_last133 u.val))

theorem tailKernelMap_bijective133 {n : ℕ} (U : Submodule K (Fin (n+1) → K)) :
    Function.Bijective (tailKernelMap133 U) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    have he := congrArg (fun t : (lastOn133 U).ker => t.val.val i.castSucc) h
    change padLastZero133 n x.val i.castSucc = padLastZero133 n y.val i.castSucc at he
    simpa only [padLast_cast133] using he
  · intro z
    let x : Fin n → K := fun i => z.val.val i.castSucc
    have hlast : z.val.val (Fin.last n) = 0 := LinearMap.mem_ker.mp z.property
    have he : padLastZero133 n x = z.val.val := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (padLast_last133 x).trans hlast.symm
      · exact padLast_cast133 x j
    have hx : x ∈ U.comap (padLastZero133 n) := by
      change padLastZero133 n x ∈ U
      rw [he]
      exact z.val.property
    exact ⟨⟨x,hx⟩, Subtype.ext (Subtype.ext he)⟩

theorem tail_last_rank133 {n : ℕ} (U : Submodule K (Fin (n+1) → K)) :
    finrank K ↥(U.comap (padLastZero133 n)) + finrank K (lastOn133 U).range =
      finrank K U := by
  have h := (LinearEquiv.ofBijective (tailKernelMap133 U) (tailKernelMap_bijective133 U)).finrank_eq
  rw [h, Nat.add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

structure LastPivots133 {n : ℕ} (U : Submodule K (Fin n → K)) where
  sites : Finset (Fin n)
  rows : Fin n → Fin n → K
  row_mem : ∀ j ∈ sites, rows j ∈ U
  row_diag : ∀ j ∈ sites, rows j j ≠ 0
  row_tail : ∀ j k, j < k → rows j k = 0
  card_sites : sites.card = finrank K U

def extendRows133 {n : ℕ} (old : Fin n → Fin n → K) (last : Fin (n+1) → K) :
    Fin (n+1) → Fin (n+1) → K :=
  Fin.snoc (fun j => padLastZero133 n (old j)) last

private theorem extendRows_tail133 {n : ℕ} (old : Fin n → Fin n → K) (last : Fin (n+1) → K)
    (h : ∀ j k, j<k → old j k=0) :
    ∀ j k, j<k → extendRows133 old last j k=0 := by
  intro j k
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro hk
    exact (not_lt_of_ge (Fin.le_last k) hk).elim
  · refine Fin.lastCases ?_ (fun l => ?_) k
    · intro _
      simpa only [extendRows133, Fin.snoc_castSucc] using padLast_last133 (old i)
    · intro hil
      rw [extendRows133, Fin.snoc_castSucc, padLast_cast133]
      exact h i l (Fin.castSucc_lt_castSucc_iff.mp hil)

theorem lastPivots_exists133 (n : ℕ) (U : Submodule K (Fin n → K)) :
    Nonempty (LastPivots133 U) := by
  classical
  induction n with
  | zero =>
    let _ : Subsingleton U := ⟨fun x y => Subtype.ext (funext (fun i => i.elim0))⟩
    exact ⟨⟨∅, fun _ _ => 0, by simp, by simp, by simp,
      by rw [Module.finrank_zero_of_subsingleton]; rfl⟩⟩
  | succ n ih =>
    let V := U.comap (padLastZero133 n)
    obtain ⟨B⟩ := ih V
    let e : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
    let S := B.sites.map e
    have hNot : Fin.last n ∉ S := by
      intro h
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
      exact Fin.castSucc_ne_last i (show i.castSucc = Fin.last n from he)
    have hcard : S.card = finrank K V := by
      rw [Finset.card_map,B.card_sites]
    have hr : finrank K V + finrank K (lastOn133 U).range = finrank K U :=
      tail_last_rank133 U
    have hprev (z : Fin (n+1) → K) (j : Fin (n+1)) (hj : j ∈ S) :
        extendRows133 B.rows z j ∈ U ∧ extendRows133 B.rows z j j ≠ 0 := by
      obtain ⟨i,hi, rfl⟩ := Finset.mem_map.mp hj
      change extendRows133 B.rows z i.castSucc ∈ U ∧ extendRows133 B.rows z i.castSucc i.castSucc ≠ 0
      rw [extendRows133,Fin.snoc_castSucc]
      exact ⟨B.row_mem i hi, by rw [padLast_cast133]; exact B.row_diag i hi⟩
    by_cases h0 : lastOn133 U = 0
    · rw [h0,LinearMap.range_zero,finrank_bot,Nat.add_zero] at hr
      refine ⟨⟨S,extendRows133 B.rows 0,
        fun j hj => (hprev 0 j hj).1, fun j hj => (hprev 0 j hj).2,
        extendRows_tail133 B.rows 0 B.row_tail, hcard.trans hr⟩⟩
    · obtain ⟨z,hz⟩ : ∃ z : U, lastOn133 U z ≠ 0 := by
        by_contra! hh
        exact h0 (LinearMap.ext hh)
      have ht : (lastOn133 U).range = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro k
        refine ⟨(k / lastOn133 U z) • z,?_⟩
        rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]
      rw [ht,finrank_top,finrank_self] at hr
      refine ⟨⟨insert (Fin.last n) S,extendRows133 B.rows z.val, ?_,?_ ,
        extendRows_tail133 B.rows z.val B.row_tail,?_⟩⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          simpa only [extendRows133, Fin.snoc_last] using z.property
        · exact (hprev z.val j h).1
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          rw [extendRows133, Fin.snoc_last]
          exact (show z.val (Fin.last n) ≠ 0 from hz)
        · exact (hprev z.val j h).2
      · rw [Finset.card_insert_of_notMem hNot,hcard,hr]

#print axioms lastPivots_exists133
end
end RectangularH3.FortyEight
