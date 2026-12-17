import SecondActualMarkedArc93

/-! Compensation in actual coefficient coordinates: one nonzero retained
node weight suffices for a prescribed covector velocity. Marked factors
are fixed throughout the polynomial curve. -/
namespace RectangularH3.SecondReserve90
open Polynomial Matrix RectangularH3.Paper
open scoped Polynomial BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def nodeCovector93 (R : Finset K) (p q : Nat) (w : ↥R → K) :
    (CoeffGrid91 p q → K) →ₗ[K] K where
  toFun f := ∑ t : ↥R, w t * evalGrid91 t.val t.val f
  map_add' f g := by simp only [map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [map_smul,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun t _ => by ac_rfl

theorem actual_marked_compensation93 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) (marked : Set (TruncIdx91 I J R))
    (w : ↥R → K) (t₀ : ↥R) (hw : w t₀ ≠ 0)
    (dψ : (CoeffGrid91 I.card J.card → K) →ₗ[K] K)
    (hmark : ∀ i ∈ marked, dψ (truncCoeff91 I J R r i) = 0) :
    ∃ V : TruncIdx91 I J R → CoeffGrid91 I.card J.card → K[X],
      (∀ i, ∃ f g df dg : K[X], V i = productArc93 I.card J.card f g df dg) ∧
      (∀ i j, (V i j).eval 0 = truncCoeff91 I J R r i j) ∧
      (∀ i ∈ marked, ∀ s : K, ∀ j, (V i j).eval s = truncCoeff91 I J R r i j) ∧
      ∀ i, nodeCovector93 R I.card J.card w (fun j => (V i j).derivative.eval 0) +
        dψ (truncCoeff91 I J R r i) = 0 := by
  classical
  let rhs : TruncIdx91 I J R → ↥R → K :=
    fun i t => if t = t₀ then -dψ (truncCoeff91 I J R r i) / w t₀ else 0
  have hfix (i) (hi : i ∈ marked) : rhs i = 0 := by
    funext t
    simp [rhs,hmark i hi]
  obtain ⟨u,v,_,_,_,hjet,hm⟩ := marked_actual_grid_arc93 I J R hIJ hR r hr marked rhs hfix
  let V := fun i => productArc93 I.card J.card (truncFactors91 I J R r i).1
    (truncFactors91 I J R r i).2 (u i) (v i)
  refine ⟨V,fun i => ⟨_,_,_,_,rfl⟩,?_,hm,?_⟩
  · intro i j
    simp [V,product_arc_eval93,truncCoeff91]
  · intro i
    change (∑ t : ↥R, w t * evalGrid91 t.val t.val (fun j => (V i j).derivative.eval 0)) + _ = 0
    have hl : (∑ t : ↥R, w t * evalGrid91 t.val t.val (fun j => (V i j).derivative.eval 0)) =
        ∑ t : ↥R, w t * rhs i t := Finset.sum_congr rfl fun t _ => by rw [hjet i t]
    rw [hl,Finset.sum_eq_single t₀]
    · have h : w t₀ * (-dψ (truncCoeff91 I J R r i) / w t₀) =
          -dψ (truncCoeff91 I J R r i) := by
        rw [mul_comm,div_mul_cancel₀ _ hw]
      simp only [rhs,if_pos rfl,h,neg_add_cancel]
    · intro b _ hb
      simp [rhs,hb]
    · simp

#print axioms actual_marked_compensation93
end RectangularH3.SecondReserve90
