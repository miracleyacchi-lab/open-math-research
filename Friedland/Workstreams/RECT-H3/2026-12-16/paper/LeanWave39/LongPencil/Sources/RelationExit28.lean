import GenericExit27
import RelationKernel28

/-! The outside code and full-spark condition are now conclusions of
    the dimension and permutation-rank argument, not supplied as a part
    of a jet matrix. All profiles may vary over one common open. -/
namespace RectangularH3.FortyEight
open Module
variable {a b c N r H ρ w : ℕ}

/-- The r-N selected radials span at least r-N dimensions in Q. X is
    chosen from their tangent lifts modulo Q. The rank condition on
    projected full relations is intrinsic, prior to choosing any frame. -/
def IntrinsicProfile28 (H ρ w : ℕ) (out : Fin N ↪ Fin r) (z : Marks25 r a b → ℂ) : Prop :=
  0 < ρ ∧
  ∃ (S Q : Submodule ℂ (Fin b → Fin a → ℂ))
    (T : Fin (H+ρ) → Submodule ℂ (Fin b → Fin a → ℂ))
    (X : Fin (H+ρ) → Fin b → Fin a → ℂ),
    finrank ℂ S = r+H ∧ Q ≤ S ∧ r ≤ N+finrank ℂ Q ∧
    (∀ i, Radial25 z i ∈ S) ∧ (∀ l, X l ∈ S) ∧
    LinearIndependent ℂ (fun l => Q.mkQ (X l)) ∧
    OutsideMotion Q S T X (fun u => Radial25 z (out u)) (fun i k => z (out i,Sum.inl k)) ∧
    (∀ l, finrank ℂ ((T l).map S.mkQ) ≤ w) ∧
    let U := fullRelations28 Q X (fun i => Radial25 z (out i))
    ∀ s t : Fin ρ ↪ Fin N,
      finrank ℂ (U.map (restrict28 s)) = finrank ℂ (U.map (restrict28 t))

theorem intrinsic_incidence28 (out : Fin N ↪ Fin r) (z : Marks25 r a b → ℂ)
    (h : IntrinsicProfile28 H ρ w out z) :
    FullIncidence (r+H) ρ ((H+ρ)*w : ℕ) (Radial25 z) (fun i k => z (out i,Sum.inl k)) := by
  obtain ⟨hp,S,Q,T,X,hs,hq,hd,hr,hx,hi,hm,hw,hu⟩ := h
  let R := fun i => Radial25 z (out i)
  have hρ := relation_dimension28 (ρ := ρ) S Q X R hs hq hd (fun i => hr (out i)) hx hi le_rfl
  have hn : ρ ≤ N := hρ.trans (by
    simpa only [finrank_pi,Fintype.card_fin] using (fullRelations28 Q X R).finrank_le)
  obtain ⟨C,hc,hspark⟩ := relation_spark28 _ hρ hu
  choose y hy using fun j => relation_equations28 Q X R (C.col j) (hc j)
  let A : Matrix (Fin (H+ρ)) (Fin ρ) ℂ := Matrix.of fun l j => y j l
  have hcost : motionCost S T ≤ (H+ρ)*w := by
    unfold motionCost
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)).trans ?_
    simp
  refine ⟨hp,hn,S,C,hs,hr,hspark,?_⟩
  exact Nat.cast_le.mpr ((moving_incidence_bound Q S T X R
    (fun i k => z (out i,Sum.inl k)) A C hy hm).trans hcost)

theorem no_intrinsic28 {I : Type*} [Finite I] (hs : Strict a b c)
    (H N ρ w : I → ℕ) (out : ∀ i, Fin (N i) ↪ Fin (expected a b c))
    (tests : ∀ i, 0 < ρ i → ρ i ≤ N i →
      ∃ (n q₀ a₀ : ℕ) (scale Kmax : ℝ),
        q₀ ≤ deficit a b c / b ∧ a₀ ≤ a ∧
        0 < scale ∧ 0 ≤ Kmax ∧ 0 < B (n+1) q₀ a₀ ∧
        (∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax) ∧
        PointTest n b q₀ a₀ (H i) (N i) (ρ i) scale Kmax ((H i+ρ i)*w i : ℕ)) :
    ¬ Contact.Generic (fun z : Marks25 (expected a b c) a b → ℂ =>
      ∃ i, IntrinsicProfile28 (H i) (ρ i) (w i) (out i) z) := by
  intro hg
  apply not_marked27 hs H N ρ (fun i => ((H i+ρ i)*w i : ℕ)) out tests
  apply hg.mono
  rintro z ⟨i,hi⟩
  exact ⟨i,intrinsic_incidence28 (out i) z hi⟩

#print axioms intrinsic_incidence28
#print axioms no_intrinsic28
end RectangularH3.FortyEight
