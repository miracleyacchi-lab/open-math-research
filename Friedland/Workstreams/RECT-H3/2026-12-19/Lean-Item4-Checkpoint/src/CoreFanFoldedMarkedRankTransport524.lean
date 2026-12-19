import CoreFanFoldedProjectedColumns522
import CoreFanFiniteContactRankTransport521
import CoreFanMotionJointRank306
import CoreFanContactRelabel457

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

theorem folded_projected_rank_relabel524 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (π : Equiv.Perm (Fin r))
    (x : Arm293 a b c r ⊕ J → ℂ) (hx : eval x (fanRawPolyDen307 e)≠0)
    (U V : Finset (Fin r)) (hπ : ∀ l, l∈U ↔ π l∈V) (i : Fin r) :
    ((foldedProjectedColumn522 Sum.inl (fanRawWord307 e) i U).map
      (eval (x ∘ fanRawWordPerm308 π))).rank =
    ((foldedProjectedColumn522 Sum.inl (fanRawWord307 e) (π i) V).map (eval x)).rank := by
  classical
  let q : U ≃ V :=
    { toFun := fun z => ⟨π z.val,(hπ z.val).mp z.property⟩
      invFun := fun z => ⟨π.symm z.val,(hπ _).mpr (by simp [z.property])⟩
      left_inv := fun z => Subtype.ext (π.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (π.apply_symm_apply z.val) }
  let A₀ := (foldedProjectedColumn522 Sum.inl (fanRawWord307 e) i U).map
    (eval (x ∘ fanRawWordPerm308 π))
  let A₁ := (foldedProjectedColumn522 Sum.inl (fanRawWord307 e) (π i) V).map (eval x)
  have hm : literalMarkOf294 ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl) =
      contactMarkRelabel457 (literalMarkOf294 (x ∘ Sum.inl)) π := rfl
  have hT : (fun p => eval (x ∘ fanRawWordPerm308 π) (fanRawWord307 e p)) =
      fun p => eval x (fanRawWord307 e p) := fan_raw_word_relabel308 e π x hx
  have hA : A₀=A₁.submatrix (Equiv.refl _) q := by
    ext l k
    change A₀.col k l=A₁.col (q k) l
    unfold A₀ A₁
    rw [folded_projected_col_eval522,folded_projected_col_eval522,hT,hm]
    have hPair : fixedPairMatrix364 (contactMarkRelabel457 (literalMarkOf294 (x ∘ Sum.inl)) π) i =
      fixedPairMatrix364 (literalMarkOf294 (x ∘ Sum.inl)) (π i) := by
      exact congrArg Matrix.transpose (contact_pair_relabel457 (literalMarkOf294 (x ∘ Sum.inl)) π i)
    dsimp only
    rw [hPair]
    rfl
  change A₀.rank=A₁.rank
  rw [hA]
  exact Matrix.rank_submatrix A₁ (Equiv.refl _) q

/-- Selections of w projected original marks are simultaneous on one
chart, once the local geometric construction supplies some selection
on a generic open. Polynomial maximal ranks decide every candidate. -/
theorem folded_marked_ranks_all524 {a b c r w : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0)
    (hSome : Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∃ (U : Finset (Fin r)) (i : Fin r), U.card=w ∧ i∉U ∧
        ((foldedProjectedColumn522 Sum.inl (fanRawWord307 e) i U).map (eval x)).rank=w)) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∀ (U : Finset (Fin r)) (i : Fin r), U.card=w → i∉U →
        ((foldedProjectedColumn522 Sum.inl (fanRawWord307 e) i U).map (eval x)).rank=w) := by
  classical
  let A := Arm293 a b c r ⊕ J
  let C := {k : Finset (Fin r) × Fin r // k.1.card=w ∧ k.2∉k.1}
  let Q (k : C) := foldedProjectedColumn522 Sum.inl (fanRawWord307 e) k.val.2 k.val.1
  let P (k : C) (x : A → ℂ) := ((Q k).map (eval x)).rank=w
  have hOpen : Generic (fun x : A → ℂ => eval x (fanRawPolyDen307 e)≠0) :=
    ⟨_,hD,fun _ h => h⟩
  have hHit : Generic (fun x => ∃ k, P k x) := hSome.mono fun x hx => by
    obtain ⟨U,i,hw,hi,hr⟩ := hx
    exact ⟨⟨(U,i),hw,hi⟩,hr⟩
  have hStat (k : C) : Generic (P k) ∨ Generic (fun x => ¬P k x) := by
    obtain ⟨n,_,hn⟩ := fan_global_rank_open306 (Q k)
    by_cases h : n=w
    · exact Or.inl (hn.mono (fun x hx => hx.trans h))
    · exact Or.inr (hn.mono (fun x hx hy => h (hx.symm.trans hy)))
  have hMove (p q : C) : ∃ π : Equiv.Perm A, ∀ x,
      eval x (fanRawPolyDen307 e)≠0 → P p (x ∘ π) → P q x := by
    obtain ⟨π,hi,hπ⟩ := marked_subset_outside_relabel521 p.val.1 q.val.1
      (p.property.1.trans q.property.1.symm) p.val.2 q.val.2 p.property.2 q.property.2
    refine ⟨fanRawWordPerm308 π,fun x hx hp => ?_⟩
    have hR := folded_projected_rank_relabel524 e π x hx p.val.1 q.val.1 hπ p.val.2
    rw [hi] at hR
    exact hR.symm.trans hp
  exact (generic_finite_contact_rank_transport521 _ P hOpen hHit hStat hMove).mono
    (fun x hx U i hu hi => hx ⟨(U,i),hu,hi⟩)

#print axioms folded_projected_rank_relabel524
#print axioms folded_marked_ranks_all524
end
end RectangularH3.FortyEight.SmallWide
