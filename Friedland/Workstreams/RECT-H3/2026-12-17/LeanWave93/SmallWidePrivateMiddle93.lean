import SmallWideCommonLocal91

namespace RectangularH3.SmallWide
open Matrix
open scoped Matrix BigOperators
variable {K S V H : Type*} [Field K] [Fintype S]

/-- Tensor rows of disjoint private middle pools. Third slots may be reused by
different pools, but the original labels of each individual pool have distinct
third slots. No abstract directions are added to the row indexing. -/
noncomputable def privateMiddleRows93 (A D : S → Type*)
    (mid : (Σ s, D s) ↪ V) (third : ∀ s, A s ↪ H)
    (B : ∀ s, A s → Matrix (D s) (D s) K) :
    (Σ s, A s × D s) → (V × H → K) := by
  classical
  exact fun p vh => if third p.1 p.2.1 = vh.2 then
    Function.extend (fun d => mid ⟨p.1,d⟩) (B p.1 p.2.1 p.2.2) (fun _ => 0) vh.1
    else 0

theorem private_middle_independent93 (A D : S → Type*)
    [∀ s, Fintype (A s)] [∀ s, Fintype (D s)]
    (mid : (Σ s, D s) ↪ V) (third : ∀ s, A s ↪ H)
    (B : ∀ s, A s → Matrix (D s) (D s) K)
    (hB : ∀ s a, LinearIndependent K (B s a).row) :
    LinearIndependent K (privateMiddleRows93 A D mid third B) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h p
  have hc : (∑ d : D p.1, f ⟨p.1,p.2.1,d⟩ • (B p.1 p.2.1).row d) = 0 := by
    funext k
    have he := congrFun h (mid ⟨p.1,k⟩,third p.1 p.2.1)
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, privateMiddleRows93] at he ⊢
    rw [Finset.sum_eq_single p.1] at he
    · rw [Finset.sum_eq_single p.2.1] at he
      · have hinj : Function.Injective (fun d : D p.1 => mid ⟨p.1,d⟩) :=
          fun i j hij => eq_of_heq (Sigma.mk.inj_iff.mp (mid.injective hij)).2
        simp only [hinj.extend_apply] at he
        exact he
      · intro j _ hj
        have hne : third p.1 j ≠ third p.1 p.2.1 := fun hij => hj ((third p.1).injective hij)
        simp [hne]
      · simp
    · intro s _ hs
      have hn : ¬ ∃ d : D s, mid ⟨s,d⟩ = mid ⟨p.1,k⟩ := by
        rintro ⟨d,hd⟩
        exact hs (congrArg Sigma.fst (mid.injective hd))
      simp [Function.extend_apply' _ _ _ hn]
    · simp
  exact Fintype.linearIndependent_iff.mp (hB p.1 p.2.1) _ hc p.2.2

variable [Infinite K]

/-- The private columns reserved by the short-group branch can coexist even
when the groups reuse the same third-coordinate slots. The middle matrices are
literal linear-velocity evaluations on each original source group. -/
theorem actual_private_short_pool93
    (J D A : S → Type*) [∀ s, Fintype (J s)] [∀ s, Fintype (D s)]
    [∀ s, Fintype (A s)] [∀ s, DecidableEq (J s)] [∀ s, DecidableEq (D s)]
    (t : ∀ s, J s → K) (ht : ∀ s, Function.Injective (t s))
    (w : ∀ s, D s → J s → K) (hw : ∀ s, LinearIndependent K (w s))
    (hz : ∀ s k, ∑ j, w s k j = 0) (lab : ∀ s, A s ↪ J s)
    (mid : (Σ s, Option (D s)) ↪ V) (third : ∀ s, A s ↪ H) :
    ∃ Y : ∀ s, Matrix (J s) (Option (D s)) K,
      LinearIndependent K (privateMiddleRows93 A (fun s => Option (D s)) mid third
        (fun s a => Matrix.of (linearVelocityRows91 (t s) (w s) (lab s a)) * Y s)) := by
  classical
  choose Y hY using fun s => common_linear_velocity91 (t s) (ht s) (w s) (hw s) (hz s)
  refine ⟨Y, private_middle_independent93 A (fun s => Option (D s)) mid third _ (fun s a => ?_)⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hY s (lab s a))))

#print axioms private_middle_independent93
#print axioms actual_private_short_pool93
end RectangularH3.SmallWide
