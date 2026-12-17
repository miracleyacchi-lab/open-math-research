import ActualOutsideSpark134
import JacobianJet28

/-! Exact moving correction for a selected true polynomial tangent word.
We differentiate the actual relation matrix on its maximal-rank open.
Its evaluated range lies inside the common contact preimage, so the
argument does not assume an independent differentiable contact space. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N ρ : ℕ}

def outsideVariable134 (out : Fin N ↪ Fin r) (l : Fin N) (j : Fin b) :
    Marks r a b c := .inl (out l,.inr j)

def derivativeLift134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (d : Marks r a b c) (t : Fin r) : PairSpace a b :=
  lift (xAt z t) (fun i => eval z (pderiv d (w (t,.inl i))))
    (yAt z t) (fun j => eval z (pderiv d (w (t,.inr (.inl j)))))

theorem derivativeLift_mem_tangent134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (d : Marks r a b c) (t : Fin r) :
    derivativeLift134 w z d t ∈ LinearMap.range (pairLift (xAt z t) (yAt z t)) :=
  ⟨(fun i => eval z (pderiv d (w (t,.inl i))),
     fun j => eval z (pderiv d (w (t,.inr (.inl j))))),rfl⟩

theorem pderiv_radial_y134 (out : Fin N ↪ Fin r) (z : Marks r a b c → ℂ)
    (o : Fin N) (j : Fin b) (t : Fin r) (v : Fin b) (i : Fin a) :
    eval z (pderiv (outsideVariable134 out o j) (polyRadial134 t v i)) =
      if t = out o ∧ v = j then xAt z t i else 0 := by
  classical
  by_cases ht : t = out o <;> by_cases hv : v = j <;>
    simp_all [polyRadial134,outsideVariable134,pderiv_X]

theorem pderiv_lift_y134 (w : Word133 r a b c) (out : Fin N ↪ Fin r)
    (z : Marks r a b c → ℂ) (o : Fin N) (j : Fin b) (t : Fin r) (ht : t ≠ out o)
    (v : Fin b) (i : Fin a) :
    eval z (pderiv (outsideVariable134 out o j) (polyLift134 w t v i)) =
      derivativeLift134 w z (outsideVariable134 out o j) t v i := by
  classical
  simp [polyLift134,outsideVariable134,pderiv_X,ht,eq_comm,
    derivativeLift134,lift,xAt]; ring

theorem actualRelation_range_inside134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (f : OutUnknown134 k N → ℂ) :
    (fun j i => ((actualRelationMatrix134 w s out).map (eval z)).mulVec f (j,i)) ∈
      actualContactPreimage133 z T := by
  let S := actualContactPreimage133 z T
  have hR (l : Fin r) : radial (xAt z l) (yAt z l) ∈ S :=
    all_radials_le_contact_preimage133 z T (subset_span (Set.mem_range_self l))
  have he : (fun j i => ((actualRelationMatrix134 w s out).map (eval z)).mulVec f (j,i)) =
    (∑ l, f (.inr l) • outsideRadial133 z out l) -
      ((∑ l : Fin k, f (.inl (.inl l)) • radial (xAt z (s l)) (yAt z (s l))) +
        (∑ l, f (.inl (.inr l)) • selectedLift133 w z s l)) := by
    funext j i
    exact relationMatrix_apply134 w z s out f j i
  rw [he]
  apply S.sub_mem
  · exact S.sum_mem (fun l _ => S.smul_mem _ (hR (out l)))
  · apply S.add_mem
    · exact S.sum_mem (fun l _ => S.smul_mem _ (hR (s l)))
    · exact S.sum_mem (fun l _ => S.smul_mem _ (word_in_contact_preimage133 w z T hz ht (s l)))

theorem pderiv_relation_readout134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (f : OutUnknown134 k N → ℂ)
    (o : Fin N) (j : Fin b) (hsep : ∀ l, s l ≠ out o) :
    (fun v i => (((actualRelationMatrix134 w s out).map (pderiv (outsideVariable134 out o j))).map
      (eval z)).mulVec f (v,i)) =
      f (.inr o) • Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o)) -
        ∑ l, f (.inl (.inr l)) • derivativeLift134 w z (outsideVariable134 out o j) (s l) := by
  classical
  funext v i
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Matrix.map_apply,actualRelationMatrix134,
    map_neg,pderiv_radial_y134,pderiv_lift_y134 w out z o j _ (hsep _),hsep,
    false_and,if_false,neg_zero,zero_mul,Finset.sum_const_zero,zero_add,neg_mul,
    Finset.sum_neg_distrib,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  have hR : (∑ l : Fin N, (if out l = out o ∧ v = j then xAt z (out l) i else 0) *
      f (.inr l)) = f (.inr o) * (Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o)) v) i := by
    rw [Finset.sum_eq_single o]
    · by_cases hv : v=j
      · subst v; simp [mul_comm]
      · simp [hv]
    · intro l _ hl
      have hn : out l ≠ out o := fun he => hl (out.injective he)
      simp [hn]
    · simp
  rw [hR]
  -- The two signed selected and outside sums use opposite ordering.
  rw [sub_eq_add_neg,add_comm]
  congr 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

theorem actual_outside_jet134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (hm : ∀ x, Gale.rankC ((actualRelationMatrix134 w s out).map (eval x)) ≤
      Gale.rankC ((actualRelationMatrix134 w s out).map (eval z)))
    (C : Matrix (Fin N) (Fin ρ) ℂ) (A : Matrix (Fin k) (Fin ρ) ℂ)
    (hEq : ∀ e, (∑ i, C i e • outsideRadial133 z out i) -
      (∑ l, A l e • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s)
    (o : Fin N) (j : Fin b) :
    ∃ D : Fin k → PairSpace a b,
      (∀ l, D l ∈ LinearMap.range (pairLift (xAt z (s l)) (yAt z (s l)))) ∧
      ∀ e, C o e • (actualContactPreimage133 z T).mkQ (Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o))) =
        ∑ l, A l e • (actualContactPreimage133 z T).mkQ (D l) := by
  classical
  let d : Marks r a b c := outsideVariable134 out o j
  let D (l : Fin k) := derivativeLift134 w z d (s l)
  refine ⟨D,fun l => derivativeLift_mem_tangent134 w z d (s l),?_⟩
  intro e
  obtain ⟨q,hq⟩ := (mem_span_range_iff_exists_fun ℂ).mp (hEq e)
  have hRel : (∑ i, C i e • outsideRadial133 z out i) =
      (∑ l, q l • radial (xAt z (s l)) (yAt z (s l))) +
        ∑ l, A l e • selectedLift133 w z s l :=
    sub_eq_iff_eq_add.mp hq.symm
  let f : OutUnknown134 k N → ℂ :=
    Sum.elim (Sum.elim q (fun l => A l e)) (fun l => C l e)
  have hf : ((actualRelationMatrix134 w s out).map (eval z)).mulVec f = 0 := by
    funext p
    obtain ⟨v,i⟩ := p
    rw [relationMatrix_apply134]
    change ((∑ i, C i e • outsideRadial133 z out i) -
      ((∑ l, q l • radial (xAt z (s l)) (yAt z (s l))) +
        ∑ l, A l e • selectedLift133 w z s l)) v i = 0
    rw [hRel,sub_self]
    rfl
  obtain ⟨u,hu⟩ := jet_range28 (actualRelationMatrix134 w s out) z hm d f hf
  have hSub : (fun v i => (((actualRelationMatrix134 w s out).map (pderiv d)).map
       (eval z)).mulVec f (v,i)) ∈ actualContactPreimage133 z T := by
    have hF := actualRelation_range_inside134 w z T s out hz ht u
    have hfun := congrArg (fun g : (Fin b × Fin a) → ℂ => fun v i => g (v,i)) hu
    exact hfun ▸ hF
  have hNe (l : Fin k) : s l ≠ out o := by
    intro he
    have ho : out o ∈ Set.range out := Set.mem_range_self o
    rw [hcover] at ho
    exact ho ⟨l,he⟩
  rw [pderiv_relation_readout134 w z s out f o j hNe] at hSub
  have hs := (Quotient.mk_eq_zero _).mpr hSub
  change (actualContactPreimage133 z T).mkQ (C o e • Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o)) -
      ∑ l, A l e • D l) = 0 at hs
  simpa only [map_sub,map_smul,map_sum,sub_eq_zero] using hs

#print axioms actual_outside_jet134
end
end RectangularH3.FortyEight.Mixed
