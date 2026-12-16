import AxisSplitRows

/-! Convert the actual row cuts back to literal Gale relations and
bound their codimension in the common pivot space, not in the ambient
array with formal copies for any repeated private labels. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale Module
noncomputable section

variable {A B R H S P : Type} [Fintype A] [Fintype B] [Fintype H] [Fintype S] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq H]
variable {z : Vars A B R → ℂ} {M : H → P → ℂ} {p : P → R} {g : H → S → R}

theorem of_stack (hd : ∀ i, Direct (g i) (Xat z) (Yat z))
    (hk : ∀ x : NormalList z p, (∀ i, x ∈ rowK z p (M i) (g i)) → x=0) :
    GaleDirect (tag g p) (wt M) (Xat z) (Yat z) := by
  intro F hF hS q
  let x : NormalList z p := fun j =>
    ⟨fun (b,a) => F (.inr j) b a,(normal_iff z _ _).mpr (hF (.inr j))⟩
  let u (i : H) : NormalList z (g i) := fun t =>
    ⟨fun (b,a) => F (.inl (i,t)) b a,(normal_iff z _ _).mpr (hF (.inl (i,t)))⟩
  have he (i : H) : sumNormals z (g i) (u i)+mix z p (M i) x=0 := by
    funext ⟨b,a⟩
    have h := hS i b a
    rw [wt_sum] at h
    simpa only [sumNormals,mix,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,x,u] using h
  have hx : x=0 := by
    apply hk
    intro i
    refine ⟨-u i,?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he i)).symm
  rcases q with ⟨i,t⟩|j
  · apply hd i (fun t => F (.inl (i,t))) (fun t => hF (.inl (i,t))) _ t
    intro b a
    have hz := he i
    rw [hx,map_zero,add_zero] at hz
    simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.zero_apply,u] using congrFun hz (b,a)
  · funext b a
    exact congrFun (congrArg Subtype.val (congrFun hx j)) (b,a)

theorem comap_cost {U V : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f : U →ₗ[ℂ] V) (W T : Submodule ℂ V) (hw : W ≤ T) (hf : ∀ x, f x ∈ T) :
    finrank ℂ U + finrank ℂ W ≤ finrank ℂ (W.comap f) + finrank ℂ T := by
  let W' := W.comap T.subtype
  let D := W'.mkQ.comp (f.codRestrict T hf)
  have hker : LinearMap.ker D = W.comap f := by
    unfold D
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    rfl
  have h₁ := D.finrank_range_add_finrank_ker
  rw [hker] at h₁
  have h₂ := W'.finrank_quotient_add_finrank
  have h₃ : finrank ℂ W' = finrank ℂ W :=
    (Submodule.comapSubtypeEquivOfLe hw).finrank_eq
  have h₄ := D.range.finrank_le
  omega

theorem row_cost {d s : ℕ} (hW : finrank ℂ (radSpace z)=Fintype.card S*d+s)
    (hn : ∀ r, d ≤ finrank ℂ (normal z r)) (p : P → R) (c : P → ℂ) (g : S → R)
    (h : Direct g (Xat z) (Yat z)) :
    finrank ℂ (NormalList z p) ≤ finrank ℂ (rowK z p c g)+s := by
  have hm (x : NormalList z p) : mix z p c x ∈ radSpace z :=
    (radSpace z).sum_mem (fun i _ =>
      (radSpace z).smul_mem _ (normal_le_rad z (p i) (x i).property))
  have hle := comap_cost (mix z p c) (normalSum z g) _ (normalSum_le_rad z g) hm
  rw [normalSum_dim z g h,hW] at hle
  have hge : ∑ _ : S, d ≤ ∑ t, finrank ℂ (normal z (g t)) :=
    Finset.sum_le_sum (fun t _ => hn _)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hge
  unfold rowK
  omega

#print axioms of_stack
#print axioms row_cost
end
end RectangularH3.AxisGraph.Split
