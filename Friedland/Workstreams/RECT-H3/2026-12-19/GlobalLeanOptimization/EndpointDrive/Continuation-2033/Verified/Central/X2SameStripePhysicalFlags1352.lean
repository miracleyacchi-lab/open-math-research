import X2MassStripeTransverse1352
import X2JointSource770245
import Mathlib.Tactic.Ring

namespace RectangularH3.X2
open Module Submodule
variable {k F D R : Type*} [Field k] [Infinite k] [Fintype F] [Fintype D] [Fintype R]
  [DecidableEq F]

omit [Infinite k] [Fintype F] in
theorem mass_stripe_primary_independent1352 {P : Type*} [Fintype P]
    (a : P ↪ F) (b : P → F) (hb : ∀ r,b r∉Set.range a) :
    LinearIndependent k (massStripeW1352 (k:=k) a b) := by
  classical
  have hp (m n : P) : massStripeW1352 (k:=k) a b m (a n) = if m=n then 1 else 0 := by
    have hb' : a n ≠ b m := fun e => hb m ⟨n,e⟩
    simp [massStripeW1352,Pi.single_apply,hb',a.injective.eq_iff,eq_comm]
  have hr (x : P → k) (n : P) :
      ((Fintype.linearCombination k (massStripeW1352 a b)) x) (a n) = x n := by
    simp [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp]
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro x y h
  funext n
  exact (hr x n).symm.trans ((congrFun h (a n)).trans (hr y n))

/-- Same labels, mass-zero graph and two physical slope diagonals. The
outgoing kernel has exactly the required W′ intersection and no spurious
kernel on the ordinary diagonal. The in/out planes are still to be read
from an ambient realization of this same source frame. -/
theorem same_stripe_select_kernel_771352
    (a : D ⊕ R ↪ F) (b : D ⊕ R → F) (hb : ∀ m,b m ∉ Set.range a)
    (hpair : Function.Injective (b ∘ Sum.inl : D → F))
    (slope : F → k) (s₀ star : k) (hs : ∀ r : D, slope (a (.inl r)) ≠ slope (b (.inl r)))
    (h₀ : ∀ n : D⊕R,slope (a n) ≠ s₀) (hA : s₀ ≠ star)
    (m : ℕ)
    (hCap : Fintype.card (D⊕R)+m ≤ Fintype.card F)
    (hSmall : Fintype.card D ≤ m) :
    let w := massStripeW1352 (k:=k) a b
    let W := Submodule.span k (Set.range w)
    let Ws := Submodule.span k (Set.range (fun r : D => w (.inl r)))
    let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 slope s₀))
    let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 slope star))
    let S := Ws.map (coordinateDiagonal (slopeDiagonal0113 slope star))
    ∃ N : Submodule k (F→k), finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
      N ⊓ W₀=⊥ ∧ N ⊓ Wstar=S := by
  classical
  intro w W Ws W₀ Wstar S
  have hD : Disjoint W S := by
    have hm (r : D) : (slope (b (.inl r))-star)⁻¹ ≠ (slope (a (.inl r))-star)⁻¹ := by
      intro e
      have e' := congrArg (fun v : k => v + star) (inv_injective e)
      exact hs r (by simpa only [sub_add_cancel] using e'.symm)
    have h := mass_stripe_transverse1352 a b hb hpair (fun _ => (1:k))
      (slopeDiagonal0113 slope star) (fun _ => one_ne_zero)
      (fun r => by simpa only [one_mul,mul_one,slopeDiagonal0113] using hm r)
    have he : coordinateDiagonal (fun _ : F => (1:k)) = LinearMap.id := by
      ext x l
      simp [coordinateDiagonal]
    rw [he,Submodule.map_id] at h
    exact h
  have hD₀ : Disjoint W₀ S := by
    apply mass_stripe_transverse1352 a b hb hpair _ _
    · intro j
      exact inv_ne_zero (sub_ne_zero.mpr (h₀ j))
    · intro r he
      let x := slope (a (.inl r))
      let y := slope (b (.inl r))
      have hxy : x≠y := hs r
      change (x-s₀)⁻¹*(y-star)⁻¹ = (x-star)⁻¹*(y-s₀)⁻¹ at he
      have ht : (x-s₀)*(y-star)=(x-star)*(y-s₀) :=
        inv_injective (by simpa only [mul_inv] using he)
      have hz : (x-y)*(s₀-star)=0 := by
        calc
          _ = (x-s₀)*(y-star) - (x-star)*(y-s₀) := by ring
          _ = 0 := sub_eq_zero.mpr ht
      exact (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hA)) hz
  have hS : S≤Wstar := Submodule.map_mono (Submodule.span_mono (by
    rintro _ ⟨l,rfl⟩
    exact ⟨Sum.inl l,rfl⟩))
  have hdWEq : finrank k W = Fintype.card (D⊕R) := finrank_span_eq_card
    (mass_stripe_primary_independent1352 (k:=k) a b hb)
  have hdW := hdWEq.le
  have hds : finrank k Ws ≤ Fintype.card D := finrank_range_le_card (R:=k) (fun r : D => w (.inl r))
  have h₀Cap : finrank k W₀ + m ≤ finrank k (F→k) := by
    change finrank k (W.map (coordinateDiagonal (slopeDiagonal0113 slope s₀)))+m ≤ _
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans hdW) m).trans hCap
  have hstarCap : finrank k Wstar + m ≤ finrank k (F→k) := by
    change finrank k (W.map (coordinateDiagonal (slopeDiagonal0113 slope star)))+m ≤ _
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans hdW) m).trans hCap
  have hWCap : finrank k W + m ≤ finrank k (F→k) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Nat.add_le_add_right hdW m).trans hCap
  have hSdim : finrank k S ≤ m := ((Submodule.finrank_map_le _ _).trans hds).trans hSmall
  obtain ⟨N,hN,hSN,hNW,hN₀,hNs⟩ :=
    select_outgoing_kernel_77_0245 W W₀ Wstar S m hS hD.symm hD₀.symm hWCap h₀Cap hstarCap hSdim
  exact ⟨N,hN,hSN,hNW,hN₀,hNs⟩

#print axioms mass_stripe_primary_independent1352
#print axioms same_stripe_select_kernel_771352
end RectangularH3.X2
