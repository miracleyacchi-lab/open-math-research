import PairZeroSlopes33
import PairMarker30
import OppRadial28
import Mathlib.Logic.Equiv.Fintype

/-! No limit or root displacement is required in the regular radial
chart: the prescribed twins can all start at slope zero. The only
distinctness needed for the chain is internal to that chain. -/
namespace RectangularH3.Four.PairedChart
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open MvPolynomial
open scoped Classical

variable {p s M : ℕ} {P : Type*} [Fintype P]
variable (e : Middle p s ≃ P) (d : Labels p s ≃ Fin M)
def initial (i : Fin M) : ℂ := (i.val : ℂ) - ((d (.inl 0)).val : ℂ)

def flat (i : Fin M) : ℂ :=
  (d.symm i).elim (fun j => initial d (d (.inl j))) (fun a => a.1.val)

theorem initial_injective : Function.Injective (initial d) := by
  intro i j h
  unfold initial at h
  exact Fin.ext (Nat.cast_injective (sub_left_inj.mp h))

theorem locked_flat : Locked (flat d) (piv e) (middle0 e d (flat d)) := by
  intro f g hf hv
  have hz (j : Fin s) : f (e (.inr j))=0 ∧ g (e (.inr j))=0 := by
    have h₀ := hv (d (.inr (0,j)))
    have h₁ := hv (d (.inr (1,j)))
    simp [middle0,flat,eval_axis] at h₀ h₁
    exact ⟨h₀,by simpa [h₀] using h₁⟩
  apply model_locked e d (initial d) (initial_injective d) f g hf
  intro i
  obtain ⟨j|⟨a,j⟩,rfl⟩ := d.surjective i
  · simpa only [middle0,flat,Equiv.symm_apply_apply,Sum.elim_inl] using hv (d (.inl j))
  · simp [middle0,eval_axis,(hz j).1,(hz j).2]

theorem locked_flat_open :
    Contact.Generic (fun q : Vars P p → ℂ =>
      Locked (flat d) (piv e) (liftY (flat d) (piv e) (middle0 e d (flat d)) q)) := by
  have he : liftY (flat d) (piv e) (middle0 e d (flat d)) (encode (base e))=middle0 e d (flat d) :=
    funext (lift_model e d (flat d))
  refine (Contact.generic_injective (radial (flat d) (piv e) (middle0 e d (flat d))) ⟨encode (base e),
    (radial_iff (flat d) _ _ _).mp (by rw [he]; exact locked_flat e d)⟩).mono ?_
  exact fun x hx => (radial_iff (flat d) _ _ x).mpr hx

variable {k l m D δ : ℕ} (H : PairData k l m D δ) (τ : Fin δ → Fin (m-δ))
include H in
theorem arrange (hτ : Function.Injective τ) :
    ∃ u : Labels (k+1-δ) (D-1) ≃ Fin (m-δ), ∀ j,flat u (τ j)=0 := by
  have hd := H.hd'
  have hm := H.hm
  have hs := sizes hd (by have hh := H.hd;omega) H.hk
  let a : Labels (k+1-δ) (D-1) ≃ Fin (m-δ) := Fintype.equivOfCardEq (by
    simp only [Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega)
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair (a ∘ zeroSeat k hd) τ
    (a.injective.comp (seats_distinct hd)) hτ
  let u := a.trans ρ
  have ht (j) : u (zeroSeat k hd j)=τ j := hρ j
  refine ⟨u,fun j => ?_⟩
  rw [←ht,flat,Equiv.symm_apply_apply]
  unfold zeroSeat
  split <;> simp [initial]

theorem radial_regular (hτ : Function.Injective τ)
    (A : Projection H.Seat (k+1-δ) → Prop)
    (ha : Contact.Generic (fun q : Vars H.Seat (k+1-δ) → ℂ => A (project q))) :
    ∃ (t : Fin (m-δ) → ℂ) (Q : Projection H.Seat (k+1-δ))
       (Y : Fin (m-δ) → H.Seat → ℂ),
      (∀ j,t (τ j)=0) ∧ A Q ∧ Presents t Q Y ∧ ∃ π : Fin (k+1-δ) → H.Seat, Locked t π Y := by
  have hs := sizes H.hd' (by have hh := H.hd;have hd' := H.hd';omega) H.hk
  have hb := H.seat_card
  let u : Middle (k+1-δ) (D-1) ≃ H.Seat := Fintype.equivOfCardEq (by
    simp only [Middle,Fintype.card_sum,Fintype.card_fin]
    omega)
  obtain ⟨d,hd⟩ := arrange H τ hτ
  obtain ⟨q,hq,hl,hp⟩ := (ha.and ((locked_flat_open u d).and (pivot_open u))).nonempty
  exact ⟨flat d,project q,_,hd,hq,realize (flat d) _ q _ hl hp,_,hl⟩

#print axioms initial_injective
#print axioms locked_flat
#print axioms locked_flat_open
#print axioms arrange
#print axioms radial_regular
end
end RectangularH3.Four.PairedChart
