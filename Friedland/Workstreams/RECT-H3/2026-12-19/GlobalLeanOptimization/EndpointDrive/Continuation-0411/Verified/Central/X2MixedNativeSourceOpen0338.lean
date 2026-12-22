import X2MixedOwnerSourcePoly0338
import X2CotypeRawOpen1352
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact
variable {K G J₀ Ω : Type*} [Field K] [Fintype G]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)]
local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))
local notation "R" => MvPolynomial Raw K

/-- Distinct source witnesses prove nonzero source factors, all in the
single mixed raw ring. They need not be the same completed physical point. -/
theorem x2_mixed_native_source_open0338
    (star : ∀g,Option (Q g ⊕ T g))
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (hSeed : ∀ u, ∃ v : Slots u→K,(x2MixedOwnerSource0338 v (star u) (e u)).det≠0) :
    Generic (fun t : Raw→K => ∀u,
      (x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0) := by
  classical
  apply generic_forall
  intro u
  let sm : Matrix (F u) (F u) R :=
    x2MixedOwnerSourcePoly0338 (fun j=>X (.inr ⟨u,j⟩)) (star u) (e u)
  have hsm (t : Raw→K) : sm.map (eval t) =
      x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u) := by
    unfold sm
    rw [x2_mixed_owner_source_poly_read0338]
    congr 1
    funext j
    exact eval_X _
  obtain ⟨v,hv⟩ := hSeed u
  let t₀ : Raw→K := Sum.elim 0 (fun q=>if h:q.1=u then v (h ▸ q.2) else 0)
  have ht : (fun j : Slots u=>t₀ (.inr ⟨u,j⟩))=v := by funext j; simp [t₀]
  have hDet : eval t₀ sm.det≠0 := by
    rw [(eval t₀).map_det]
    change (sm.map (eval t₀)).det≠0
    rw [hsm,ht]
    exact hv
  refine ⟨sm.det,fun h=>hDet (by rw [h,map_zero]),fun t h=>?_⟩
  rw [(eval t).map_det] at h
  change (sm.map (eval t)).det≠0 at h
  rwa [hsm] at h
#print axioms x2_mixed_native_source_open0338
end RectangularH3.X2
