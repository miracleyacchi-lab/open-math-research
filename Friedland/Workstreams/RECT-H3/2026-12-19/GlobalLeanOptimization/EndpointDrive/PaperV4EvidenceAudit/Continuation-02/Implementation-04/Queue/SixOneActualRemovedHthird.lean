import SixOneActualThirdCoords
import SixOneActualOwnThirdGenerator
import SixOneActualFullThirdGenerator
import SixOneLiteralIntegratedM
import SixOneEpsLift145
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section
variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {L K : A → Type*} [∀ g,Fintype (L g)] [∀ g,Fintype (K g)] [∀ g,DecidableEq (K g)]
  [Fintype D] {J : D → Type*} [∀ d,Fintype (J d)]

omit [Fintype A] [∀ g,Fintype (K g)] in
private theorem actualStripe_coords (g : Sigma K) (z : C → ℂ) (r : Sigma K × C) :
    (SixOneThirdRemoved.stripe g z) r =
      if h : r.1.1 = g.1 then (Pi.single g.2 (1:ℂ) : K g.1 → ℂ) (cast (congrArg K h) r.1.2) * z r.2 else 0 := by
  rcases g with ⟨a,k⟩
  rcases r with ⟨⟨b,l⟩,c⟩
  by_cases h : b=a
  · subst b
    have he : (Sigma.mk a l : Sigma K) = ⟨a,k⟩ ↔ l=k := by simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    simp only [SixOneThirdRemoved.stripe,LinearMap.coe_mk,AddHom.coe_mk,he,dif_pos,cast_eq,Pi.single_apply]
    by_cases h : l=k <;> simp [h]
  · have he : (Sigma.mk b l : Sigma K) ≠ ⟨a,k⟩ := fun hh => h (congrArg Sigma.fst hh)
    change (if (Sigma.mk b l : Sigma K) = ⟨a,k⟩ then z c else 0) = _
    simp [h,he]

def actualRemovedLabels (owner : D → Sigma L) (g₁ g₂ : D → A) (g : A) : Set (Sigma L) :=
  {j | j.1 = g ∨ ∃ d, owner d = j ∧ (g₁ d = g ∨ g₂ d = g)}

theorem actualSixOne_removed_hthird
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (g₁ g₂ : D → A) (hne : ∀ d, g₁ d ≠ g₂ d)
    (hQ : ∀ g, Function.Surjective (Q g)) (hs : ∀ d j, s d j ≠ 0)
    (hV : ∀ d j g, V₀ (nb d j) g - V₀ (owner d) g =
      if g=g₁ d ∨ g=g₂ d then s d j else 0)
    (hPivot : ∀ d (u : K (g₁ d) → ℂ) (v : K (g₂ d) → ℂ), ∃ (w : J d → ℂ) (α β : ℂ),
      (∀ k, α * Q (g₁ d) (y (owner d)) k + ∑ j, Q (g₁ d) (y (nb d j)) k * w j = u k) ∧
      (∀ k, β * Q (g₂ d) (y (owner d)) k + ∑ j, Q (g₂ d) (y (nb d j)) k * w j = v k))
    (t : ownerIndex A C K → ℂ)
    (ht : actualThirdQ (actualRemovedLabels owner g₁ g₂) z t = 0) :
    ∃ x, (epsActual (actualSixOneO Q y z) (actualSixOneProjectedBC Q V₀ owner nb s y z)
      (actualSixOneProjectedBC Q V₁ owner nb s y z) 0).mulVec x = t := by
  classical
  let M := epsActual (actualSixOneO Q y z) (actualSixOneProjectedBC Q V₀ owner nb s y z)
      (actualSixOneProjectedBC Q V₁ owner nb s y z) 0
  apply actualThird_hthird (actualRemovedLabels owner g₁ g₂) z M.mulVecLin _ t ht
  rintro ⟨g,k⟩ j (hj | ⟨d,rfl,hd | hd⟩)
  · change j.1=g at hj
    subst g
    obtain ⟨x,hx⟩ := actualOwnThirdGenerator Q y z (actualSixOneProjectedBC Q V₀ owner nb s y z)
      (actualSixOneProjectedBC Q V₁ owner nb s y z) j (hQ j.1) (Pi.single k 1)
    refine ⟨x,?_⟩
    change ownerThirdCoords (M.mulVec x) = _
    rw [hx]
    funext r
    exact (actualStripe_coords ⟨j.1,k⟩ (z j) r).symm
  · change g₁ d=g at hd
    subst g
    obtain ⟨x,hx⟩ := actualFullThirdGenerator Q V₀ V₁ owner nb s y z d (g₁ d) (g₂ d)
      (hs d) (hV d) (hPivot d) (Pi.single k 1) 0
    refine ⟨x,?_⟩
    change ownerThirdCoords (M.mulVec x) = _
    rw [hx]
    funext r
    rw [actualStripe_coords]
    change (if h : r.1.1 = g₁ d then
      (Pi.single k (1:ℂ) : K (g₁ d) → ℂ) (cast (congrArg K h) r.1.2) else
      if h : r.1.1 = g₂ d then (0 : K (g₂ d) → ℂ) (cast (congrArg K h) r.1.2) else 0) *
      z (owner d) r.2 = _
    by_cases h : r.1.1 = g₁ d <;> simp [h]
  · change g₂ d=g at hd
    subst g
    obtain ⟨x,hx⟩ := actualFullThirdGenerator Q V₀ V₁ owner nb s y z d (g₁ d) (g₂ d)
      (hs d) (hV d) (hPivot d) 0 (Pi.single k 1)
    refine ⟨x,?_⟩
    change ownerThirdCoords (M.mulVec x) = _
    rw [hx]
    funext r
    rw [actualStripe_coords]
    change (if h : r.1.1 = g₁ d then (0 : K (g₁ d) → ℂ) (cast (congrArg K h) r.1.2)
      else if h : r.1.1 = g₂ d then (Pi.single k (1:ℂ) : K (g₂ d) → ℂ) (cast (congrArg K h) r.1.2) else 0) *
      z (owner d) r.2 = _
    by_cases h : r.1.1 = g₂ d
    · simp [h, Ne.symm (hne d)]
    · simp [h]
end
end RectangularH3.FirstAxes.SixOne
