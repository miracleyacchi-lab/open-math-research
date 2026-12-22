import X2CotypeOwnerAssignment1444
import X2CotypeNativeCoordinates1419

namespace RectangularH3.X2
open Matrix
open scoped BigOperators

variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))

/-- Original native coordinates of the physical cofactor chart. A single
ambient assignment is retained on the left, and each physical owner uses
its own original slots on the right. -/
def x2CotypeNativeChart1444 (star : ∀g,Q g ⊕ T g)
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : (Ω → K) → ∀g, Matrix I₀ (V₁ g) K)
    (Out : (Ω → K) → ∀g, Matrix I₀ (V₂ g) K)
    (Own : (Ω → K) → ∀g, Matrix I₀ (V₃ g) K)
    (t : Raw → K) : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K :=
  let x := t ∘ Sum.inl
  let z (g : G) (i : Slots g) := t (.inr ⟨g,i⟩)
  x2CotypeNativeCoordinates1419
    (fun g i => z g (.slope i)) (fun g i => z g (.speed i))
    (fun g => cotypeOwnerFrame1444 (z g) (star g) (e g) (Next x g) (Out x g) (Own x g))
    (fun g i j => z g (.third i j))
    (fun g i j => z g (.w i j))
    (fun g i j => ∑ k : W g, z g (.w i k) * z g (.wp k j))
    (fun g i j => ∑ k : W g, z g (.w i k) * z g (.wc k j))
    (fun g => z g .anchor)

def x2CotypeRawAssignment1444 (π : ∀g,Equiv.Perm (B g)) (t : Raw → K) : Raw → K
  | .inl j => t (.inl j)
  | .inr ⟨g,i⟩ => cotypeOwnerAssignment1444 (π g) (fun j => t (.inr ⟨g,j⟩)) i

/-- The chart changes only the actual owner coordinates; ambient U banks
are unchanged. Both W′ and WC are read from the very same selected W. -/
theorem x2_cotype_native_chart_orbit1444
    (star : ∀g,Q g ⊕ T g)
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : (Ω → K) → ∀g, Matrix I₀ (V₁ g) K)
    (Out : (Ω → K) → ∀g, Matrix I₀ (V₂ g) K)
    (Own : (Ω → K) → ∀g, Matrix I₀ (V₃ g) K)
    (t : Raw → K)
    (hs : ∀ g b, t (.inr ⟨g,.slope (.inl b)⟩) ≠ t (.inr ⟨g,.slope (.inr (star g))⟩))
    (hd : ∀g,(cotypeOwnerSource1444 (fun j => t (.inr ⟨g,j⟩)) (star g) (e g)).det ≠ 0)
    (π : ∀g,Equiv.Perm (B g)) :
    let t' := x2CotypeRawAssignment1444 π t
    (∀ g b, t' (.inr ⟨g,.slope (.inl b)⟩) ≠ t' (.inr ⟨g,.slope (.inr (star g))⟩)) ∧
    (∀g,(cotypeOwnerSource1444 (fun j => t' (.inr ⟨g,j⟩)) (star g) (e g)).det ≠ 0) ∧
    x2CotypeNativeChart1444 star e Next Out Own t' =
      x2CotypeNativeChart1444 star e Next Out Own t ∘ (nativeCoordPerm0203 π).symm := by
  intro t'
  have act (g : G) := x2_cotype_owner_assignment_action1444
    (fun j => t (.inr ⟨g,j⟩)) (star g) (e g)
    (Next (t ∘ Sum.inl) g) (Out (t ∘ Sum.inl) g) (Own (t ∘ Sum.inl) g)
    (hs g) (π g) (hd g)
  refine ⟨fun g b => hs g ((π g).symm b),fun g => (act g).1,?_⟩
  funext i
  cases i with
  | y g j k => exact congrFun (congrFun (act g).2 k) j
  | slope g j => rfl
  | speed g j => rfl
  | z g j k => rfl
  | w g j k => rfl
  | wp g j k => rfl
  | wc g j k => rfl
  | anchor g => rfl

#print axioms x2_cotype_native_chart_orbit1444
end RectangularH3.X2
