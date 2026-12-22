import X2CotypeNativeOrigin1444
import X2CotypeOwnerSourcePoly1858
import X2CotypePrincipalPhysicalTest1521

namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact

variable {K G I₀ J₀ I J Ω : Type*} [Field K] [Fintype G] [Fintype I₀] [Fintype J₀]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))
local notation "R" => MvPolynomial Raw K

theorem x2_cotype_native_pivot_source_open1949
    (star : ∀g,Q g ⊕ T g)
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : ∀g, Matrix I₀ (V₁ g) (MvPolynomial Ω K))
    (Out : ∀g, Matrix I₀ (V₂ g) (MvPolynomial Ω K))
    (Own : ∀g, Matrix I₀ (V₃ g) (MvPolynomial Ω K))
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) (q₀ : Raw → K) :
    let NB := fun (x : Ω → K) u => (Next u).map (eval x)
    let OB := fun (x : Ω → K) u => (Out u).map (eval x)
    let MB := fun (x : Ω → K) u => (Own u).map (eval x)
    let Rseed := fun t => decodeNative0203 (x2CotypeNativeChart1444 star e NB OB MB t)
    let Sgood := fun (t : Raw → K) => ∀u,
      (cotypeOwnerSource1444 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0
    NativePivotGuard0203 (Rseed q₀) g p SY SZ →
    Sgood q₀ →
    Generic (fun t => NativePivotGuard0203 (Rseed t) g p SY SZ ∧ Sgood t) := by
  intro NB OB MB Rseed Sgood hPivot hS
  let origin := x2CotypeNativeOrigin1444 (J₀:=J₀) (WC:=WC) star e Next Out Own
  let sm (u : G) : Matrix (F u) (F u) R :=
    cotypeOwnerSourcePoly1858 (fun j : Slots u => X (.inr ⟨u,j⟩)) (star u) (e u)
  have ho (t : Raw → K) : (fun l => eval t (origin l)) =
      x2CotypeNativeChart1444 star e NB OB MB t :=
    x2_cotype_native_origin_read1444 star e Next Out Own t
  have hsm (t : Raw → K) (u : G) :
      (sm u).map (eval t) = cotypeOwnerSource1444 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u) := by
    change (cotypeOwnerSourcePoly1858 (fun j : Slots u => X (.inr ⟨u,j⟩)) (star u) (e u)).map (eval t) = _
    rw [x2_cotype_owner_source_poly_read1858]
    congr 1
    funext j
    exact eval_X _
  have gp : Generic (fun t => NativePivotGuard0203 (Rseed t) g p SY SZ ∧ Sgood t) := by
    apply (cotype_principal_physical_nonzero1521 origin sm g p SY SZ q₀ (by rw [ho]; exact hPivot) (by intro u; rw [hsm]; exact hS u)).mono
    rintro t ⟨ht₁,ht₂⟩
    refine ⟨?_,?_⟩
    · rw [ho] at ht₁
      exact ht₁
    · intro u
      rw [← hsm t u]
      exact ht₂ u
  exact gp

#print axioms x2_cotype_native_pivot_source_open1949
end RectangularH3.X2
