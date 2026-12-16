import PairFibers32
import PairMarker30
import OddReduction29

/-! Exact all-four-row splice including arithmetic and actual simultaneous data. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape.Opposite.Asym
variable {b c m δ : ℕ}

def Simultaneous (b c m δ : ℕ) : Prop :=
  ∃ (τ : Fin δ → Fin (m-δ)) (t : Fin (m-δ) → ℂ) (T : Fin (m+1) → ℂ)
    (p r w : ℕ) (Y : Fin (m-δ) ⊕ Fin δ → Fin b → ℂ) (W : Fin (m+1) → Fin b → ℂ)
    (Z : Fin (m-δ) ⊕ Fin δ → Fin c → ℂ) (R : Fin (m+1) → Fin c → ℂ),
    Function.Injective τ ∧ Function.Injective t ∧ Function.Injective T ∧
    Erased (fun j => Y (.inl j)) ∧ DetectH τ t T Y Z W R p r ∧ DetectG τ t T Y Z W R w

theorem simultaneous_grid (h : Simultaneous b c m δ) (hd : δ≤m) :
    GridSpan 4 b c (2*m+1) := by
  obtain ⟨τ,t,T,p,r,w,Y,W,Z,R,hiτ,hit,hiT,her,hh,hg⟩ := h
  exact doubled τ t T p r w Y Z W R hit hiτ hiT her hg hh
    (Fintype.card_fin b) (by simp [Nat.sub_add_cancel hd]) (Fintype.card_fin _)

theorem all_axes_four (make : ∀ b c k l m D δ : ℕ, Strict 4 b c →
    b=k+D+1 → m=b+D → c=m+1+l → expected 4 b c=2*m+1 → PairData k l m D δ →
    (k+1)*(l+1)+δ≤(D+3)*(m+1) → Simultaneous b c m δ) :
    ∀ b c, Strict 4 b c → GridSpan 4 b c (expected 4 b c) := by
  apply four_iff_paired.mpr
  rintro b c hs ⟨D,k,l,δ,hb,hc,he,hd,hd',hk,hl,hl',hg,hS,hu⟩
  have H : PairData k l (b+D) D δ := ⟨by omega,hk,hl,hl',hd,hd',hg,hS⟩
  rw [he]
  exact simultaneous_grid (make b c k l (b+D) D δ hs hb rfl hc he H hu) (by omega)

#print axioms simultaneous_grid
#print axioms all_axes_four
end
end RectangularH3.Four.Jet
