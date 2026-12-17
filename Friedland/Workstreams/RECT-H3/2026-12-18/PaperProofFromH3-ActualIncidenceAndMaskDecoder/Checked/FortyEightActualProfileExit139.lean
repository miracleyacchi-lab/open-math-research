import FortyEightActualProfile139
import FortyEightActualFullIncidence139

namespace RectangularH3.FortyEight
open Matrix Set Module Mixed
noncomputable section

theorem no_actual_profile_catalog139
    {I : Type*} [Finite I] {a a₀ a₁ b c₃ r n q q₀ Q E u : ℕ}
    {x h M k QB : ℝ} {c : MixedRow134}
    (hb : 0<b) (hnb : n+1≤b)
    (roster : Fin b → ℕ) (e : Roster136 roster ≃ Fin r)
    (hroster : ∀ j, roster j+q≤a) (hQ : ∀ j, a-roster j≤Q)
    (ha₀ : 0<a₀) (ha : a₀≤a) (ha₁ : a≤a₁) (hq : q₀≤q) (hq₀ : 0<q₀)
    (hx : 0<x) (hbx : x*(a:ℝ)≤b)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0<M) (hk : 0≤k)
    (hQB : 0≤QB) (hQB0 : QB≤a₀) (hE : (E:ℝ)≤QB*b) (hr : r+E=a*b)
    (hstyle : (u=0 ∧ k=0) ∨ 1≤u)
    (hc : c ∈ allMixedRows134) (hn : c.n=n+1)
    (hcR : profileRho139 a₀ a₁ h u M k≤c.rho.val)
    (hcN : 0≤profileN139 a₀ x QB k)
    (hcT : c.T.val≤endpointT0134 (n+1) a₀ a₁
      ((lowChoices132 (n+1) q₀ a₀).card:ℝ)
      ((lowChoices132 n q₀ a₀).card:ℝ)
      (profileH139 h M x) (profileN139 a₀ x QB k))
    (hcC : endpointCost0134 (n+1) a₀ Q (profileH139 h M x)≤c.cost.val)
    (hcU : profileRight139 a₀ x h u M k≤c.right.val)
    (hcPi : c.pi.val≤1-(((n+1)*n:ℕ):ℝ)/(2*((a₀:ℝ)*x)))
    (H N ρ : I → ℕ) (m w budget : I → ℝ) (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hProfile : ∀ i, 0<ρ i → ρ i≤N i →
      0≤m i ∧ m i≤M*a ∧ (H i:ℝ)≤h*m i ∧ w i≤(a:ℝ)+b ∧
      ρ i=⌈((a:ℝ)-u-h)*m i+k*a⌉₊ ∧
      budget i≤((H i:ℝ)+ρ i)*w i ∧ N i+a+⌈k*(a:ℝ)⌉₊=r+u ∧ N i≤a*b) :
    ¬ Contact.Generic (fun z : Marks r a b c₃ → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)) ∧
        ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
          ∃ (T : TensorIndex a b c₃ → ℂ) (A : Matrix (Fin (N i)) (Fin (ρ i)) ℂ),
            FullSpark134 A ∧ finrank ℂ (jointProjectedContact133 z T) = H i ∧
            (finrank ℂ (outsideIncidence134 z T (outside i) A) : ℝ) ≤ budget i) := by
  intro hActual
  exact no_owner_actual_profile_catalog139 hb hnb roster e hroster hQ
    ha₀ ha ha₁ hq hq₀ hx hbx hh hh0 hM hk hQB hQB0 hE hr hstyle hc hn
    hcR hcN hcT hcC hcU hcPi H N ρ m w budget outside hProfile
    (actual_generic_full_incidence139 H N ρ budget outside hActual)

#print axioms no_actual_profile_catalog139
end
end RectangularH3.FortyEight
