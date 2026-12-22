import X2JointFrameAvoidance0245
import Mathlib.Tactic.FinCases
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k E V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup V] [Module k V]

theorem select_outgoing_kernel_77_gnext2033
    (W W₀ Wstar S : Submodule k E) (m : ℕ) (Y : E →ₗ[k] V)
    (hY : Function.Surjective Y) (hYS : finrank k S < finrank k V)
    (hS : S ≤ Wstar) (hW : Disjoint S W) (h0 : Disjoint S W₀)
    (hWL : finrank k W + m ≤ finrank k E)
    (h0L : finrank k W₀ + m ≤ finrank k E)
    (hstarL : finrank k Wstar + m ≤ finrank k E)
    (hPos : finrank k S < m) :
    ∃ N : Submodule k E, finrank k N=m ∧ S≤N ∧ Disjoint N W ∧
      N⊓W₀=⊥ ∧ N⊓Wstar=S ∧ ∃ x∈N,Y x≠0 := by
  classical
  let F : Fin 3 → Submodule k E := ![W,W₀,Wstar]
  have h : ∀ i, finrank k (S ⊔ F i : Submodule k E) + (m-finrank k S) ≤ finrank k E := by
    intro i
    fin_cases i
    · change finrank k (S ⊔ W : Submodule k E) + (m-finrank k S) ≤ _
      have := Submodule.finrank_add_le_finrank_add_finrank S W
      omega
    · change finrank k (S ⊔ W₀ : Submodule k E) + (m-finrank k S) ≤ _
      have := Submodule.finrank_add_le_finrank_add_finrank S W₀
      omega
    · change finrank k (S ⊔ Wstar : Submodule k E) + (m-finrank k S) ≤ _
      rw [sup_of_le_right hS]
      omega
  let F₄ : Option (Fin 3) → Submodule k E := fun i => i.elim Y.ker F
  have h₄ : ∀ i, finrank k (S ⊔ F₄ i : Submodule k E) + 1 ≤ finrank k E := by
    intro i
    cases i with
    | none =>
      change finrank k (S ⊔ Y.ker : Submodule k E) + 1 ≤ _
      have hK := Y.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hY,finrank_top] at hK
      have hSK := Submodule.finrank_add_le_finrank_add_finrank S Y.ker
      omega
    | some i =>
      change finrank k (S ⊔ F i : Submodule k E) + 1 ≤ _
      have hi := h i
      omega
  obtain ⟨N₁,hSN₁,hN₁,hI₁⟩ := extend_prescribed_intersections_0245 S F₄ 1 h₄
  have hNZ : ∃ x∈N₁,Y x≠0 := by
    by_contra! hz
    have hNker : N₁ ≤ Y.ker := fun x hx => LinearMap.mem_ker.mpr (hz x hx)
    have hI : N₁ ⊓ Y.ker=S ⊓ Y.ker := hI₁ none
    rw [inf_of_le_left hNker] at hI
    have hc := Submodule.finrank_mono (show N₁ ≤ S by rw [hI]; exact inf_le_left)
    omega
  have hI₂ (i : Fin 3) : N₁ ⊓ F i=S ⊓ F i := hI₁ (some i)
  have h₂ (i : Fin 3) : finrank k (N₁ ⊔ F i : Submodule k E)+(m-finrank k S-1) ≤ finrank k E := by
    have b₁ := Submodule.finrank_sup_add_finrank_inf_eq N₁ (F i)
    have b₀ := Submodule.finrank_sup_add_finrank_inf_eq S (F i)
    rw [hI₂ i,hN₁] at b₁
    have hi := h i
    omega
  obtain ⟨N,hN₁N,hN,hI⟩ := extend_prescribed_intersections_0245 N₁ F (m-finrank k S-1) h₂
  obtain ⟨h1,h2,h3⟩ : N⊓W=S⊓W ∧ N⊓W₀=S⊓W₀ ∧ N⊓Wstar=S⊓Wstar :=
    ⟨(hI 0).trans (hI₂ 0),(hI 1).trans (hI₂ 1),(hI 2).trans (hI₂ 2)⟩
  obtain ⟨x,hx,hxY⟩ := hNZ
  exact ⟨N,by omega,hSN₁.trans hN₁N,disjoint_iff.mpr (h1.trans hW.eq_bot),
    h2.trans h0.eq_bot,h3.trans (inf_of_le_left hS),x,hN₁N hx,hxY⟩
#print axioms select_outgoing_kernel_77_gnext2033
end RectangularH3.X2
