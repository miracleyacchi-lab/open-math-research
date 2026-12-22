import X2PaperFloorRoster2159
import X2ConcreteOutNext2033
import X2SelectOutgoingKernelGNext2033

namespace RectangularH3.X2
open Module Submodule LinearMap RectangularH3.EarlyTransport46
variable {k E H V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V]

/-- Original zero-send owner: q=e=0, so there is no star label
and no WP plane. Select the actual ordinary outgoing kernel while
retaining the chosen physical primary lift and common receiver map.
This discharges the auxiliary starter N₀ as well as the positivity
branch; no arbitrary replacement of the actual Y is made. -/
theorem x2_paper_zero_send_outgoing2159 {a b R : ℕ} (ha : 0<a)
    (i g : Fin a)
    (hPair : b≤balancedOwner100 a R i+balancedOwner100 a R (finRotate a i))
    (hOut : b≤balancedOwner100 a R i+balancedOwner100 a R (finRotate a g))
    (Ui Ug : Submodule k H) (J : E→ₗ[k] H) (hJ : Function.Injective J) (hJU : J.range=Ui)
    (P : H→ₗ[k] V) (hPU : P.ker=Ug) (Y : E→ₗ[k] V) (hY : Function.Surjective Y)
    (hJY : P.comp J=Y) (W : Submodule k E) (D₀ : E→ₗ[k] E) :
    let M := balancedOwner100 a R
    let d := M i+M (finRotate a i)-b
    let o := M i+M (finRotate a g)-b
    let K := b-M g
    2≤d → d<K → d<b-M (finRotate a g) → K+3≤M i →
    finrank k Ui=M i → finrank k Ug=M g → finrank k E=M i → finrank k V=K →
    finrank k W=d →
    ∃ (N : Submodule k E) (Out : Submodule k H),
      finrank k N=o ∧ Disjoint N W ∧ N⊓W.map D₀=⊥ ∧
      (finrank k Ug<finrank k Ui → ∃ x∈N,Y x≠0) ∧
      finrank k Out=o+(finrank k H-finrank k Ui) ∧
      (Out.mkQ.comp J).ker=N ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ := by
  intro M d o K hD hK hOther hBasic hUi hUg hE hV hW
  have hBasic₀ : K+3≤M i-0/d-(if 0%d=0 then 0 else 1) := by simpa using hBasic
  have hMark₀ : 0<0%d → 2*d-0%d≤M i-0/d-(if 0%d=0 then 0 else 1) := by simp
  obtain ⟨_,_,_,_,_,_,_,_,hCap,hDiff,hPos⟩ :=
    x2_paper_floor_marked_inputs2159 (y:=0) ha i g hPair hOut hD hK hOther hBasic₀ hMark₀
  change d+o≤M i at hCap
  have hWL : finrank k W+o≤finrank k E := by rw [hW,hE]; exact hCap
  have h0L : finrank k (W.map D₀)+o≤finrank k E :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) _).trans hWL
  let F : Bool→Submodule k E := fun e=> if e then W else W.map D₀
  obtain ⟨N₀,_,hN₀,hInf⟩ := extend_prescribed_intersections_0245 (⊥ : Submodule k E) F o (by
    intro e
    cases e
    · change finrank k (⊥ ⊔ W.map D₀ : Submodule k E)+o≤finrank k E
      rw [bot_sup_eq]
      exact h0L
    · change finrank k (⊥ ⊔ W : Submodule k E)+o≤finrank k E
      rw [bot_sup_eq]
      exact hWL)
  simp only [finrank_bot,zero_add] at hN₀
  have hNw : Disjoint N₀ W := disjoint_iff.mpr (by simpa [F] using hInf true)
  have hN0 : N₀⊓W.map D₀=⊥ := by simpa [F] using hInf false
  change M i≤M g+1 at hDiff
  have hSmall (h : finrank k Ug<finrank k Ui) : 0<o ∧ 0<finrank k V := by
    rw [hUi,hUg] at h
    have h' := hPos h
    change d-(if 0%d=0 then d else 0%d)<o ∧
      d-(if 0%d=0 then d else 0%d)<K at h'
    simpa [hV] using h'
  have hPick :
      ∃ N : Submodule k E, finrank k N=o ∧ Disjoint N W ∧ N⊓W.map D₀=⊥ ∧
        (finrank k Ug<finrank k Ui → ∃ x∈N,Y x≠0) := by
    by_cases h : finrank k Ug<finrank k Ui
    · obtain ⟨hO,hV'⟩ := hSmall h
      obtain ⟨N,hN,_,hW',h0',_,x,hx,hYx⟩ :=
        select_outgoing_kernel_77_gnext2033 W (W.map D₀) ⊥ ⊥ o Y hY
          (by simpa only [finrank_bot] using hV') le_rfl (by simp) (by simp)
          hWL h0L (by rw [finrank_bot,zero_add,hE]; omega) (by simpa only [finrank_bot] using hO)
      exact ⟨N,hN,hW',h0',fun _=>⟨x,hx,hYx⟩⟩
    · exact ⟨N₀,hN₀,hNw,hN0,fun h'=> (h h').elim⟩
  obtain ⟨N,hN,hNW,hN0',hYN⟩ := hPick
  have hRank : finrank k Ui≤finrank k Ug+finrank k (N.map Y) := by
    by_cases h : finrank k Ug<finrank k Ui
    · obtain ⟨x,hx,hYx⟩ := hYN h
      have hr : 0<finrank k (N.map Y) := Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨Y x,⟨x,hx,rfl⟩⟩,fun hh=>hYx (congrArg Subtype.val hh)⟩
      omega
    · omega
  obtain ⟨O,hd,hNO,hI,hG⟩ := x2_concrete_out_next2033 Ui Ug N J hJ hJU P hPU Y hJY hRank
  rw [hN] at hd
  exact ⟨N,O,hN,hNW,hN0',hYN,hd,hNO,hI,hG⟩

#print axioms x2_paper_zero_send_outgoing2159
end RectangularH3.X2
