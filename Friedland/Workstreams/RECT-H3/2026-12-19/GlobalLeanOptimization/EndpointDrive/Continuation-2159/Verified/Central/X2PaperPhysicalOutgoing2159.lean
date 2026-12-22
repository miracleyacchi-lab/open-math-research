import X2PaperFloorRoster2159
import X2ConcreteOutNext2033
import X2SelectOutgoingKernelGNext2033

namespace RectangularH3.X2
open Module Submodule LinearMap RectangularH3.EarlyTransport46

variable {k E H V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V]

/-- Use the original floor owner sizes, not a postulated strict
outgoing-rank guard. After the real Y is chosen, the one exact
(77) kernel is extended so its physical Out is also g.Next.
At the positive size difference there is an actual x in that same N
with Y x≠0. The r=0 case uses WP=0, with no requirement for a
fictitious star coordinate; Dstar can then be the zero map. -/
theorem x2_paper_physical_outgoing2159 {a b R y : ℕ} (ha : 0<a)
    (i g : Fin a)
    (hPair : b≤balancedOwner100 a R i+balancedOwner100 a R (finRotate a i))
    (hOut : b≤balancedOwner100 a R i+balancedOwner100 a R (finRotate a g))
    (Ui Ug : Submodule k H) (J : E→ₗ[k] H) (hJ : Function.Injective J) (hJU : J.range=Ui)
    (P : H→ₗ[k] V) (hPU : P.ker=Ug) (Y : E→ₗ[k] V) (hY : Function.Surjective Y)
    (hJY : P.comp J=Y)
    (W WP N₀ : Submodule k E) (D₀ Dstar : E→ₗ[k] E) :
    let M := balancedOwner100 a R
    let d := M i+M (finRotate a i)-b
    let o := M i+M (finRotate a g)-b
    let K := b-M g
    let r := y%d
    let single := if r=0 then d else r
    let q := y/d
    let e := if r=0 then 0 else 1
    let p := M i-q-e
    let W₀ := W.map D₀
    let Wstar := W.map Dstar
    let S := WP.map Dstar
    2≤d → d<K → d<b-M (finRotate a g) → K+3≤p → (0<r → 2*d-r≤p) →
    finrank k Ui=M i → finrank k Ug=M g → finrank k E=M i → finrank k V=K →
    finrank k W=d → finrank k WP=d-single →
    finrank k N₀=o → S≤N₀ → Disjoint N₀ W → N₀⊓W₀=⊥ → N₀⊓Wstar=S →
    ∃ (N : Submodule k E) (Out : Submodule k H),
      finrank k N=o ∧ S≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S ∧
      (finrank k Ug<finrank k Ui → ∃ x∈N,Y x≠0) ∧
      finrank k Out=o+(finrank k H-finrank k Ui) ∧
      (Out.mkQ.comp J).ker=N ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ := by
  intro M d o K r single q e p W₀ Wstar S hD hK hOther hBasic hMarked hUi hUg hE hV hW hWP
    hN₀ hSN hNW hN0 hNS
  obtain ⟨_,_,_,_,_,_,_,_,hCap,hDiff,hPos⟩ :=
    x2_paper_floor_marked_inputs2159 (y:=y) ha i g hPair hOut hD hK hOther hBasic hMarked
  change d+o≤M i at hCap
  change M i≤M g+1 at hDiff
  change M g<M i → d-single<o ∧ d-single<K at hPos
  have hWL : finrank k W+o ≤ finrank k E := by rw [hW,hE]; exact hCap
  have h0L : finrank k W₀+o ≤ finrank k E :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) _).trans hWL
  have hstarL : finrank k Wstar+o ≤ finrank k E :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) _).trans hWL
  have hS : finrank k S≤d-single := (Submodule.finrank_map_le _ _).trans_eq hWP
  have hFinish (N : Submodule k E) (hN : finrank k N=o)
      (hRank : finrank k Ui≤finrank k Ug+finrank k (N.map Y)) :
      ∃ Out : Submodule k H, finrank k Out=o+(finrank k H-finrank k Ui) ∧
        (Out.mkQ.comp J).ker=N ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ := by
    obtain ⟨O,hd,hRead,hSpanI,hSpanG⟩ :=
      x2_concrete_out_next2033 Ui Ug N J hJ hJU P hPU Y hJY hRank
    rw [hN] at hd
    exact ⟨O,hd,hRead,hSpanI,hSpanG⟩
  by_cases hLE : finrank k Ui≤finrank k Ug
  · obtain ⟨O,hd,hRead,hSpanI,hSpanG⟩ := hFinish N₀ hN₀ (hLE.trans (Nat.le_add_right _ _))
    exact ⟨N₀,O,hN₀,hSN,hNW,hN0,hNS,fun h=>((not_lt_of_ge hLE) h).elim,hd,hRead,hSpanI,hSpanG⟩
  · have hlt : M g<M i := by rw [←hUg,←hUi]; omega
    obtain ⟨hSO,hSK⟩ := hPos hlt
    have hSV : finrank k S < finrank k V := hV.symm ▸ hS.trans_lt hSK
    have hSS : S≤Wstar := hNS ▸ (inf_le_right : N₀⊓Wstar≤Wstar)
    have hS0 : Disjoint S W₀ := (disjoint_iff.mpr hN0).mono_left hSN
    obtain ⟨N,hN,hS',hW',h0',hstar',x,hx,hxY⟩ :=
      select_outgoing_kernel_77_gnext2033 W W₀ Wstar S o Y hY hSV hSS (hNW.mono_left hSN) hS0
        hWL h0L hstarL (hS.trans_lt hSO)
    have hRankN : 0 < finrank k (N.map Y) := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨Y x,⟨x,hx,rfl⟩⟩,fun h => hxY (congrArg Subtype.val h)⟩
    obtain ⟨O,hd,hRead,hSpanI,hSpanG⟩ := hFinish N hN (by omega)
    exact ⟨N,O,hN,hS',hW',h0',hstar',fun _=>⟨x,hx,hxY⟩,hd,hRead,hSpanI,hSpanG⟩

#print axioms x2_paper_physical_outgoing2159
end RectangularH3.X2
