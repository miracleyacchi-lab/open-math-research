import X2ActualRadoKCut1328
import X2NativeRadoInstall0245

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I₀ J₀ I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- Literal §8.51 Rado installation excluding the three original
owners g, g−1, i. The budget is (a−3)K≤δ as in (75), rather than the
larger sum with the exceptional owner's entire basic-label count. -/
theorem actual_rado_paper_roster1328
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (hgp : g≠p) (hgi : g≠i) (hpi : p≠i)
    (k : ℕ) (f : (G → ℕ) → ℕ)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hg : ∀ l∈roster,l.1≠g) (hp : ∀ l∈roster,l.1≠p) (hi : ∀ l∈roster,l.1≠i) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let H0 := Submodule.span K (Set.range (R.core i j))
    finrank K ((I×J→K) ⧸ H0) ≤ roster.card →
    (Fintype.card G - 3)*k ≤ finrank K ((I×J→K) ⧸ H0) →
    (∀ s,s⊆roster → literalAugProfile0245 R i j s = f (ownerCounts0113 Sigma.fst s)) →
    (∀ u,u≠g → u≠p → u≠i → ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ (∀ l∈s,l.1=u) ∧ s.card=k ∧
      finrank K ((I×J→K) ⧸ H0) ≤ literalAugProfile0245 R i j s) →
    ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧
      s.card = finrank K ((I×J→K) ⧸ H0) ∧
      ∃ A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC,
      ∃ h' : NativePivotGuard0203 A' g p SY SZ,
      let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
      R'.core i j=R.core i j ∧
      (∀ u,(A'.donor u).y=(A.donor u).y) ∧
      (∀ u,(A'.donor u).slope=(A.donor u).slope) ∧
      H0 ⊔ Submodule.span K (Set.range
        (fun l : s => ordinary0134 (R'.donor l.val.1) (.inl l.val.2))) = ⊤ := by
  intro R H0 hEnough hBudget hProfile hSat
  classical
  let O : Finset G := ((Finset.univ.erase g).erase p).erase i
  let active : G → Bool := fun u => decide (u∈O)
  have hO (u : G) : u∈O ↔ u≠g ∧ u≠p ∧ u≠i := by
    simp only [O, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1⟩⟩
  have hCard : O.card = Fintype.card G - 3 := by
    have h1 : p∈(Finset.univ : Finset G).erase g := by simpa using hgp.symm
    have h2 : i∈((Finset.univ : Finset G).erase g).erase p := by
      simp [hgi.symm,hpi.symm]
    dsimp [O]
    rw [Finset.card_erase_of_mem h2,Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ g),Finset.card_univ]
    omega
  have hSum : (∑ u : G, if active u then k else 0) ≤ finrank K ((I×J→K) ⧸ H0) := by
    have hs : (∑ u : G, if active u then k else 0) = O.card*k := by
      dsimp [active]
      simp only [decide_eq_true_eq]
      rw [← Finset.sum_filter]
      have hF : Finset.univ.filter (fun u => u∈O)=O := by
        ext u
        simp
      rw [hF, Finset.sum_const]
      simp

    rwa [hs,hCard]
  have hInactive (u : G) (hu : active u=false) : ownerCounts0113 Sigma.fst roster u=0 := by
    have hn : u∉O := of_decide_eq_false hu
    have he : roster.filter (fun l => l.1=u)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hl,e⟩ := Finset.mem_filter.mp hl
      exact hn ((hO u).mpr ⟨e ▸ hg l hl, e ▸ hp l hl, e ▸ hi l hl⟩)
    change (roster.filter (fun l => l.1=u)).card=0
    rw [he,Finset.card_empty]
  exact actual_rado_K_cut1328 A g p i j SY SZ h k active f roster hg hp hi hEnough
    hInactive hSum hProfile (fun u hu => by
      obtain ⟨hg',hp',hi'⟩ := (hO u).mp (of_decide_eq_true hu)
      exact hSat u hg' hp' hi')

#print axioms actual_rado_paper_roster1328
end RectangularH3.X2
