import X2HallAllOwnersKCut1328
import X2NativeRadoInstall0245

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I₀ J₀ I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- Install fresh third coordinates in the original raw receiver, preserving
its existing pivot flags and entire physical core. In §8.51 the
exceptional owner uses the same K cutoff as other active owners. A
selected K-bank only has to saturate H0, not span the first factor. -/
theorem actual_rado_K_cut1328
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (k : ℕ) (ordinary : G → Bool) (f : (G → ℕ) → ℕ)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hg : ∀ l∈roster,l.1≠g) (hp : ∀ l∈roster,l.1≠p) (hi : ∀ l∈roster,l.1≠i) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let H0 := Submodule.span K (Set.range (R.core i j))
    let cap := ownerCounts0113 Sigma.fst roster
    finrank K ((I×J→K) ⧸ H0) ≤ roster.card →
    (∀ u,ordinary u=false → cap u=0) →
    (∑ u : G, if ordinary u then k else 0) ≤ finrank K ((I×J→K) ⧸ H0) →
    (∀ s,s⊆roster → literalAugProfile0245 R i j s = f (ownerCounts0113 Sigma.fst s)) →
    (∀ u,ordinary u=true → ∃ s : Finset (rawBasic0134 (B:=B)),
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
  intro R H0 cap hEnough hExcluded hBudget hProfile hSat
  refine native_rado_install_span0245 A g p i j SY SZ h cap
    (fun x => (f x : ℤ)) roster hg hp hi hEnough (fun _ => le_rfl) ?_ ?_
  · intro s hs
    exact_mod_cast hProfile s hs
  · intro x hx
    have hh := literal_X2_hall_all_K_cut1328 R i j k ordinary f roster
      hExcluded hBudget hProfile hSat x hx
    exact_mod_cast hh

#print axioms actual_rado_K_cut1328
end RectangularH3.X2
