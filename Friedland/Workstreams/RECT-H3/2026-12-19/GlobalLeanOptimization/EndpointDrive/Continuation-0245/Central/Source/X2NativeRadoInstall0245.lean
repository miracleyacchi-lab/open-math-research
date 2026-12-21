import X2NativeRadoConsume0245
import X2ActualBasicZInstall0245

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I₀ J₀ I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- On the branch with enough original eligible basic labels, the literal
Hall profile supplies actual modified raw third vectors spanning with the
very same H0. No assumption of simultaneous free third vectors at the used
pivots: those labels are explicitly excluded from the replacement. -/
theorem native_rado_install_span0245
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (cap : G→ℕ) (f : (G→ℕ)→ℤ) (roster : Finset (rawBasic0134 (B:=B)))
    (hg : ∀ l ∈ roster,l.1≠g) (hp : ∀ l ∈ roster,l.1≠p) (hi : ∀ l ∈ roster,l.1≠i) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let H0 := Submodule.span K (Set.range (R.core i j))
    finrank K ((I×J→K) ⧸ H0) ≤ roster.card →
    (∀ u,ownerCounts0113 Sigma.fst roster u ≤ cap u) →
    (∀ s,s⊆roster → (literalAugProfile0245 R i j s : ℤ)=f (ownerCounts0113 Sigma.fst s)) →
    (∀ t,(∀ u,t u≤cap u) →
      min (finrank K ((I×J→K) ⧸ H0) : ℤ) (∑ u:G,(t u : ℤ)) ≤ f t) →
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
  intro R H0 hEnough hCap hProfile hEnv
  obtain ⟨s,hs,hδ,z,_,hz⟩ := literal_hall_rado0245 R i j cap f roster hEnough hCap hProfile hEnv
  obtain ⟨A',h',hy,hsl,hcore,hz'⟩ :=
    native_install_basic_z0245 A g p i j SY SZ h s z
      (fun l => hg l (hs l.property)) (fun l => hp l (hs l.property)) (fun l => hi l (hs l.property))
  refine ⟨s,hs,hδ,A',h',hcore,hy,hsl,?_⟩
  have hc : (fun l : s => ordinary0134 ((normalizedPhysicalRow0203 A' g p SY SZ h').donor l.val.1)
        (.inl l.val.2)) =
      (fun l : s => freeThirdColumn0134 (R.freeBasicY l) (z l)) := funext hz'
  rw [hc]
  exact hz

#print axioms native_rado_install_span0245
end RectangularH3.X2
