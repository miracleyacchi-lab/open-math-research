import X2SelectedRoutinePhysicalFrames1521
import X2ActualResidualShortHallCount1521
import X2ExactPureResidualCarry1521
import X2ActualRoutineCarry1521

namespace RectangularH3.X2
open RectangularH3.X1 Module
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I] [Fintype J] [DecidableEq (Sigma (fun u => Q u⊕T u))]

/-- Complete the physical receiver once its maximal basic Hall
representatives are fixed. The residual budget is read from their
actual quotient dimension. All routine columns are chosen by a basis
extension on original labels, realized on the actual unchanged Ui,
then read by the SAME native projection. The surviving full span is
for the literal core, basic columns and installed routine columns. -/
theorem native_residual_physical_span1521
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (U : G → Submodule K (I₀→K)) (Ψ : ∀ u,(Site0203 B Q T u→K) ≃ₗ[K] U u)
    (hFrame : ∀ u l,(A.donor u).y l = (Ψ u (Pi.basisFun K (Site0203 B Q T u) l) : I₀→K))
    (b : Finset (rawBasic0134 (B:=B))) (n : ℕ)
    (free : Finset (Sigma (fun u => Q u⊕T u)))
    (hg : ∀ l∈free,l.1≠g) (hp : ∀ l∈free,l.1≠p) (hj : ∀ l∈free,l.1≠j)
    (hi : ∀ t : T i,(⟨i,Sum.inr t⟩ : Sigma (fun u => Q u⊕T u))∉free) :
    let P := actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let H0 := Submodule.span K (Set.range (R.core i j))
    let cB := fun l : b => ordinary0134 (R.donor l.val.1) (.inl l.val.2)
    (∀ u, (∃ q : Q u⊕T u,(⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈free) →
      Function.Surjective (fun x : B u→K => P (Ψ u (Sum.elim x (fun _ : Q u⊕T u=>0))))) →
    finrank K (Submodule.span K (Set.range (H0.mkQ ∘ cB))) =
      min (finrank K ((I×J→K) ⧸ H0)) n →
    finrank K ((I×J→K) ⧸ H0) ≤ n + free.card →
    ∃ (s : Finset (Sigma (fun u => Q u⊕T u))), s⊆free ∧
      ∃ (Ψ' : ∀ u,(Site0203 B Q T u→K) ≃ₗ[K] U u)
        (A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
        (h' : NativePivotGuard0203 A' g p SY SZ),
          let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
          (∀ u l,(A'.donor u).y l = (Ψ' u (Pi.basisFun K (Site0203 B Q T u) l) : I₀→K)) ∧
          (∀ u x, (∀ e : Q u⊕T u,x (.inr e)=0) → Ψ' u x = Ψ u x) ∧
          (∀ u (q : Q u⊕T u), (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∉s →
            Ψ' u (Pi.basisFun K (Site0203 B Q T u) (.inr q)) =
            Ψ u (Pi.basisFun K (Site0203 B Q T u) (.inr q))) ∧
          A'.w = A.w ∧ A'.wp = A.wp ∧ A'.wc = A.wc ∧ A'.anchor = A.anchor ∧
          (∀ u, (A'.donor u).slope = (A.donor u).slope) ∧
          R'.core i j = R.core i j ∧
          (H0 ⊔ Submodule.span K (Set.range
            (fun l : b => ordinary0134 (R'.donor l.val.1) (.inl l.val.2)))) ⊔
            Submodule.span K (Set.range
              (fun l : s => ordinary0134 (R'.donor l.val.1) (extraSite1521 B Q T l.val))) = ⊤ := by
  intro P R H0 cB hBasic hRank hTotal
  classical
  have hq := (actual_short_hall_residual_count1521 H0 cB n free.card hRank hTotal).2
  obtain ⟨s,hs,_,y,z,_,hSpan⟩ := exact_pure_residual_carry1521
    (H0 ⊔ Submodule.span K (Set.range cB)) free hq
  have hb (u : G) (hu : ∃ q : Q u⊕T u,(⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s) :=
    hBasic u (by obtain ⟨q,hq⟩ := hu; exact ⟨q,hs hq⟩)
  obtain ⟨Ψ',hFix,hKeep,hProj⟩ := selected_extra_physical_frames1521 U P Ψ s y hb
  let yr := fun l : s =>
    (Ψ' l.val.1 (Pi.basisFun K (Site0203 B Q T l.val.1) (extraSite1521 B Q T l.val)) : I₀→K)
  let A' := A.installExtraYZ1521 s yr (fun l => SZ.symm (0,z l))
  obtain ⟨h',hCore,hBasicOrd,hOrd⟩ :=
    native_install_extra_yz1521 A g p i j SY SZ h s yr y z
      (fun l => hg l (hs l.property)) (fun l => hp l (hs l.property))
      (fun l => hj l (hs l.property)) (fun t ht => hi t (hs ht)) hProj
  have hRead (u : G) (l : Site0203 B Q T u) :
      (A'.donor u).y l = (Ψ' u (Pi.basisFun K (Site0203 B Q T u) l) : I₀→K) := by
    rcases l with (x | q)
    · change (A.donor u).y (.inl x) = _
      rw [hFrame]
      have he := hFix u (Pi.basisFun K (Site0203 B Q T u) (.inl x))
        (fun e => by simp [Pi.basisFun_apply])
      exact congrArg Subtype.val he.symm
    · by_cases hm : (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s
      · simp only [A',X2RawReceiver0134.installExtraYZ1521,dif_pos hm,yr,extraSite1521]
      · simp only [A',X2RawReceiver0134.installExtraYZ1521,dif_neg hm]
        rw [hFrame]
        exact congrArg Subtype.val (hKeep u q hm).symm
  refine ⟨s,hs,Ψ',A',h',hRead,hFix,hKeep,rfl,rfl,rfl,rfl,fun _ => rfl,hCore,?_⟩
  have hcb : (fun l : b => ordinary0134
      ((normalizedPhysicalRow0203 A' g p SY SZ h').donor l.val.1) (.inl l.val.2))=cB :=
    funext (fun l => hBasicOrd l.val.1 l.val.2)
  rw [hcb,funext hOrd]
  exact hSpan

#print axioms native_residual_physical_span1521
end
end RectangularH3.X2
