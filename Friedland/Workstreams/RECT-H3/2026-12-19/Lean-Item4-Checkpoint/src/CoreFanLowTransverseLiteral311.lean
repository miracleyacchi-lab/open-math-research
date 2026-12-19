import CoreFanExtendedLow309
import CoreFanLiteralLowRelabel307
import CoreFanLowTransverseExtra308
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {T : Type*}

theorem extended_low_relabel311
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ T) ℂ)
    (u : Arm293 a b c r ⊕ T → ℂ) (e : Equiv.Perm (Fin r))
    (hf : ∀ j, eval (u ∘ relabelExtra308 e) (f j) = eval u (f j)) (i : Fin r) :
    extendedLow309 Sum.inl f (u ∘ relabelExtra308 e) i =
      extendedLow309 Sum.inl f u (e i) := by
  have hm : (u ∘ relabelExtra308 e) ∘ Sum.inl = (u ∘ Sum.inl) ∘ relabel287 e := rfl
  let F : Fiber293 a b c → P302 a b c r := fun j => C (eval u (f j))
  unfold extendedLow309 extendedContact308
  simp_rw [hf,hm]
  exact literal_low_shadow_relabel307 F (u ∘ Sum.inl) e
    (fun j => by simp [F]) i

theorem literal_low_transverse311 (hb : b ≤ r) (n : ℕ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ T) ℂ)
    (good : (Arm293 a b c r ⊕ T → ℂ) → Prop) (hg : Generic good)
    (hF : ∀ u e, good u → good (u ∘ relabelExtra308 e) →
      ∀ j, eval (u ∘ relabelExtra308 e) (f j) = eval u (f j))
    (hsmall : ∀ u, good u → ∀ i,
      n + finrank ℂ (extendedLow309 Sum.inl f u i) ≤ b) :
    ∃ d : Fin r → ℕ, ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b)
        (MvPolynomial (Arm293 a b c r ⊕ T) ℂ),
      Generic (fun u => good u ∧ ∀ i,
        ker ((Q i).map (eval u)).mulVecLin = extendedLow309 Sum.inl f u i ∧
        ∀ t : Fin n ↪ {j : Fin r // j ≠ i},
          LinearIndependent ℂ (fun q => ((Q i).map (eval u)).mulVecLin
            ((literalMarkOf294 (u ∘ Sum.inl)).y (t q).val))) := by
  obtain ⟨d,Q,hQ⟩ := fan_extended_low_joint_open309
    (⟨Sum.inl, Sum.inl_injective⟩ : Arm293 a b c r ↪ Arm293 a b c r ⊕ T) hb f
  let G := fun u : Arm293 a b c r ⊕ T → ℂ => good u ∧
    Submodule.span ℂ (Set.range (literalMarkOf294 (u ∘ Sum.inl)).y) = ⊤ ∧
    ∀ i, ker ((Q i).map (eval u)).mulVecLin = extendedLow309 Sum.inl f u i ∧
      (literalMarkOf294 (u ∘ Sum.inl)).y i ∈ extendedLow309 Sum.inl f u i
  have hG : Generic G := hg.and hQ
  let ax : Fin b → (Fin a ⊕ (Fin b ⊕ Fin c)) := fun j => .inr (.inl j)
  have hp := fan_low_second_mark_transverse_extra308 (n:=n) ax Q
    (extendedLow309 Sum.inl f) G hG
    (fun u h i => (h.2.2 i).1)
    (fun u e i hu hu' => extended_low_relabel311 f u e (hF u e hu.1 hu'.1) i)
    (fun u h => h.2.1)
    (fun u h i => (h.2.2 i).2)
    (fun u h i => by simpa only [Fintype.card_fin] using hsmall u h.1 i)
  exact ⟨d,Q,hp.mono fun u h => ⟨h.1.1,fun i => ⟨(h.1.2.2 i).1,h.2 i⟩⟩⟩

#print axioms extended_low_relabel311
#print axioms literal_low_transverse311
end
end RectangularH3.FortyEight.SmallWide
