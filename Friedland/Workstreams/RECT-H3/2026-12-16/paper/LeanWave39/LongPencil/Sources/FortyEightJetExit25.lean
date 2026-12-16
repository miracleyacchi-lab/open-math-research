import FortyEightJetBridge25

/-! Conditional end-to-end exit for an arbitrary strict format.
    The two other branches of FORTYEIGHT (uniform outside evaluation
    and the pointwise numerical inequality) remain explicit. -/
namespace RectangularH3.FortyEight
open Module
variable {a b c N ρ H p w n q₀ a₀ : ℕ} {scale Kmax : ℝ}

def UniformEvaluation25 (a b E r N H n : ℕ) (Kmax : ℝ)
    (out : Fin N ↪ Fin r) : Prop :=
  ∀ e : OwnerLabels (count a b E) ≃ Fin r,
    Contact.Generic (fun x : Fin r × Fin a → ℂ =>
      let P := parents (a := a) (b := b) (E := E) e x
      ∀ S : Submodule ℂ (Fin b → Fin a → ℂ), finrank ℂ S = r + H →
        (∀ t : Fin r, (Pi.single (e.symm t).1 (fun i => x (t,i)) : Fin b → Fin a → ℂ) ∈ S) →
        OutsideEvaluation (fun i => (e.symm (out i)).1)
          (fun i l => x (out i,l)) (fun j => P j ⊓ splitCut (graded S) j)
          (cutSize P (splitCut (graded S))) Kmax (n+1))

theorem no_jets_of_evaluation25 (hs : Strict a b c)
    (out : Fin N ↪ Fin (expected a b c))
    (C : Matrix (Fin N) (Fin ρ) (MvPolynomial (Marks25 (expected a b c) a b) ℂ))
    (hρ : 0 < ρ) (hp : p ≤ H + ρ)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (heval : UniformEvaluation25 a b (deficit a b c) (expected a b c) N H n Kmax out)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H + ρ) * w : ℕ)) :
    ¬ Contact.Generic (fun z => JetProfile25 H p w out C z ∧ RowTransport C z) := by
  intro hg
  have hi := marked_of_jets25 out C hρ hp hg
  obtain ⟨e,he⟩ := strict_owner_limit hs _ _ _ _ _ hi
  obtain ⟨x,⟨_,exit,⟨⟩,_,hn,S,A,hd,hr,hm,_,hinc⟩,heval'⟩ := (he.and (heval e)).nonempty
  exact exit q₀ hq a₀ ha n H N ρ (hρ.trans_le hn) hρ out S A hd hr hm
    scale Kmax _ hscale hk hB (heval' S hd hr) hinc htest

#print axioms no_jets_of_evaluation25
end RectangularH3.FortyEight
