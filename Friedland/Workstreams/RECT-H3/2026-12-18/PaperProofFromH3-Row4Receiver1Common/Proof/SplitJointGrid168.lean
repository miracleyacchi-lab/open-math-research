import SplitJointReceivers168

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
noncomputable section
variable {M N : Type*} {a b c r : ℕ} {own : Fin a → ℕ}

/-- Reduces global assembly to one exact local rank witness per receiver.
The local witnesses may have different middle and third marks and use
different fixed polynomial quotient charts. On the joint raw space the
minor product selects a single global point; the readback still requires
a genuine derivative construction, not an independently picked basis. -/
theorem grid_of_joint_local_witnesses {J : Fin a → Type*} [∀ g,Fintype (J g)]
    (roster : (Σ g,Fin (own g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r)
    (y : (M → ℂ) → ListOf r b) (z : (N → ℂ) → ListOf r c)
    (F : ∀ g, Matrix (Fin b) (Fin (b-own g)) (MvPolynomial M ℂ))
    (G : ∀ g, Matrix (Fin c) (Fin (c-(own g+own (next.symm g)))) (MvPolynomial N ℂ))
    (Y : ∀ g, J g → Fin b → MvPolynomial M ℂ)
    (Z : ∀ g, J g → Fin c → MvPolynomial N ℂ)
    (den : MvPolynomial (M ⊕ N) ℂ) (hd : den≠0)
    (each : ∀ g, ∃ (p : M → ℂ) (q : N → ℂ),
      Submodule.span ℂ (Set.range (fun j : J g => pair
        (vecMul (fun i => eval p (Y g j i)) ((F g).map (eval p)))
        (vecMul (fun i => eval q (Z g j i)) ((G g).map (eval q)))))=⊤)
    (read : ∀ (p : M → ℂ) (q : N → ℂ), eval (Sum.elim p q) den≠0 → ∀ g,
      Function.Surjective ((jointReceiver (F g) (G g) (Y g) (Z g)).map (eval (Sum.elim p q))).mulVec →
        Nonempty (ReceiverReady roster next D (y p) (z q) g)) : GridSpan a b c r := by
  apply grid_of_polynomial_receiver_certificates roster next D
    (fun x => y (x ∘ Sum.inl)) (fun x => z (x ∘ Sum.inr))
    (fun g => jointReceiver (F g) (G g) (Y g) (Z g)) den hd
  · intro g
    obtain ⟨p,q,h⟩ := each g
    exact ⟨Sum.elim p q,jointReceiver_local (F g) (G g) (Y g) (Z g) p q h⟩
  · intro x hx g hg
    have hh : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)=x := by
      funext t
      cases t <;> rfl
    exact read (x ∘ Sum.inl) (x ∘ Sum.inr) (hh.symm ▸ hx) g (hh.symm ▸ hg)

#print axioms grid_of_joint_local_witnesses
end
end RectangularH3.SmallWide.Split168
