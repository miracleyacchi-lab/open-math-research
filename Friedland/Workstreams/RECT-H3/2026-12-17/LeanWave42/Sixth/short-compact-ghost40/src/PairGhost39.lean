import PairGlue39
import SplitFin26
import StripeGrid44

/-!
A zero third factor is legal only on the auxiliary parameters of a
mixed interpolation chart. There its first and second velocities vanish;
the third velocities are precisely the requested extra arms. The proof
uses a modular right inverse at fixed coordinates, lifts those same
coordinates to ℂ, and only then drops the zero columns. In particular a
bare existential GridSpan with extra labels is *not* enough here.
-/
namespace RectangularH3.Split26.Pair39.Ghost
noncomputable section
open Matrix
variable {a b c r g : ℕ}

def pars (X : Fin (r+g) → Fin a → ℂ) (Y : Fin (r+g) → Fin b → ℂ)
    (Z : Fin (r+g) → Fin c → ℂ) :
    Par (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin g) → ℂ
  | .inl (.inl t,i) => X (Fin.castAdd g t) i
  | .inl (.inr (.inl t),_) => Fin.elim0 t
  | .inl (.inr (.inr t),i) => X (Fin.natAdd r t) i
  | .inr (.inl (.inl t,j)) => Y (Fin.castAdd g t) j
  | .inr (.inl (.inr (.inl t),_)) => Fin.elim0 t
  | .inr (.inl (.inr (.inr t),j)) => Y (Fin.natAdd r t) j
  | .inr (.inr (.inl t,k)) => Z (Fin.castAdd g t) k
  | .inr (.inr (.inr (.inl t),_)) => Fin.elim0 t
  | .inr (.inr (.inr (.inr t),_)) => Fin.elim0 t

theorem drop_zero (X : Fin (r+g) → Fin a → ℂ) (Y : Fin (r+g) → Fin b → ℂ)
    (Z : Fin (r+g) → Fin c → ℂ) (hz : ∀ t k, Z (Fin.natAdd r t) k = 0)
    (h : Function.Surjective (tangentMatrix X Y Z).mulVec) :
    NatRealized a b c r 0 0 g := by
  let M := matrix (pars X Y Z)
  have supply : ∀ j : ArmIndex a b c (r+g), ∃ w, ∀ i,
      (M *ᵥ w) i = tangentMatrix X Y Z i j := by
    rintro ⟨u,s⟩
    obtain ⟨t,rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin g ≃ Fin (r+g)).surjective u
    rcases t with t|t
    · refine ⟨pick (.inl (t,s)) 1,?_⟩
      rintro ⟨i,j,k⟩
      rw [at_unit]
      rcases s with e|e|e <;> simp [M,matrix,x,y,z,pars,tangentMatrix,eq_comm]
    · rcases s with e|e|e
      · refine ⟨0,?_⟩
        rintro ⟨i,j,k⟩
        simp [tangentMatrix,hz]
      · refine ⟨0,?_⟩
        rintro ⟨i,j,k⟩
        simp [tangentMatrix,hz]
      · refine ⟨pick (.inr (.inr (.inr (t,e)))) 1,?_⟩
        rintro ⟨i,j,k⟩
        rw [at_unit]
        simp [M,matrix,x,y,pars,tangentMatrix,eq_comm]
  choose w hw using supply
  let W : Matrix (Col (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin g))
      (ArmIndex a b c (r+g)) ℂ := fun i j => w j i
  have prod : M * W = tangentMatrix X Y Z := funext fun i => funext fun j => hw j i
  refine ⟨pars X Y Z,?_⟩
  intro f
  obtain ⟨v,hv⟩ := h f
  refine ⟨W *ᵥ v,?_⟩
  change M *ᵥ (W *ᵥ v) = f
  rw [mulVec_mulVec,prod,hv]

theorem modular {p : ℕ} [NeZero p] [Nontrivial (ZMod p)]
    (X : Fin (r+g) → Fin a → ZMod p) (Y : Fin (r+g) → Fin b → ZMod p)
    (Z : Fin (r+g) → Fin c → ZMod p) (hz : ∀ t k, Z (Fin.natAdd r t) k = 0)
    (h : Function.Surjective (tangentMatrix X Y Z).mulVec) :
    NatRealized a b c r 0 0 g := by
  let rep (w : ZMod p) : ℤ := w.val
  have restore (w : ZMod p) : Int.castRingHom (ZMod p) (rep w) = w := by
    change ((w.val : ℤ) : ZMod p) = w
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val w
  let N := tangentMatrix (fun t i => rep (X t i)) (fun t j => rep (Y t j))
    (fun t k => rep (Z t k))
  have hm : N.map (Int.castRingHom (ZMod p)) = tangentMatrix X Y Z := by
    simp only [N,tangentMatrix_map,restore]
  have hc : Function.Surjective (N.map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod N (hm ▸ h)
  unfold N at hc
  rw [tangentMatrix_map] at hc
  refine drop_zero _ _ _ ?_ hc
  intro t k
  simp [hz,rep]

theorem stripe {d : Binary.Stripe.Data} (hz : d.z < 2^(r*c))
    (h : Binary.Stripe.check d a b c (r+g)=true) : NatRealized a b c r 0 0 g := by
  have hs := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_,Binary.Stripe.identity h⟩
  refine modular _ _ _ ?_ hs
  intro t k
  have he : r*c ≤ (Fin.natAdd r t).val*c+k.val :=
    (Nat.mul_le_mul_right c (Fin.le_coe_natAdd r t)).trans (Nat.le_add_right ..)
  have hbit := Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) he))
  simp only [Binary.factor,Binary.coeff,hbit,Binary.val,Bool.false_eq_true,if_false]

#print axioms drop_zero
#print axioms modular
#print axioms stripe
end
end RectangularH3.Split26.Pair39.Ghost

