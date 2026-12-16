import Stripe44
import BinaryTangent

/-! Decode one output bit from a packed stripe. The small-prime
minor lifting theorem gives the same integer grid and literal
three-arm tangent test as in the unconsolidated binary checker. -/
namespace RectangularH3.Binary.Stripe
variable {a b c r n : Nat} {d : Data}

theorem index_bound (v : TensorIndex a b c) : index v < a*b*c := by
  rcases v with ⟨i,j,k⟩
  have h : i.val*b+j.val<a*b := by
    have h₁ := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at h₁
    omega
  have h₂ := Nat.mul_le_mul_right c h
  rw [Nat.succ_mul] at h₂
  change (i.val*b+j.val)*c+k.val<a*b*c
  omega

theorem plain (i j k e t : Nat) (H : maskOK d n c r=true)
    (ht : t<r) (hk : k<c) (he : e<n) (a b : Nat) :
    bit (block d a b n i j t) (n*k+e)=
      bit (FastBinary.word d.u a t i) e * (val (coeff d.y b t j) * val (coeff d.z c t k)) +
      val (coeff d.x a t i) * (bit (FastBinary.word d.v b t j) e * val (coeff d.z c t k)) +
      val (coeff d.x a t i) * (val (coeff d.y b t j) * bit (d.w.at t) (n*k+e)) := by
  have h (w : Nat) : bit (d.mask.at t*(w%2^n)) (n*k+e)=
      bit w e * val (coeff d.z c t k) := by
    rw [bit,scale_bit H ht hk he]
    cases coeff d.z c t k <;> simp [bit,val]
  dsimp only [block]
  rw [bit_xor,bit_xor]
  cases coeff d.x a t i <;> cases coeff d.y b t j <;> simp [h,val,bit_zero]

def response (d : Data) (a b c r : Nat) :
    Matrix (ArmIndex a b c r) (TensorIndex a b c) F :=
  fun (t,s) l => match s with
    | .inl i => bit (FastBinary.word d.u a t i) (index l)
    | .inr (.inl j) => bit (FastBinary.word d.v b t j) (index l)
    | .inr (.inr k) => bit (d.w.at t) (a*b*c*k+index l)

theorem identity (H : check d a b c r=true) :
    tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c) *
      response d a b c r = 1 := by
  rw [check,Bool.and_eq_true] at H
  ext ⟨i,j,k⟩ l
  let q := fun v : ArmIndex a b c r => response d a b c r v l
  change (tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c)).mulVec q
    (i,j,k) = _
  rw [tangentMatrix_action,Matrix.one_apply]
  have h : accum (block d a b (a*b*c) i j) r=pack (a*b*c) (unit (a*b*c) b c i j) 0 c :=
    eq_of_beq (checked (checked H.2 i i.isLt) j j.isLt)
  calc
    _ = bit (accum (block d a b (a*b*c) i j) r) (a*b*c*k+index l) := by
      rw [bit_accum]
      apply Finset.sum_congr rfl
      intro t _
      exact (plain i j k (index l) t H.1 t.isLt k.isLt (index_bound l) a b).symm
    _ = _ := by
      rw [h,bit,target_bit k.isLt (index_bound l)]
      change val (decide (index (i,j,k)=index l)) = _
      simp [val,index_injective.eq_iff]

theorem stripe_grid (hp : 0<a*b*c) (H : check d a b c r=true) :
    GridSpan a b c r := by
  have h := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,identity H⟩
  exact grid_of_mod_tangent_of_modulus_le (p:=2) (by omega) _ _ _ h

#print axioms identity
#print axioms stripe_grid
end RectangularH3.Binary.Stripe
