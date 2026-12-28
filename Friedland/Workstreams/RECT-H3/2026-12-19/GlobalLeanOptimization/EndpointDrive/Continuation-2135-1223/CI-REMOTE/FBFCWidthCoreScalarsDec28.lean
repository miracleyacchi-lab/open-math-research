import Init

/- Scalar facts used by the native, existing two-receiver physical core.
   No bound on b is assumed. These statements do not assert GridSpan or an official cut. -/
namespace RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28

theorem packet_room_from_actual_core (M d : Nat)
    (h : 3 ≤ (M-3)/(d+1)) : 3*d+2 ≤ M := by
  have z : 3*(d+1) ≤ M-3 := (Nat.le_div_iff_mul_le (by omega : 0<d+1)).mp h
  omega

theorem reverse_width_from_actual_core (a b r m d M ell sg : Nat)
    (cell : r-b-d≤(b-M)*ell)
    (cash : 4*(m+1)+15*(a+30)+sg≤r-b-d) : M < b := by
  by_cases ok : M<b
  · exact ok
  · have z : b-M=0 := by omega
    rw [z,Nat.zero_mul] at cell
    omega

theorem native_degree_from_actual_width_and_low_defect (a b r m d M N ell sg : Nat)
    (cell : r-b-d≤(b-N)*ell)
    (cash : 4*(m+1)+15*(a+30)+sg≤r-b-d)
    (low : 0<2*m-b) (hM : m≤M) (hN : m≤N)
    (degree : d=M+N-b) : b-N+d=M := by
  have h : N<b := reverse_width_from_actual_core a b r m d N ell sg cell cash
  omega

theorem exact_all_native_owner_scalar_room_from_the_actual_core
    {a b r m : Nat} (M d dPrev ell sg : Fin a→Nat)
    (cnt : ∀ i, 3≤(M i-3)/(d i+1))
    (cell : ∀i, r-b-dPrev i≤(b-M i)*ell i)
    (cash : ∀i, 4*(m+1)+15*(a+30)+sg i≤r-b-dPrev i) :
    (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) :=
  ⟨fun i=>packet_room_from_actual_core (M i) (d i) (cnt i),
    fun i=>Nat.le_of_lt (reverse_width_from_actual_core a b r m (dPrev i) (M i) (ell i) (sg i) (cell i) (cash i))⟩

end RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28
