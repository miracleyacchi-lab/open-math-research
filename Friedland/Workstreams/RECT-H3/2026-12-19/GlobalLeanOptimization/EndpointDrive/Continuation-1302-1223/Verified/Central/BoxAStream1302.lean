import BoxANumeric1302
namespace RectangularH3.Backwards107

def boxAFastEligible1302 (a b r : Nat) : Bool :=
  (0 : Nat).blt r && r.blt (a*b) && r.ble 1343 &&
    (boxANumLo1302 a b r).ble (boxANumHi1302 a b r) &&
    (a+b-2+5).ble (boxANumHi1302 a b r) && (3*b).blt (a*b-r)

def boxAFastPremise1302 (a b r tag : Nat) : Bool :=
  (tag==1 && ((2*r%a==0) || (2*r%b==0))) ||
  (tag==2 && (4*(a*b-r-(a+b-2))).ble (5*(a+b-2))) ||
  (tag==3 && (2*(a+b-2)).ble (boxANumHi1302 a b r+5)) ||
  ((4 : Nat).ble tag && tag.ble 9)

theorem boxAFastEligible_eq1302 (a b r : Nat) :
    boxAFastEligible1302 a b r=boxANumEligible1302 a b r := by
  apply Bool.eq_iff_iff.mpr
  simp [boxAFastEligible1302,boxANumEligible1302, and_assoc]

theorem boxAFastPremise_eq1302 (a b r tag : Nat) :
    boxAFastPremise1302 a b r tag=boxANumPremise1302 a b r tag := by
  apply Bool.eq_iff_iff.mpr
  simp [boxAFastPremise1302,boxANumPremise1302, or_assoc]

/-- Same source nibbles, consumed once from low to high. No alternative
tag, oracle, or discarded eligible index. -/
def boxAStream1302 (a b : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, r, code =>
    if (!boxAFastEligible1302 a b r || boxAFastPremise1302 a b r (code%16)) then
      boxAStream1302 a b n (r+1) (code >>> 4)
    else false

def boxAStreamWidth1302 (a b code : Nat) : Bool :=
  boxAStream1302 a b (min 1344 (a*b)) 0 code

theorem boxAStream_range_eq1302 (a b full n r : Nat) :
    boxAStream1302 a b n r (full >>> (4*r)) =
      (List.range' r n).all (fun u =>
        !boxANumEligible1302 a b u || boxANumPremise1302 a b u ((full >>> (4*u))%16)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have hshift : (full >>> (4*r)) >>> 4 = full >>> (4*(r+1)) := by
      rw [Nat.mul_succ, Nat.shiftRight_add]
    simp only [boxAStream1302, List.range'_succ, List.all_cons, hshift, ih, boxAFastEligible_eq1302, boxAFastPremise_eq1302]
    cases h : (!boxANumEligible1302 a b r || boxANumPremise1302 a b r ((full >>> (4*r))%16)) <;> simp

theorem boxAStream_width_eq1302 (a b code : Nat) :
    boxAStreamWidth1302 a b code=boxANumWidth1302 a b code := by
  simpa [boxAStreamWidth1302,boxANumWidth1302,List.range_eq_range'] using
    boxAStream_range_eq1302 a b code (min 1344 (a*b)) 0

#print axioms boxAFastEligible_eq1302
#print axioms boxAFastPremise_eq1302
#print axioms boxAStream_range_eq1302
#print axioms boxAStream_width_eq1302
end RectangularH3.Backwards107
