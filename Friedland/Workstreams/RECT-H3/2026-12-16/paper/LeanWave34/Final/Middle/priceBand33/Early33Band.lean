import Early33Divisible

/-! Every small divisor of the first axis gives an actual nonempty
rank plateau, uniformly in the second axis. No ceiling test remains
in the hypotheses of the endpoint theorem. -/
namespace RectangularH3.Middle33

def residue33 (a b k : ℕ) := a+(b-2)*k
def endpoint33 (a b k : ℕ) :=
  (a*b-residue33 a b k)*L a b / residue33 a b k

theorem cauchy33 {a b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hks : k*k ≤ a) :
    residue33 a b k * residue33 a b k ≤ a*b*L a b := by
  let x := b-2
  have hL : L a b = a+x := by unfold L x;omega
  have hR : residue33 a b k = a+x*k := rfl
  have h : (a+x*k)*(a+x*k) + a*x*(k-1)*(k-1) = (a+x*(k*k))*(a+x) := by
    have he : k-1+1=k := by omega
    calc
      _ = (a+x*(k-1+1))*(a+x*(k-1+1)) + a*x*(k-1)*(k-1) := by rw [he]
      _ = (a+x*((k-1+1)*(k-1+1)))*(a+x) := by ring
      _ = _ := by rw [he]
  have hB : x*a+2*a=a*b := by
    rw [←Nat.add_mul,show x+2=b by unfold x;omega,Nat.mul_comm]
  have hc := Nat.mul_le_mul_left x hks
  have hm : a+x*(k*k)≤a*b := by omega
  rw [hR,hL]
  exact (Nat.le.intro h).trans (Nat.mul_le_mul_right _ hm)

theorem endpoint_spec33 {a b k : ℕ} (ha : 4≤a) (hb : a≤b)
    (hk : 2≤k) (hks : k*k≤a) :
    Strict a b (endpoint33 a b k) ∧
    deficit a b (endpoint33 a b k) = residue33 a b k := by
  let d := residue33 a b k
  let r := a*b-d
  let c := r*L a b/d
  have hp : 0<d := by unfold d residue33;omega
  have hl : L a b+2 ≤ d := by
    have h := Nat.mul_le_mul_left (b-2) hk
    unfold d residue33 L
    omega
  have hr : d+d≤a*b := by
    have hx : 2*k≤a := (Nat.mul_le_mul_right k hk).trans hks
    have hy : (b-2)*(2*k) ≤ (b-2)*a := Nat.mul_le_mul_left _ hx
    have he : (b-2)*a+2*a=a*b := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤b),Nat.mul_comm]
    rw [show (b-2)*(2*k)=(b-2)*k+(b-2)*k by ring] at hy
    unfold d residue33
    omega
  have hdr : d≤r := by unfold r;omega
  have he : r+d=a*b := Nat.sub_add_cancel (by omega)
  have hL : L a b≤c := (Nat.le_div_iff_mul_le hp).mpr
    (by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ hdr)
  have hc : d*c≤r*L a b := Nat.mul_div_le _ _
  have hR : c≤r := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact hc.trans (by rw [Nat.mul_comm d r];exact Nat.mul_le_mul_left r (by omega))
  have hupper : Upper a b+L a b+1=a*b := by
    have h : L a b = (a-1)+(b-1) := by unfold L;omega
    calc
      _ = ((a-1)+1)*((b-1)+1) := by rw [h];unfold Upper;ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤a),Nat.sub_add_cancel (by omega : 1≤b)]
  have hbc : b<c := by unfold L at hL;omega
  have hs : Strict a b c := ⟨ha,hb,hbc,by omega⟩
  have hfloor : d≤c+L a b := by
    have hsq : d*d≤a*b*L a b := cauchy33 (by omega) hk hks
    rw [←he,Nat.add_mul] at hsq
    have hm := Nat.mod_lt (r*L a b) hp
    have hd : r*L a b%d+d*c=r*L a b := Nat.mod_add_div _ _
    apply Nat.le_of_not_gt
    intro bad
    have bad' := Nat.mul_le_mul_left d (show c+L a b+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at bad'
    omega
  have heq : expected a b c=r := by
    apply (critical_plateau (by omega : 2≤a+b) (by omega : 0<r)
      (by omega) (by omega : 0<L a b+c)).mpr
    rw [show a*b-r=d by omega]
    have hm := Nat.mod_lt (r*L a b) hp
    have hd : r*L a b%d+d*c=r*L a b := Nat.mod_add_div _ _
    have hrL : (r-1)*L a b+L a b=r*L a b := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,hc⟩
  refine ⟨hs,?_⟩
  change a*b-expected a b c=d
  omega

theorem grid_for_all_small_divisors33 {a b k : ℕ} (ha : 4≤a) (hb : a≤b)
    (hk : 2≤k) (hks : k*k≤a) (hd : k ∣ a) :
    GridSpan a b (endpoint33 a b k) (a*b-residue33 a b k) := by
  obtain ⟨hs,he⟩ := endpoint_spec33 ha hb hk hks
  have hw := swapped_divisible_grid hs (by omega : 0<k) hd he
  have hlt := (expected_pos_lt_product hs).2
  unfold deficit at he
  rwa [show a*b-residue33 a b k=expected a b (endpoint33 a b k) by omega]

#print axioms endpoint_spec33
#print axioms grid_for_all_small_divisors33
end RectangularH3.Middle33
