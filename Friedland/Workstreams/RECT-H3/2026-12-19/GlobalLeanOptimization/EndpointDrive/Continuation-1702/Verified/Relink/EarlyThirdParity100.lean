import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact local parity tables and pointwise width/demand bounds of
THIRD_GAP §3. All subtractions in the physical count are natural before
the original signed demand is formed. -/
namespace RectangularH3.EarlyTransport46

def thirdDemand100 (b c R prev cur : ℕ) : ℤ :=
  (((b-cur)*(c-(cur+prev)) : ℕ) : ℤ) - ((R-cur-prev : ℕ) : ℤ)

theorem third_demand_eval100 {b c R u v K e : ℕ}
    (hK : b-v=K) (he : c-(v+u)=e) (hR : u+v≤R) :
    thirdDemand100 b c R u v = (K:ℤ)*e - R + v + u := by
  unfold thirdDemand100
  have hv : v ≤ R := by omega
  have hu : u ≤ R-v := by omega
  rw [hK,he,Nat.cast_mul,Nat.cast_sub hu,Nat.cast_sub hv]
  ring

theorem third_even_table100 {a m h u v : ℕ} (ha : 2≤a) (hm : 1≤m)
    (hR : u+v≤a*m+h) :
    let X := thirdDemand100 (2*m) (a+2*m+1) (a*m+h) u v
    (u=m → v=m+1 → X=2*(m:ℤ)-a-h+1) ∧
    (u=m+1 → v=m → X=2*(m:ℤ)-h+1) ∧
    (u=m+1 → v=m+1 → X=(m:ℤ)-a-h+3) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro hu hv
    subst u
    subst v
    have he := third_demand_eval100 (b:=2*m) (c:=a+2*m+1) (K:=m-1) (e:=a)
      (u:=m) (v:=m+1) (by omega) (by omega) hR
    rw [he,Nat.cast_sub hm]
    push_cast
    ring
  · intro hu hv
    subst u
    subst v
    have he := third_demand_eval100 (b:=2*m) (c:=a+2*m+1) (K:=m) (e:=a)
      (u:=m+1) (v:=m) (by omega) (by omega) hR
    rw [he]
    push_cast
    ring
  · intro hu hv
    subst u
    subst v
    have he := third_demand_eval100 (b:=2*m) (c:=a+2*m+1) (K:=m-1) (e:=a-1)
      (u:=m+1) (v:=m+1) (by omega) (by omega) hR
    rw [he,Nat.cast_sub hm,Nat.cast_sub (show 1≤a by omega)]
    push_cast
    ring

theorem third_odd_table100 {a m h u v : ℕ} (ha : 2≤a) (hm : 1≤m)
    (hR : u+v≤a*(m+1)+h) :
    let X := thirdDemand100 (2*m+1) (a+2*m+2) (a*(m+1)+h) u v
    (u=m+1 → v=m+1 → X=2*(m:ℤ)-a-h+2) ∧
    (u=m+1 → v=m+2 → X=(m:ℤ)-2*a-h+4) ∧
    (u=m+2 → v=m+1 → X=(m:ℤ)-a-h+3) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro hu hv
    subst u
    subst v
    have he := third_demand_eval100 (b:=2*m+1) (c:=a+2*m+2) (K:=m) (e:=a)
      (u:=m+1) (v:=m+1) (by omega) (by omega) hR
    rw [he]
    push_cast
    ring
  · intro hu hv
    subst u
    subst v
    have he := third_demand_eval100 (b:=2*m+1) (c:=a+2*m+2) (K:=m-1) (e:=a-1)
      (u:=m+1) (v:=m+2) (by omega) (by omega) hR
    rw [he,Nat.cast_sub hm,Nat.cast_sub (show 1≤a by omega)]
    push_cast
    ring
  · intro hu hv
    subst u
    subst v
    have he := third_demand_eval100 (b:=2*m+1) (c:=a+2*m+2) (K:=m) (e:=a-1)
      (u:=m+2) (v:=m+1) (by omega) (by omega) hR
    rw [he,Nat.cast_sub (show 1≤a by omega)]
    push_cast
    ring

theorem third_even_pointwise100 {a m h u v : ℕ}
    (ha : 25≤a) (hm : 3*a≤m) (hh : 4*h≤3*a)
    (hu : u=m ∨ u=m+1) (hv : v=m ∨ v=m+1)
    (hdeg : 2*m+1≤u+v) (hR : u+v≤a*m+h) :
    let X := thirdDemand100 (2*m) (a+2*m+1) (a*m+h) u v
    a-1 ≤ (a+2*m+1)-(v+u) ∧ m-1 ≤ 2*m-v ∧
      (m:ℤ) ≤ 4*X ∧ X ≤ 2*(m:ℤ)+3 := by
  have H := third_even_table100 (by omega : 2≤a) (by omega : 1≤m) hR
  dsimp only at H ⊢
  refine ⟨by omega,by omega,?_⟩
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · omega
  · rw [H.1 hu hv]
    omega
  · rw [H.2.1 hu hv]
    omega
  · rw [H.2.2 hu hv]
    omega

theorem third_odd_pointwise100 {a m h u v : ℕ}
    (ha : 25≤a) (hm : 3*a≤m) (hh : 4*h≤a)
    (hu : u=m+1 ∨ u=m+2) (hv : v=m+1 ∨ v=m+2)
    (hdeg : u+v≤2*m+3) (hR : u+v≤a*(m+1)+h) :
    let X := thirdDemand100 (2*m+1) (a+2*m+2) (a*(m+1)+h) u v
    a-1 ≤ (a+2*m+2)-(v+u) ∧ m-1 ≤ 2*m+1-v ∧
      (m:ℤ) ≤ 4*X ∧ X ≤ 2*(m:ℤ)+3 := by
  have H := third_odd_table100 (by omega : 2≤a) (by omega : 1≤m) hR
  dsimp only at H ⊢
  refine ⟨by omega,by omega,?_⟩
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · rw [H.1 hu hv]
    omega
  · rw [H.2.1 hu hv]
    omega
  · rw [H.2.2 hu hv]
    omega
  · omega

#print axioms third_even_table100
#print axioms third_odd_table100
#print axioms third_even_pointwise100
#print axioms third_odd_pointwise100
end RectangularH3.EarlyTransport46
