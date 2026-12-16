import DoubledPlateauTails

/-! Universal last-plateau seeds for gaps one to four below the
diagonal. The even-first proof retains the integer remainder, rather
than imposing a divisibility condition on the double owner budget. -/
namespace RectangularH3.SubmissionWave21.DoubledPlateau
open ShortPlateau

theorem odd_near_four {a q b : ℕ} (ha : 7≤a) (hp : a%2=1) (h1 : 1≤q) (h4 : q≤4) :
    let u := a-q-2
    let e := ((a-1)/2)*(a+u-2)
    e≤b → b%2=e%2 → GridSpan a b (b+u) (expected a b (b+u)) := by
  intro u e hb hbp
  let t := a-1
  have ht : 3≤t := by dsimp [t]; omega
  have hA : a=t+1 := by dsimp [t]; omega
  have hU : 0<u := by dsimp [u]; omega
  have hG : u+2<a := by dsimp [u]; omega
  have hD : D a u=q := by unfold D u; omega
  have het : e=(t/2)*J a u := rfl
  have ht' : 2*(t/2)=t := by dsimp [t]; omega
  have he : a≤e := by
    have hJ : a-1≤J a u := by unfold J; omega
    have h := Nat.mul_le_mul (show 2≤t/2 by omega) hJ
    rw [←het] at h
    omega
  have hB : 2*1*e=t*J a u := by
    rw [het,show 2*1*(t/2*J a u)=(2*(t/2))*J a u by ring,ht']
  exact doubled_budget_tail (by omega) he hU hG hA ht hB.le
    (by rw [hD,←hB]; omega) (.inl (by dsimp [t]; omega)) hb hbp

theorem even_near_two {a q b : ℕ} (ha : 6≤a) (hp : a%2=0) (h1 : 1≤q) (h2 : q≤2) :
    let u := a-q-2
    let e := ((a-2)*(a+u-2))/4
    e≤b → b%2=e%2 → GridSpan a b (b+u) (expected a b (b+u)) := by
  intro u e hb hbp
  let t := a-2
  let p := t*J a u
  have heP : e=p/4 := rfl
  have ht : 4≤t := by dsimp [t]; omega
  have htP : t%2=0 := by dsimp [t]; omega
  have hA : a=t+2 := by dsimp [t]; omega
  have hU : 0<u := by dsimp [u]; omega
  have hG : u+2<a := by dsimp [u]; omega
  have hD : D a u=q := by unfold D u; omega
  have hJ : a≤J a u := by unfold J u; omega
  have he : a≤e := by
    have h : 4*a≤p := Nat.mul_le_mul ht hJ
    omega
  have hp₂ : p%2=0 := by unfold p; rw [Nat.mul_mod,htP]; simp
  have hc : p%4+2*q≤4 := by
    by_cases hq : q=2
    · have hJP : J a u%2=0 := by unfold J u; omega
      have hT : t=2*(t/2) := by omega
      have hJ' : J a u=2*(J a u/2) := by omega
      have h4D : 4∣p := by
        use (t/2)*(J a u/2)
        unfold p
        calc
          t*J a u = (2*(t/2))*(2*(J a u/2)) := by rw [←hT,←hJ']
          _ = 4*((t/2)*(J a u/2)) := by ring
      have hzero := Nat.mod_eq_zero_of_dvd h4D
      omega
    · omega
  exact doubled_budget_tail (by omega) he hU hG hA (by omega)
    (by change 2*2*e≤p; omega)
    (by rw [hD]; change p+2*q≤2*2*e+4; omega) (.inl htP) hb hbp

#print axioms odd_near_four
#print axioms even_near_two
end RectangularH3.SubmissionWave21.DoubledPlateau
