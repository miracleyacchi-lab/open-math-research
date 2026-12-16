import ShortDirectSeeds

namespace RectangularH3.ShortPlateau

theorem all_widths_direct_bounded {a u b : ℕ} (hu : u+2<a) (hb : a≤b)
    (seeds : ∀ e t, (e=a ∨ e=a+1) → e%2=b%2 → t≤expected a e (e+u) →
      0 < slope a e u t →
      let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
      e+2*j≤b → expected a (e+2*j) (e+2*j+u)=t+a*j → SpanAt a (e+2*j) (e+2*j+u))
    (lift : ∀ w, a≤w → expected a (w+2) (w+2+u)=expected a w (w+u)+a →
      SpanAt a w (w+u) → SpanAt a (w+2) (w+2+u)) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  let e := a+(b-a)%2
  let k := (b-a)/2
  have he : a≤e := by dsimp [e]; omega
  have he' : e=a ∨ e=a+1 := by dsimp [e]; omega
  have hb' : b=e+2*k := by dsimp [e,k]; omega
  obtain ⟨t,ht,ht',hk,hR⟩ := direct_seed (e:=e) (k:=k) hu he
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  change j≤k at hk
  have hep : e%2=b%2 := by omega
  have hw : e+2*j≤b := by omega
  have hseed : SpanAt a (e+2*j) (e+2*j+u) :=
    seeds e t he' hep ht ht' hw (hR j le_rfl hk)
  have hall (m : ℕ) (hm : j+m≤k) : SpanAt a (e+2*(j+m)) (e+2*(j+m)+u) := by
    induction m with
    | zero => simpa using hseed
    | succ m ih =>
      have hj : j+m≤k := by omega
      have hw' : e+2*(j+(m+1))=e+2*(j+m)+2 := by omega
      have hA := hR (j+m) (by omega) hj
      have hB := hR (j+(m+1)) (by omega) hm
      have hs : expected a (e+2*(j+m)+2) (e+2*(j+m)+2+u) =
          expected a (e+2*(j+m)) (e+2*(j+m)+u)+a := by
        rw [hw'] at hB
        rw [hA,hB,show j+(m+1)=(j+m)+1 by omega,Nat.mul_add,Nat.mul_one]
        omega
      rw [hw']
      exact lift _ (by omega) hs (ih hj)
  have hw := hall (k-j) (by omega)
  rw [show j+(k-j)=k by omega,← hb'] at hw
  exact grid_of_complex hw

#print axioms all_widths_direct_bounded
end RectangularH3.ShortPlateau
