import EchoForestRoute39

/-! Use only the least number of packets. This removes the artificial
lower bound on the number of packets that may be discarded. All
quantities, including the admissible total cost R, are integers. -/
namespace RectangularH3.Wide29.Forest39.Flow
variable {s j b c n l h δ k : ℕ}

theorem floor_payout (hc : 0<c) (hl : 2≤l) (hh : l≤h)
    (low : k*l≤c) (step : (k+1)*l≤k*h+1) (maxi : c≤n*h) :
    ∃ x, x*l≤c ∧ c≤x*h ∧ x≤n := by
  let y := (c-1)/h
  have t : 0<h := by omega
  have hy : y*h+(c-1)%h=c-1 := by rw [Nat.mul_comm y h];exact Nat.div_add_mod _ _
  have ht := Nat.mod_lt (c-1) t
  refine ⟨y+1,?_,by rw [Nat.succ_mul];omega,?_⟩
  · by_cases e : y<k
    · exact (Nat.mul_le_mul_right _ e).trans low
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show k≤y by omega)
    have zy := Nat.mul_le_mul_left z hh
    have : (y+1)*l≤y*h+1 := by
      rw [hz,show k+z+1=k+1+z by omega,Nat.add_mul (k+1) z,Nat.add_mul k z]
      omega
    omega
  · by_contra! he
    have := Nat.mul_le_mul_right h (show n≤y by omega)
    omega

theorem accept (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ) (hl : 2≤l)
    (hh : l≤h) (hw : h≤b+s) (hc : δ*h≤b+s)
    (lo : k*l≤c) (step : (k+1)*l≤k*h+1)
    (limit : c≤(expected (s+2) b c-j*c)*h)
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,_,_⟩ := Joint38.actual H ht he
  have hb := H.ordered₂
  obtain ⟨x,low,high,pay⟩ := floor_payout (by omega) hl hh lo step limit
  have : 0<x := by
    by_contra! e
    rw [show x=0 by omega,Nat.zero_mul] at high
    omega
  exact assigned hj ht hr hl hh hw hc low high (by omega) (fun q hq _ => G q hq)

theorem one (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+1) (hl : 2≤l)
    (lo : k*l≤c) (step : (k+1)*l≤k*(b+s)+1)
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨_,hv,_⟩ := Joint38.actual H ht he
  rw [Nat.add_mul,Nat.one_mul,show j*(b+s)*c=j*c*(b+s) by ring] at hv
  have hh : l≤b+s := by
    rw [Nat.succ_mul] at step
    by_contra! e
    have := Nat.mul_le_mul_left k e.le
    omega
  apply accept H hj ht he hl hh le_rfl (by rw [Nat.one_mul]) lo step _ G
  rw [Nat.sub_mul];omega

#print axioms floor_payout
#print axioms accept
#print axioms one
end RectangularH3.Wide29.Forest39.Flow
