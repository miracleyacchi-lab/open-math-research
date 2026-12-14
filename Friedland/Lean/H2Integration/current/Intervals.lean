import AnchorTable
namespace ResearchVerification.Friedland.SquareH2.Additional

def startWidth : ℕ → ℕ
  | 8 => 33
  | 9 => 28
  | 10 => 24
  | 11 => 23
  | 12 => 25
  | 13 => 23
  | 14 => 21
  | 15 => 26
  | 16 => 20
  | 17 => 35
  | 18 => 21
  | 19 => 23
  | 20 => 20
  | 21 => 23
  | 22 => 25
  | 23 => 23
  | a => a

theorem bounds : ∀ j, startWidth (nextPair j).1 ≤ (nextPair j).2 := by decide +kernel

theorem least_dimension : ∀ j, 5760 ≤ (nextPair j).1*((nextPair j).2*(nextPair j).2) := by
  decide +kernel

theorem initial_of_width (P : ℕ → ℕ → Prop)
    (width : ∀ a m, 8 ≤ a → a ≤ m →
      (∀ i, (Fixed74.pair i).1 = a → (Fixed74.pair i).2 ≤ m → P a (Fixed74.pair i).2) → P a m)
    (h5508 : P 17 18) (h4335 : P 15 17) (h4536 : P 14 18) (h5600 : P 14 20)
    (h5290 : P 10 23) (h5200 : P 13 20) (h4400 : P 11 20) (h4693 : P 13 19)
    (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) (hs : m < startWidth a) : P a m := by
  apply width a m ha hm
  let R := fun b n => b=a → n≤m → P a n
  have hR (b n) (h : P b n) : R b n := fun he _ => he ▸ h
  apply (drop R (hR _ _ h5508) (hR _ _ h4335) (hR _ _ h4536) (hR _ _ h5600)
    (hR _ _ h5290) (hR _ _ h5200) (hR _ _ h4400) (hR _ _ h4693)).mpr
  intro j he hl
  have hb := bounds j
  rw [he] at hb
  omega
#print axioms initial_of_width
end ResearchVerification.Friedland.SquareH2.Additional
