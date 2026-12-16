import PacketBinExtract

/-!
# Last-position markers for a layout of ordinary and derivative blocks

Blocks may be permuted. Apart from the ordinary block, only the first
block needs maximal width. Exponents decrease with marker positions.
-/
namespace RectangularH3.Packet.Bin

noncomputable section
variable {m n : ℕ}

structure Layout (m n : ℕ) where
  ord : Fin n
  w : Fin n → ℕ
  u : ℕ
  A : Fin n → Fin m
  pos : ∀ j, 0 < w j
  lower : ∀ j, w j ≤ (A j).val+1
  size : ∀ j, j ≠ ord → w j ≤ u
  first : ∀ j, j ≠ ord → w ord+u ≤ (A j).val+1
  apart : ∀ j h, A j < A h → (A j).val+w h ≤ (A h).val
  inject : Function.Injective A

variable {t : Fin m → ℂ} (L : Layout m n) (M : Markers t)

def Layout.p (j : Fin n) : ℕ := if j=L.ord then 0 else m-(L.A j).val

theorem Layout.p_inj : Function.Injective L.p := by
  intro i j h
  by_contra hne
  have h₁ := L.inject.ne hne
  simp only [Layout.p] at h
  split_ifs at h <;> omega

def Layout.slot (j : Fin n) (x : ℕ) : Fin m :=
  down (L.A j) (L.w j - 1 - x)

theorem Layout.slot_val (j : Fin n) (x : ℕ) (hx : x < L.w j) :
    (L.A j).val - (L.slot j x).val = L.w j - 1 - x := by
  have h := L.lower j
  simp only [Layout.slot,down]
  omega

def test (j : Fin n) (i : Fin m) (Y : Fin m → ℂ) : ℂ :=
  if j=L.ord then Y i else M.read (L.A j) L.u (t i) Y

def block (j : Fin n) (x : ℕ) : Fin m → ℂ :=
  if j=L.ord then (fun l => (t l)^x) else M.inv (L.slot j x)

def Layout.shift (j : Fin n) : ℕ := if j=L.ord then 0 else L.u-L.w j

theorem block_self (j : Fin n) (x : ℕ) (hx : x < L.w j) (i : Fin m) :
    test L M j i (block L M j x) = (t i)^(L.shift j) * (t i)^x := by
  by_cases hj : j=L.ord
  · simp only [test,block,Layout.shift,if_pos hj,pow_zero,one_mul]
  have hm := L.first j hj
  have hu := L.size j hj
  have hk : (L.slot j x).val ≤ (L.A j).val := Nat.sub_le _ _
  simp only [test,block,Layout.shift,if_neg hj]
  rw [M.read_inv _ _ _ (by omega),L.slot_val _ _ hx,if_pos ⟨hk,by omega⟩,← pow_add]
  congr 1
  omega

theorem block_earlier (j h : Fin n) (hle : L.p h < L.p j) (x : ℕ)
    (hx : x < L.w h) (i : Fin m) : test L M j i (block L M h x) = 0 := by
  have hj : j ≠ L.ord := by intro he; simp [Layout.p,he] at hle
  have hm := L.first j hj
  simp only [test,if_neg hj,block]
  by_cases hh : h=L.ord
  · have hw := L.lower h
    rw [if_pos hh]
    subst h
    exact M.read_low _ ⟨x,by omega⟩ _ (by dsimp; omega) _
  rw [if_neg hh,M.read_inv _ _ _ (by omega)]
  have ha : L.A j < L.A h := by
    simp only [Layout.p,if_neg hj,if_neg hh] at hle
    omega
  have hs := L.apart _ _ ha
  have ha' : (L.A j).val < (L.slot h x).val := by
    simp only [Layout.slot,down]
    omega
  exact if_neg (by omega)

end
#print axioms block_self
#print axioms block_earlier
end RectangularH3.Packet.Bin
