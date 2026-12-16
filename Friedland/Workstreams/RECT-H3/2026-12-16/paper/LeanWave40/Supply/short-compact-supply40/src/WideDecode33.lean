import WideDetect33

/-! Normalize the t ordinary nodes and m poles. Each diagonal arm then
fixes the last row; one edge per pole and noninitial column propagates
its residue. This is a statement about the exact dual equations. -/
namespace RectangularH3.Wide29.Poles
open scoped BigOperators
noncomputable section

variable {b m c : ℕ}
abbrev A (m : ℕ) := Fin (m+1) ⊕ Fin 1
abbrev ArrayT (m b c : ℕ) := A m × Fin b × Fin c → ℂ
abbrev VT (b m : ℕ) := Nodes b m → Fin (m+1) → ℂ
abbrev WT (b m : ℕ) := Nodes b m → Fin b → ℂ

def originFrame (m : ℕ) (hb : 0<b) : Fin (m+1) ↪ Nodes b m :=
  extend (.inl (origin hb)) (poles b m) (by intro j; simp)

theorem frame_succ (hb : 0<b) (s : Fin m) :
    originFrame m hb s.succ = .inr s :=
  extend_succ (.inl (origin hb)) (poles b m) (by intro j; simp) s

theorem frame_zero (m : ℕ) (hb : 0<b) :
    originFrame m hb 0 = .inl (origin hb) :=
  by
    change Fin.cons (α:=fun _ : Fin (m+1) => Nodes b m) (.inl (origin hb)) (poles b m) 0 = _
    simp

theorem pole_law {V : VT b m} {hb : 0<b} (hs : Standard V (originFrame m hb))
    (s : Fin m) (i : Fin (m+1)) : V (.inr s) i = if s.succ=i then 1 else 0 := by
  have h := hs s.succ i
  rwa [frame_succ] at h

theorem root_law {V : VT b m} {hb : 0<b} (hs : Standard V (originFrame m hb))
    (i : Fin (m+1)) : V (.inl (origin hb)) i = if 0=i then 1 else 0 := by
  have h := hs 0 i
  rwa [frame_zero] at h

theorem first_nonzero {V : VT b m} {hb : 0<b} (hf : Full V)
    (hs : Standard V (originFrame m hb)) (j : Fin b) : V (.inl j) 0 ≠ 0 := by
  by_cases hj : j=origin hb
  · rw [hj,root_law hs];simp
  · apply outside hf hs _ 0
    intro i
    cases i using Fin.cases with
    | zero => rw [frame_zero]; exact fun h => hj (Sum.inl.inj h).symm
    | succ r => rw [frame_succ]; simp

theorem pole_nonzero {W : WT b m} (hf : Full W) (hs : Standard W (mainNodes b m))
    (s : Fin m) (j : Fin b) : W (.inr s) j ≠ 0 :=
  outside hf hs (by intro i;simp) j

def coeff (hb : 0<b) (V : VT b m) (W : WT b m) (T : ArrayT m b c) :
    Nodes b m → Fin c → ℂ
  | .inl j,k => T (.inl 0,j,k)/V (.inl j) 0
  | .inr s,k => T (.inl s.succ,origin hb,k)/W (.inr s) (origin hb)

def Diag (hb : 0<b) (V : VT b m) (T : ArrayT m b c) : Prop :=
  ∀ j k, T (.inr 0,j,k) = if j=origin hb then 0 else T (.inl 0,j,k)/V (.inl j) 0

def Edge (hb : 0<b) (V : VT b m) (W : WT b m) (T : ArrayT m b c) : Prop :=
  ∀ (s : Fin m) (j : Fin b) (k : Fin c), j≠origin hb →
    T (.inl s.succ,j,k) - V (.inl j) s.succ * T (.inr 0,j,k) =
      W (.inr s) j * (T (.inl s.succ,origin hb,k) / W (.inr s) (origin hb))

theorem extracted {V : VT b m} {W : WT b m} {hb : 0<b}
    (hv : Full V) (hw : Full W) (hs : Standard V (originFrame m hb))
    (ht : Standard W (mainNodes b m)) (T : ArrayT m b c)
    (hd : Diag hb V T) (he : Edge hb V W T)
    (i : Fin (m+1)) (j : Fin b) (k : Fin c) :
    T (.inl i,j,k) = decode V W (coeff hb V W T) i j k := by
  have main (l j : Fin b) : W (.inl l) j=if l=j then 1 else 0 := ht l j
  unfold decode
  rw [Fintype.sum_sum_type]
  have hmain :
      ∑ l : Fin b, coeff hb V W T (.inl l) k * V (.inl l) i * W (.inl l) j =
        coeff hb V W T (.inl j) k * V (.inl j) i := by
    simp [main,mul_ite]
  rw [hmain]
  cases i using Fin.cases with
  | zero =>
    simp [pole_law hs,coeff,div_mul_cancel₀ _ (first_nonzero hv hs j)]
  | succ s =>
    have hpole :
        ∑ u : Fin m, coeff hb V W T (.inr u) k * V (.inr u) s.succ * W (.inr u) j =
          coeff hb V W T (.inr s) k * W (.inr s) j := by
      simp [pole_law hs,mul_ite,ite_mul]
    rw [hpole]
    by_cases hj : j=origin hb
    · rw [hj]
      simp [root_law hs,Ne.symm (Fin.succ_ne_zero s),coeff,div_mul_cancel₀ _ (pole_nonzero hw ht s (origin hb))]
    · have h := he s j k hj
      rw [hd,if_neg hj] at h
      rw [sub_eq_iff_eq_add] at h
      rw [h,add_comm]
      simp only [coeff]
      ring

#print axioms first_nonzero
#print axioms pole_nonzero
#print axioms extracted
end
end RectangularH3.Wide29.Poles
