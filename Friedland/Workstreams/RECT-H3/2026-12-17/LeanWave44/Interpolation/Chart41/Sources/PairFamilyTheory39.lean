import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod


/-! Two distinct quadratic observations through s cut out the point [1:s:s²].
Two short positive shifts on a cycle of length ≥5 give a uniform scheme.
No diagonal independence is assumed. -/
namespace RectangularH3.Split26.Pair39.Discount
noncomputable section

abbrev V := Fin 3 → ℂ
def observe (s t : ℂ) (x : V) : ℂ := s*t*x 0-(s+t)*x 1+x 2
def Line (s : ℂ) (x : V) : Prop := x 1=s*x 0 ∧ x 2=s*(s*x 0)
variable {s t u : ℂ} {x y : V}

theorem obs_add (s t : ℂ) (x y : V) :
    observe s t (x+y) = observe s t x + observe s t y := by
  simp only [observe,Pi.add_apply]
  ring

theorem obs_zero (s t : ℂ) : observe s t 0 = 0 := by simp [observe]
theorem obs_flip (s t : ℂ) (v : V) : observe s t v = observe t s v := by
  rw [observe,observe,mul_comm s t,add_comm s t]

theorem Line.zero_one (h : Line s x) (hx : x 0=0) : x=0 := by
  funext k
  fin_cases k <;> simp [h.1,h.2,hx]

theorem Line.zero_two (h : Line s x) (hs : s≠0) (hx : x 1=0) : x=0 := by
  rw [h.1] at hx
  exact h.zero_one ((mul_eq_zero.mp hx).resolve_left hs)

theorem Line.zero_three (h : Line s x) (hs : s≠0) (hx : x 2=0) : x=0 := by
  rw [h.2] at hx
  exact h.zero_one ((mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hs)).resolve_left hs)

theorem two (hne : t≠u) (h : observe s t x=0) (k : observe s u x=0) :
    Line s x := by
  unfold observe at h k
  have aux : (u-t)*(x 1-s*x 0)=0 := by linear_combination h-k
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr hne.symm))
  exact ⟨hx,by linear_combination h + (s+t)*hx⟩

theorem Line.read (h : Line s x) (t u : ℂ) :
    observe t u x=(s-t)*(s-u)*x 0 := by
  rw [observe,h.2,h.1]
  ring

theorem Line.vanish (h : Line s x) (t : ℂ) : observe s t x=0 := by
  rw [h.read,sub_self,zero_mul,zero_mul]

theorem Line.kill (h : Line s x) (ht : s≠t) (hu : s≠u)
    (hz : observe t u x=0) : x=0 := by
  rw [h.read] at hz
  exact h.zero_one ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hu)))

structure Scheme (I : Type) where
  t : I → ℂ
  inj : Function.Injective t
  nz : ∀ i, t i ≠ 0
  A : Equiv.Perm I
  B : Equiv.Perm I
  diff : ∀ j, A j ≠ B j
  avoid : ∀ j k, k=A j ∨ k=B j → j≠k ∧ j≠A k ∧ j≠B k

def rot (n d i : ℕ) := if i+d<n then i+d else i+d-n

def shift {n : ℕ} (hn : 5≤n) (d : ℕ) (hd : 1≤d ∧ d≤2) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (⟨rot n d i.val, by unfold rot; split <;> omega⟩ : Fin n))
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      have hh : rot n d i.val = rot n d j.val := congrArg Fin.val h
      apply Fin.ext
      unfold rot at hh
      split_ifs at hh <;> omega))

theorem shift_avoid {n : ℕ} (hn : 5≤n) (d k : ℕ) (hd : 1≤d ∧ d≤2)
    (hk : 1≤k ∧ k≤2) (i : Fin n) :
    i ≠ shift hn d hd i ∧ i ≠ shift hn k hk (shift hn d hd i) := by
  constructor
  · intro h
    have hh : i.val = rot n d i.val := congrArg Fin.val h
    unfold rot at hh
    split_ifs at hh <;> omega
  · intro h
    have hh : i.val = rot n k (rot n d i.val) := congrArg Fin.val h
    unfold rot at hh
    split_ifs at hh <;> omega

def cycle {n : ℕ} (hn : 5≤n) : Scheme (Fin n) where
  t i := (↑(i.val+1) : ℂ)
  inj := by
    intro i j h
    have he : i.val+1=j.val+1 := Nat.cast_injective (R:=ℂ) h
    exact Fin.ext (Nat.add_right_cancel he)
  nz i := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
  A := shift hn 1 (by omega)
  B := shift hn 2 (by omega)
  diff := by
    intro i h
    have hh : rot n 1 i.val = rot n 2 i.val := congrArg Fin.val h
    unfold rot at hh
    split_ifs at hh <;> omega
  avoid := by
    intro i j h
    rcases h with rfl|rfl
    · have h₁ := shift_avoid hn 1 1 (by omega) (by omega) i
      exact ⟨h₁.1,h₁.2,(shift_avoid hn 1 2 (by omega) (by omega) i).2⟩
    · have h₁ := shift_avoid hn 2 1 (by omega) (by omega) i
      exact ⟨h₁.1,h₁.2,(shift_avoid hn 2 2 (by omega) (by omega) i).2⟩

#print axioms two
#print axioms Line.kill
#print axioms cycle
end
end RectangularH3.Split26.Pair39.Discount


/-! Arbitrarily many extra colors, each with its own reserved tag.
Every color has its own genuine first-factor coordinate and slope.
The crucial gate is a scalar cancellation, not a rank guess. -/
namespace RectangularH3.Split26.Pair39.Discount.All
noncomputable section

abbrev Color (D : Type) := Bool ⊕ D
abbrev Axis (D : Type) := Color D ⊕ Unit
abbrev Full (D : Type) := Axis D → ℂ
abbrev Owners (I D : Type) := Color D × I
abbrev Rows (I D : Type) := Owners I D ⊕ Unit
abbrev Slots (I : Type) := I ⊕ Unit

structure Data (I D : Type) where
  base : Scheme I
  spare : D → ℂ
  fresh : ∀ i d, base.t i≠spare d
  inj : Function.Injective spare

variable {I D : Type}

def natural {n : ℕ} (hn : 5≤n) (m : ℕ) : Data (Fin n) (Fin m) where
  base := cycle hn
  spare d := (↑(n+d.val+1) : ℂ)
  fresh := by
    intro i d he
    have e : i.val+1=n+d.val+1 := Nat.cast_injective (R:=ℂ) he
    omega
  inj := by
    intro i d he
    have e : n+i.val+1=n+d.val+1 := Nat.cast_injective (R:=ℂ) he
    exact Fin.ext (by omega)

def Data.goal (S : Data I D) : Color D → Equiv.Perm I
  | .inl false => S.base.A
  | .inl true => S.base.B
  | .inr _ => S.base.A

def Data.tag (S : Data I D) (i : I) : Color D → ℂ
  | .inl false => S.base.t (S.base.B i)
  | .inl true => S.base.t (S.base.A i)
  | .inr d => S.spare d

def Data.slope (S : Data I D) (i : I) (d : Color D) :=
  (S.tag i d-S.base.t (S.base.B i))/(S.base.t (S.base.A i)-S.base.t (S.base.B i))

theorem Data.tags (S : Data I D) (i : I) : Function.Injective (S.tag i) := by
  have hdiff := S.base.inj.ne (S.base.diff i)
  rintro (b|e) (c|f) h
  · cases b <;> cases c
    · rfl
    · exact (hdiff.symm h).elim
    · exact (hdiff h).elim
    · rfl
  · cases b
    · exact (S.fresh (S.base.B i) f h).elim
    · exact (S.fresh (S.base.A i) f h).elim
  · cases c
    · exact (S.fresh (S.base.B i) e h.symm).elim
    · exact (S.fresh (S.base.A i) e h.symm).elim
  · exact congrArg Sum.inr (S.inj h)

theorem Data.normalize (S : Data I D) (i : I) (d : Color D) :
    S.slope i d*(S.base.t (S.base.A i)-S.base.t (S.base.B i))=
      S.tag i d-S.base.t (S.base.B i) :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr (S.base.inj.ne (S.base.diff i)))

theorem Data.different (S : Data I D) (i : I) : Function.Injective (S.slope i) := by
  intro e d h
  apply S.tags i
  have he := S.normalize i e
  rw [h,S.normalize] at he
  linear_combination -he

theorem Data.zero (S : Data I D) (i : I) : S.slope i (.inl false)=0 := by
  rw [slope,tag,sub_self,zero_div]

theorem Data.one (S : Data I D) (i : I) : S.slope i (.inl true)=1 := by
  rw [slope,tag,div_self (sub_ne_zero.mpr (S.base.inj.ne (S.base.diff i)))]

theorem Data.separated (S : Data I D) (i : I) (d : Color D) :
    S.base.t i≠S.base.t (S.goal d i) ∧
    S.base.t i≠S.base.t (S.goal d (S.goal d i)) ∧
    S.base.t i≠S.tag (S.goal d i) d := by
  rcases d with (b | e)
  · cases b
    · obtain ⟨h,h',h''⟩ := S.base.avoid i (S.base.A i) (.inl rfl)
      exact ⟨S.base.inj.ne h,S.base.inj.ne h',S.base.inj.ne h''⟩
    · obtain ⟨h,h',h''⟩ := S.base.avoid i (S.base.B i) (.inr rfl)
      exact ⟨S.base.inj.ne h,S.base.inj.ne h'',S.base.inj.ne h'⟩
  · obtain ⟨h,h',_⟩ := S.base.avoid i (S.base.A i) (.inl rfl)
    exact ⟨S.base.inj.ne h,S.base.inj.ne h',S.fresh _ _⟩

theorem gate {s t a b z u r : ℂ} {x y : V} (hy : Line s y)
    (hst : s≠t) (hsz : s≠z) (hsu : s≠u) (ratio : r*(a-b)=u-b)
    (first : observe t a x=0)
    (second : observe t b x+observe t b y=0)
    (edge : observe s t x-observe t z x=r*(observe t z y-observe s t y)) :
    y=0 := by
  rw [hy.read t b] at second
  rw [hy.read t z,hy.vanish t,sub_zero] at edge
  unfold observe at first second edge
  have h : (a-b)*(t*x 0-x 1)=(s-t)*(s-b)*y 0 := by
    linear_combination first - second
  have k : (s-z)*(t*x 0-x 1)=(s-z)*(r*((s-t)*y 0)) := by
    linear_combination edge
  rw [mul_left_cancel₀ (sub_ne_zero.mpr hsz) k] at h
  have z' : (s-u)*((s-t)*y 0)=0 := by
    linear_combination -h + ((s-t)*y 0)*ratio
  exact hy.zero_one ((mul_eq_zero.mp ((mul_eq_zero.mp z').resolve_left
    (sub_ne_zero.mpr hsu))).resolve_left (sub_ne_zero.mpr hst))

#print axioms natural
#print axioms Data.different
#print axioms Data.separated
#print axioms gate
end
end RectangularH3.Split26.Pair39.Discount.All
