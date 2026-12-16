import FoldLayout52
import Mathlib.Data.Fintype.Option

/-! Coordinate layout for the shared-tail derivative test. Last chain
positions are glued by genuine radial products, not free equations. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section

namespace ChainIndex58
abbrev Scalar (n h : ℕ) := Fin n × Fin h
abbrev Rows (n m : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin m
abbrev Cols (n h d s : ℕ) := Scalar n h ⊕ (Fin d × Fin (h+2)) ⊕ Fin s
abbrev Labels (n h d m s : ℕ) (g₀ : Fin n) :=
  (Scalar n h × Rows n m) ⊕
  ((Fin n × Fin d) × (Fin (h+2) ⊕ Fin (h+1))) ⊕
  ({g : Fin n // g ≠ g₀} × Fin d) ⊕
  (Fin s × Rows n m) ⊕ (Fin m × Fin d × Fin (h+2))

theorem card_labels {n : ℕ} (h d m s : ℕ) (g₀ : Fin n) :
    Fintype.card (Labels n h d m s g₀) + d =
      (2*n+m)*(n*h+d*(h+2)+s) := by
  have hc : Fintype.card {g : Fin n // g ≠ g₀}=n-1 := card_other28 g₀
  have he := congrArg (fun x => x*d) (Nat.sub_add_cancel (show 1≤n from Nat.succ_le_of_lt
    (Nat.zero_le g₀.val |>.trans_lt g₀.isLt)))
  simp only [Labels,Scalar,Rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hc]
  linarith only [he]

theorem card_without {n : ℕ} (i : Fin n) : Fintype.card {l : Fin n // l≠i}=n-1 :=
  card_other28 i
end ChainIndex58
open ChainIndex58

structure Chain58 (a b r d n h : ℕ) where
  m : ℕ
  s : ℕ
  base : Fin n
  A : Option (Rows n m) ≃ Fin a
  B : Cols n h d s ≃ Fin b
  R : Labels n h d m s base ≃ Fin r

variable {a b r d n h : ℕ}
theorem chain58 (hn : 0<n) (ha : 2*n+1≤a) (hb : n*h+(h+2)*d≤b)
    (hr : r+(b+d)=a*b) : Nonempty (Chain58 a b r d n h) := by
  let m := a-(2*n+1)
  let s := b-(n*h+d*(h+2))
  let g₀ : Fin n := ⟨0,hn⟩
  have h₁ : 2*n+m+1=a := by unfold m;omega
  have h₂ : n*h+d*(h+2)+s=b := by
    unfold s
    rw [Nat.mul_comm d]
    omega
  have h₃ : Fintype.card (Labels n h d m s g₀)=r := by
    have hx := card_labels h d m s g₀
    rw [h₂] at hx
    have hy := congrArg (fun l => l*b) h₁
    linarith only [hx,hy,hr]
  refine ⟨⟨m,s,g₀,Fintype.equivFinOfCardEq ?_,Fintype.equivFinOfCardEq ?_,
    Fintype.equivFinOfCardEq h₃⟩⟩
  · simp only [Rows,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega
  · simpa only [Cols,Scalar,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Nat.add_assoc] using h₂

namespace Chain58
variable (D : Chain58 a b r d n h)

abbrev zero := D.A none
abbrev row (l : Rows n D.m) := D.A (some l)
abbrev p (g : Fin n) := D.row (.inl (.inl g))
abbrev q (g : Fin n) := D.row (.inl (.inr g))
abbrev aux (l : Fin D.m) := D.row (.inr l)
abbrev scalar (i : Scalar n h) := D.B (.inl i)
abbrev cell (l : Fin d) (j : Fin (h+2)) := D.B (.inr (.inl (l,j)))
abbrev spare (t : Fin D.s) := D.B (.inr (.inr t))
abbrev paired (i : Scalar n h) (l : Rows n D.m) := D.R (.inl (i,l))
abbrev selected (i : Scalar n h) := D.paired i (.inl (.inl i.1))

theorem selected_inj : Function.Injective D.selected := by
  intro i j h
  exact congrArg Prod.fst (Sum.inl.inj (D.R.injective h))

def labels : Fin (n*h) ≃ Scalar n h :=
  (Fintype.equivFinOfCardEq (by simp [Scalar] : Fintype.card (Scalar n h)=n*h)).symm

def alphabet (i : Scalar n h) : Fin (L a b) ≃
    ({l : Fin b // l ≠ D.scalar i} ⊕ {l : Fin a // l ≠ D.p i.1}) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,card_without,card_without]
    have ha := (D.p i.1).isLt
    have hb := (D.scalar i).isLt
    unfold L
    omega)).symm

theorem base_ne (g : Fin n) : D.zero ≠ D.p g := by
  intro h
  cases D.A.injective h

#print axioms selected_inj
#print axioms chain58
end Chain58
end
end RectangularH3.FortyEight

/-! Assign arbitrary output values to the ordinary cells, then extend
linearly. The identities below keep the chain calculations coordinate
local, without constructing any large square minor. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]

def array58 (f : Fin n → U) : (Fin n → ℂ) →ₗ[ℂ] U :=
  ∑ i, (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ).smulRight (f i)

theorem array_atom58 (f : Fin n → U) (i : Fin n) : array58 f (atom52 i)=f i := by
  simp only [array58,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp [atom52]
  · intro l _ h
    simp [atom52,h]
  · simp

theorem atom_expand58 (x : Fin n → ℂ) : ∑ i, x i • atom52 i=x := by
  funext l
  simp [Finset.sum_apply,atom52,Pi.single_apply,mul_ite]

theorem atom_ext58 (A B : (Fin n → ℂ) →ₗ[ℂ] U)
    (h : ∀ i, A (atom52 i)=B (atom52 i)) : A=B := by
  apply LinearMap.ext
  intro x
  rw [← atom_expand58 x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

abbrev dot58 (i : Fin a) (j : Fin b) : Pair31 a b := outer52 (atom52 i) (atom52 j)
def column58 (v : Fin b → ℂ) : (Fin a → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun x := outer52 x v
  map_add' x y := outer_add52 x y v
  map_smul' t x := by funext j i;simp [outer52,mul_left_comm]

theorem outer_sub58 (p q : Fin a → ℂ) (v : Fin b → ℂ) :
    outer52 (p-q) v=outer52 p v-outer52 q v :=
  map_sub (column58 v) p q
theorem outer_scale58 (t : ℂ) (p : Fin a → ℂ) (v : Fin b → ℂ) :
    outer52 (t • p) v=t • outer52 p v :=
  map_smul (column58 v) t p

def table58 (X : Fin a → Fin b → U) : Pair31 a b →ₗ[ℂ] U :=
  ∑ i, (array58 (X i)).comp (LinearMap.pi fun j =>
    (LinearMap.proj i : (Fin a → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj j : Pair31 a b →ₗ[ℂ] (Fin a → ℂ)))

theorem table_row58 (X : Fin a → Fin b → U) (i : Fin a) (v : Fin b → ℂ) :
    table58 X (outer52 (atom52 i) v)=array58 (X i) v := by
  rw [table58,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply]
    apply congrArg (array58 (X i))
    funext j
    simp [outer52,atom52]
  · intro l _ hl
    rw [LinearMap.comp_apply]
    apply (congrArg (array58 (X l)) ?_).trans (map_zero _)
    funext j
    simp [outer52,atom52,hl]
  · simp

theorem table_dot58 (X : Fin a → Fin b → U) (i : Fin a) (j : Fin b) :
    table58 X (dot58 i j)=X i j := by
  rw [dot58,table_row58,array_atom58]

theorem dots_ext58 (A B : Pair31 a b →ₗ[ℂ] U)
    (h : ∀ i j, A (dot58 i j)=B (dot58 i j)) : A=B := by
  have hm (i : Fin a) : A.comp (outer52 (atom52 i))=B.comp (outer52 (atom52 i)) :=
    atom_ext58 _ _ (fun j => h i j)
  apply LinearMap.ext
  intro x
  rw [← outer_expand52 x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hm i) _

#print axioms table_dot58
#print axioms dots_ext58
end
end RectangularH3.FortyEight
