import AntiPrimary
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n N F H k w d : ℕ}

def shortEntry (low second : Bool) (t : ℕ) (a b c ε x y z : ℂ) :=
  if low then anti (if second then t else t-1) (lowV x y z) (tailV t a b c ε)
  else anti (if second then t+1 else t) (highC x y z) (tailV t a b c ε)

/-- Includes both endpoint errors t=3 and t=4. -/
theorem short_formula (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    shortEntry low second t a b c ε x y z =
      if low then
        if second then z*b+y*a else z*a+ε*(if t=3 then x*c else 0)
      else
        if second then z*b+ε*(if t=3 then y*c else 0)
        else z*a+ε*(if t=3 then x*c else if t=4 then y*c else 0) := by
  have hh := high_coefficients t ht x y z 0 a b c ε 0
  have hl := low_coefficients t ht x y z 0 a b c ε 0
  cases low <;> cases second
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hl.2.1
  · exact hl.2.2.1

theorem short_affine (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    shortEntry low second t a b c ε x y z =
      shortEntry low second t a b c 0 x y z +
      ε*(shortEntry low second t a b c 1 x y z - shortEntry low second t a b c 0 x y z) := by
  simp only [short_formula low second t ht]
  split_ifs <;> ring

theorem short_linear (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    shortEntry low second t a b c ε x y z =
      shortEntry low second t a b c ε 1 0 0 * x +
      shortEntry low second t a b c ε 0 1 0 * y +
      shortEntry low second t a b c ε 0 0 1 * z := by
  simp only [short_formula low second t ht]
  split_ifs <;> ring

theorem top_add (p : Params n N F H) (s : Fin 3) (x y : Row H) :
    top p s (x+y)=top p s x+top p s y := by
  funext j
  simp [top,mul_add,sum_add_distrib]

theorem top_smul (p : Params n N F H) (s : Fin 3) (a : ℂ) (x : Row H) :
    top p s (a • x)=a • top p s x := by
  funext j
  simp [top,mul_sum,mul_left_comm]

def op₁ (p : Params n N F H) (E : BasisMap F k H) : Row H →ₗ[ℂ] Row H where
  toFun := coeff₁ p E
  map_add' x y := by
    unfold coeff₁
    rw [top_add,← map_add]
    simp
  map_smul' a x := by
    unfold coeff₁
    rw [top_smul,RingHom.id_apply,← map_smul]
    simp

def col₀ (p : Params n N F H) (E : BasisMap F k H) (i : Fin n) :
    Source n H k →ₗ[ℂ] Row H where
  toFun x := coeff₀ p E x i
  map_add' x y := by
    unfold coeff₀
    rw [show atRow (x+y).1 i=atRow x.1 i + atRow y.1 i from rfl,top_add,← map_add]
    rfl
  map_smul' a x := by
    unfold coeff₀
    rw [show atRow (a • x).1 i=a • atRow x.1 i from rfl,top_smul,RingHom.id_apply,← map_smul]
    rfl

def col₂ (i : Fin n) : Source n H k →ₗ[ℂ] Row H where
  toFun x := atRow x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def firstId (r : Fin (2*w)) : Fin (2*w) :=
  ⟨if r.val<w then r.val else r.val-w,by split <;> omega⟩
def secondId (r : Fin (2*w)) : Fin (2*w) :=
  ⟨(firstId r).val+w,by simp only [firstId]; split <;> omega⟩
def isSecond (r : Fin (2*w)) := decide (w≤r.val)
def fill (D : Matrix (Fin d) (Fin n) ℂ) (r : Fin (2*w)) (i : Fin n) :=
  if h : (firstId r).val<d then D ⟨(firstId r).val,h⟩ i else 0

def shortTerm (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (r : Fin (2*w)) (i : Fin n) : Source n H k →ₗ[ℂ] Row H :=
  let f := shortEntry low (isSecond r) t (M (firstId r) i) (M (secondId r) i) (fill D r i) ε
  f 1 0 0 • col₀ p E i + f 0 1 0 • (op₁ p E).comp (col₂ i) + f 0 0 1 • col₂ i

def shortPath (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) : Source n H k →ₗ[ℂ] Table (2*w) H :=
  LinearMap.pi fun rj => (LinearMap.proj rj.2).comp (∑ i, shortTerm low t p E M D ε rj.1 i)

variable (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
include ht
theorem short_path (ε : ℂ) (x : Source n H k) (r : Fin (2*w)) (j : Fin H) :
    shortPath low t p E M D ε x (r,j) =
      ∑ i, shortEntry low (isSecond r) t (M (firstId r) i) (M (secondId r) i)
        (fill D r i) ε (coeff₀ p E x i j) (coeff₁ p E (atRow x.1 i) j) (x.1 (i,j)) := by
  change ((∑ i, shortTerm low t p E M D ε r i) x) j = _
  rw [LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (short_linear low (isSecond r) t ht _ _ _ _ _ _ _).symm

theorem short_line (ε : ℂ) :
    shortPath low t p E M D ε = shortPath low t p E M D 0 +
      ε • (shortPath low t p E M D 1 - shortPath low t p E M D 0) := by
  apply LinearMap.ext
  intro x
  funext ⟨r,j⟩
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,Pi.add_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,short_path low t ht,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => short_affine low _ t ht _ _ _ _ _ _ _
#print axioms short_path
#print axioms short_line
end
end ResearchVerification.Friedland.RectH2.Chain
