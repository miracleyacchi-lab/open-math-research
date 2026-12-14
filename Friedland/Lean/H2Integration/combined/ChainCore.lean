import FourierRepair

section
/- AntiPrimary.lean -/
/-! §4 of the unbalanced-chain proof. In the LOW case the axes are
interchanged before taking anti-diagonal sums. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1600000

abbrev Row (m : ℕ) := Fin m → ℂ
abbrev Table (n m : ℕ) := Fin n × Fin m → ℂ
abbrev Source (n H k : ℕ) := Table n H × Table n k
abbrev BasisMap (F k H : ℕ) := (Row F × Row k) ≃ₗ[ℂ] Row H
variable {n N F H k : ℕ}
def atRow (x : Table n H) (i : Fin n) : Row H := fun j => x (i,j)
def top (p : Params n N F H) (r : Fin 3) (x : Row H) : Row F :=
  fun j => ∑ a, p.P (r,j) a*x a

def coeff₀ (p : Params n N F H) (E : BasisMap F k H) (x : Source n H k) (i : Fin n) :=
  E (top p 0 (atRow x.1 i),atRow x.2 i)
def coeff₁ (p : Params n N F H) (E : BasisMap F k H) (v : Row H) :=
  E (top p 1 v,0)
def bottom (p : Params n N F H) (E : BasisMap F k H) :
    Table n H →ₗ[ℂ] Table n k where
  toFun v ij := (p.l ij.1)^2 * (E.symm (atRow v ij.1)).2 ij.2
  map_add' x y := by
    funext ij
    rw [show atRow (x+y) ij.1 = atRow x ij.1 + atRow y ij.1 from rfl,map_add]
    simp [mul_add]
  map_smul' t x := by
    funext ij
    rw [show atRow (t • x) ij.1 = t • atRow x ij.1 from rfl,map_smul]
    simp [mul_left_comm]

def longEntry (low : Bool) (t : ℕ) (a b c z : ℂ) : ℂ :=
  if low then anti (t-1) (lowV a b c) (lowC t z)
  else anti (t+1) (highC a b c) (highV t z)

def longPath (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (x : Source n H k) (i : Fin n) : Row H :=
  fun j => longEntry low t (coeff₀ p E x i j)
    (coeff₁ p E (atRow x.1 i) j) (x.1 (i,j)) (p.l i)

theorem long_entry (low : Bool) (t : ℕ) (ht : 3≤t) (a b c z : ℂ) :
    longEntry low t a b c z=a+b*z+c*z^2 := by
  cases low
  · exact (high_coefficients t ht a b c z 0 0 0 0 0).1
  · exact (low_coefficients t ht a b c z 0 0 0 0 0).1

theorem long_form (p : Params n N F H) (x : Table n H) (i : Fin n) (j : Fin F) :
    (longRows p).mulVecLin x (i,j) =
      top p 0 (atRow x i) j + top p 1 (atRow x i) j*p.l i +
        (leading p *ᵥ atRow x i) j*(p.l i)^2 := by
  simp only [Matrix.mulVecLin_apply,longRows,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  simp_rw [← Finset.ite_sum_zero]
  rw [Finset.sum_ite_eq,if_pos (mem_univ _)]
  simp only [top,leading,atRow,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [Fin.sum_univ_succ]
  ring

/-- The last k equations are solved using the same leading-coefficient
normalization as the first F equations, even for the hyperplane restriction. -/
theorem long_path (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (hE : ∀ z, leading p *ᵥ E z=z.1)
    (x : Source n H k) (i : Fin n) :
    E.symm (longPath low t p E x i) =
      (atRow ((longRows p).mulVecLin x.1) i, atRow (bottom p E x.1+x.2) i) := by
  have hl : longPath low t p E x i = coeff₀ p E x i +
      p.l i • coeff₁ p E (atRow x.1 i) + (p.l i)^2 • atRow x.1 i := by
    funext j
    simp only [longPath,long_entry low t ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold atRow
    ring
  have hz := hE (E.symm (atRow x.1 i))
  rw [E.apply_symm_apply] at hz
  rw [hl,map_add,map_add,map_smul,map_smul,coeff₀,coeff₁,
    E.symm_apply_apply,E.symm_apply_apply]
  apply Prod.ext
  · funext j
    change _ = (longRows p).mulVecLin x.1 (i,j)
    rw [long_form,hz]
    simp [mul_comm]
  · funext j
    simp [bottom,atRow,add_comm]
#print axioms long_path
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiShort.lean -/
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

end

section
/- AntiCorrect.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {n N F H k w d : ℕ}
theorem first_small (r : Fin (2*w)) : (firstId r).val < w := by
  simp only [firstId]
  split <;> omega

/-- Only the second LOW row contains a multiple of the first. -/
def shear (w : ℕ) (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Table (2*w) H →ₗ[ℂ] Table (2*w) H where
  toFun v rj := if low=true ∧ w≤rj.1.val then
    op₁ p E (atRow v (firstId rj.1)) rj.2 else 0
  map_add' x y := by
    funext rj
    rw [show atRow (x+y) (firstId rj.1) = atRow x (firstId rj.1)+atRow y (firstId rj.1) from rfl]
    simp only [map_add,Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext rj
    rw [show atRow (a • x) (firstId rj.1) = a • atRow x (firstId rj.1) from rfl]
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem shear_two (low : Bool) (p : Params n N F H) (E : BasisMap F k H)
    (x : Table (2*w) H) : shear w low p E (shear w low p E x)=0 := by
  funext ⟨r,j⟩
  have he : atRow (shear w low p E x) (firstId r)=0 := by
    funext i
    simp [atRow,shear,not_le.mpr (first_small r)]
  change (if low=true ∧ w≤r.val then
    op₁ p E (atRow (shear w low p E x) (firstId r)) j else 0)=0
  simp [he]

def correct (w : ℕ) (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :=
  LinearMap.id - shear w low p E

theorem correction (low : Bool) (p : Params n N F H) (E : BasisMap F k H)
    (x : Table (2*w) H) : correct w low p E (x+shear w low p E x)=x := by
  simp [correct,shear_two]

theorem no_loss (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Function.Injective (correct w low p E) := by
  have aux (x : Table (2*w) H) : correct w low p E x +
      shear w low p E (correct w low p E x) = x := by simp [correct,shear_two]
  intro x y h
  exact (aux x).symm.trans ((congrArg (fun z => z+shear w low p E z) h).trans (aux y))

theorem shear_entry (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (x : Table n H) (r : Fin (2*w)) (j : Fin H) :
    op₁ p E (atRow (up M x) r) j = ∑ i, coeff₁ p E (atRow x i) j*M r i := by
  have hu : atRow (up M x) r = ∑ i, M r i • atRow x i := by
    funext a
    simp [atRow,up,mulVec,dotProduct,Finset.sum_apply]
  rw [hu,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem short_zero (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (x : Source n H k) :
    shortPath low t p E M D 0 x = up M x.1 + shear w low p E (up M x.1) := by
  funext ⟨r,j⟩
  rw [short_path low t ht,Pi.add_apply]
  change _ = (∑ i,M r i * x.1 (i,j)) + (if low=true ∧ w≤r.val then
    op₁ p E (atRow (up M x.1) (firstId r)) j else 0)
  rw [shear_entry]
  by_cases h : w≤r.val
  · have hs : secondId r=r := by
      apply Fin.ext
      simp [secondId,firstId,not_lt.mpr h,Nat.sub_add_cancel h]
    cases low <;>
      simp [short_formula _ _ t ht,isSecond,h,hs,sum_add_distrib,mul_comm]
  · have hf : firstId r=r := by
      apply Fin.ext
      simp [firstId,lt_of_not_ge h]
    cases low <;> simp [short_formula _ _ t ht,isSecond,h,hf,mul_comm]

theorem short_normal (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) (x : Source n H k) :
    correct w low p E (shortPath low t p E M D ε x) = up M x.1 +
      ε • correct w low p E ((shortPath low t p E M D 1 - shortPath low t p E M D 0) x) := by
  rw [short_line low t ht p E M D ε,LinearMap.add_apply,LinearMap.smul_apply,map_add,
      map_smul,short_zero low t ht p E M D x,correction]
#print axioms short_normal
#print axioms no_loss
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiSpecialize.lean -/
/-! The secondary equation arrays of §4. Long rows are returned in
their original coordinates via E. No independent variation of individual
anti-diagonals is assumed. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 2500000
variable {n N F H k w d : ℕ}

def repack (n : ℕ) (E : BasisMap F k H) : (Table n F × Table n k) →ₗ[ℂ] Table n H where
  toFun v ij := E (atRow v.1 ij.1,atRow v.2 ij.1) ij.2
  map_add' x y := by
    funext ij
    exact congrFun (E.map_add (atRow x.1 ij.1,atRow x.2 ij.1)
      (atRow y.1 ij.1,atRow y.2 ij.1)) ij.2
  map_smul' a x := by
    funext ij
    exact congrFun (E.map_smul a (atRow x.1 ij.1,atRow x.2 ij.1)) ij.2

theorem pack_inj (E : BasisMap F k H) : Function.Injective (repack n E) := by
  intro x y h
  have he (i : Fin n) : (atRow x.1 i,atRow x.2 i)=(atRow y.1 i,atRow y.2 i) :=
    E.injective (funext fun j => congrFun h (i,j))
  apply Prod.ext
  · funext ⟨i,j⟩
    exact congrFun (congrArg Prod.fst (he i)) j
  · funext ⟨i,j⟩
    exact congrFun (congrArg Prod.snd (he i)) j

abbrev Primary (n H k w F : ℕ) := Table (2*w) H × Table n F × Table n k

def unstack (low : Bool) (p : Params n N F H) (E : BasisMap F k H) (w : ℕ) :
    Primary n H k w F →ₗ[ℂ] (Table (2*w) H × Table n H) :=
  LinearMap.prodMap (LinearMap.id + shear w low p E) (repack n E)

theorem unstack_inj (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Function.Injective (unstack low p E w) := by
  intro x y h
  apply Prod.ext
  · have hu : x.1+shear w low p E x.1=y.1+shear w low p E y.1 := congrArg Prod.fst h
    simpa only [correction] using congrArg (correct w low p E) hu
  · exact pack_inj E (congrArg Prod.snd h)

def variation (low : Bool) (t : ℕ) (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) :
    Source n H k →ₗ[ℂ] Primary n H k w F :=
  ((correct w low p E).comp (shortPath low t p E M D 1-shortPath low t p E M D 0)).prod 0

def arrayMap (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) :=
  let U := stacked p M (bottom p E)
  let V := variation low t p E M D
  ((unstack low p E w).comp (U + ε • V)).prod (ε • middleRow k H D)

variable (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F (H+1))
    (E : BasisMap F k (H+1)) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ)
include ht

theorem actual_short (ε : ℂ) (x : Source n (H+1) k) :
    (arrayMap low t p E M D ε x).1.1 = shortPath low t p E M D ε x := by
  apply no_loss low p E
  let y := (stacked p M (bottom p E) + ε • variation low t p E M D) x
  change correct w low p E (y.1+shear w low p E y.1) = _
  rw [correction,short_normal low t ht]
  rfl

theorem actual_long (he : ∀ z, leading p *ᵥ E z=z.1)
    (ε : ℂ) (x : Source n (H+1) k) (i : Fin n) :
    atRow (arrayMap low t p E M D ε x).1.2 i = longPath low t p E x i := by
  have heq : ((stacked p M (bottom p E) + ε • variation low t p E M D) x).2 =
      (stacked p M (bottom p E) x).2 := by
    simp [variation]
  change atRow (repack n E (((stacked p M (bottom p E) + ε • variation low t p E M D) x).2)) i = _
  rw [heq]
  apply E.symm.injective
  rw [long_path low t ht p E he]
  exact E.symm_apply_apply (atRow ((longRows p).mulVecLin x.1) i, atRow (bottom p E x.1+x.2) i)

theorem actual_middle (ε : ℂ) (x : Source n (H+1) k) (r : Fin d) (a b : Fin n → ℂ) :
    (arrayMap low t p E M D ε x).2 r =
      ∑ i, anti t (pulse t (x.1 (i,Fin.last H))) (tailV t (a i) (b i) (D r i) ε) := by
  change ε * (∑ i, D r i * x.1 (i,Fin.last H)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(high_coefficients t ht 0 0 0 0 (a i) (b i) (D r i) ε (x.1 (i,Fin.last H))).2.2.2,
      mul_comm (D r i)]

omit ht in
theorem array_rank (ε : ℂ) :
    finrank ℂ (range (arrayMap low t p E M D ε)) =
    finrank ℂ (range ((stacked p M (bottom p E) + ε • variation low t p E M D).prod
      (ε • middleRow k H D))) := by
  let U := stacked p M (bottom p E) + ε • variation low t p E M D
  let V := ε • middleRow k H D
  have hk : ker (arrayMap low t p E M D ε) = ker (U.prod V) := by
    change ker (((unstack low p E w).comp U).prod V) = _
    rw [ker_prod,ker_prod,ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (unstack_inj low p E))]
  have h := finrank_range_add_finrank_ker (arrayMap low t p E M D ε)
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans (finrank_range_add_finrank_ker (U.prod V)).symm)
#print axioms actual_short
#print axioms actual_long
#print axioms actual_middle
#print axioms array_rank
end
end ResearchVerification.Friedland.RectH2.Chain

end

section
/- AntiRank.lean -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000

/-- §4 in the two unbalanced cases. In HIGH take x=2h+e, k=y, n=z.
In LOW take the short-path count on the right to be 2h+e and set
k=z, n=y, w=x after swapping the indices. The parameters are common
to both choices of orientation and every length t≥3.
The rank here is that of the secondary anti-diagonal map. -/
theorem both_orientations (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ ε : ℂ, ε≠0 ∧ ε∉bad ∧
          finrank ℂ (range (arrayMap low t p E M D ε)) =
            min ((h+k)*n) (h*n+2*h*w+e*w) := by
  obtain ⟨p,M,D,hi,hu,hm,hkM,_,⟨E,heq⟩,hall⟩ :=
    specialize_template h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hkM,heq,?_⟩
  intro low t _ bad hb
  obtain ⟨ε,hε,hbad,hr⟩ := hall (bottom p E) (variation low t p E M D) 0 bad hb
  refine ⟨ε,hε,hbad,?_⟩
  rw [array_rank]
  rw [smul_zero,add_zero] at hr
  rw [hr]
  congr 2
  ring

/-- Rank transfer for the actual first variation. The rank lower bound
only uses the displayed factorization through the projected derivative. -/
theorem projected_transfer {V W Z I J : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup I] [Module ℂ I] [FiniteDimensional ℂ I]
    [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J]
    (A B : V →ₗ[ℂ] W) (P : W →ₗ[ℂ] Z) (hP : P.comp A=0)
    (R : I →ₗ[ℂ] J) (u : I →ₗ[ℂ] ker A) (v : Z →ₗ[ℂ] J)
    (hR : R=v.comp (((P.comp B).comp (ker A).subtype).comp u))
    (hr : finrank ℂ (range R)=min (finrank ℂ (ker A)) (finrank ℂ W-finrank ℂ (range A)))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧ finrank ℂ (range (A+θ • B)) =
        min (finrank ℂ V) (finrank ℂ W) := by
  obtain ⟨θ,hθ,ha,h⟩ := projected_rank A B P hP bad hb
  let U := (P.comp B).comp (ker A).subtype
  have hu : finrank ℂ (range R) ≤ finrank ℂ (range U) := by
    rw [hR,range_comp]
    refine le_trans (Submodule.finrank_map_le _ _) (Submodule.finrank_mono ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,rfl⟩
  have hdim := finrank_range_add_finrank_ker A
  have hv := finrank_range_add_finrank_ker (A+θ • B)
  have hw := Submodule.finrank_le (range (A+θ • B))
  have hu' : finrank ℂ (range R) ≤ finrank ℂ (range ((P.comp B).comp (ker A).subtype)) := hu
  refine ⟨θ,hθ,ha,?_⟩
  omega
#print axioms both_orientations
#print axioms projected_transfer
end
end ResearchVerification.Friedland.RectH2.Chain

end
