import FourierRepair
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
