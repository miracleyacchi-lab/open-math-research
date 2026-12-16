import PairHDirection34
import PairActions34
import PairBudget30
import Mathlib.Algebra.Polynomial.Roots

/-! A scalar factorization argument for the paired Fourier specialization.
Use q−1 shared nodes, one Fourier node and the constant term. The leading
coefficient determines the extra linear term when the bin is wider. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Polynomial
open Polynomial
variable {r : ℕ} (a : Fin r → ℂ)
def base := ∏ i, (X-C (a i))
def oneRoot (w : ℂ) : Polynomial ℂ := 1-C w * X

theorem base_deg : (base a).natDegree=r := by
  rw [base,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem base_top : (base a).coeff r=1 := by
  have h : (base a).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  exact (congrArg (fun n => (base a).coeff n) (base_deg a).symm).trans h.leadingCoeff

theorem base_eval (t : ℂ) : (base a).eval t=∏ i, (t-a i) := by
  simp [base,eval_prod]

theorem base_vanish (i : Fin r) : (base a).eval (a i)=0 := by
  rw [base_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem base_nonzero {t : ℂ} (h : ∀ i,t≠a i) : (base a).eval t≠0 := by
  rw [base_eval]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (h i))

theorem one_deg (w : ℂ) : (oneRoot w).natDegree≤1 := by
  unfold oneRoot
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  simpa using natDegree_C_mul_le w (X : Polynomial ℂ)

theorem one_top (w : ℂ) : (oneRoot w).coeff 1= -w := by
  simp [oneRoot,coeff_one]

theorem one_eval (w t : ℂ) : (oneRoot w).eval t=1-w*t := by
  simp [oneRoot]

def piece (w : ℂ) := base a * oneRoot w

theorem piece_deg (w : ℂ) : (piece a w).natDegree≤r+1 := by
  unfold piece
  refine natDegree_mul_le.trans ?_
  rw [base_deg]
  exact Nat.add_le_add_left (one_deg w) _

theorem piece_top (w : ℂ) : (piece a w).coeff (r+1)= -w := by
  rw [piece,coeff_mul_add_eq_of_natDegree_le (base_deg a).le (one_deg w),
    base_top,one_top,one_mul]

variable (ha : Function.Injective a) (hn : ∀ i, a i≠0)
  (w : ℂ) (hw : w≠0) (hd : ∀ i, a i≠w⁻¹)

include ha hn hw hd in
theorem clear (p : Polynomial ℂ) (hp : p.natDegree≤r+1)
    (h1 : ∀ i,p.eval (a i)=0) (h2 : p.eval w⁻¹=0) (h3 : p.eval 0=0) : p=0 := by
  let t : (Fin r ⊕ (Unit ⊕ Unit)) → ℂ := Sum.elim a (Sum.elim (fun _ => 0) (fun _ => w⁻¹))
  have ht : Function.Injective t := by
    rintro (i|(_|_)) (j|(_|_)) h <;> simp only [t,Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (ha h)
    · exact (hn i h).elim
    · exact (hd i h).elim
    · exact (hn j h.symm).elim
    · rfl
    · exact (inv_ne_zero hw h.symm).elim
    · exact (hd j h.symm).elim
    · exact (inv_ne_zero hw h).elim
    · rfl
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht ?_ ?_
  · rintro (i|(_|_))
    · exact h1 i
    · exact h3
    · exact h2
  · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega

include ha hn hw hd in
theorem affine (p : Polynomial ℂ) (hp : p.natDegree≤r+1)
    (h1 : ∀ i,p.eval (a i)=0) (h2 : p.eval w⁻¹=0) :
    p = piece a w * C (p.eval 0 / (base a).eval 0) := by
  apply sub_eq_zero.mp
  apply clear a ha hn w hw hd
  · apply (natDegree_sub_le _ _).trans
    exact max_le hp ((natDegree_mul_C_le _ _).trans (piece_deg a w))
  · intro i
    simp [piece,h1 i,base_vanish]
  · simp [piece,h2,one_eval,hw]
  · have hb := base_nonzero a (fun i => (hn i).symm)
    simp only [piece,eval_sub,eval_mul,eval_C,one_eval,mul_zero,sub_zero,mul_one]
    rw [mul_div_cancel₀ _ hb,sub_self]

def line (x y : ℂ) : Polynomial ℂ := C x + C y * X

theorem line_deg (x y : ℂ) : (line x y).natDegree≤1 := by
  unfold line
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  simpa using natDegree_C_mul_le y (X : Polynomial ℂ)
theorem line_top (x y : ℂ) : (line x y).coeff 1=y := by simp [line]

include ha hn hw hd in
theorem quadratic (p : Polynomial ℂ) (hp : p.natDegree≤r+2)
    (h1 : ∀ i,p.eval (a i)=0) (h2 : p.eval w⁻¹=0) :
    p = piece a w * line (p.eval 0 / (base a).eval 0) (-p.coeff (r+2)/w) := by
  let x := p.eval 0 / (base a).eval 0
  let y := -p.coeff (r+2)/w
  let q := piece a w * line x y
  change p=q
  apply sub_eq_zero.mp
  apply clear a ha hn w hw hd
  · have hm := Nat.add_le_add (piece_deg a w) (line_deg x y)
    have hq : q.natDegree≤r+2 := natDegree_mul_le.trans hm
    have hg : (p-q).natDegree≤r+2 := (natDegree_sub_le p q).trans (max_le hp hq)
    by_contra! h
    have he : (p-q).natDegree = r+2 := by omega
    have hz : p-q≠0 := by intro hz;rw [hz,natDegree_zero] at he;omega
    have hh := leadingCoeff_ne_zero.mpr hz
    rw [leadingCoeff,he,coeff_sub] at hh
    have ht : q.coeff (r+2) = p.coeff (r+2) := by
      change (piece a w * line x y).coeff ((r+1)+1) = _
      rw [coeff_mul_add_eq_of_natDegree_le (piece_deg a w) (line_deg x y),piece_top,line_top]
      unfold y
      rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ hw]
    exact hh (sub_eq_zero.mpr ht.symm)
  · intro i
    simp [q,piece,h1 i,base_vanish]
  · simp [q,piece,h2,one_eval,hw]
  · have hb := base_nonzero a (fun i => (hn i).symm)
    simp only [q,line,x,piece,eval_sub,eval_mul,eval_add,eval_C,eval_X,one_eval,
      mul_zero,sub_zero,mul_one,add_zero]
    rw [mul_div_cancel₀ _ hb,sub_self]

#print axioms base_nonzero
#print axioms affine
#print axioms quadratic
end
end RectangularH3.Four.Bins.PairData
/-! The polynomial associated to a literal paired bin and an arbitrary
third covector. The endpoint coefficients are actual adjacent rows. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open Polynomial
open scoped BigOperators
variable {k l m j : ℕ} (x : Cell k l → ℂ)
def atRow (n : ℕ) : Fin l → ℂ := fun i => if h : n<k then x (⟨n,h⟩,i) else 0

def band (m j : ℕ) (z : Fin l → ℂ) : Polynomial ℂ :=
  ∑ p : Fin k, C (weight m l j p * ∑ i,z i * x (p,i)) * X ^ degree m l j p

def values (m j : ℕ) (t : ℂ) : Fin l → ℂ :=
  fun i => ∑ p : Fin k, value m l j t p*x (p,i)

theorem eval_band (m j : ℕ) (z : Fin l → ℂ) (t : ℂ) :
    (band x m j z).eval t=Shape.test z (value m l j t) x := by
  simp only [band,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum,Finset.sum_mul,
    Shape.test,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,value]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem test_band (m j : ℕ) (z : Fin l → ℂ) (t : ℂ) :
    Shape.test z (value m l j t) x=∑ i,z i*values x m j t i := by
  simp only [Shape.test,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,values,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem coeff_band (m j : ℕ) (z : Fin l → ℂ) (n : ℕ)
    (h : start m l j+n<k) (h' : start m l j+n≤start m l (j+1)) :
    (band x m j z).coeff n=∑ i,z i * atRow x (start m l j+n) i := by
  let p : Fin k := ⟨start m l j+n,h⟩
  have hp : p.val=start m l j+n := rfl
  rw [band,finsetSum_coeff,Finset.sum_eq_single_of_mem p (Finset.mem_univ _),coeff_C_mul_X_pow]
  · have hw : weight m l j p=1 := if_pos ⟨by omega,by omega⟩
    rw [hw,one_mul,if_pos (show n=degree m l j p by unfold degree;omega)]
    simp only [atRow,dif_pos h]
    rfl
  · intro q _ hq
    rw [coeff_C_mul_X_pow]
    by_cases hv : start m l j≤q.val ∧ q.val≤start m l (j+1)
    · apply if_neg
      intro he
      apply hq
      ext
      unfold degree at he
      omega
    · simp [weight,hv]

theorem degree_band (m j : ℕ) (z : Fin l → ℂ) :
    (band x m j z).natDegree≤start m l (j+1)-start m l j := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  by_cases hv : start m l j≤p.val ∧ p.val≤start m l (j+1)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le_sub_right hv.2 _))
  · simp [weight,hv]

#print axioms eval_band
#print axioms test_band
#print axioms coeff_band
#print axioms degree_band
end
end RectangularH3.Four.Bins.PairData

/-! The repeated labels need agree only within the designated pairs.
All further collisions, and all zero slopes, may occur on the scalar
test fibre. The same specialisation must handle the δ spare rows. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open Shape (test)
open Jet MvPolynomial
open scoped BigOperators
variable {I : Type*} [Fintype I] {k l D m δ M : ℕ}
    (idx : I → Fin M) (rep : Fin δ → I) (z : I → Fin l → ℂ)

def assembleRows (k m D : ℕ) (s : Fin M → ℂ) :
    (Cell k l → ℂ) →ₗ[ℂ] (Slots I D δ → ℂ) :=
  LinearMap.pi (fun i => test (rowZ rep z i) (model k l m idx s i))

theorem vary_rows (x : Cell k l → ℂ) :
    Vary (fun s => assembleRows idx rep z k m D s x) := by
  apply Vary.assemble
  rintro (⟨j,i⟩|v)
  · change Vary (fun s => test (z i) (value m l (ind j) (s (idx i))) x)
    apply Vary.scalar _
      (∑ p : Cell k l,C (weight m l (ind j) p.1) * X (idx i)^degree m l (ind j) p.1 *
          C (z i p.2) * C (x p))
    intro s
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk,value,map_sum,map_mul,map_pow,
      eval_C,eval_X]
  · exact Vary.fixed (test (z (rep v)) last x)

theorem perturb {s : Fin M → ℂ} (h : sound k l m D idx rep s z) :
    ∃ t : Fin M → ℂ, Function.Injective t ∧ (∀ i,t i≠0) ∧ sound k l m D idx rep t z := by
  have hg := Vary.universal (assembleRows idx rep z k m D) (vary_rows idx rep z)
    s (fun x hx => h x (fun i => congrFun hx i))
  obtain ⟨t,⟨hi,hn⟩,he⟩ := ((nodes_open M).and hg).nonempty
  exact ⟨t,hi,hn,fun x hx => he x (funext hx)⟩

theorem ind_onto (j : ℕ) (hj : j<D+2) : ∃ i : Fin D ⊕ Bool,ind i=j := by
  by_cases h : j<D
  · exact ⟨.inl ⟨j,h⟩,rfl⟩
  by_cases hg : j=D
  · exact ⟨.inr false,hg.symm⟩
  exact ⟨.inr true,show D+1=j by omega⟩

def Covers (k m D : ℕ) (a : I → ℂ) : Prop :=
  ∀ x : Cell k l → ℂ,
    (∀ j : ℕ,j<D+2 → ∀ i,test (z i) (value m l j (a i)) x=0) →
    (∀ s,test (z (rep s)) last x=0) → x=0

omit [Fintype I] in
theorem rows_relabel (e : Group m δ ≃ I) (τ : Fin δ → Fin (m-δ)) (a : I → ℂ)
    (hp : ∀ s,a (e (.inl (τ s)))=a (e (.inr s)))
    (h : Covers (e ∘ twin τ) z k m D a) :
    sound k l m D (Jet.index τ) (twin τ) (fun j => a (e (.inl j))) (z ∘ e) := by
  intro x hx
  apply h x
  · intro j hj i
    obtain ⟨v,rfl⟩ := ind_onto j hj
    obtain ⟨s|s,rfl⟩ := e.surjective i
    · exact hx (.inl (v,.inl s))
    · rw [←hp s]
      exact hx (.inl (v,.inr s))
  · exact fun s => hx (.inr s)

omit [Fintype I] in
theorem exposedH (H : PairData k l m D δ) (e : Group m δ ≃ I)
    (τ : Fin δ → Fin (m-δ)) (a : I → ℂ)
    (hp : ∀ s,a (e (.inl (τ s)))=a (e (.inr s)))
    (h : Covers (e ∘ twin τ) z k m D a) : GoalH H τ (m+1+l) := by
  obtain ⟨t,hi,hn,ht⟩ := perturb _ _ _ (rows_relabel z e τ a hp h)
  exact gateH H τ t (z ∘ e) hi hn ht

#print axioms vary_rows
#print axioms perturb
#print axioms rows_relabel
#print axioms exposedH
end
end RectangularH3.Four.Bins.PairData
