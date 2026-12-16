import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Rename
import ContactOpen
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Monad

/-!
A strictly smaller algebraic parameter space cannot cover a generic
mark.  The exceptional polynomial is built by dependence of the
coordinate maps; the parameter is allowed to depend arbitrarily on the
mark.  Finite stratifications may use different input spaces.
-/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {I O K : Type} [Field K]

theorem thin_image33 [Fintype I] [Fintype O] (F : O → MvPolynomial I K)
    (h : Fintype.card I < Fintype.card O) :
    Contact.Generic (fun z : O → K => ∀ t : I → K, eval t ∘ F ≠ z) := by
  have hd : ¬AlgebraicIndependent K F := by
    intro hi
    apply (not_le.mpr h)
    simpa [Cardinal.mk_fintype] using hi.cardinalMk_le_trdeg
  rw [algebraicIndependent_iff] at hd
  obtain ⟨p,h⟩ := not_forall.mp hd
  obtain ⟨hp,hn⟩ := Classical.not_imp.mp h
  refine ⟨p,hn,?_⟩
  rintro z hz t rfl
  apply hz
  rw [aeval_eq_bind₁] at hp
  have he := congrArg (aeval t : MvPolynomial I K →ₐ[K] K) hp
  rw [aeval_bind₁,map_zero] at he
  exact he

theorem thin_charts33 {D : Type} [Fintype D] [Fintype O]
    (A : D → Type) [∀ d, Fintype (A d)] (F : ∀ d, O → MvPolynomial (A d) K)
    (h : ∀ d, Fintype.card (A d) < Fintype.card O) :
    Contact.Generic (fun z : O → K => ∀ d (t : A d → K), eval t ∘ F d ≠ z) :=
  Contact.generic_forall fun d => thin_image33 (F d) (h d)

section Hyperplane
variable [Fintype I] [DecidableEq I] {R : Type} [CommRing R]

/-- Delete the pivot slot, then fill it with zero. -/
def pin33 (j : I) (u : {i : I // i ≠ j} → R) (i : I) : R :=
  if e : i ≠ j then u ⟨i,e⟩ else 0

/-- Polynomial chart for a plane with a specified nonzero pivot. -/
def hyper33 (p : I → R) (j : I) (u : {i : I // i ≠ j} → R) (i : I) : R :=
  p j * pin33 j u i - if i = j then ∑ k, p k * pin33 j u k else 0

theorem hyper_eval33 {A : Type} (v : A → K) (p : I → MvPolynomial A K)
    (j : I) (u : {i : I // i ≠ j} → MvPolynomial A K) (i : I) :
    eval v (hyper33 p j u i) = hyper33 (eval v ∘ p) j (eval v ∘ u) i := by
  have hp (k : I) : eval v (pin33 j u k) = pin33 j (eval v ∘ u) k := by
    by_cases hk : k ≠ j <;> simp [pin33,hk]
  by_cases he : i = j <;> simp [hyper33,he,hp]

theorem hyper_surject33 (p x : I → K) (j : I) (hj : p j ≠ 0) (hx : ∑ i, p i * x i = 0) :
    ∃ u : {i : I // i ≠ j} → K, hyper33 p j u = x := by
  let u := fun i : {i : I // i ≠ j} => x i / p j
  have he (i) : p j * pin33 j u i = x i - if i = j then x i else 0 := by
    by_cases h : i = j
    · simp [h,pin33]
    · simp [h,pin33,u,mul_div_cancel₀ _ hj]
  have hsum : p j * (∑ i, p i * pin33 j u i) = -(p j * x j) := by
    rw [Finset.mul_sum]
    have haux (i : I) : p j * (p i * pin33 j u i) = p i * x i - if i = j then p i * x i else 0 := by
      rw [mul_left_comm,he,mul_sub,mul_ite,mul_zero]
    simp_rw [haux]
    rw [Finset.sum_sub_distrib,hx,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),zero_sub]
  refine ⟨u,?_⟩
  funext i
  unfold hyper33
  rw [he]
  by_cases hi : i = j
  · subst i
    rw [if_pos rfl,if_pos rfl,sub_self,zero_sub]
    apply mul_left_cancel₀ hj
    rw [mul_neg,hsum,neg_neg]
  · simp [hi]

end Hyperplane
#print axioms thin_image33
#print axioms thin_charts33
#print axioms hyper_eval33
#print axioms hyper_surject33
end
end RectangularH3.FortyEight


/-! Incidence exclusion with a common parameter and independent
    finite choices of local chart. Neither the parameter nor the
    choices of chart are required to be algebraic in the marks. -/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {I O D R K : Type} [Field K]
    [Fintype I] [Fintype O] [Fintype D] [Fintype R]

theorem thin_family33 (U : D → Type) [∀ d, Fintype (U d)]
    (P : (I → K) → (O → K) → Prop)
    (F : ∀ d, O → MvPolynomial (I ⊕ U d) K)
    (lift : ∀ s x, P s x → ∃ (d : D) (u : U d → K), eval (Sum.elim s u) ∘ F d = x)
    (h : ∀ d : R → D, Fintype.card I + ∑ i, Fintype.card (U (d i)) <
      Fintype.card R * Fintype.card O) :
    Contact.Generic (fun z : R × O → K => ∀ s, ¬ ∀ i : R, P s (fun j => z (i,j))) := by
  classical
  let A := fun d : R → D => I ⊕ (Σ i, U (d i))
  let α := fun (d : R → D) (i : R) => Sum.map (id : I → I)
    (fun u : U (d i) => (⟨i,u⟩ : Σ i, U (d i)))
  let G := fun (d : R → D) (p : R × O) => rename (α d p.1) (F (d p.1) p.2)
  have hc (d) : Fintype.card (A d) < Fintype.card (R × O) := by
    simpa only [A,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod] using h d
  apply (thin_charts33 A G hc).mono
  intro z hz s hp
  choose d u hu using fun i => lift s _ (hp i)
  let v : A d → K := Sum.elim s fun p => u p.1 p.2
  apply hz d v
  funext ⟨i,j⟩
  change eval v (rename (α d i) (F (d i) j)) = z (i,j)
  rw [eval_rename]
  have he : v ∘ α d i = Sum.elim s (u i) := by
    funext l
    cases l <;> rfl
  rw [he]
  exact congrFun (hu i) j

theorem thin_uniform33 (U : D → Type) [∀ d, Fintype (U d)]
    (P : (I → K) → (O → K) → Prop)
    (F : ∀ d, O → MvPolynomial (I ⊕ U d) K)
    (lift : ∀ s x, P s x → ∃ (d : D) (u : U d → K), eval (Sum.elim s u) ∘ F d = x)
    {q : ℕ} (width : ∀ d, Fintype.card (U d)+q ≤ Fintype.card O)
    (h : Fintype.card I < Fintype.card R * q) :
    Contact.Generic (fun z : R × O → K => ∀ s, ¬ ∀ i : R, P s (fun j => z (i,j))) := by
  apply thin_family33 U P F lift
  intro d
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => width (d i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,smul_eq_mul] at he
  omega

#print axioms thin_family33
#print axioms thin_uniform33
end
end RectangularH3.FortyEight

/-!
The vanishing equation M(x,y)=0, with M nonzero, costs at least one
scalar per mark even when M itself depends on all marks. The two
chart types treat nonzero M(x,-) and the exceptional M(x,-)=0 fibre
separately. This latter fibre cannot simply be discarded.
-/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {a b r k : ℕ} {K R : Type} [Field K] [CommRing R]

abbrev Block33 (a b : ℕ) := Fin a ⊕ Fin b
abbrev Chart33 (a b : ℕ) := Fin b × Block33 a b
abbrev Fibre33 (d : Chart33 a b) := {i : Block33 a b // i ≠ d.2}

def dot33 (M : Fin a → Fin b → R) (x : Fin a → R) (j : Fin b) : R :=
  ∑ i, M i j * x i

def pairValue33 (M : Fin a → Fin b → R) (z : Block33 a b → R) : R :=
  ∑ j, dot33 M (z ∘ Sum.inl) j * z (.inr j)

def part33 (M : Fin a → Fin b → R) (j : Fin b) :
    (l : Block33 a b) → ({i : Block33 a b // i ≠ l} → R) → Block33 a b → R
  | .inl h, u => Sum.elim
      (hyper33 (fun i => M i j) h
        (fun i => u ⟨.inl i.val,fun e => i.property (Sum.inl.inj e)⟩))
      (fun i => u ⟨.inr i,by simp⟩)
  | .inr h, u =>
      let x := fun i => u ⟨.inl i,by simp⟩
      Sum.elim x (hyper33 (dot33 M x) h
        (fun i => u ⟨.inr i.val,fun e => i.property (Sum.inr.inj e)⟩))

theorem part_eval33 {A : Type} (v : A → K) (M : Fin a → Fin b → MvPolynomial A K)
    (j : Fin b) (l : Block33 a b) (u : {i : Block33 a b // i ≠ l} → MvPolynomial A K) :
    eval v ∘ part33 M j l u =
      part33 (fun i k => eval v (M i k)) j l (eval v ∘ u) := by
  funext p
  cases l with
  | inl h =>
    cases p with
    | inl i =>
      exact hyper_eval33 v (fun k => M k j) h
        (fun k => u ⟨.inl k.val,fun e => k.property (Sum.inl.inj e)⟩) i
    | inr i => rfl
  | inr h =>
    cases p with
    | inl i => rfl
    | inr i =>
      let x := fun k : Fin a => u ⟨.inl k,by simp⟩
      have he : eval v ∘ dot33 M x = dot33 (fun i j => eval v (M i j)) (eval v ∘ x) := by
        funext k
        simp [dot33]
      have ht := hyper_eval33 v (dot33 M x) h
        (fun k => u ⟨.inr k.val,fun e => k.property (Sum.inr.inj e)⟩) i
      rw [he] at ht
      exact ht

theorem part_surject33 (M : Fin a → Fin b → K) (hM : M ≠ 0)
    (z : Block33 a b → K) (hz : pairValue33 M z = 0) :
    ∃ (d : Chart33 a b) (u : Fibre33 d → K), part33 M d.1 d.2 u = z := by
  by_cases h : ∀ j, dot33 M (z ∘ Sum.inl) j = 0
  · have hne : ∃ i j, M i j ≠ 0 := by
      by_contra! h
      exact hM (funext fun i => funext fun j => h i j)
    obtain ⟨i,j,hij⟩ := hne
    obtain ⟨u,hu⟩ := hyper_surject33 (fun t => M t j) (z ∘ Sum.inl) i hij (h j)
    let w : Block33 a b → K := Sum.elim (pin33 i u) (z ∘ Sum.inr)
    refine ⟨(j,.inl i),fun t => w t.val,?_⟩
    have he : (fun t : {l : Fin a // l ≠ i} => w (.inl t.val)) = u := by
      funext t
      simp [w,pin33,t.property]
    funext t
    cases t with
    | inl l =>
        change hyper33 (fun t => M t j) i (fun t => w (.inl t.val)) l = _
        rw [he,hu]
        rfl
    | inr l => rfl
  · obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨u,hu⟩ := hyper_surject33 (dot33 M (z ∘ Sum.inl)) (z ∘ Sum.inr) j hj hz
    let w : Block33 a b → K := Sum.elim (z ∘ Sum.inl) (pin33 j u)
    refine ⟨(j,.inr j),fun t => w t.val,?_⟩
    have he : (fun t : {l : Fin b // l ≠ j} => w (.inr t.val)) = u := by
      funext t
      simp [w,pin33,t.property]
    funext t
    cases t with
    | inl l => rfl
    | inr l =>
        change hyper33 (dot33 M (z ∘ Sum.inl)) j (fun t => w (.inr t.val)) l = _
        rw [he,hu]
        rfl

theorem fibre_card33 (d : Chart33 a b) :
    Fintype.card (Fibre33 d) + 1 = Fintype.card (Block33 a b) := by
  have hc := Fintype.card_subtype_compl (fun t : Block33 a b => t = d.2)
  rw [Fintype.card_subtype_eq] at hc
  have hp : 0 < Fintype.card (Block33 a b) := Fintype.card_pos_iff.mpr ⟨d.2⟩
  have he : Fintype.card (Fibre33 d) = Fintype.card (Block33 a b) - 1 := hc
  omega

#print axioms part_eval33
#print axioms part_surject33
#print axioms fibre_card33
end
end RectangularH3.FortyEight

/-! Any family of dimension less than r misses all nonzero forms in
    the simultaneous radial annihilator on a dense open. -/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {a b r : ℕ} {K I : Type} [Field K] [Fintype I]

def shortChart33 (F : Fin a → Fin b → MvPolynomial I K) (d : Chart33 a b) :
    Block33 a b → MvPolynomial (I ⊕ Fibre33 d) K :=
  part33 (fun i j => rename Sum.inl (F i j)) d.1 d.2 (fun p => X (.inr p))

def value33 (F : Fin a → Fin b → MvPolynomial I K) (s : I → K)
    (i : Fin a) (j : Fin b) := eval s (F i j)

omit [Fintype I] in
theorem short_eval33 (F : Fin a → Fin b → MvPolynomial I K) (d : Chart33 a b)
    (s : I → K) (w : Fibre33 d → K) :
    eval (Sum.elim s w) ∘ shortChart33 F d = part33 (value33 F s) d.1 d.2 w := by
  unfold shortChart33
  rw [part_eval33]
  simp [eval_rename,Function.comp_def]
  rfl

theorem short_family33 (F : Fin a → Fin b → MvPolynomial I K) (h : Fintype.card I < r) :
    Contact.Generic (fun z : Fin r × Block33 a b → K =>
      ∀ s, (∀ i : Fin r, pairValue33 (value33 F s) (fun j => z (i,j)) = 0) → value33 F s = 0) := by
  let P := fun (s : I → K) (x : Block33 a b → K) =>
    value33 F s ≠ 0 ∧ pairValue33 (value33 F s) x = 0
  have lift (s x) (hp : P s x) :
      ∃ (d : Chart33 a b) (u : Fibre33 d → K), eval (Sum.elim s u) ∘ shortChart33 F d = x := by
    obtain ⟨d,u,he⟩ := part_surject33 _ hp.1 x hp.2
    exact ⟨d,u,(short_eval33 F d s u).trans he⟩
  have hc : Fintype.card I < Fintype.card (Fin r)*1 := by simpa using h
  apply (thin_uniform33 Fibre33 P (shortChart33 F) lift (fun d => (fibre_card33 d).le) hc).mono
  intro z hz s hs
  by_contra hn
  exact hz s (fun i => ⟨hn,hs i⟩)

#print axioms short_eval33
#print axioms short_family33
end
end RectangularH3.FortyEight

/-! A rank-two form cannot contain all the marks. Quantifying over the
    four coefficients *after* choosing the marks is essential. -/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {a b r : ℕ} {K : Type} [Field K]

abbrev Coeff35 (a b : ℕ) := Block33 a b ⊕ Block33 a b
abbrev Covector35 (K : Type) [Field K] (a : ℕ) := (Fin a → K) →ₗ[K] K

def twoForm35 (i : Fin a) (j : Fin b) : MvPolynomial (Coeff35 a b) K :=
  X (.inl (.inl i))*X (.inl (.inr j))-X (.inr (.inl i))*X (.inr (.inr j))

def coeff35 (F : Covector35 K a) (i : Fin a) : K :=
  F (fun j => if i = j then 1 else 0)

def point35 (F G : Covector35 K a) (P Q : Covector35 K b) : Coeff35 a b → K :=
  Sum.elim (Sum.elim (coeff35 F) (coeff35 P)) (Sum.elim (coeff35 G) (coeff35 Q))

theorem coeff_value35 (F : Covector35 K a) (x : Fin a → K) :
    ∑ i, coeff35 F i * x i = F x := by
  rw [LinearMap.pi_apply_eq_sum_univ F x]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem det_value35 (F G : Covector35 K a) (P Q : Covector35 K b)
    (v : Block33 a b → K) :
    pairValue33 (value33 twoForm35 (point35 F G P Q)) v =
      F (v ∘ Sum.inl)*P (v ∘ Sum.inr) - G (v ∘ Sum.inl)*Q (v ∘ Sum.inr) := by
  have h (j : Fin b) : dot33 (value33 twoForm35 (point35 F G P Q)) (v ∘ Sum.inl) j =
      F (v ∘ Sum.inl)*coeff35 P j-G (v ∘ Sum.inl)*coeff35 Q j := by
    rw [← coeff_value35 F,← coeff_value35 G,Finset.sum_mul,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [value33,twoForm35,map_sub,map_mul,eval_X,point35,Sum.elim_inl,Sum.elim_inr]
    ring
  rw [← coeff_value35 P,← coeff_value35 Q,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  simp only [Function.comp_apply]
  ring

def Avoid35 (z : Fin r × Block33 a b → K) : Prop :=
  ∀ (F G : Covector35 K a) (P Q : Covector35 K b),
  (∀ i, F (fun j => z (i,.inl j))*P (fun j => z (i,.inr j)) =
    G (fun j => z (i,.inl j))*Q (fun j => z (i,.inr j))) →
    ∀ x y, F x*P y = G x*Q y

theorem avoid35 (h : 2*(a+b) < r) :
    Contact.Generic (fun z : Fin r × Block33 a b → K => Avoid35 z) := by
  have hc : Fintype.card (Coeff35 a b) < r := by
    simp only [Coeff35,Block33,Fintype.card_sum,Fintype.card_fin]
    omega
  apply (short_family33 (K:=K) twoForm35 hc).mono
  intro z hz F G P Q he x y
  have hzero := hz (point35 F G P Q) (fun i => by
    rw [det_value35]
    exact sub_eq_zero.mpr (he i))
  have hxy := det_value35 F G P Q (Sum.elim x y)
  rw [hzero] at hxy
  apply sub_eq_zero.mp
  simpa [pairValue33,dot33,Function.comp_def] using hxy.symm

#print axioms det_value35
#print axioms avoid35
end
end RectangularH3.FortyEight
