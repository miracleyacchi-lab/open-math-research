import ResearchVerification.Friedland.TripleDirectionCharts

/-! Secant geometry for the actual three-plane normalized own
directions. The generic position condition is supplied by a single
finite product of explicitly nonzero polynomials. In particular
no-three-collinear and no concurrence of three disjoint secants
need not be assumed without proof. -/

namespace ResearchVerification.Friedland.TripleSecantGeometry

open TripleOwnConormal TripleDirectionCharts MvPolynomial
open scoped BigOperators

variable {m : ℕ}

def parabola (s : Fin m → ℂ) : Fin m → ℂ := fun i => (s i)^2

/-- Normalized secant determinant for three disjoint pairs on
the parabola. At 0,1,2,3,4,5 its value is 32. -/
noncomputable def detPoly (e : Fin 6 ↪ Fin m) : MvPolynomial (Fin m) ℂ :=
  let a := X (e 0)
  let b := X (e 1)
  let c := X (e 2)
  let d := X (e 3)
  let u := X (e 4)
  let v := X (e 5)
  u*v*(c+d-a-b)-(u+v)*(c*d-a*b)+(a+b)*c*d-(c+d)*a*b

theorem detPoly_ne_zero (e : Fin 6 ↪ Fin m) : detPoly e ≠ 0 := by
  classical
  let f : Fin m → ℂ := fun j =>
    if h : j ∈ Set.range e then ((Classical.choose h : Fin 6).val : ℂ) else 0
  have hf (i : Fin 6) : f (e i)=(i.val : ℂ) := by
    have hi : e i ∈ Set.range e := ⟨i,rfl⟩
    have h : Classical.choose hi=i := e.injective (Classical.choose_spec hi)
    change (if H : e i ∈ Set.range e then ((Classical.choose H : Fin 6).val : ℂ) else 0)=(i.val : ℂ)
    rw [dif_pos hi,h]
  intro hz
  have H := congrArg (eval f) hz
  simp only [detPoly,map_mul,map_add,map_sub,eval_X,hf,map_zero] at H
  norm_num at H

theorem det_identity (s : Fin m → ℂ) (e : Fin 6 ↪ Fin m) :
    dot (line s (parabola s) (e 4) (e 5))
      (cross (line s (parabola s) (e 0) (e 1))
        (line s (parabola s) (e 2) (e 3))) =
      (s (e 1)-s (e 0))*(s (e 3)-s (e 2))*(s (e 5)-s (e 4))*
        eval s (detPoly e) := by
  simp [dot,cross,line,parabola,detPoly,Fin.sum_univ_three]
  ring

abbrev DistinctPair (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

noncomputable def diffPoly (p : DistinctPair m) : MvPolynomial (Fin m) ℂ :=
  X p.val.2-X p.val.1

theorem diffPoly_ne_zero (p : DistinctPair m) : diffPoly p ≠ 0 := by
  classical
  intro H
  let f : Fin m → ℂ := fun j => if j=p.val.2 then 1 else 0
  have hz := congrArg (eval f) H
  simp [diffPoly,f,p.property] at hz

/-- There is one actual collection of heads satisfying ALL the
finitely many secant conditions. The product is itself nonzero. -/
theorem exists_generic_parabola (m : ℕ) :
    ∃ s : Fin m → ℂ,Function.Injective s ∧
      (∀ e : Fin 6 ↪ Fin m,
        dot (line s (parabola s) (e 4) (e 5))
          (cross (line s (parabola s) (e 0) (e 1))
            (line s (parabola s) (e 2) (e 3))) ≠ 0) := by
  classical
  let : Fintype (DistinctPair m) := Fintype.ofFinite _
  let : Fintype (Fin 6 ↪ Fin m) := Fintype.ofFinite _
  let P : MvPolynomial (Fin m) ℂ :=
    (∏ p : DistinctPair m,diffPoly p)*(∏ e : Fin 6 ↪ Fin m,detPoly e)
  have hp : P ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun p _ => diffPoly_ne_zero p))
    (Finset.prod_ne_zero_iff.mpr (fun e _ => detPoly_ne_zero e))
  have H : ∃ s : Fin m → ℂ,eval s P ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro s
    rw [h s,map_zero]
  obtain ⟨s,hs⟩ := H
  have hprod : (∏ p : DistinctPair m,eval s (diffPoly p))*
      (∏ e : Fin 6 ↪ Fin m,eval s (detPoly e)) ≠ 0 := by
    simpa only [P,map_mul,map_prod] using hs
  have hdiff : ∀ p : DistinctPair m,eval s (diffPoly p) ≠ 0 :=
    fun p => Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hprod) p (Finset.mem_univ p)
  have hdet : ∀ e : Fin 6 ↪ Fin m,eval s (detPoly e) ≠ 0 :=
    fun e => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod) e (Finset.mem_univ e)
  have hinj : Function.Injective s := by
    intro i j h
    by_contra hij
    have hn := hdiff ⟨(i,j),hij⟩
    apply hn
    simp [diffPoly,h]
  refine ⟨s,hinj,?_⟩
  intro e
  rw [det_identity]
  have hne (i j : Fin 6) (h : i ≠ j) : s (e j)-s (e i) ≠ 0 :=
    sub_ne_zero.mpr (fun H => h (e.injective (hinj H)).symm)
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (hne 0 1 (by decide)) (hne 2 3 (by decide)))
    (hne 4 5 (by decide))) (hdet e)

abbrev Edge (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

def Endpoint (e : Edge m) (k : Fin m) : Prop :=
  k=e.val.1 ∨ k=e.val.2

def edgeLine (s t : Fin m → ℂ) (e : Edge m) : Vec :=
  line s t e.val.1 e.val.2

theorem dot_line_eq (s t : Fin m → ℂ) (x : Vec) (i j : Fin m) :
    dot (line s t i j) x=secantEval s t x i j := by
  unfold dot secantEval
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

theorem secant_swap (s t : Fin m → ℂ) (x : Vec) (i j : Fin m) :
    secantEval s t x j i= -secantEval s t x i j := by
  simp [secantEval,line,Fin.sum_univ_three]
  ring

theorem line_two_ne_zero (s t : Fin m → ℂ) (hs : Function.Injective s)
    (e : Edge m) : edgeLine s t e 2 ≠ 0 := by
  change s e.val.2-s e.val.1 ≠ 0
  exact sub_ne_zero.mpr (fun H => (ne_of_lt e.property) (hs H).symm)

theorem endpoint_dot (s t : Fin m → ℂ) (e : Edge m) (k : Fin m)
    (hk : Endpoint e k) : dot (edgeLine s t e) (head s t k)=0 := by
  change dot (line s t e.val.1 e.val.2) (head s t k)=0
  rw [dot_line_eq]
  rcases hk with h|h
  · rw [h]
    exact line_at_left s t _ _
  · rw [h]
    exact line_at_right s t _ _

theorem fresh_endpoint (e f : Edge m) (hef : e ≠ f) :
    ∃ k,Endpoint f k ∧ ¬ Endpoint e k := by
  by_contra! H
  have h₁ := H f.val.1 (Or.inl rfl)
  have h₂ := H f.val.2 (Or.inr rfl)
  have he := e.property
  have hf := f.property
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · omega
  · exact hef (Subtype.ext (Prod.ext h₁.symm h₂.symm))
  · omega
  · omega

/-- Distinct unoriented secants are genuinely independent when
no three marked directions are collinear. -/
theorem independent_edges (s t : Fin m → ℂ) (hs : Function.Injective s)
    (hg : ∀ i j k : Fin m,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (e f : Edge m) (hef : e ≠ f) :
    cross (edgeLine s t e) (edgeLine s t f) ≠ 0 := by
  let L := edgeLine s t e
  let M := edgeLine s t f
  intro hz
  obtain ⟨k,hkf,hke⟩ := fresh_endpoint e f hef
  have h₀ := congrFun hz (0 : Fin 3)
  have h₁ := congrFun hz (1 : Fin 3)
  change L 1*M 2-L 2*M 1=0 at h₀
  change L 2*M 0-L 0*M 2=0 at h₁
  have hprop (l : Fin 3) : M 2*L l=L 2*M l := by
    fin_cases l
    · change M 2*L 0=L 2*M 0
      linear_combination -h₁
    · change M 2*L 1=L 2*M 1
      linear_combination h₀
    · change M 2*L 2=L 2*M 2
      ring
  let y := head s t k
  have hMy : dot M y=0 := endpoint_dot s t f k hkf
  have hsum : M 2*dot L y=L 2*dot M y := by
    unfold dot
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = (M 2*L l)*y l := by ring
      _ = (L 2*M l)*y l := by rw [hprop]
      _ = _ := by ring
  rw [hMy,mul_zero] at hsum
  have hLy := (mul_eq_zero.mp hsum).resolve_left (line_two_ne_zero s t hs f)
  change dot (line s t e.val.1 e.val.2) (head s t k)=0 at hLy
  rw [dot_line_eq] at hLy
  exact hg e.val.1 e.val.2 k (ne_of_lt e.property)
    (fun h => hke (Or.inl h.symm)) (fun h => hke (Or.inr h.symm)) hLy

def Unmarked (s t : Fin m → ℂ) (x : Vec) : Prop :=
  ∀ k : Fin m,∀ c : ℂ,x ≠ fun l => c*head s t k l

/-- Two distinct lost edges through an unmarked nonzero direction
cannot share an endpoint. -/
theorem lost_disjoint (s t : Fin m → ℂ) (hs : Function.Injective s)
    (hg : ∀ i j k : Fin m,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (x : Vec) (hx : x ≠ 0) (hu : Unmarked s t x)
    (e f : Edge m) (hef : e ≠ f)
    (he : dot (edgeLine s t e) x=0) (hf : dot (edgeLine s t f) x=0)
    (k : Fin m) (hek : Endpoint e k) (hfk : Endpoint f k) : False := by
  have hy : head s t k ≠ 0 := by
    intro H
    have H' := congrFun H (0 : Fin 3)
    change (1 : ℂ)=0 at H'
    exact one_ne_zero H'
  obtain ⟨c,_,H⟩ := same_direction (edgeLine s t e) (edgeLine s t f)
    x (head s t k) (independent_edges s t hs hg e f hef) hx hy he hf
    (endpoint_dot s t e k hek) (endpoint_dot s t f k hfk)
  exact hu k c H

/-- Three distinct lost edges with disjoint endpoints would
contradict the nonzero determinant condition. -/
theorem no_three_disjoint (s t : Fin m → ℂ) (e : Fin 6 ↪ Fin m)
    (x : Vec) (hx : x ≠ 0)
    (hdet : dot (line s t (e 4) (e 5))
      (cross (line s t (e 0) (e 1)) (line s t (e 2) (e 3))) ≠ 0)
    (h₁ : dot (line s t (e 0) (e 1)) x=0)
    (h₂ : dot (line s t (e 2) (e 3)) x=0)
    (h₃ : dot (line s t (e 4) (e 5)) x=0) : False := by
  let L := line s t (e 0) (e 1)
  let M := line s t (e 2) (e 3)
  let N := line s t (e 4) (e 5)
  have hcross : cross L M ≠ 0 := by
    intro h
    apply hdet
    change dot N (cross L M)=0
    rw [h]
    simp [dot]
  obtain ⟨k,hxk,hck,_⟩ := two_covers L M x hcross hx h₁ h₂
  have hsum : cross L M k*dot N x=dot N (cross L M)*x k := by
    unfold dot
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = N l*(cross L M k*x l) := by ring
      _ = N l*(cross L M l*x k) := by rw [cross_proportional L M x h₁ h₂ k l]
      _ = _ := by ring
  change dot N x=0 at h₃
  rw [h₃,mul_zero] at hsum
  exact (mul_ne_zero hdet hxk) hsum.symm

noncomputable def lostEdges (s t : Fin m → ℂ) (x : Vec) :
    Finset (Edge m) := by
  classical
  let : Fintype (Edge m) := Fintype.ofFinite _
  exact Finset.univ.filter (fun e => dot (edgeLine s t e) x=0)

noncomputable def lostCells (s t : Fin m → ℂ) (x : Vec) :
    Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ secantEval s t x p.1 p.2=0)

theorem mem_lostEdges (s t : Fin m → ℂ) (x : Vec) (e : Edge m) :
    e ∈ lostEdges s t x ↔ dot (edgeLine s t e) x=0 := by
  classical
  simp [lostEdges]

theorem mem_lostCells (s t : Fin m → ℂ) (x : Vec) (i j : Fin m) :
    (i,j) ∈ lostCells s t x ↔ i ≠ j ∧ secantEval s t x i j=0 := by
  classical
  simp [lostCells]

/-- Each unoriented lost secant contributes at most two ordered
tensor cells; the proof uses the actual orientation reversal. -/
theorem lost_cells_bound (s t : Fin m → ℂ) (x : Vec) :
    (lostCells s t x).card ≤ 2*(lostEdges s t x).card := by
  classical
  let E := lostEdges s t x
  let A := E.image (fun e : Edge m => e.val)
  let B := E.image (fun e : Edge m => (e.val.2,e.val.1))
  have hsub : lostCells s t x ⊆ A ∪ B := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hne,hz⟩ := (mem_lostCells s t x i j).mp hp
    rcases lt_or_gt_of_ne hne with hij|hji
    · apply Finset.mem_union.mpr
      left
      refine Finset.mem_image.mpr ⟨⟨(i,j),hij⟩,?_,rfl⟩
      apply (mem_lostEdges s t x _).mpr
      change dot (line s t i j) x=0
      rwa [dot_line_eq]
    · apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨⟨(j,i),hji⟩,?_,rfl⟩
      apply (mem_lostEdges s t x _).mpr
      change dot (line s t j i) x=0
      rw [dot_line_eq,secant_swap,hz,neg_zero]
  have hA : A.card ≤ E.card := Finset.card_image_le
  have hB : B.card ≤ E.card := Finset.card_image_le
  have H := Finset.card_le_card hsub
  have H' := Finset.card_union_le A B
  change (lostCells s t x).card ≤ 2*E.card
  omega

#print axioms exists_generic_parabola
#print axioms independent_edges
#print axioms lost_disjoint
#print axioms no_three_disjoint
#print axioms lost_cells_bound

end ResearchVerification.Friedland.TripleSecantGeometry
