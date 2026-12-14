import SC
-- ResearchVerification.Friedland.PairOwnConormal
section


/-! Exact coordinate normal form of the two-plane own-mark conormal.
The long factors are normalized to distinct coordinate units, and
own first directions are (1,t_i), including repeated slopes.
This proves the own-mark parameter count, not the remaining generic
radial rank or incidence claims. -/

namespace ResearchVerification.Friedland.PairOwnConormal

abbrev Axis (I U : Type) := I ⊕ U
abbrev Tensor (I U : Type) := Fin 2 × Axis I U × Axis I U → ℂ

def Conditions {I U : Type} (t : I → ℂ) (F : Tensor I U) : Prop :=
  (∀ i s, F (s,.inl i,.inl i)=0) ∧
  (∀ i k, F (0,.inl i,k)+t i*F (1,.inl i,k)=0) ∧
  (∀ j i, F (0,j,.inl i)+t i*F (1,j,.inl i)=0)

def space {I U : Type} (t : I → ℂ) : Submodule ℂ (Tensor I U) where
  carrier := {F | Conditions t F}
  zero_mem' := by simp [Conditions]
  add_mem' := by
    intro F G hF hG
    rcases hF with ⟨hFd,hFr,hFc⟩
    rcases hG with ⟨hGd,hGr,hGc⟩
    refine ⟨?_,?_,?_⟩
    · intro i s
      simp [hFd i s,hGd i s]
    · intro i k
      change (F (0,.inl i,k)+G (0,.inl i,k))+
        t i*(F (1,.inl i,k)+G (1,.inl i,k))=0
      linear_combination hFr i k+hGr i k
    · intro j i
      change (F (0,j,.inl i)+G (0,j,.inl i))+
        t i*(F (1,j,.inl i)+G (1,j,.inl i))=0
      linear_combination hFc j i+hGc j i
  smul_mem' := by
    intro a F hF
    rcases hF with ⟨hFd,hFr,hFc⟩
    refine ⟨?_,?_,?_⟩
    · intro i s
      simp [hFd i s]
    · intro i k
      change a*F (0,.inl i,k)+t i*(a*F (1,.inl i,k))=0
      linear_combination a*hFr i k
    · intro j i
      change a*F (0,j,.inl i)+t i*(a*F (1,j,.inl i))=0
      linear_combination a*hFc j i

abbrev Same {I : Type} (t : I → ℂ) :=
  {p : I × I // p.1 ≠ p.2 ∧ t p.1=t p.2}

abbrev Coord {I : Type} (U : Type) (t : I → ℂ) :=
  (Fin 2 × U × U) ⊕ ((I × U) ⊕ ((U × I) ⊕ Same t))

def coordTensor {I U : Type} (t : I → ℂ) : Coord U t → Fin 2 × Axis I U × Axis I U
  | .inl (s,j,k) => (s,.inr j,.inr k)
  | .inr (.inl (j,k)) => (1,.inl j,.inr k)
  | .inr (.inr (.inl (j,k))) => (1,.inr j,.inl k)
  | .inr (.inr (.inr p)) => (1,.inl p.val.1,.inl p.val.2)

/-- Retain both entries in an unmarked cell, and one in a strip
or same-slope off-diagonal marked cell. -/
def pack {I U : Type} (t : I → ℂ) :
    space (U:=U) t →ₗ[ℂ] (Coord U t → ℂ) where
  toFun F q := F.val (coordTensor t q)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem pack_zero {I U : Type} (t : I → ℂ)
    (F : space (U:=U) t) (h : pack t F=0) : F=0 := by
  classical
  have hcond : Conditions t F.val := F.property
  rcases hcond with ⟨hdiag,hrow,hcol⟩
  have hget (q : Coord U t) : F.val (coordTensor t q)=0 := congrFun h q
  have hl (i : I) (k : Axis I U) (hz : F.val (1,.inl i,k)=0) (s : Fin 2) :
      F.val (s,.inl i,k)=0 := by
    have hh := hrow i k
    rw [hz,mul_zero,add_zero] at hh
    fin_cases s
    · exact hh
    · exact hz
  have hr (j : Axis I U) (i : I) (hz : F.val (1,j,.inl i)=0) (s : Fin 2) :
      F.val (s,j,.inl i)=0 := by
    have hh := hcol j i
    rw [hz,mul_zero,add_zero] at hh
    fin_cases s
    · exact hh
    · exact hz
  apply Subtype.ext
  funext p
  obtain ⟨s,j,k⟩ := p
  rcases j with j|j <;> rcases k with k|k
  · by_cases he : j=k
    · subst k
      exact hdiag j s
    · by_cases ht : t j=t k
      · exact hl j (.inl k) (hget (.inr (.inr (.inr ⟨(j,k),he,ht⟩)))) s
      · have H : (t j-t k)*F.val (1,.inl j,.inl k)=0 := by
          linear_combination hrow j (.inl k)-hcol (.inl j) k
        exact hl j (.inl k) ((mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr ht)) s
  · exact hl j (.inr k) (hget (.inr (.inl (j,k)))) s
  · exact hr (.inr j) k (hget (.inr (.inr (.inl (j,k))))) s
  · exact hget (.inl (s,j,k))

theorem pack_injective {I U : Type} (t : I → ℂ) :
    Function.Injective (pack (U:=U) t) := by
  intro F G h
  apply sub_eq_zero.mp
  apply pack_zero t
  rw [map_sub,h,sub_self]

def coeff (t x : ℂ) (s : Fin 2) : ℂ := if s=0 then -t*x else x

/-- Construct the literal tensor from arbitrary independent coordinates. -/
noncomputable def raw {I U : Type} (t : I → ℂ) (f : Coord U t → ℂ) :
    Tensor I U := by
  classical
  exact fun (s,j,k) => match j,k with
    | .inr j,.inr k => f (.inl (s,j,k))
    | .inl j,.inr k => coeff (t j) (f (.inr (.inl (j,k)))) s
    | .inr j,.inl k => coeff (t k) (f (.inr (.inr (.inl (j,k))))) s
    | .inl j,.inl k => if h : j ≠ k ∧ t j=t k then
        coeff (t j) (f (.inr (.inr (.inr ⟨(j,k),h⟩)))) s
      else 0

theorem raw_conditions {I U : Type} (t : I → ℂ) (f : Coord U t → ℂ) :
    Conditions t (raw t f) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i s
    simp [raw]
  · intro i k
    rcases k with k|k
    · by_cases h : i ≠ k ∧ t i=t k <;> simp [raw,h,coeff]
    · simp [raw,coeff]
  · intro j i
    rcases j with j|j
    · by_cases h : j ≠ i ∧ t j=t i
      · simp [raw,h,coeff]
      · simp [raw,h]
    · simp [raw,coeff]

theorem pack_surjective {I U : Type} (t : I → ℂ) :
    Function.Surjective (pack (U:=U) t) := by
  classical
  intro f
  refine ⟨⟨raw t f,raw_conditions t f⟩,?_⟩
  funext q
  change raw t f (coordTensor t q)=f q
  rcases q with ⟨s,j,k⟩|⟨j,k⟩|⟨j,k⟩|p
  · rfl
  · simp [raw,coordTensor,coeff]
  · simp [raw,coordTensor,coeff]
  · rcases p with ⟨⟨j,k⟩,h⟩
    simp [raw,coordTensor,coeff,h]

/-- Exact dimension 2u^2 + 2ku + S, with S counting actual
ordered same-slope distinct marked pairs. -/
theorem finrank_eq {I U : Type} [Fintype I] [Fintype U] (t : I → ℂ) :
    Module.finrank ℂ (space (U:=U) t)=
      2*Fintype.card U*Fintype.card U+2*Fintype.card I*Fintype.card U+
        Nat.card (Same t) := by
  classical
  let : Fintype (Same t) := Fintype.ofFinite _
  let e := LinearEquiv.ofBijective (pack (U:=U) t)
    ⟨pack_injective t,pack_surjective t⟩
  have H := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at H
  rw [H]
  simp only [Coord,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.card_eq_fintype_card]
  ring


end ResearchVerification.Friedland.PairOwnConormal

end

-- ResearchVerification.Friedland.ScalarSupportDetector
section


/-! Simultaneous scalar radial detection on finitely many actual
coordinate supports. Each support of cardinality at most r has a
coordinate-unit specialization. The product of nonzero determinant
polynomials gives the same r pairs for every support. -/

namespace ResearchVerification.Friedland.ScalarSupportDetector

open MvPolynomial
open scoped BigOperators

variable {J C R Q : Type}
  [Fintype J] [Fintype C] [Fintype R] [Fintype Q]

abbrev Param (J C R : Type) := R × (J ⊕ C)

noncomputable def matrix (e : Q ↪ J × C) :
    Matrix Q R (MvPolynomial (Param J C R) ℂ) :=
  fun q r => X (r,.inl (e q).1)*X (r,.inr (e q).2)

omit [Fintype J] [Fintype C] in
/-- The rectangular evaluation matrix is surjective at an actual
coordinate-unit specialization, whenever its row count fits. -/
theorem local_specialization (e : Q ↪ J × C)
    (hcard : Fintype.card Q ≤ Fintype.card R) :
    ∃ x : Param J C R → ℂ,
      Function.Surjective ((matrix e).map (eval x)).mulVec := by
  classical
  let eq := Fintype.equivFin Q
  let er := Fintype.equivFin R
  let iota : Q → R := fun q => er.symm ⟨(eq q).val,
    lt_of_lt_of_le (eq q).isLt hcard⟩
  have hi : Function.Injective iota := by
    intro q p h
    apply eq.injective
    apply Fin.ext
    have H := congrArg (fun i : Fin (Fintype.card R) => i.val) (er.symm.injective h)
    exact H
  let Y : R → J → ℂ := Function.extend iota
    (fun q j => if j=(e q).1 then 1 else 0) (fun _ _ => 0)
  let Z : R → C → ℂ := Function.extend iota
    (fun q k => if k=(e q).2 then 1 else 0) (fun _ _ => 0)
  let x : Param J C R → ℂ := fun (r,s) => s.elim (Y r) (Z r)
  have he (q p : Q) :
      eval x (matrix e q (iota p))=if q=p then 1 else 0 := by
    have hy (j : J) : Y (iota p) j=if j=(e p).1 then 1 else 0 := by
      simp only [Y,hi.extend_apply]
    have hz (k : C) : Z (iota p) k=if k=(e p).2 then 1 else 0 := by
      simp only [Z,hi.extend_apply]
    simp only [matrix,map_mul,eval_X,x,Sum.elim_inl,Sum.elim_inr,hy,hz]
    by_cases h : q=p
    · subst p
      simp
    · have hne : e q ≠ e p := fun hp => h (e.injective hp)
      by_cases hj : (e q).1=(e p).1
      · have hk : (e q).2 ≠ (e p).2 := fun hk => hne (Prod.ext hj hk)
        simp [h,hj,hk]
      · simp [h,hj]
  refine ⟨x,?_⟩
  intro T
  let v : R → ℂ := fun r => ∑ p : Q, if iota p=r then T p else 0
  refine ⟨v,?_⟩
  funext q
  change ((matrix e).map (eval x)).mulVec
    (fun r => ∑ p : Q, if iota p=r then T p else 0) q=T q
  rw [TensorBorderGlue.mulVec_column_extension]
  simp only [Matrix.map_apply,he,ite_mul,one_mul,zero_mul]
  simp

omit [Fintype J] [Fintype C] in
/-- Row surjectivity implies that the actual scalar radial equations
have zero kernel on the indicated support. -/
theorem zero_of_surjective (e : Q ↪ J × C) (x : Param J C R → ℂ)
    (hs : Function.Surjective ((matrix e).map (eval x)).mulVec)
    (f : Q → ℂ)
    (hf : ∀ r, (∑ q, f q*x (r,.inl (e q).1)*x (r,.inr (e q).2))=0) :
    f=0 := by
  classical
  let M := (matrix e).map (eval x)
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hL : A.transpose*M.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hA
  have hzero : M.transpose.mulVec f=0 := by
    funext r
    have H := hf r
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,M,Matrix.map_apply,
      matrix,map_mul,eval_X,Pi.zero_apply]
    calc
      _ = ∑ q, f q*x (r,.inl (e q).1)*x (r,.inr (e q).2) := by
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = 0 := H
  calc
    f=(1 : Matrix Q Q ℂ).mulVec f := by simp
    _=(A.transpose*M.transpose).mulVec f := by rw [hL]
    _=A.transpose.mulVec (M.transpose.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _=0 := by rw [hzero]; simp

section Simultaneous

variable {K : Type} [Fintype K]

omit [Fintype J] [Fintype C] in
/-- All actual coordinate supports can be detected by a single tuple
of shared radial pairs, even with different support cardinalities. -/
theorem simultaneous (U : K → Type) [∀ k,Fintype (U k)]
    (e : ∀ k,U k ↪ J × C)
    (hcard : ∀ k,Fintype.card (U k) ≤ Fintype.card R) :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ (k : K) (f : U k → ℂ),
        (∀ r, (∑ q, f q*Y r (e k q).1*Z r (e k q).2)=0) → f=0 := by
  classical
  choose x hx using fun k => local_specialization (e k) (hcard k)
  choose P hP hgood using fun k => CommonBorderGlue.surjectivity_polynomial
    (matrix (e k)) (x k) (hx k)
  have hprod : (∏ k,P k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hP k
  have hex : ∃ x : Param J C R → ℂ, eval x (∏ k,P k) ≠ 0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  have hvals : (∏ k,eval x (P k)) ≠ 0 := by simpa only [map_prod] using hx
  refine ⟨fun r j => x (r,.inl j),fun r k => x (r,.inr k),?_⟩
  intro k f hf
  exact zero_of_surjective (e k) x
    (hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))) f hf

end Simultaneous


end ResearchVerification.Friedland.ScalarSupportDetector

end

-- ResearchVerification.Friedland.PairRankOneExclusion
section



/-! Eliminate all first-rank-one forms in the normalized two-plane
conormal by the actual common radial pair tuple. The only numerical
hypothesis is the cardinality of each exact scalar support. -/

namespace ResearchVerification.Friedland.PairRankOneExclusion

open scoped BigOperators
open PairOwnConormal

variable {I U R : Type}

def allowed (t : I → ℂ) (g : Option I) : Axis I U → Prop
  | .inl i => ∃ j, g=some j ∧ t i=t j
  | .inr _ => True

def good (t : I → ℂ) (g : Option I) (p : Axis I U × Axis I U) : Prop :=
  allowed t g p.1 ∧ allowed t g p.2 ∧
    ∀ i : I, p ≠ (.inl i,.inl i)

abbrev Support (t : I → ℂ) (g : Option I) :=
  {p : Axis I U × Axis I U // good t g p}

def embed (t : I → ℂ) (g : Option I) : Support (U:=U) t g ↪ Axis I U × Axis I U :=
  ⟨Subtype.val,Subtype.val_injective⟩

/-- First-rank-one own conormals can only be supported on the unmarked
core or on the core plus one repeated-slope group, excluding its diagonal. -/
theorem rank_one_support (t : I → ℂ) (F : Tensor I U)
    (hF : Conditions t F) (a b : ℂ) (Q : Axis I U × Axis I U → ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h0 : ∀ j k, F (0,j,k)=a*Q (j,k))
    (h1 : ∀ j k, F (1,j,k)=b*Q (j,k)) :
    ∃ g : Option I, ∀ p, ¬good t g p → Q p=0 := by
  classical
  rcases hF with ⟨hdiag,hrow,hcol⟩
  have hD (i : I) : Q (.inl i,.inl i)=0 := by
    rcases hab with ha|hb
    · have H := hdiag i 0
      rw [h0] at H
      exact (mul_eq_zero.mp H).resolve_left ha
    · have H := hdiag i 1
      rw [h1] at H
      exact (mul_eq_zero.mp H).resolve_left hb
  have hL (i : I) (k : Axis I U) (h : a+t i*b ≠ 0) : Q (.inl i,k)=0 := by
    have H := hrow i k
    rw [h0,h1] at H
    have H' : (a+t i*b)*Q (.inl i,k)=0 := by linear_combination H
    exact (mul_eq_zero.mp H').resolve_left h
  have hR (j : Axis I U) (i : I) (h : a+t i*b ≠ 0) : Q (j,.inl i)=0 := by
    have H := hcol j i
    rw [h0,h1] at H
    have H' : (a+t i*b)*Q (j,.inl i)=0 := by linear_combination H
    exact (mul_eq_zero.mp H').resolve_left h
  have hgroup : ∃ g : Option I, ∀ i : I, ¬allowed (U:=U) t g (.inl i) →
      a+t i*b ≠ 0 := by
    by_cases he : ∃ i : I,a+t i*b=0
    · obtain ⟨j,hj⟩ := he
      have hb : b ≠ 0 := by
        intro he
        have ha : a=0 := by simpa [he] using hj
        exact hab.elim (fun h => h ha) (fun h => h he)
      refine ⟨some j,?_⟩
      intro i hallowed hi
      have H : (t i-t j)*b=0 := by linear_combination hi-hj
      have ht : t i=t j := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hb)
      exact hallowed ⟨j,rfl,ht⟩
    · refine ⟨none,?_⟩
      intro i _ hi
      exact he ⟨i,hi⟩
  obtain ⟨g,hg⟩ := hgroup
  refine ⟨g,?_⟩
  intro p hn
  by_contra hq
  apply hn
  refine ⟨?_,?_,?_⟩
  · rcases p with ⟨j,k⟩
    cases j with
    | inl i =>
      by_contra hh
      exact hq (hL i k (hg i hh))
    | inr j => trivial
  · rcases p with ⟨j,k⟩
    cases k with
    | inl i =>
      by_contra hh
      exact hq (hR j i (hg i hh))
    | inr k => trivial
  · intro i hi
    rw [hi] at hq
    exact hq (hD i)

/-- The same radial tuple eliminates every first-rank-one conormal,
even though its scalar coefficients and repeated-slope group are
chosen after the tuple. -/
theorem exists_no_rank_one [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ)
    (hcard : ∀ g : Option I,Nat.card (Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Y Z : R → Axis I U → ℂ,
      ∀ (F : Tensor I U) (a b : ℂ) (Q : Axis I U × Axis I U → ℂ),
        Conditions t F → (a ≠ 0 ∨ b ≠ 0) →
        (∀ j k,F (0,j,k)=a*Q (j,k)) →
        (∀ j k,F (1,j,k)=b*Q (j,k)) →
        (∀ r s,(∑ p : Axis I U × Axis I U,F (s,p.1,p.2)*Y r p.1*Z r p.2)=0) →
        Q=0 := by
  classical
  let S (g : Option I) := Support (U:=U) t g
  let : ∀ g : Option I,Fintype (S g) := fun g => Subtype.fintype (good t g)
  have hsize (g : Option I) : Fintype.card (S g) ≤ Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard g
  obtain ⟨Y,Z,hdet⟩ := ScalarSupportDetector.simultaneous
    (R:=R) S (embed (U:=U) t) hsize
  refine ⟨Y,Z,?_⟩
  intro F a b Q hF hab h0 h1 hrad
  obtain ⟨g,hg⟩ := rank_one_support t F hF a b Q hab h0 h1
  have hradQ (r : R) :
      (∑ p : Axis I U × Axis I U,Q p*Y r p.1*Z r p.2)=0 := by
    rcases hab with ha|hb
    · have H := hrad r 0
      simp_rw [h0] at H
      have HH : a*(∑ p : Axis I U × Axis I U,Q p*Y r p.1*Z r p.2)=0 := by
        rw [Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro p _
        ring
      exact (mul_eq_zero.mp HH).resolve_left ha
    · have H := hrad r 1
      simp_rw [h1] at H
      have HH : b*(∑ p : Axis I U × Axis I U,Q p*Y r p.1*Z r p.2)=0 := by
        rw [Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro p _
        ring
      exact (mul_eq_zero.mp HH).resolve_left hb
  have hres (r : R) :
      (∑ q : S g,Q q.val*Y r q.val.1*Z r q.val.2)=0 := by
    let f (p : Axis I U × Axis I U) := Q p*Y r p.1*Z r p.2
    have hsum := Fintype.sum_subtype_add_sum_subtype (good t g) f
    have hzero : (∑ q : {p : Axis I U × Axis I U // ¬good t g p},f q.val)=0 := by
      apply Finset.sum_eq_zero
      intro q _
      simp [f,hg q.val q.property]
    rw [hzero,add_zero] at hsum
    exact hsum.trans (hradQ r)
  have H := hdet g (fun q => Q q.val) hres
  funext p
  by_cases hp : good t g p
  · exact congrFun H ⟨p,hp⟩
  · exact hg p hp


end ResearchVerification.Friedland.PairRankOneExclusion

end

-- ResearchVerification.Friedland.PairSupportCardinality
section


/-! Exact size of the scalar carrier for a repeated-slope group.
The support consists of a square on the unmarked coordinates and
the group, with exactly the group's marked diagonal removed. -/

namespace ResearchVerification.Friedland.PairSupportCardinality

open PairRankOneExclusion PairOwnConormal
open scoped BigOperators

variable {I U R : Type}

abbrev Group (t : I → ℂ) (g : Option I) :=
  {i : I // ∃ j, g=some j ∧ t i=t j}

abbrev Allowed (U : Type) (t : I → ℂ) (g : Option I) :=
  {j : Axis I U // allowed t g j}

abbrev AllowedPair (U : Type) (t : I → ℂ) (g : Option I) :=
  {p : Axis I U × Axis I U // allowed t g p.1 ∧ allowed t g p.2}

def diagonal (t : I → ℂ) (g : Option I) (p : AllowedPair U t g) : Prop :=
  ∃ i : I, p.val=(.inl i,.inl i)

def allowedEquiv (t : I → ℂ) (g : Option I) :
    Allowed U t g ≃ Group t g ⊕ U where
  toFun := fun j => match j with
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr u,_⟩ => .inr u
  invFun := fun j => match j with
    | .inl i => ⟨.inl i.val,i.property⟩
    | .inr u => ⟨.inr u, trivial⟩
  left_inv := by
    rintro ⟨i,h⟩
    cases i <;> rfl
  right_inv := by
    intro i
    cases i <;> rfl

def pairEquiv (t : I → ℂ) (g : Option I) :
    AllowedPair U t g ≃ Allowed U t g × Allowed U t g where
  toFun p := (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
  left_inv := by rintro ⟨⟨j,k⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩; rfl

def supportEquiv (t : I → ℂ) (g : Option I) :
    Support (U:=U) t g ≃ {p : AllowedPair U t g // ¬diagonal t g p} where
  toFun p := ⟨⟨p.val,p.property.1,p.property.2.1⟩,
    fun ⟨i,hi⟩ => p.property.2.2 i hi⟩
  invFun p := ⟨p.val.val,p.val.property.1,p.val.property.2,
    fun i hi => p.property ⟨i,hi⟩⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

noncomputable def diagEquiv (t : I → ℂ) (g : Option I) :
    Group t g ≃ {p : AllowedPair U t g // diagonal t g p} := by
  let f : Group t g → {p : AllowedPair U t g // diagonal t g p} :=
    fun i => ⟨⟨(.inl i.val,.inl i.val),i.property,i.property⟩,⟨i.val,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply Subtype.ext
    have H := congrArg (fun p : {p : AllowedPair U t g // diagonal t g p} =>
      p.val.val.1) h
    exact Sum.inl.inj H
  · intro p
    obtain ⟨i,hi⟩ := p.property
    have ha := p.val.property.1
    rw [hi] at ha
    refine ⟨⟨i,ha⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hi.symm

theorem support_card [Fintype I] [Fintype U] (t : I → ℂ) (g : Option I) :
    Nat.card (Support (U:=U) t g)=
      (Fintype.card U+Nat.card (Group t g))^2-Nat.card (Group t g) := by
  classical
  let : Fintype (Group t g) := Fintype.ofFinite _
  let : Fintype (Allowed U t g) := Fintype.ofFinite _
  let : Fintype (AllowedPair U t g) := Fintype.ofFinite _
  let : Fintype (Support (U:=U) t g) := Fintype.ofFinite _
  let : Fintype {p : AllowedPair U t g // diagonal t g p} := Fintype.ofFinite _
  let : Fintype {p : AllowedPair U t g // ¬diagonal t g p} := Fintype.ofFinite _
  have ha := Fintype.card_congr (allowedEquiv (U:=U) t g)
  rw [Fintype.card_sum] at ha
  have hp := Fintype.card_congr (pairEquiv (U:=U) t g)
  rw [Fintype.card_prod,ha] at hp
  have hd := Fintype.card_congr (diagEquiv (U:=U) t g)
  have h := Fintype.card_congr (supportEquiv (U:=U) t g)
  rw [Fintype.card_subtype_compl (diagonal t g),hp,← hd] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h]
  rw [add_comm (Fintype.card U),pow_two]

/-- The carrier count increases with the repeated-slope group size,
including the empty group for first directions not equal to any mark. -/
theorem support_size_monotone (u : ℕ) : Monotone (fun g : ℕ => (u+g)^2-g) := by
  apply monotone_nat_of_le_succ
  intro g
  have H : (u+(g+1))^2=(u+g)^2+2*(u+g)+1 := by ring
  rw [H]
  omega

theorem scalar_gate [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ) (G : ℕ)
    (hgroup : ∀ g : Option I,Nat.card (Group t g) ≤ G)
    (hbudget : (Fintype.card U+G)^2-G ≤ Fintype.card R) :
    ∃ Y Z : R → Axis I U → ℂ,
      ∀ (F : Tensor I U) (a b : ℂ) (Q : Axis I U × Axis I U → ℂ),
        Conditions t F → (a ≠ 0 ∨ b ≠ 0) →
        (∀ j k,F (0,j,k)=a*Q (j,k)) →
        (∀ j k,F (1,j,k)=b*Q (j,k)) →
        (∀ r s,(∑ p : Axis I U × Axis I U,F (s,p.1,p.2)*Y r p.1*Z r p.2)=0) →
        Q=0 := by
  apply exists_no_rank_one t
  intro g
  rw [support_card]
  exact ((support_size_monotone (Fintype.card U)) (hgroup g)).trans hbudget


end ResearchVerification.Friedland.PairSupportCardinality

end

-- ResearchVerification.Friedland.SquareH2.ScheduleLabelRealization
section


/-! Actual labels for the grouped square proof. Each original point
is a pair of a globally unique group identifier and a label in
that group's finite fiber. A receiver slope depends only on the
group; the sender scale depends injectively on the full point.
The ordered equal-slope off-diagonal count is the original
carry, not an independently specified dimension. -/

namespace ResearchVerification.Friedland.SquareH2.ScheduleLabelRealization

open scoped BigOperators Classical
open PairOwnConormal

variable {G R K O : Type} {L : O → Type}

noncomputable def code (T : Type) [Fintype T] (t : T) : ℂ :=
  ((Fintype.equivFin T t).val : ℂ)

theorem code_injective (T : Type) [Fintype T] :
    Function.Injective (code T) := by
  intro i j h
  apply (Fintype.equivFin T).injective
  apply Fin.ext
  exact Nat.cast_injective h

abbrev Points (g : G → ℕ) := Σ b : G,Fin (g b)

noncomputable def slopes [Fintype G] (g : G → ℕ) (i : Points g) : ℂ :=
  code G i.1

theorem slope_eq [Fintype G] (g : G → ℕ) (i j : Points g) :
    slopes g i=slopes g j ↔ i.1=j.1 := by
  constructor
  · intro h
    exact code_injective G (show code G i.1=code G j.1 from h)
  · intro h
    exact congrArg (code G) h

/-- The actual points in one slope fiber have exactly the
prescribed group size, including the case of empty groups. -/
noncomputable def fiberEquiv [Fintype G] (g : G → ℕ) (i : Points g) :
    Fin (g i.1) ≃ PairSupportCardinality.Group (slopes g) (some i) :=
  Equiv.ofBijective
    (fun j => ⟨⟨i.1,j⟩,i,rfl,(slope_eq g _ _).mpr rfl⟩) (by
      constructor
      · intro a b h
        have H := congrArg Subtype.val h
        exact (Sigma.mk.inj_iff.mp H).2.eq
      · rintro ⟨⟨j,a⟩,k,hk,hs⟩
        have he : k=i := Option.some.inj hk.symm
        subst k
        have hj : j=i.1 := (slope_eq g _ _).mp hs
        subst j
        exact ⟨a,rfl⟩)

theorem fiber_bound [Fintype G] (g : G → ℕ) (B : ℕ)
    (hB : ∀ i,g i ≤ B) (s : Option (Points g)) :
    Nat.card (PairSupportCardinality.Group (slopes g) s) ≤ B := by
  classical
  cases s with
  | none =>
    let : IsEmpty (PairSupportCardinality.Group (slopes g) none) :=
      ⟨fun i => by obtain ⟨j,hj,_⟩ := i.property; cases hj⟩
    simp
  | some i =>
    rw [← Nat.card_congr (fiberEquiv g i),Nat.card_fin]
    exact hB i.1

/-- Ordered unequal labels in the same actual group. -/
abbrev Off (g : G → ℕ) (s : G) :=
  {p : Fin (g s) × Fin (g s) // p.1 ≠ p.2}

noncomputable def sameEquiv [Fintype G] (g : G → ℕ) :
    (Σ s : G,Off g s) ≃ Same (slopes g) :=
  Equiv.ofBijective
    (fun a => ⟨(⟨a.1,a.2.val.1⟩,⟨a.1,a.2.val.2⟩),
      fun h => a.2.property (Sigma.mk.inj_iff.mp h).2.eq,
      (slope_eq g _ _).mpr rfl⟩) (by
      constructor
      · rintro ⟨s,⟨⟨i,j⟩,hij⟩⟩ ⟨t,⟨⟨k,l⟩,hkl⟩⟩ H
        have h := congrArg Subtype.val H
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        have hs : s=t := congrArg Sigma.fst h₁
        subst t
        have hi : i=k := (Sigma.mk.inj_iff.mp h₁).2.eq
        have hj : j=l := (Sigma.mk.inj_iff.mp h₂).2.eq
        subst k
        subst l
        rfl
      · rintro ⟨⟨⟨s,i⟩,⟨t,j⟩⟩,hn,he⟩
        have hs : s=t := (slope_eq g _ _).mp he
        subst t
        refine ⟨⟨s,⟨(i,j),?_⟩⟩,rfl⟩
        intro h
        change i=j at h
        exact hn (by subst j; rfl))

theorem off_card (g : G → ℕ) (s : G) :
    Nat.card (Off g s)=g s*(g s-1) := by
  classical
  let e : (Σ i : Fin (g s),{j : Fin (g s) // j ≠ i}) ≃ Off g s := {
    toFun := fun a => ⟨(a.1,a.2.val),Ne.symm a.2.property⟩
    invFun := fun a => ⟨a.val.1,⟨a.val.2,Ne.symm a.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_sigma]
  have h (i : Fin (g s)) : Nat.card {j : Fin (g s) // j ≠ i}=g s-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      Fintype.card_subtype_eq,Fintype.card_fin]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp

/-- Exact carry identity on the own mark labels. -/
theorem same_card [Fintype G] (g : G → ℕ) :
    Nat.card (Same (slopes g))=∑ s,g s*(g s-1) := by
  rw [← Nat.card_congr (sameEquiv g),Nat.card_sigma]
  simp only [off_card]

/-- Reindexing the own points does not change their actual
slope multiplicities or ordered equal-slope pairs. -/
def sameReindex (e : K ≃ R) (t : R → ℂ) :
    Same (t ∘ e) ≃ Same t where
  toFun a := ⟨(e a.val.1,e a.val.2),fun h => a.property.1 (e.injective h),a.property.2⟩
  invFun a := ⟨(e.symm a.val.1,e.symm a.val.2),
    fun h => a.property.1 (e.symm.injective h),by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using a.property.2⟩
  left_inv := by intro a; apply Subtype.ext; simp
  right_inv := by intro a; apply Subtype.ext; simp

noncomputable def groupReindex (e : K ≃ R) (t : R → ℂ) (s : Option K) :
    PairSupportCardinality.Group (t ∘ e) s ≃
      PairSupportCardinality.Group t (s.map e) where
  toFun a := ⟨e a.val,by
    obtain ⟨j,hj,ht⟩ := a.property
    exact ⟨e j,by rw [hj]; rfl,ht⟩⟩
  invFun a := ⟨e.symm a.val,by
    obtain ⟨j,hj,ht⟩ := a.property
    cases s with
    | none => simp at hj
    | some i =>
      have he : e i=j := Option.some.inj hj
      refine ⟨i,rfl,?_⟩
      change t (e (e.symm a.val))=t (e i)
      rw [Equiv.apply_symm_apply,he]
      exact ht⟩
  left_inv := by intro a; apply Subtype.ext; simp
  right_inv := by intro a; apply Subtype.ext; simp

/-- Global first-block owner and group of a literal point. -/
def owner (b : G → ℕ) (g : G → ℕ) (i : Points g) : ℕ := b i.1

abbrev OwnGroup (b : G → ℕ) (i : ℕ) := {s : G // b s=i}
abbrev OutGroup (b g : G → ℕ) (i : ℕ) :=
  {s : G // b s=i+1 ∧ 2 ≤ g s}

abbrev Own (b g : G → ℕ) (i : ℕ) := Points (fun s : OwnGroup b i => g s.val)
abbrev Out (b g : G → ℕ) (i : ℕ) := Points (fun s : OutGroup b g i => g s.val)
abbrev Rest (b g : G → ℕ) (i : ℕ) :=
  {s : Points g // b s.1 ≠ i ∧ ¬(b s.1=i+1 ∧ 2 ≤ g s.1)}

def ownEmbed (b g : G → ℕ) (i : ℕ) : Own b g i ↪ Points g where
  toFun a := ⟨a.1.val,a.2⟩
  inj' := by
    rintro ⟨s,j⟩ ⟨t,k⟩ h
    have he : s=t := Subtype.ext (congrArg Sigma.fst h)
    subst t
    have H : j=k := (Sigma.mk.inj_iff.mp h).2.eq
    subst k
    rfl

def outEmbed (b g : G → ℕ) (i : ℕ) : Out b g i ↪ Points g where
  toFun a := ⟨a.1.val,a.2⟩
  inj' := by
    rintro ⟨s,j⟩ ⟨t,k⟩ h
    have he : s=t := Subtype.ext (congrArg Sigma.fst h)
    subst t
    have H : j=k := (Sigma.mk.inj_iff.mp h).2.eq
    subst k
    rfl

/-- Partition every actual original point exactly once into own,
outgoing, and other external labels. No padded point is added. -/
noncomputable def partition (b g : G → ℕ) (i : ℕ) :
    Own b g i ⊕ (Rest b g i ⊕ Out b g i) ≃ Points g where
  toFun := Sum.elim (ownEmbed b g i) (Sum.elim Subtype.val (outEmbed b g i))
  invFun a := if h : b a.1=i then .inl ⟨⟨a.1,h⟩,a.2⟩
    else if h' : b a.1=i+1 ∧ 2 ≤ g a.1 then .inr (.inr ⟨⟨a.1,h'⟩,a.2⟩)
    else .inr (.inl ⟨a,h,h'⟩)
  left_inv := by
    rintro (a|a|a)
    · rcases a with ⟨⟨j,hj⟩,t⟩
      change (if h : b j=i then Sum.inl ⟨⟨j,h⟩,t⟩ else
        if h' : b j=i+1 ∧ 2≤g j then Sum.inr (Sum.inr ⟨⟨j,h'⟩,t⟩)
        else Sum.inr (Sum.inl ⟨⟨j,t⟩,h,h'⟩) :
          Own b g i ⊕ (Rest b g i ⊕ Out b g i))=_
      rw [dif_pos hj]
    · simp [a.property.1,a.property.2]
    · rcases a with ⟨⟨j,hj⟩,t⟩
      have hn : b j≠i := by have H := hj.1; omega
      change (if h : b j=i then Sum.inl ⟨⟨j,h⟩,t⟩ else
        if h' : b j=i+1 ∧ 2≤g j then Sum.inr (Sum.inr ⟨⟨j,h'⟩,t⟩)
        else Sum.inr (Sum.inl ⟨⟨j,t⟩,h,h'⟩) :
          Own b g i ⊕ (Rest b g i ⊕ Out b g i))=_
      rw [dif_neg hn,dif_pos hj]
  right_inv := by
    intro a
    dsimp only
    split_ifs <;> rfl

theorem count_partition [Fintype G] (b g : G → ℕ) (i : ℕ) :
    Nat.card (Rest b g i)=Nat.card (Points g)-Nat.card (Own b g i)-Nat.card (Out b g i) := by
  have H := Nat.card_congr (partition b g i)
  rw [Nat.card_sum,Nat.card_sum] at H
  omega

theorem own_owner (b g : G → ℕ) (i : ℕ) (a : Own b g i) :
    owner b g (ownEmbed b g i a)=i := a.1.property

theorem out_owner (b g : G → ℕ) (i : ℕ) (a : Out b g i) :
    owner b g (outEmbed b g i a)=i+1 := a.1.property.1


end ResearchVerification.Friedland.SquareH2.ScheduleLabelRealization

end

-- ResearchVerification.Friedland.GroupedPolynomialAssembly
section



/-! Common-factor parameter space for the grouped collision construction
in odd-axis-complete-rank-strata/PROOF.md, §§2,6, and
even-grouped-closure/PROOF.md. Every column is an actual radial or own
long arm, or the difference of two actual arms on a receiver group.
Only the existence of the individual local full-rank witnesses is
left as a premise; no additional compatibility assumption is needed. -/

namespace ResearchVerification.Friedland.GroupedPolynomialAssembly

open MvPolynomial GroupedCollisionGlue
open scoped BigOperators

variable {I J C R G : Type}

abbrev P (I J C R G : Type) := ((G × I) ⊕ (G × I)) ⊕ (R × (J ⊕ C))
abbrev EqCol (I J C R : Type) := (R × (I ⊕ (J ⊕ C))) ⊕ (R × R)
abbrev Cell (I J C : Type) := I × J × C
abbrev LocalCell (block : I → ℕ) (b : ℕ) (J C : Type) :=
  {q : Cell I J C // block q.1 = b}

/-- The receiver vector is identical on a group. On the preceding block
its coefficient is the fixed label scalar times the group's sender
vector. No component in another block is allowed. -/
noncomputable def xp (block : I → ℕ) (owner : R → ℕ) (group : R → G)
    (scale : R → ℂ) (t : R) (i : I) : MvPolynomial (P I J C R G) ℂ :=
  if block i = owner t then X (.inl (.inl (group t,i)))
  else if block i+1 = owner t then
    MvPolynomial.C (scale t)*X (.inl (.inr (group t,i)))
  else 0

noncomputable def yp (t : R) (j : J) : MvPolynomial (P I J C R G) ℂ :=
  X (.inr (t,.inl j))

noncomputable def zp (t : R) (k : C) : MvPolynomial (P I J C R G) ℂ :=
  X (.inr (t,.inr k))

/-- Actual equations, coefficient by coefficient. This definition also
makes sense over the common polynomial ring. -/
noncomputable def atom {K : Type*} [CommRing K] (owner : R → ℕ)
    (group : R → G) (b : ℕ)
    (x : R → I → K) (y : R → J → K) (z : R → C → K)
    (q : Cell I J C) (c : EqCol I J C R) : K := by
  classical
  exact match c with
  | .inl (t,.inl i) => if i=q.1 then y t q.2.1*z t q.2.2 else 0
  | .inl (t,.inr (.inl j)) =>
    if owner t=b ∧ j=q.2.1 then x t q.1*z t q.2.2 else 0
  | .inl (t,.inr (.inr k)) =>
    if owner t=b ∧ k=q.2.2 then x t q.1*y t q.2.1 else 0
  | .inr (s,t) =>
    if owner s=b+1 ∧ owner t=b+1 ∧ group s=group t then
      (x s q.1-x t q.1)*y t q.2.1*z s q.2.2
    else 0

noncomputable def localMatrix (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (b : ℕ) :
    Matrix (LocalCell block b J C) (EqCol I J C R)
      (MvPolynomial (P I J C R G) ℂ) :=
  fun q c => atom owner group b (xp block owner group scale)
    yp zp q.val c

theorem eval_atom (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (b : ℕ)
    (v : P I J C R G → ℂ) (q : Cell I J C) (c : EqCol I J C R) :
    eval v (atom owner group b (xp block owner group scale) yp zp q c) =
      atom owner group b (fun t i => eval v (xp block owner group scale t i))
        (fun t j => eval v (yp t j)) (fun t k => eval v (zp t k)) q c := by
  classical
  rcases c with ⟨t,i|j|k⟩|⟨s,t⟩ <;>
    simp only [atom] <;> split <;> simp

theorem supported (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ)
    (v : P I J C R G → ℂ) (t : R) (i : I)
    (h₁ : block i ≠ owner t) (h₂ : block i+1 ≠ owner t) :
    eval v (xp block owner group scale t i)=0 := by
  simp [xp,h₁,h₂]

theorem equal_receiver (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ)
    (v : P I J C R G → ℂ) (s t : R) (b : ℕ) (i : I)
    (hs : owner s=b+1) (ht : owner t=b+1)
    (hg : group s=group t) (hi : block i=b+1) :
    eval v (xp block owner group scale s i)=eval v (xp block owner group scale t i) := by
  simp [xp,hs,ht,hi,hg]

section Linear

variable [Fintype I] [Fintype J] [Fintype C] [Fintype R]

/-- A surjective column matrix has no nonzero row annihilator. -/
theorem annihilator_zero {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) (hM : Function.Surjective M.mulVec)
    (f : A → ℂ) (hf : ∀ b, (∑ a,f a*M a b)=0) : f=0 := by
  classical
  obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hM
  have hL : N.transpose*M.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hN
  have hzero : M.transpose.mulVec f=0 := by
    funext b
    simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using hf b
  calc
    f=(1 : Matrix A A ℂ).mulVec f := by simp
    _=(N.transpose*M.transpose).mulVec f := by rw [hL]
    _=N.transpose.mulVec (M.transpose.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _=0 := by rw [hzero]; simp

/-- The full actual local detector follows from the polynomial local
matrix evaluated on the same factor tuple. -/
theorem detector_of_surj (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (b : ℕ)
    (v : P I J C R G → ℂ)
    (hs : Function.Surjective ((localMatrix (J:=J) (C:=C)
      block owner group scale b).map (eval v)).mulVec) :
    LocalDetector block owner
      (fun t i => eval v (xp block owner group scale t i))
      (fun t j => eval v (yp t j))
      (fun t k => eval v (zp t k)) b := by
  classical
  let x (t : R) (i : I) : ℂ := eval v (xp block owner group scale t i)
  let y (t : R) (j : J) : ℂ := eval v (yp t j)
  let z (t : R) (k : C) : ℂ := eval v (zp t k)
  intro F hsup hrad hown hcross
  have hh (c : EqCol I J C R) :
      (∑ q : Cell I J C,F q*atom owner group b x y z q c)=0 := by
    rcases c with ⟨t,i|j|k⟩|⟨s,t⟩
    · have H := hrad t (fun l => if i=l then 1 else 0)
      unfold eval3 at H
      calc
        _ = ∑ q : Cell I J C,F q*(if i=q.1 then 1 else 0)*y t q.2.1*z t q.2.2 := by
          apply Finset.sum_congr rfl
          intro q _
          by_cases he : i=q.1
          · simp [atom,he]; ring
          · simp [atom,he]
        _ = 0 := H
    · by_cases ho : owner t=b
      · have H := (hown t ho).1 (fun l => if j=l then 1 else 0)
        unfold eval3 at H
        calc
          _ = ∑ q : Cell I J C,F q*x t q.1*(if j=q.2.1 then 1 else 0)*z t q.2.2 := by
            apply Finset.sum_congr rfl
            intro q _
            by_cases he : j=q.2.1
            · simp [atom,ho,he]; ring
            · simp [atom,ho,he]
          _ = 0 := H
      · simp [atom,ho]
    · by_cases ho : owner t=b
      · have H := (hown t ho).2 (fun l => if k=l then 1 else 0)
        unfold eval3 at H
        calc
          _ = ∑ q : Cell I J C,F q*x t q.1*y t q.2.1*(if k=q.2.2 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro q _
            by_cases he : k=q.2.2
            · simp [atom,ho,he]; ring
            · simp [atom,ho,he]
          _ = 0 := H
      · simp [atom,ho]
    · by_cases h : owner s=b+1 ∧ owner t=b+1 ∧ group s=group t
      · have H := hcross s t h.1 h.2.1
          (fun i hi => equal_receiver block owner group scale v s t b i h.1 h.2.1 h.2.2 hi)
        unfold eval3 at H
        calc
          _ = ∑ q : Cell I J C,F q*(x s q.1-x t q.1)*y t q.2.1*z s q.2.2 := by
            apply Finset.sum_congr rfl
            intro q _
            simp [atom,h]
            ring
          _ = 0 := H
      · simp [atom,h]
  have hsum (c : EqCol I J C R) :
      (∑ q : LocalCell block b J C,
        F q.val*((localMatrix (J:=J) (C:=C) block owner group scale b).map (eval v)) q c)=0 := by
    let d (q : Cell I J C) := F q*atom owner group b x y z q c
    have H := Fintype.sum_subtype_add_sum_subtype
      (fun q : Cell I J C => block q.1=b) d
    have hother : (∑ q : {q : Cell I J C // block q.1 ≠ b},d q.val)=0 := by
      apply Finset.sum_eq_zero
      intro q _
      simp [d,hsup q.val q.property]
    rw [hother,add_zero] at H
    have hsum' := H.trans (hh c)
    simpa only [d,Matrix.map_apply,localMatrix,eval_atom,x,y,z] using hsum'
  have hf := annihilator_zero _ hs (fun q : LocalCell block b J C => F q.val) hsum
  funext q
  by_cases h : block q.1=b
  · exact congrFun hf ⟨q,h⟩
  · exact hsup q h

/-- The finite product of actual nonzero minors gives a common tuple.
This is the precise simultaneous-specialization step of the existing
paper proof, with the original three arms at the endpoint. -/
theorem assemble (B : ℕ) (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (hb : ∀ i,block i < B)
    (hlocal : ∀ b : Fin B, ∃ v : P I J C R G → ℂ,
      Function.Surjective ((localMatrix (J:=J) (C:=C)
        block owner group scale b.val).map (eval v)).mulVec) :
    ∃ x : R → I → ℂ, ∃ y : R → J → ℂ, ∃ z : R → C → ℂ,
      ∀ T : I → J → C → ℂ,
        ∃ u : R → I → ℂ, ∃ w : R → J → ℂ, ∃ s : R → C → ℂ,
          ∀ i j k,T i j k=∑ t,(u t i*(y t j*z t k)+
            x t i*(w t j*z t k)+x t i*(y t j*s t k)) := by
  classical
  choose v hv using hlocal
  choose Q hQ hgood using fun b : Fin B =>
    CommonBorderGlue.surjectivity_polynomial
      (localMatrix (J:=J) (C:=C) block owner group scale b.val) (v b) (hv b)
  have hprod : (∏ b,Q b) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b _ => hQ b)
  have hex : ∃ v : P I J C R G → ℂ,eval v (∏ b,Q b) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨p,hp⟩ := hex
  have hvalues : (∏ b,eval p (Q b)) ≠ 0 := by simpa only [map_prod] using hp
  refine ⟨fun t i => eval p (xp block owner group scale t i),
    fun t j => eval p (yp t j),fun t k => eval p (zp t k),?_⟩
  apply spans_of_detectors block owner
  · exact supported block owner group scale p
  · intro b
    by_cases hh : b < B
    · let bb : Fin B := ⟨b,hh⟩
      exact detector_of_surj block owner group scale b p
        (hgood bb p (Finset.prod_ne_zero_iff.mp hvalues bb (Finset.mem_univ bb)))
    · intro F hsup _ _ _
      funext q
      exact hsup q (by have H := hb q.1; omega)

end Linear


end ResearchVerification.Friedland.GroupedPolynomialAssembly

end

-- ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge
section


/-! Submission-path bridge: literal local tests imply surjectivity
of the actual common-parameter local matrix, under coordinate
equivalences. Cross tests refer to actual receiver groups only. -/

namespace ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge

open Matrix MvPolynomial GroupedCollisionGlue GroupedPolynomialAssembly
open scoped BigOperators

variable {I J R G A B : Type}

def cellEquiv (block : I → ℕ) (b : ℕ)
    (e : A ≃ {i : I // block i=b}) (f : B ≃ J) :
    (A × B × B) ≃ LocalCell block b J J where
  toFun q := ⟨((e q.1).val,f q.2.1,f q.2.2),(e q.1).property⟩
  invFun q := (e.symm ⟨q.val.1,q.property⟩,f.symm q.val.2.1,f.symm q.val.2.2)
  left_inv := by rintro ⟨i,j,k⟩; simp
  right_inv := by rintro ⟨⟨i,j,k⟩,hi⟩; apply Subtype.ext; simp

def Test [Fintype A] [Fintype B]
    (owner : R → ℕ) (group : R → G) (b : ℕ)
    (X : R → A → ℂ) (Y Z : R → B → ℂ) : Prop :=
  ∀ F : A × B × B → ℂ,
    (∀ t u,eval3 F u (Y t) (Z t)=0) →
    (∀ t,owner t=b →
      (∀ v,eval3 F (X t) v (Z t)=0) ∧
      (∀ w,eval3 F (X t) (Y t) w=0)) →
    (∀ s t,owner s=b+1 → owner t=b+1 → group s=group t →
      eval3 F (fun i => X s i-X t i) (Y t) (Z s)=0) →
    F=0

set_option maxHeartbeats 1000000 in
theorem surj [Fintype I] [Fintype J] [Fintype R]
    [Fintype A] [Fintype B]
    (block : I → ℕ) (owner : R → ℕ) (group : R → G) (scale : R → ℂ)
    (b : ℕ) (e : A ≃ {i : I // block i=b}) (f : B ≃ J)
    (v : P I J J R G → ℂ)
    (hdet : Test owner group b
      (fun t i => eval v (xp block owner group scale t (e i).val))
      (fun t j => eval v (yp t (f j)))
      (fun t k => eval v (zp t (f k)))) :
    Function.Surjective ((localMatrix (J:=J) (C:=J)
      block owner group scale b).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=J) (C:=J) block owner group scale b).map (eval v)
  let x (t : R) (i : I) := eval v (xp block owner group scale t i)
  let y (t : R) (j : J) := eval v (yp t j)
  let z (t : R) (k : J) := eval v (zp t k)
  let X (t : R) (i : A) := x t (e i).val
  let Y (t : R) (j : B) := y t (f j)
  let Z (t : R) (k : B) := z t (f k)
  let E := cellEquiv block b e f
  have he (i j : A) : (e i).val=(e j).val ↔ i=j := by
    constructor
    · intro H
      exact e.injective (Subtype.ext H)
    · rintro rfl
      rfl
  have hind : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    let F : A × B × B → ℂ := c ∘ E
    have hcol (j : EqCol I J J R) :
        (∑ p : LocalCell block b J J,c p*M p j)=0 := by
      simpa [Matrix.row] using congrFun hc j
    have hcol' (j : EqCol I J J R) :
        (∑ p : A × B × B,F p*
          atom owner group b x y z (E p).val j)=0 := by
      calc
        _ = ∑ q : LocalCell block b J J,c q*
            atom owner group b x y z q.val j :=
          E.sum_comp (fun q => c q*atom owner group b x y z q.val j)
        _ = 0 := by
          simpa only [M,localMatrix,Matrix.map_apply,eval_atom,x,y,z] using hcol j
    have hrad (t : R) (u : A → ℂ) : eval3 F u (Y t) (Z t)=0 := by
      let W (p : A × B × B) := F p*Y t p.2.1*Z t p.2.2
      have H (i : A) : (∑ p : A × B × B,if p.1=i then W p else 0)=0 := by
        calc
          _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
              (.inl (t,.inl (e i).val)) := by
            apply Finset.sum_congr rfl
            intro p _
            by_cases hp : p.1=i
            · simp [atom,E,cellEquiv,W,Y,Z,hp]; ring
            · simp [atom,E,cellEquiv,he,hp,Ne.symm hp]
          _ = 0 := hcol' _
      calc
        eval3 F u (Y t) (Z t)=∑ p : A × B × B,W p*u p.1 := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          dsimp [W]
          ring
        _ = 0 := weighted_eval_zero W Prod.fst H u
    have hown (t : R) (ht : owner t=b) :
        (∀ w : B → ℂ,eval3 F (X t) w (Z t)=0) ∧
        (∀ w : B → ℂ,eval3 F (X t) (Y t) w=0) := by
      constructor
      · intro w
        let W (p : A × B × B) := F p*X t p.1*Z t p.2.2
        have H (j : B) : (∑ p : A × B × B,if p.2.1=j then W p else 0)=0 := by
          calc
            _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
                (.inl (t,.inr (.inl (f j)))) := by
              apply Finset.sum_congr rfl
              intro p _
              by_cases hp : p.2.1=j
              · simp [atom,E,cellEquiv,W,X,Z,ht,hp]; ring
              · simp [atom,E,cellEquiv,ht,f.injective.eq_iff,hp,Ne.symm hp]
            _ = 0 := hcol' _
        calc
          eval3 F (X t) w (Z t)=∑ p : A × B × B,W p*w p.2.1 := by
            unfold eval3
            apply Finset.sum_congr rfl
            intro p _
            dsimp [W]
            ring
          _ = 0 := weighted_eval_zero W (fun p => p.2.1) H w
      · intro w
        let W (p : A × B × B) := F p*X t p.1*Y t p.2.1
        have H (j : B) : (∑ p : A × B × B,if p.2.2=j then W p else 0)=0 := by
          calc
            _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
                (.inl (t,.inr (.inr (f j)))) := by
              apply Finset.sum_congr rfl
              intro p _
              by_cases hp : p.2.2=j
              · simp [atom,E,cellEquiv,W,X,Y,ht,hp]; ring
              · simp [atom,E,cellEquiv,ht,f.injective.eq_iff,hp,Ne.symm hp]
            _ = 0 := hcol' _
        exact weighted_eval_zero W (fun p => p.2.2) H w
    have hcross (s t : R) (hs : owner s=b+1) (ht : owner t=b+1)
        (hg : group s=group t) :
        eval3 F (fun i => X s i-X t i) (Y t) (Z s)=0 := by
      calc
        _ = ∑ p : A × B × B,F p*atom owner group b x y z (E p).val
            (.inr (s,t)) := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          simp [atom,E,cellEquiv,X,Y,Z,hs,ht,hg]; ring
        _ = 0 := hcol' _
    have hz : F=0 := hdet F hrad hown hcross
    obtain ⟨a,ha⟩ := E.surjective q
    simpa only [F,Function.comp_apply,ha,Pi.zero_apply] using congrFun hz a
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin)=
      Module.finrank ℂ (LocalCell block b J J → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)


end ResearchVerification.Friedland.SquareH2.ActualLocalMatrixBridge

end

-- ResearchVerification.Friedland.SparseRadialExclusion
section


/-! One common collection of actual long-factor pairs detects every
scalar array of support cardinality at most the number of pairs.
This packages the existing finite-support polynomial argument into
the form needed for first-conciseness in square H2. -/

namespace ResearchVerification.Friedland.SparseRadialExclusion

open MvPolynomial
open scoped BigOperators

/-- Every support in the finite family is tested with the same pairs.
The support and the scalar array may be chosen afterwards. -/
theorem simultaneous_sparse_open {J C R : Type}
    [Fintype J] [Fintype C] [Fintype R] :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ v : R × (J ⊕ C) → ℂ,eval v Q ≠ 0 →
        ∀ (S : Finset (J × C)) (f : J × C → ℂ),
          S.card ≤ Fintype.card R →
          (∀ p,p ∉ S → f p=0) →
          (∀ r,(∑ p : J × C,f p*v (r,.inl p.1)*v (r,.inr p.2))=0) → f=0 := by
  classical
  let K := {S : Finset (J × C) // S.card ≤ Fintype.card R}
  let : Fintype K := Fintype.ofFinite _
  let U (k : K) := {p : J × C // p ∈ k.val}
  let : ∀ k : K,Fintype (U k) := fun k =>
    inferInstanceAs (Fintype {p : J × C // p ∈ k.val})
  let e (k : K) : U k ↪ J × C := ⟨Subtype.val,Subtype.val_injective⟩
  have hcard (k : K) : Fintype.card (U k) ≤ Fintype.card R := by
    change Fintype.card {p : J × C // p ∈ k.val} ≤ Fintype.card R
    rw [Fintype.card_coe]
    exact k.property
  choose x hx using fun k : K => ScalarSupportDetector.local_specialization
    (R:=R) (e k) (hcard k)
  choose Q hQ hgood using fun k : K => CommonBorderGlue.surjectivity_polynomial
    (ScalarSupportDetector.matrix (R:=R) (e k)) (x k) (hx k)
  refine ⟨∏ k,Q k,Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k),?_⟩
  intro v hv S f hS hsupport hrad
  let Y (r : R) (i : J) := v (r,.inl i)
  let Z (r : R) (j : C) := v (r,.inr j)
  have hprod : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  let k : K := ⟨S,hS⟩
  have hres (r : R) : (∑ q : U k,f q.val*Y r q.val.1*Z r q.val.2)=0 := by
    let g (p : J × C) := f p*Y r p.1*Z r p.2
    have he : (∑ q : U k,g q.val)=∑ p ∈ S,g p := by
      refine Finset.sum_bij (fun q _ => q.val) ?_ ?_ ?_ ?_
      · intro q _
        exact q.property
      · intro q _ q' _ h
        exact Subtype.ext h
      · intro p hp
        exact ⟨⟨p,hp⟩,Finset.mem_univ _,rfl⟩
      · intro q _
        rfl
    have hsum : (∑ p ∈ S,g p)=∑ p,g p := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      simp [g,hsupport p hp]
    change (∑ q : U k,g q.val)=0
    exact he.trans (hsum.trans (hrad r))
  have H := ScalarSupportDetector.zero_of_surjective (e k) v
    (hgood k v (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k)))
    (fun q => f q.val) hres
  funext p
  by_cases hp : p ∈ S
  · exact congrFun H (⟨p,hp⟩ : U k)
  · exact hsupport p hp

/-- Existence form of the common nonzero polynomial. -/
theorem simultaneous_sparse {J C R : Type}
    [Fintype J] [Fintype C] [Fintype R] :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ (S : Finset (J × C)) (f : J × C → ℂ),
        S.card ≤ Fintype.card R →
        (∀ p,p ∉ S → f p=0) →
        (∀ r,(∑ p : J × C,f p*Y r p.1*Z r p.2)=0) → f=0 := by
  obtain ⟨Q,hQ,hgood⟩ := simultaneous_sparse_open (J:=J) (C:=C) (R:=R)
  have hex : ∃ v : R × (J ⊕ C) → ℂ,eval v Q ≠ 0 := by
    by_contra! H
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  exact ⟨fun r i => v (r,.inl i),fun r j => v (r,.inr j),hgood v hv⟩


end ResearchVerification.Friedland.SparseRadialExclusion

end

-- ResearchVerification.Friedland.RationalIncidence
section


/-! A strict lower-dimensional rational chart cannot cover the affine
parameter space. Work in the localization of a polynomial ring at
the actual nonzero denominator, so specialization is valid at every
allowed parameter. This is a reusable algebraic incidence interface:
the individual rank-stratum charts still have to be constructed. -/

namespace ResearchVerification.Friedland.RationalIncidence

open MvPolynomial Algebra
open scoped BigOperators

/-- Evaluation of a rational chart is an algebra homomorphism on its
actual denominator-nonzero domain. -/
noncomputable def specialize {I : Type} (D : MvPolynomial I ℂ)
    (x : I → ℂ) (hx : eval x D ≠ 0) :
    Localization.Away D →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom D (f:=MvPolynomial.aeval x)
    (isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx))

/-- A principal localization of a multivariate polynomial ring has
the same transcendence degree. -/
theorem localization_trdeg {I : Type} (D : MvPolynomial I ℂ) (hD : D ≠ 0) :
    trdeg ℂ (Localization.Away D)=Cardinal.mk I := by
  let A := MvPolynomial I ℂ
  let L := Localization.Away D
  let : IsDomain L := IsLocalization.Away.isDomain L hD
  let : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hD))
  have hAlg : Algebra.IsAlgebraic A L :=
    IsLocalization.isAlgebraic L (Submonoid.powers D)
  change trdeg ℂ L=Cardinal.mk I
  rw [← trdeg_add_eq ℂ A, trdeg_eq_zero_iff.mpr hAlg,add_zero]
  simp [A]

/-- Exact algebraic exclusion of one lower-dimensional rational chart.
No topological approximation or numerical dimension assumption. -/
theorem chart_relation {I J : Type} [Fintype I] [Fintype J]
    (D : MvPolynomial I ℂ) (hD : D ≠ 0)
    (F : J → Localization.Away D)
    (hd : Fintype.card I<Fintype.card J) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ (x : I → ℂ) (hx : eval x D ≠ 0),
        eval (fun j => specialize D x hx (F j)) P=0 := by
  classical
  have hn : ¬ AlgebraicIndependent ℂ F := by
    intro h
    have hc := h.cardinalMk_le_trdeg
    rw [localization_trdeg D hD] at hc
    have H : Fintype.card J ≤ Fintype.card I := by
      simpa [Cardinal.mk_fintype] using hc
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P,ha,hP⟩ := hn
  refine ⟨P,hP,?_⟩
  intro x hx
  let e := specialize D x hx
  have he : e.comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun j => e (F j)) := by
    ext j
    simp
  have H := DFunLike.congr_fun he P
  change e (MvPolynomial.aeval F P) =
    MvPolynomial.aeval (fun j => e (F j)) P at H
  rw [ha,map_zero] at H
  simpa only [MvPolynomial.aeval_eq_eval,e] using H.symm

/-- Finite unions of lower-dimensional rational charts are excluded
by a single nonzero polynomial, even when the parameter counts vary. -/
theorem finite_chart_relation {K J : Type} [Fintype K] [Fintype J]
    (I : K → Type) [∀ k, Fintype (I k)]
    (D : ∀ k, MvPolynomial (I k) ℂ)
    (hD : ∀ k, D k ≠ 0)
    (F : ∀ k, J → Localization.Away (D k))
    (hd : ∀ k, Fintype.card (I k)<Fintype.card J) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ (k : K) (x : I k → ℂ) (hx : eval x (D k) ≠ 0),
        eval (fun j => specialize (D k) x hx (F k j)) P=0 := by
  classical
  choose Q hQ hzero using fun k => chart_relation (D k) (hD k) (F k) (hd k)
  refine ⟨∏ k,Q k,Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k),?_⟩
  intro k x hx
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  exact hzero k x hx

/-- The common complement has a genuine complex parameter tuple. -/
theorem exists_avoiding_charts {K J : Type} [Fintype K] [Fintype J]
    (I : K → Type) [∀ k, Fintype (I k)]
    (D : ∀ k, MvPolynomial (I k) ℂ)
    (hD : ∀ k, D k ≠ 0)
    (F : ∀ k, J → Localization.Away (D k))
    (hd : ∀ k, Fintype.card (I k)<Fintype.card J) :
    ∃ y : J → ℂ,
      ∀ (k : K) (x : I k → ℂ) (hx : eval x (D k) ≠ 0),
        y ≠ (fun j => specialize (D k) x hx (F k j)) := by
  obtain ⟨P,hP,hzero⟩ := finite_chart_relation I D hD F hd
  have hy : ∃ y : J → ℂ,eval y P ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro y
    rw [h y,map_zero]
  obtain ⟨y,hy⟩ := hy
  refine ⟨y,?_⟩
  intro k x hx h
  rw [h] at hy
  exact hy (hzero k x hx)


end ResearchVerification.Friedland.RationalIncidence

end

-- ResearchVerification.Friedland.ScalarRadialIncidence
section


/-! Scalar radial incidence by explicit elimination of a coordinate of
each actual long-factor pair. For a polynomial family with d parameters,
the bad tuples of r pairs have a finite rational cover using
d + r*(m+n-1) parameters. A nonzero specialized matrix always supplies
a pivot on one side or the other. Projective rank-stratum families
must still be constructed separately. -/

namespace ResearchVerification.Friedland.ScalarRadialIncidence

open MvPolynomial RationalIncidence
open scoped BigOperators

variable {P J C R : Type}

abbrev W (J C : Type) := J ⊕ C
abbrev Pattern (J C R : Type) := C × (R → W J C)
abbrev Free (p : Pattern J C R) := Σ r : R, {v : W J C // v ≠ p.2 r}
abbrev Param (P : Type) (p : Pattern J C R) := P ⊕ Free p

noncomputable def freeVar (p : Pattern J C R) (r : R) (v : W J C) :
    MvPolynomial (Param P p) ℂ := by
  classical
  exact if h : v ≠ p.2 r then X (.inr ⟨r, ⟨v,h⟩⟩) else 0

noncomputable def liftM (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (i : J) (j : C) : MvPolynomial (Param P p) ℂ :=
  rename Sum.inl (M i j)

noncomputable def denominator [Fintype J] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (r : R) : MvPolynomial (Param P p) ℂ :=
  match p.2 r with
  | .inl i => liftM M p i p.1
  | .inr j => ∑ i, liftM M p i j * freeVar p r (.inl i)

noncomputable def numerator [Fintype J] [Fintype C] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (r : R) : MvPolynomial (Param P p) ℂ :=
  match p.2 r with
  | .inl _ => -∑ i, liftM M p i p.1 * freeVar p r (.inl i)
  | .inr _ => -∑ i, ∑ j, liftM M p i j * freeVar p r (.inl i) * freeVar p r (.inr j)

noncomputable def totalDen [Fintype J] [Fintype R] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) : MvPolynomial (Param P p) ℂ :=
  ∏ r, denominator M p r

noncomputable def otherDen [Fintype J] [Fintype R] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (r : R) : MvPolynomial (Param P p) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase r, denominator M p s

theorem specialize_poly {I : Type} (D A : MvPolynomial I ℂ)
    (x : I → ℂ) (h : eval x D ≠ 0) :
    specialize D x h (algebraMap (MvPolynomial I ℂ) (Localization.Away D) A) = eval x A := by
  simp [specialize]

/-- The missing coordinate uses the actual product of pivot denominators. -/
noncomputable def chart [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (v : R × W J C) : Localization.Away (totalDen M p) := by
  classical
  exact if v.2 = p.2 v.1 then
    algebraMap (MvPolynomial (Param P p) ℂ) (Localization.Away (totalDen M p)) (numerator M p v.1) *
      algebraMap (MvPolynomial (Param P p) ℂ) (Localization.Away (totalDen M p)) (otherDen M p v.1) *
        IsLocalization.Away.invSelf (totalDen M p)
  else algebraMap (MvPolynomial (Param P p) ℂ) (Localization.Away (totalDen M p)) (freeVar p v.1 v.2)

def pack (p : Pattern J C R) (x : P → ℂ) (v : R × W J C → ℂ) : Param P p → ℂ
  | .inl i => x i
  | .inr q => v (q.1,q.2.val)

open scoped Classical in
theorem eval_free (p : Pattern J C R) (x : P → ℂ) (v : R × W J C → ℂ)
    (r : R) (w : W J C) :
    eval (pack p x v) (freeVar p r w) = if w = p.2 r then 0 else v (r,w) := by
  by_cases h : w = p.2 r <;> simp [freeVar, h, pack]

theorem eval_lift (M : J → C → MvPolynomial P ℂ) (p : Pattern J C R)
    (x : P → ℂ) (v : R × W J C → ℂ) (i : J) (j : C) :
    eval (pack p x v) (liftM M p i j) = eval x (M i j) := by
  rw [liftM, eval_rename]
  congr 1

/-- Recover the original tuple exactly on the chart's domain. -/
theorem chart_recovers [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ) (p : Pattern J C R)
    (x : P → ℂ) (v : R × W J C → ℂ)
    (hden : ∀ r, eval (pack p x v) (denominator M p r) ≠ 0)
    (hsolve : ∀ r, v (r,p.2 r) * eval (pack p x v) (denominator M p r) =
      eval (pack p x v) (numerator M p r)) :
    ∃ h : eval (pack p x v) (totalDen M p) ≠ 0,
      (fun q => specialize (totalDen M p) (pack p x v) h (chart M p q)) = v := by
  classical
  have hD : eval (pack p x v) (totalDen M p) ≠ 0 := by
    rw [totalDen,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hden r)
  refine ⟨hD,?_⟩
  funext q
  rcases q with ⟨r,w⟩
  by_cases h : w = p.2 r
  · subst w
    have hproduct : otherDen M p r * denominator M p r = totalDen M p := by
      unfold otherDen totalDen
      exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
    have hprod := congrArg (eval (pack p x v)) hproduct
    rw [map_mul] at hprod
    have hi := congrArg (specialize (totalDen M p) (pack p x v) hD)
      (IsLocalization.Away.mul_invSelf (S := Localization.Away (totalDen M p)) (totalDen M p))
    rw [map_mul,specialize_poly,map_one] at hi
    simp only [chart,if_true,map_mul,specialize_poly]
    rw [← hsolve r]
    calc
      _ = v (r,p.2 r) * (eval (pack p x v) (totalDen M p) *
          specialize (totalDen M p) (pack p x v) hD
            (IsLocalization.Away.invSelf (totalDen M p))) := by
        rw [← hprod]
        ring
      _ = _ := by rw [hi,mul_one]
  · simp [chart,h,specialize_poly,eval_free]

open scoped Classical in
theorem card_param [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (p : Pattern J C R) :
    Fintype.card (Param P p) = Fintype.card P +
      Fintype.card R*(Fintype.card (W J C)-1) := by
  have h (r : R) : Fintype.card {v : W J C // v ≠ p.2 r} =
      Fintype.card (W J C)-1 := by
    rw [Fintype.card_subtype_compl (fun v : W J C => v = p.2 r),Fintype.card_subtype_eq]
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp [h]

open scoped Classical in
theorem erase_equation {I : Type} [Fintype I]
    (a b : I → ℂ) (i : I) (h : ∑ k,a k*b k = 0) :
    b i*a i = -∑ k,a k*(if k=i then 0 else b k) := by
  have hsplit : (∑ k,a k*b k) =
      a i*b i + ∑ k,a k*(if k=i then 0 else b k) := by
    have hsingle : (∑ k : I, if k=i then a i*b i else 0) = a i*b i := by simp
    rw [← hsingle,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=i
    · subst k
      simp
    · simp [hk]
  rw [h] at hsplit
  linear_combination -hsplit

/-- A nonzero contraction supplies a z pivot; if all contractions
are zero, a fixed nonzero matrix entry supplies a y pivot. -/
theorem covers_bad [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (x : P → ℂ) (v : R × W J C → ℂ)
    (hM : ∃ i j,eval x (M i j) ≠ 0)
    (hbad : ∀ r, (∑ i,∑ j,eval x (M i j)*v (r,.inl i)*v (r,.inr j))=0) :
    ∃ p : Pattern J C R,
      ∃ h : eval (pack p x v) (totalDen M p) ≠ 0,
        (fun q => specialize (totalDen M p) (pack p x v) h (chart M p q))=v := by
  classical
  obtain ⟨i₀,j₀,h₀⟩ := hM
  let A (r : R) (j : C) := ∑ i,eval x (M i j)*v (r,.inl i)
  let miss (r : R) : W J C :=
    if h : ∃ j,A r j ≠ 0 then .inr (Classical.choose h) else .inl i₀
  let p : Pattern J C R := (j₀,miss)
  have hcase (r : R) :
      (eval (pack p x v) (denominator M p r) ≠ 0) ∧
      (v (r,p.2 r)*eval (pack p x v) (denominator M p r)=
        eval (pack p x v) (numerator M p r)) := by
    by_cases h : ∃ j,A r j ≠ 0
    · let j := Classical.choose h
      have hj : A r j ≠ 0 := Classical.choose_spec h
      have hm : p.2 r = .inr j := by simp [p,miss,h,j]
      have hsum : (∑ k,A r k*v (r,.inr k))=0 := by
        have H := hbad r
        rw [Finset.sum_comm] at H
        simpa only [A,Finset.sum_mul] using H
      have he := erase_equation (A r) (fun k => v (r,.inr k)) j hsum
      have hden : eval (pack p x v) (denominator M p r)=A r j := by
        simp [denominator,hm,map_sum,map_mul,eval_lift,eval_free,A]
      have hnum : eval (pack p x v) (numerator M p r) =
          -∑ k,A r k*(if k=j then 0 else v (r,.inr k)) := by
        simp only [numerator,hm,map_neg,map_sum,map_mul,eval_lift,eval_free]
        simp only [Sum.inl_ne_inr,if_false,Sum.inr.injEq]
        congr 1
        rw [Finset.sum_comm]
        simp only [A,Finset.sum_mul]
      rw [hden,hnum,hm]
      exact ⟨hj,he⟩
    · have hm : p.2 r = .inl i₀ := by simp [p,miss,h]
      have hz : A r j₀=0 := by
        by_contra hn
        exact h ⟨j₀,hn⟩
      have he := erase_equation (fun i => eval x (M i j₀))
        (fun i => v (r,.inl i)) i₀ hz
      have hp1 : p.1=j₀ := rfl
      have hden : eval (pack p x v) (denominator M p r)=eval x (M i₀ j₀) := by
        simp only [denominator,hm,eval_lift,hp1]
      have hnum : eval (pack p x v) (numerator M p r) =
          -∑ i,eval x (M i j₀)*(if i=i₀ then 0 else v (r,.inl i)) := by
        simp only [numerator,hm,map_neg,map_sum,map_mul,eval_lift,eval_free,Sum.inl.injEq,hp1]
      rw [hden,hnum,hm]
      exact ⟨h₀,he⟩
  obtain ⟨hh,hv⟩ := chart_recovers M p x v (fun r => (hcase r).1) (fun r => (hcase r).2)
  exact ⟨p,hh,hv⟩

/-- A single nonzero polynomial vanishes on every actual bad pair
tuple of the entire polynomial matrix family. -/
theorem radial_relation [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (hJ : Nonempty J) (hd : Fintype.card P < Fintype.card R) :
    ∃ Q : MvPolynomial (R × W J C) ℂ, Q ≠ 0 ∧
      ∀ (x : P → ℂ) (v : R × W J C → ℂ),
        (∃ i j,eval x (M i j) ≠ 0) →
        (∀ r,(∑ i,∑ j,eval x (M i j)*v (r,.inl i)*v (r,.inr j))=0) →
        eval v Q=0 := by
  classical
  let K := {p : Pattern J C R // totalDen M p ≠ 0}
  let : Fintype K := Fintype.ofFinite _
  let I (p : K) := Param P p.val
  let : ∀ k,Fintype (I k) := fun k => inferInstanceAs (Fintype (Param P k.val))
  let D (p : K) := totalDen M p.val
  let F (p : K) := chart M p.val
  have hcard (p : K) : Fintype.card (I p) < Fintype.card (R × W J C) := by
    change Fintype.card (Param P p.val) < Fintype.card (R × W J C)
    rw [card_param,Fintype.card_prod]
    have hW : 0 < Fintype.card (W J C) := by
      apply Fintype.card_pos_iff.mpr
      obtain ⟨j⟩ := hJ
      exact ⟨.inl j⟩
    have hw : Fintype.card (W J C)=Fintype.card (W J C)-1+1 := by omega
    have HH : Fintype.card R*Fintype.card (W J C)=
        Fintype.card R*(Fintype.card (W J C)-1)+Fintype.card R := by
      conv_lhs => rw [hw]
      ring
    rw [HH]
    omega
  obtain ⟨Q,hQ,hzero⟩ := finite_chart_relation I D (fun k => k.property) F hcard
  refine ⟨Q,hQ,?_⟩
  intro x v hM hbad
  obtain ⟨p,hp,he⟩ := covers_bad M x v hM hbad
  have hP : totalDen M p ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    exact hp rfl
  have H := hzero ⟨p,hP⟩ (pack p x v) hp
  exact (congrArg (fun v => eval v Q) he.symm).trans H

theorem exists_radial_exclusion [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (hJ : Nonempty J) (hd : Fintype.card P < Fintype.card R) :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ x : P → ℂ, (∃ i j,eval x (M i j) ≠ 0) →
        ∃ r, (∑ i,∑ j,eval x (M i j)*Y r i*Z r j) ≠ 0 := by
  obtain ⟨Q,hQ,hzero⟩ := radial_relation M hJ hd
  have hex : ∃ v : R × W J C → ℂ,eval v Q ≠ 0 := by
    by_contra! h
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [h v,map_zero]
  obtain ⟨v,hv⟩ := hex
  refine ⟨fun r i => v (r,.inl i),fun r j => v (r,.inr j),?_⟩
  intro x hx
  by_contra! hbad
  exact hv (hzero x v hx hbad)


end ResearchVerification.Friedland.ScalarRadialIncidence

end

-- ResearchVerification.Friedland.RowRankCharts
section


/-! Polynomial charts for projectivized matrix rank strata. Choose an
actual basis of rows, use identity coefficients on the selected rows,
and normalize one nonzero entry of the basis matrix. The parameter
count is h*(m+n-h)-1 for matrices of exact nonzero rank h. -/

namespace ResearchVerification.Friedland.RowRankCharts

open scoped BigOperators
open Module MvPolynomial

variable {J C : Type}

section Factor

variable [Fintype J] [Fintype C]

open scoped Classical in
/-- A genuine rank-size row basis with its identity rows. -/
theorem row_factor (M : Matrix J C ℂ) :
    ∃ (e : Fin M.rank ↪ J) (A : J → Fin M.rank → ℂ)
      (B : Fin M.rank → C → ℂ),
      (∀ i j, M i j=∑ l,A i l*B l j) ∧
      (∀ l k, A (e l) k=if l=k then 1 else 0) ∧
      (∀ l j,B l j=M (e l) j) := by
  obtain ⟨K,e,he,hspan,hli⟩ := exists_linearIndependent' ℂ (fun i : J => M i)
  let : Finite K := Finite.of_injective e he
  let : Fintype K := Fintype.ofFinite K
  let S := Submodule.span ℂ (Set.range ((fun i : J => M i) ∘ e))
  let b : Module.Basis K ℂ S := Module.Basis.span hli
  have hmem (i : J) : M i ∈ S := by
    change M i ∈ Submodule.span ℂ (Set.range ((fun i : J => M i) ∘ e))
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  let v (i : J) : S := ⟨M i,hmem i⟩
  let A₀ (i : J) (k : K) := b.repr (v i) k
  have hcard : Fintype.card K=M.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Fintype.card K=Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : J => M i)))
    rw [← hspan]
    exact (finrank_eq_card_basis b).symm
  have hfac (i : J) (j : C) : M i j=∑ l : K,A₀ i l*M (e l) j := by
    let ev : S →ₗ[ℂ] ℂ := (LinearMap.proj j).comp S.subtype
    have H := congrArg ev (b.sum_repr (v i))
    simp only [map_sum,map_smul,smul_eq_mul] at H
    have hb (l : K) : ev (b l)=M (e l) j := by
      change ((b l : S) : C → ℂ) j=M (e l) j
      rw [show b=Module.Basis.span hli from rfl,Module.Basis.coe_span_apply]
      rfl
    simp_rw [hb] at H
    exact H.symm
  have hA (l k : K) : A₀ (e l) k=if l=k then 1 else 0 := by
    have H : v (e l)=b l := by
      apply Subtype.ext
      change M (e l)=((b l : S) : C → ℂ)
      rw [show b=Module.Basis.span hli from rfl,Module.Basis.coe_span_apply]
      rfl
    change b.repr (v (e l)) k=_
    rw [H,b.repr_self_apply]
  let f : Fin M.rank ≃ K := Fintype.equivOfCardEq (by simp [hcard])
  let E : Fin M.rank ↪ J := ⟨e ∘ f,he.comp f.injective⟩
  refine ⟨E,fun i k => A₀ i (f k),fun k j => M (E k) j,?_ ,?_ ,fun _ _ => rfl⟩
  · intro i j
    exact (hfac i j).trans (f.sum_comp (fun l => A₀ i l*M (e l) j)).symm
  · intro l k
    simpa [E,f.injective.eq_iff] using hA (f l) (f k)

end Factor

abbrev Outside {h : ℕ} (e : Fin h ↪ J) := {i : J // i ∉ Set.range e}

abbrev Param {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C) :=
  (Outside e × Fin h) ⊕ {p : Fin h × C // p ≠ q}

noncomputable def first {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C)
    (i : J) (l : Fin h) : MvPolynomial (Param e q) ℂ := by
  classical
  exact if hi : i ∈ Set.range e then
    MvPolynomial.C (if Classical.choose hi=l then 1 else 0)
  else X (.inl (⟨i,hi⟩,l))

noncomputable def second {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C)
    (l : Fin h) (j : C) : MvPolynomial (Param e q) ℂ := by
  classical
  exact if hp : (l,j) ≠ q then X (.inr ⟨(l,j),hp⟩) else 1

noncomputable def chart {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C)
    (i : J) (j : C) : MvPolynomial (Param e q) ℂ :=
  ∑ l,first e q i l*second e q l j

open scoped Classical in
/-- Exact number of variables; the normalization removes one entry
from the otherwise free basis rows. -/
theorem card_param [Fintype J] [Fintype C] {h : ℕ}
    (e : Fin h ↪ J) (q : Fin h × C) :
    Fintype.card (Param e q) =
      (Fintype.card J-h)*h+(h*Fintype.card C-1) := by
  have h₁ : Fintype.card (Outside e)=Fintype.card J-h := by
    rw [Fintype.card_subtype_compl (fun i : J => i ∈ Set.range e)]
    have H := Fintype.card_congr (Equiv.ofInjective e e.injective)
    rw [Fintype.card_fin] at H
    rw [← H]
  have h₂ : Fintype.card {p : Fin h × C // p ≠ q}=h*Fintype.card C-1 := by
    rw [Fintype.card_subtype_compl (fun p : Fin h × C => p=q),Fintype.card_subtype_eq]
    simp
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,h₁,h₂]

/-- A matrix with a genuine identity-row factorization is represented
by the chart after division by its chosen nonzero basis entry. -/
theorem chart_of_factor {h : ℕ} (M : Matrix J C ℂ)
    (e : Fin h ↪ J) (A : J → Fin h → ℂ) (B : Fin h → C → ℂ)
    (hfac : ∀ i j,M i j=∑ l,A i l*B l j)
    (hA : ∀ l k,A (e l) k=if l=k then 1 else 0)
    (q : Fin h × C) (hq : B q.1 q.2 ≠ 0) :
    ∃ x : Param e q → ℂ, ∀ i j,eval x (chart e q i j)=M i j/B q.1 q.2 := by
  classical
  let x : Param e q → ℂ
    | .inl (i,l) => A i.val l
    | .inr p => B p.val.1 p.val.2/B q.1 q.2
  have ha (i : J) (l : Fin h) : eval x (first e q i l)=A i l := by
    by_cases hi : i ∈ Set.range e
    · have H := hA (Classical.choose hi) l
      rw [Classical.choose_spec hi] at H
      simp [first,hi,H]
    · simp [first,hi,x]
  have hb (l : Fin h) (j : C) : eval x (second e q l j)=B l j/B q.1 q.2 := by
    by_cases he : (l,j)=q
    · have hl : l=q.1 := congrArg Prod.fst he
      have hj : j=q.2 := congrArg Prod.snd he
      simp [second,hl,hj,hq]
    · simp [second,he,x]
  refine ⟨x,?_⟩
  intro i j
  simp only [chart,map_sum,map_mul,ha,hb]
  rw [hfac,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Every nonzero matrix of exact rank h belongs projectively to one
of the finite family of these actual polynomial charts. -/
theorem covers_nonzero [Fintype J] [Fintype C] (M : Matrix J C ℂ) (hM : M ≠ 0) :
    ∃ (e : Fin M.rank ↪ J) (q : Fin M.rank × C) (scale : ℂ),
      scale ≠ 0 ∧ ∃ x : Param e q → ℂ, ∀ i j,eval x (chart e q i j)=M i j/scale := by
  classical
  obtain ⟨e,A,B,hfac,hA,_⟩ := row_factor M
  have hB : ∃ l j,B l j ≠ 0 := by
    by_contra! h
    apply hM
    ext i j
    rw [hfac]
    simp [h]
  obtain ⟨l,j,hj⟩ := hB
  exact ⟨e,(l,j),B l j,hj,chart_of_factor M e A B hfac hA (l,j) hj⟩


end ResearchVerification.Friedland.RowRankCharts

end

-- ResearchVerification.Friedland.AmbientMinrank
section



/-! The ambient scalar minrank gate r >= h(m+n-h), with the actual
shared rank-one radial evaluations and every nonzero low-rank matrix
quantified after the factors. Derived from projective rank charts. -/

namespace ResearchVerification.Friedland.AmbientMinrank

open MvPolynomial
open scoped BigOperators

theorem chart_budget (m n h H : ℕ)
    (hh : h ≤ H) (hHm : H ≤ m) (hHn : H ≤ n)
    (hp : 0 < h) (hn : 0 < n) :
    (m-h)*h+(h*n-1)<H*(m+n-H) := by
  obtain ⟨d,rfl⟩ : ∃ d,H=h+d := ⟨H-h,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ a,m=h+d+a := ⟨m-(h+d),by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,n=h+d+b := ⟨n-(h+d),by omega⟩
  have hm : h+d+a-h=d+a := by omega
  have hsum : h+d+a+(h+d+b)-(h+d)=h+d+a+b := by omega
  rw [hm,hsum]
  have hpos : 0<h*(h+d+b) := Nat.mul_pos hp hn
  have H : (d+a)*h+h*(h+d+b) ≤ (h+d)*(h+d+a+b) := by
    calc
      _ ≤ (d+a)*h+h*(h+d+b)+d*(d+a+b) := Nat.le_add_right _ _
      _ = _ := by ring
  omega

section

variable {J C R : Type} [Fintype J] [Fintype C] [Fintype R]

abbrev Pattern (J C : Type) (H : ℕ) :=
  Σ h : Fin (H+1), (Fin h.val ↪ J) × (Fin h.val × C)

abbrev Param {H : ℕ} (p : Pattern J C H) :=
  RowRankCharts.Param p.2.1 p.2.2

/-- One tuple excludes all nonzero matrices with rank at most H.
The polynomial excludes bad tuples before the tested matrix is chosen. -/
theorem radial_minrank_open (H : ℕ) (hH : 0 < H)
    (hm : H ≤ Fintype.card J) (hn : H ≤ Fintype.card C)
    (hR : H*(Fintype.card J+Fintype.card C-H) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ v : R × (J ⊕ C) → ℂ, eval v Q ≠ 0 →
        ∀ M : Matrix J C ℂ, M.rank ≤ H →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  let K := Pattern J C H
  let : Fintype K := Fintype.ofFinite _
  let : ∀ k : K,Fintype (Param k) := fun _ => inferInstance
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (hH.trans_le hm)
  have hC : 0<Fintype.card C := hH.trans_le hn
  have hbudget (k : K) : Fintype.card (Param k)<Fintype.card R := by
    have hk : k.1.val ≤ H := by have h := k.1.isLt; omega
    have hpos : 0<k.1.val := Nat.zero_lt_of_lt k.2.2.1.isLt
    change Fintype.card (RowRankCharts.Param k.2.1 k.2.2)<Fintype.card R
    rw [RowRankCharts.card_param]
    exact (chart_budget _ _ _ _ hk hm hn hpos hC).trans_le hR
  choose Q hQ hzero using fun k : K =>
    ScalarRadialIncidence.radial_relation
      (R:=R) (RowRankCharts.chart k.2.1 k.2.2) hJ (hbudget k)
  have hprod : (∏ k,Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  refine ⟨∏ k,Q k,hprod,?_⟩
  intro v hv M hMr hrad
  have hvprod : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  by_contra hM
  obtain ⟨e,q,scale,hscale,x,hx⟩ := RowRankCharts.covers_nonzero M hM
  let k : K := ⟨⟨M.rank,by omega⟩,e,q⟩
  have hx' (i : J) (j : C) :
      eval x (RowRankCharts.chart k.2.1 k.2.2 i j)=M i j/scale := hx i j
  have hentry : ∃ i j,M i j ≠ 0 := by
    by_contra! he
    apply hM
    ext i j
    exact he i j
  obtain ⟨i,j,hij⟩ := hentry
  have hnonzero : ∃ i j,eval x (RowRankCharts.chart k.2.1 k.2.2 i j) ≠ 0 :=
    ⟨i,j,by rw [hx']; exact div_ne_zero hij hscale⟩
  have hbad (r : R) :
      (∑ i,∑ j,eval x (RowRankCharts.chart k.2.1 k.2.2 i j)*v (r,.inl i)*v (r,.inr j))=0 := by
    simp_rw [hx']
    have he : (∑ i,∑ j,M i j/scale*v (r,.inl i)*v (r,.inr j))=
        (∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))/scale := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,hrad,zero_div]
  exact (Finset.prod_ne_zero_iff.mp hvprod k (Finset.mem_univ k))
    (hzero k x v hnonzero hbad)

/-- Existence form of the same nonempty open condition. -/
theorem radial_minrank (H : ℕ) (hH : 0 < H)
    (hm : H ≤ Fintype.card J) (hn : H ≤ Fintype.card C)
    (hR : H*(Fintype.card J+Fintype.card C-H) ≤ Fintype.card R) :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ M : Matrix J C ℂ, M.rank ≤ H →
        (∀ r,(∑ i,∑ j,M i j*Y r i*Z r j)=0) → M=0 := by
  obtain ⟨Q,hQ,hgood⟩ := radial_minrank_open (R:=R) H hH hm hn hR
  have hex : ∃ v : R × (J ⊕ C) → ℂ,eval v Q ≠ 0 := by
    by_contra! H
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  exact ⟨fun r i => v (r,.inl i),fun r j => v (r,.inr j),hgood v hv⟩

end


end ResearchVerification.Friedland.AmbientMinrank

end

-- ResearchVerification.Friedland.KernelPivotChart
section



/-! Polynomial pivot charts for actual kernels of rectangular matrices.
For an invertible selected k by k minor, the retained coordinates
outside its selected columns are the only new variables. The other
coordinates are Cramer numerators over one common determinant.
This is a reusable algebraic component of the multi-radial
incidence proof; selection of rank strata and sequential budgets
remain separate obligations. -/

namespace ResearchVerification.Friedland.KernelPivotChart

open MvPolynomial RationalIncidence ScalarRadialIncidence
open scoped BigOperators

variable {I J P : Type}

abbrev Outside {k : ℕ} (e : Fin k ↪ J) :=
  {j : J // j ∉ Set.range e}

abbrev Param (P : Type) {k : ℕ} (e : Fin k ↪ J) :=
  P ⊕ Outside e

noncomputable def pack {k : ℕ} (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) : Param P e → ℂ :=
  Sum.elim x (fun j => v j.val)

noncomputable def freeVar {k : ℕ} (e : Fin k ↪ J) (j : J) :
    MvPolynomial (Param P e) ℂ := by
  classical
  exact if h : j ∉ Set.range e then X (.inr ⟨j,h⟩) else 0

noncomputable def freeVec {k : ℕ} (e : Fin k ↪ J)
    (v : J → ℂ) (j : J) : ℂ := by
  classical
  exact if j ∈ Set.range e then 0 else v j

theorem eval_free {k : ℕ} (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) (j : J) :
    eval (pack e x v) (freeVar e j)=freeVec e v j := by
  classical
  by_cases h : j ∈ Set.range e <;> simp [freeVar,freeVec,pack,h]

noncomputable def pivot {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Param P e) ℂ) :=
  fun i j => rename Sum.inl (A (r i) (e j))

noncomputable def rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (i : Fin k) :
    MvPolynomial (Param P e) ℂ :=
  -∑ j,rename Sum.inl (A (r i) j)*freeVar e j

noncomputable def den {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) :
    MvPolynomial (Param P e) ℂ := (pivot A r e).det

noncomputable def numerator [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (j : J) :
    MvPolynomial (Param P e) ℂ := by
  classical
  exact if h : j ∈ Set.range e then
    Matrix.cramer (pivot A r e) (rhs A r e) (Classical.choose h)
  else den A r e*freeVar e j

noncomputable def chart [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (j : J) :
    Localization.Away (den A r e) :=
  algebraMap (MvPolynomial (Param P e) ℂ) (Localization.Away (den A r e))
    (numerator A r e j)*IsLocalization.Away.invSelf (den A r e)

theorem eval_pivot {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) :
    (pivot A r e).map (eval (pack e x v)) =
      (fun i j => eval x (A (r i) (e j)) :
        Matrix (Fin k) (Fin k) ℂ) := by
  ext i j
  simp only [Matrix.map_apply,pivot,eval_rename]
  rfl

theorem eval_rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) (i : Fin k) :
    eval (pack e x v) (rhs A r e i) =
      -∑ j,eval x (A (r i) j)*freeVec e v j := by
  have H : pack e x v ∘ Sum.inl=x := rfl
  simp only [rhs,map_neg,map_sum,map_mul,eval_rename,H,eval_free]

theorem eval_den {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) :
    eval (pack e x v) (den A r e)=
      Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) := by
  rw [den,RingHom.map_det,RingHom.mapMatrix_apply,eval_pivot]

/-- The ordinary Cramer identity, written without division. -/
theorem cramer_of_solution {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℂ) (u b : Fin k → ℂ)
    (h : B.mulVec u=b) (i : Fin k) :
    Matrix.cramer B b i=B.det*u i := by
  rw [← h,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem eval_cramer {k : ℕ} {Q : Type}
    (B : Matrix (Fin k) (Fin k) (MvPolynomial Q ℂ))
    (b : Fin k → MvPolynomial Q ℂ) (w : Q → ℂ) (i : Fin k) :
    eval w (Matrix.cramer B b i)=
      Matrix.cramer (B.map (eval w)) (fun j => eval w (b j)) i := by
  rw [Matrix.cramer_apply,Matrix.cramer_apply,RingHom.map_det,
    RingHom.mapMatrix_apply]
  congr 1
  ext j l
  by_cases h : l=i
  · subst l
    simp [Matrix.map_apply,Matrix.updateCol]
  · simp [Matrix.map_apply,Matrix.updateCol,h]

open scoped Classical in
/-- Split a genuine vector into its retained coordinates and its
selected coordinates. This is not a new independent row space. -/
theorem free_split {k : ℕ} (e : Fin k ↪ J) (v : J → ℂ) :
    v=freeVec e v+(fun j => ∑ i : Fin k,if e i=j then v (e i) else 0) := by
  classical
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,hi⟩ := hj
    subst j
    have H : (∑ l : Fin k,if e l=e i then v (e l) else 0)=v (e i) := by
      simp [e.injective.eq_iff]
    change v (e i)=freeVec e v (e i)+(∑ l : Fin k,if e l=e i then v (e l) else 0)
    rw [H]
    simp [freeVec]
  · have H : (∑ l : Fin k,if e l=j then v (e l) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro l _
      exact if_neg (fun h => hj ⟨l,h⟩)
    change v j=freeVec e v j+(∑ l : Fin k,if e l=j then v (e l) else 0)
    rw [H]
    simp [freeVec,hj]

/-- The selected coordinates satisfy precisely the selected square
system, with the right-hand side formed from the actual free vector. -/
theorem pivot_system [Fintype J] {k : ℕ}
    (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J)
    (v : J → ℂ) (hv : M.mulVec v=0) :
    (M.submatrix r e).mulVec (fun i => v (e i)) =
      fun i => -∑ j,M (r i) j*freeVec e v j := by
  classical
  let z : J → ℂ := fun j => ∑ i : Fin k,if e i=j then v (e i) else 0
  have hsplit : v=freeVec e v+z := free_split e v
  funext i
  have hzero := congrFun hv (r i)
  change M.mulVec v (r i)=0 at hzero
  have hh : M.mulVec v (r i)=
      M.mulVec (freeVec e v) (r i)+M.mulVec z (r i) := by
    calc
      _ = M.mulVec (freeVec e v+z) (r i) :=
        congrArg (fun u : J → ℂ => M.mulVec u (r i)) hsplit
      _ = _ := by
        simp only [Matrix.mulVec,dotProduct,Pi.add_apply,mul_add,
          Finset.sum_add_distrib]
  have hz : M.mulVec z (r i)=
      (M.submatrix r e).mulVec (fun i => v (e i)) i :=
    TensorBorderGlue.mulVec_column_extension M e (fun i => v (e i)) (r i)
  rw [hh,hz] at hzero
  change (∑ j,M (r i) j*freeVec e v j)+
      (M.submatrix r e).mulVec (fun i => v (e i)) i=0 at hzero
  linear_combination hzero

/-- Every actual kernel vector with a nonzero selected determinant
is recovered on the chart, including empty pivot systems. -/
theorem recovers [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=0)
    (hd : Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) ≠ 0) :
    ∃ h : eval (pack e x v) (den A r e) ≠ 0,
      ∀ j,specialize (den A r e) (pack e x v) h (chart A r e j)=v j := by
  classical
  let w := pack e x v
  let D := den A r e
  have hD : eval w D ≠ 0 := by
    change eval (pack e x v) (den A r e) ≠ 0
    rw [eval_den]
    exact hd
  let B : Matrix (Fin k) (Fin k) ℂ := fun i j => eval x (A (r i) (e j))
  let b (i : Fin k) : ℂ := -∑ j,eval x (A (r i) j)*freeVec e v j
  have hsys : B.mulVec (fun i => v (e i))=b :=
    pivot_system (fun i j => eval x (A i j)) r e v hv
  have hp (j : J) : eval w (numerator A r e j)=eval w D*v j := by
    by_cases hj : j ∈ Set.range e
    · simp only [numerator,dif_pos hj]
      rw [eval_cramer]
      have hb : (fun i => eval w (rhs A r e i))=b := by
        funext i
        exact eval_rhs A r e x v i
      have hB : (pivot A r e).map (eval w)=B := eval_pivot A r e x v
      have hDet : eval w D=B.det := eval_den A r e x v
      rw [hB,hb,cramer_of_solution B (fun i => v (e i)) b hsys,
        Classical.choose_spec hj,hDet]
    · simp [numerator,hj,w,D,map_mul,eval_free,freeVec]
  refine ⟨hD,?_⟩
  intro j
  have hi := congrArg (specialize D w hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,specialize_poly,map_one] at hi
  simp only [chart,map_mul,specialize_poly]
  rw [hp]
  calc
    _ = v j*(eval w D*specialize D w hD (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [hi,mul_one]

/-- Polynomial numerator recovery at a genuine kernel solution.
This retains the actual common determinant for the next elimination
stage, so that no inverse is introduced as an independent parameter. -/
theorem numerator_recovers [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=0)
    (hd : Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) ≠ 0) :
    eval (pack e x v) (den A r e) ≠ 0 ∧
      ∀ j,eval (pack e x v) (numerator A r e j)=
        eval (pack e x v) (den A r e)*v j := by
  obtain ⟨h,hrec⟩ := recovers A r e x v hv hd
  refine ⟨h,?_⟩
  intro j
  let w := pack e x v
  let D := den A r e
  have hi := congrArg (specialize D w h)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,specialize_poly,map_one] at hi
  have H := hrec j
  simp only [chart,map_mul,specialize_poly] at H
  change eval w (numerator A r e j)=eval w D*v j
  calc
    _ = eval w (numerator A r e j)*(eval w D*
        specialize D w h (IsLocalization.Away.invSelf D)) := by rw [hi,mul_one]
    _ = eval w D*(eval w (numerator A r e j)*
        specialize D w h (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [H]

open scoped Classical in
theorem card_param [Fintype P] [Fintype J] {k : ℕ} (e : Fin k ↪ J) :
    Fintype.card (Param P e)=Fintype.card P+(Fintype.card J-k) := by
  have h : Fintype.card (Outside e)=Fintype.card J-k := by
    rw [Fintype.card_subtype_compl (fun j : J => j ∈ Set.range e)]
    have H := Fintype.card_congr (Equiv.ofInjective e e.injective)
    rw [Fintype.card_fin] at H
    rw [← H]
  rw [Fintype.card_sum,h]


end ResearchVerification.Friedland.KernelPivotChart

end

-- ResearchVerification.Friedland.RankPivotSelection
section



/-! Selection of actual nonsingular minors for the multi-equation
radial charts. Use the existing genuine row factorization twice
and restrict a surjective row map. All pivots are selected from
the original matrix, including rank zero and empty minors. -/

namespace ResearchVerification.Friedland.RankPivotSelection

open Matrix Module
open scoped BigOperators

/-- The genuine row factorization gives a row submatrix of full rank. -/
theorem row_basis {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) :
    ∃ e : Fin A.rank ↪ I,(A.submatrix e id).rank=A.rank := by
  classical
  obtain ⟨e,U,V,hfac,_,hV⟩ := RowRankCharts.row_factor A
  let C : Matrix I (Fin A.rank) ℂ := U
  let B : Matrix (Fin A.rank) J ℂ := V
  have hB : B=A.submatrix e id := by
    ext i j
    exact hV i j
  have hA : A=C*B := by
    ext i j
    exact hfac i j
  refine ⟨e,?_⟩
  apply le_antisymm (Matrix.rank_submatrix_le A e id)
  calc
    A.rank=(C*B).rank := congrArg Matrix.rank hA
    _ ≤ B.rank := Matrix.rank_mul_le_right C B
    _ = _ := congrArg Matrix.rank hB

/-- Full row rank is surjectivity on the actual coordinate space. -/
theorem surj_of_full_rows {J : Type} [Fintype J] {k : ℕ}
    (B : Matrix (Fin k) J ℂ) (hb : B.rank=k) :
    Function.Surjective B.mulVec := by
  classical
  change Function.Surjective B.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change B.rank=Module.finrank ℂ (Fin k → ℂ)
  rw [hb,Module.finrank_pi,Fintype.card_fin]

theorem full_rows_of_surj {J : Type} [Fintype J] {k : ℕ}
    (B : Matrix (Fin k) J ℂ) (hb : Function.Surjective B.mulVec) :
    B.rank=k := by
  classical
  change Function.Surjective B.mulVecLin at hb
  change Module.finrank ℂ (LinearMap.range B.mulVecLin)=k
  rw [LinearMap.range_eq_top.mpr hb,finrank_top,Module.finrank_pi,Fintype.card_fin]

/-- Restricting any onto row map to a subset of its output coordinates
is again onto: extend the target by zero, not by assuming an
independence condition for new variables. -/
theorem restrict_rows {I J K : Type} [Fintype J]
    (B : Matrix I J ℂ) (hb : Function.Surjective B.mulVec)
    (e : K ↪ I) :
    Function.Surjective (B.submatrix e id).mulVec := by
  classical
  intro v
  let w := Function.extend e v (fun _ => 0)
  obtain ⟨u,hu⟩ := hb w
  refine ⟨u,?_⟩
  funext i
  have H := congrFun hu (e i)
  change B.mulVec u (e i)=w (e i) at H
  change B.mulVec u (e i)=v i
  rw [H]
  exact e.injective.extend_apply v (fun _ => 0) i

/-- Every rank lower bound supplies a genuine square minor of that
size in the original matrix. The embeddings include the ordering
of the actual selected rows and columns. -/
theorem exists_minor {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (k : ℕ) (hk : k ≤ A.rank) :
    ∃ r : Fin k ↪ I,∃ e : Fin k ↪ J,(A.submatrix r e).det ≠ 0 := by
  classical
  obtain ⟨r₀,hr₀⟩ := row_basis A
  let p : Fin k ↪ Fin A.rank :=
    ⟨Fin.castLE hk,fun i j H => Fin.ext
      (congrArg (fun x : Fin A.rank => x.val) H)⟩
  let r : Fin k ↪ I := ⟨fun i => r₀ (p i),r₀.injective.comp p.injective⟩
  let B := A.submatrix r₀ id
  let M : Matrix (Fin k) J ℂ := A.submatrix r id
  have hB : Function.Surjective B.mulVec := surj_of_full_rows B hr₀
  have hM : Function.Surjective M.mulVec := by
    change Function.Surjective (B.submatrix p id).mulVec
    exact restrict_rows B hB p
  have hMr : M.rank=k := full_rows_of_surj M hM
  have ht : M.transpose.rank=k := (Matrix.rank_transpose M).trans hMr
  obtain ⟨c₀,hc₀⟩ := row_basis M.transpose
  let q : Fin k ≃ Fin M.transpose.rank := finCongr ht.symm
  let c : Fin k ↪ J := ⟨fun i => c₀ (q i),c₀.injective.comp q.injective⟩
  let D : Matrix (Fin k) (Fin k) ℂ := M.transpose.submatrix c id
  have hD : D.rank=k := by
    have hEq : D=(M.transpose.submatrix c₀ id).submatrix q (Equiv.refl (Fin k)) := by
      ext i j
      rfl
    rw [hEq,Matrix.rank_submatrix,hc₀,ht]
  have hu : IsUnit D := Matrix.mulVec_surjective_iff_isUnit.mp
    (surj_of_full_rows D hD)
  have hd : D.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det D).mp hu)
  refine ⟨r,c,?_⟩
  have he : A.submatrix r c=D.transpose := by
    ext i j
    rfl
  rwa [he,Matrix.det_transpose]

/-- Select and recover a pivot for every actual kernel vector on
every specialization of a polynomial family. This is the exact
one-stage input used by the sequential two-stage radial charts. -/
theorem kernel_chart_of_rank {I J P : Type} [Fintype I] [Fintype J]
    (A : I → J → MvPolynomial P ℂ) (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => MvPolynomial.eval x (A i j)) v=0)
    (k : ℕ) (hk : k ≤ Matrix.rank (fun i j => MvPolynomial.eval x (A i j))) :
    ∃ (r : Fin k ↪ I) (e : Fin k ↪ J)
      (h : MvPolynomial.eval (KernelPivotChart.pack e x v)
        (KernelPivotChart.den A r e) ≠ 0),
      ∀ j,RationalIncidence.specialize (KernelPivotChart.den A r e)
        (KernelPivotChart.pack e x v) h (KernelPivotChart.chart A r e j)=v j := by
  let M : Matrix I J ℂ := fun i j => MvPolynomial.eval x (A i j)
  obtain ⟨r,e,hd⟩ := exists_minor M k hk
  obtain ⟨h,hrec⟩ := KernelPivotChart.recovers A r e x v hv hd
  exact ⟨r,e,h,hrec⟩


end ResearchVerification.Friedland.RankPivotSelection

end

-- ResearchVerification.Friedland.MultiRadialSelection
section


/-! Select the actual deficient-row relation in the simultaneous
radial incidence proof. The relation uses a genuine basis of rows,
and its coefficient at an omitted row is 1. The minimum contraction
rank hypothesis therefore gives a nonzero square pivot on the other
long factor. No assertion of independence of the radial equations
is made. -/

namespace ResearchVerification.Friedland.MultiRadialSelection

open Matrix
open scoped BigOperators

variable {J C : Type} {d : ℕ}

noncomputable def rows [Fintype J]
    (F : Fin d → J → C → ℂ) (y : J → ℂ) :
    Matrix (Fin d) C ℂ :=
  fun l b => ∑ a,F l a b*y a

noncomputable def combination (F : Fin d → J → C → ℂ) (alpha : Fin d → ℂ) :
    Matrix C J ℂ :=
  fun b a => ∑ l,alpha l*F l a b

noncomputable def missingMatrix {j : ℕ}
    (F : Fin d → J → C → ℂ) (e : Fin j ↪ Fin d) (k : Fin d)
    (lambda : Fin j → ℂ) : Matrix C J ℂ :=
  fun b a => F k a b-∑ i,lambda i*F (e i) a b

def Minrank [Fintype J] (F : Fin d → J → C → ℂ) : Prop :=
  ∀ alpha : Fin d → ℂ,alpha ≠ 0 → d ≤ (combination F alpha).rank

/-- When the row rank is deficient, choose one actual omitted row
and its actual coefficients in the selected row basis. -/
theorem omitted_row [Fintype C] (R : Matrix (Fin d) C ℂ)
    (hR : R.rank<d) :
    ∃ (e : Fin R.rank ↪ Fin d) (k : Fin d) (lambda : Fin R.rank → ℂ),
      k ∉ Set.range e ∧ ∀ b,R k b=∑ i,lambda i*R (e i) b := by
  classical
  obtain ⟨e,U,V,hfac,_,hV⟩ := RowRankCharts.row_factor R
  have hmissing : ∃ k : Fin d,k ∉ Set.range e := by
    by_contra! H
    have he : Function.Surjective e := fun k => H k
    have hc := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,he⟩)
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨k,hk⟩ := hmissing
  refine ⟨e,k,U k,hk,?_⟩
  intro b
  simpa only [hV] using hfac k b

noncomputable def missingCoeff {j : ℕ}
    (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ) :
    Fin d → ℂ :=
  fun l => (if l=k then 1 else 0)-∑ i,if e i=l then lambda i else 0

/-- The chosen coefficient vector is nonzero for the actual relation,
including the empty basis when the row matrix has rank zero. -/
theorem missingCoeff_nonzero {j : ℕ}
    (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ)
    (hk : k ∉ Set.range e) :
    missingCoeff e k lambda ≠ 0 := by
  classical
  have hsum : (∑ i : Fin j,if e i=k then lambda i else 0)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => hk ⟨i,h⟩)
  have he : missingCoeff e k lambda k=1 := by
    simp [missingCoeff,hsum]
  intro h
  rw [h] at he
  exact zero_ne_one he

/-- This is the genuine contraction corresponding to the omitted
row. In particular the minrank hypothesis applies to it. -/
theorem missingMatrix_eq {j : ℕ}
    (F : Fin d → J → C → ℂ) (e : Fin j ↪ Fin d) (k : Fin d)
    (lambda : Fin j → ℂ) :
    missingMatrix F e k lambda=combination F (missingCoeff e k lambda) := by
  classical
  ext b a
  unfold missingMatrix combination missingCoeff
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have h₁ : (∑ l : Fin d,(if l=k then 1 else 0)*F l a b)=F k a b := by
    simp [ite_mul]
  rw [h₁]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul,eq_comm]

/-- The omitted-row relation forces y into the kernel of this
actual nonzero coefficient combination. -/
theorem missing_kernel [Fintype J] {j : ℕ}
    (F : Fin d → J → C → ℂ) (y : J → ℂ)
    (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ)
    (h : ∀ b,rows F y k b=∑ i,lambda i*rows F y (e i) b) :
    (missingMatrix F e k lambda).mulVec y=0 := by
  funext b
  change (∑ a,(F k a b-∑ i,lambda i*F (e i) a b)*y a)=0
  have h₁ : (∑ a,(∑ i,lambda i*F (e i) a b)*y a)=
      ∑ i,lambda i*rows F y (e i) b := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold rows
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [show (∑ a,(F k a b-∑ i,lambda i*F (e i) a b)*y a)=
    (∑ a,F k a b*y a)-(∑ a,(∑ i,lambda i*F (e i) a b)*y a) by
      simp only [sub_mul,Finset.sum_sub_distrib],h₁]
  change rows F y k b-(∑ i,lambda i*rows F y (e i) b)=0
  rw [h,sub_self]

/-- The full row-rank branch needs only a pivot of size d in z. -/
theorem full_branch [Fintype J] [Fintype C]
    (F : Fin d → J → C → ℂ) (y : J → ℂ) (z : C → ℂ)
    (hy : (rows F y).rank=d) (hz : (rows F y).mulVec z=0) :
    ∃ (r : Fin d ↪ Fin d) (e : Fin d ↪ C),
      ((rows F y).submatrix r e).det ≠ 0 ∧ (rows F y).mulVec z=0 := by
  obtain ⟨r,e,h⟩ := RankPivotSelection.exists_minor (rows F y) d (by rw [hy])
  exact ⟨r,e,h,hz⟩

/-- The rank-deficient branch supplies two actual pivots, of sizes
d for y and j for z, and j genuine coefficients. -/
theorem deficient_branch [Fintype J] [Fintype C]
    (F : Fin d → J → C → ℂ) (hmin : Minrank F)
    (y : J → ℂ) (z : C → ℂ) (hdef : (rows F y).rank<d)
    (hz : (rows F y).mulVec z=0) :
    let j := (rows F y).rank
    ∃ (e : Fin j ↪ Fin d) (k : Fin d) (lambda : Fin j → ℂ)
      (rY : Fin d ↪ C) (eY : Fin d ↪ J)
      (rZ : Fin j ↪ Fin d) (eZ : Fin j ↪ C),
      k ∉ Set.range e ∧
      (missingMatrix F e k lambda).mulVec y=0 ∧
      ((missingMatrix F e k lambda).submatrix rY eY).det ≠ 0 ∧
      (rows F y).mulVec z=0 ∧
      ((rows F y).submatrix rZ eZ).det ≠ 0 := by
  dsimp only
  obtain ⟨e,k,lambda,hk,hr⟩ := omitted_row (rows F y) hdef
  have hRank : d ≤ (missingMatrix F e k lambda).rank := by
    rw [missingMatrix_eq]
    exact hmin _ (missingCoeff_nonzero e k lambda hk)
  obtain ⟨rY,eY,hY⟩ := RankPivotSelection.exists_minor
    (missingMatrix F e k lambda) d hRank
  obtain ⟨rZ,eZ,hZ⟩ := RankPivotSelection.exists_minor
    (rows F y) (rows F y).rank le_rfl
  exact ⟨e,k,lambda,rY,eY,rZ,eZ,hk,
    missing_kernel F y e k lambda hr,hY,hz,hZ⟩

/-- Parameter count in the two-pivot branch. The new relation
coefficients exactly compensate for the smaller z pivot. -/
theorem parameter_budget (N m n d j : ℕ) (_hjm : j ≤ d)
    (hdm : d ≤ m) (hjn : j ≤ n) :
    N+j+(m-d)+(n-j)=N+m+n-d := by omega


end ResearchVerification.Friedland.MultiRadialSelection

end

-- ResearchVerification.Friedland.MultiRadialPairCharts
section


/-! Actual one-pair polynomial numerators with a common denominator.
The deficient branch first solves for y using an actual missing-row
relation, then solves for z using the genuine reconstructed y.
All second-stage row entries are multiplied by the first denominator.
The chart adds no inverse-matrix entries as independent variables. -/

namespace ResearchVerification.Friedland.MultiRadialPairCharts

open MvPolynomial
open scoped BigOperators

variable {P J C : Type} {d : ℕ}

abbrev Family (P J C : Type) (d : ℕ) :=
  Fin d → J → C → MvPolynomial P ℂ

noncomputable def evalFamily (F : Family P J C d) (x : P → ℂ) :=
  fun l a b => eval x (F l a b)

/-- The two factors of one pair are encoded on a single domain.
Every recovered coordinate has the SAME nonzero denominator. -/
structure PairChart (Q J C : Type) where
  den : MvPolynomial Q ℂ
  num : J ⊕ C → MvPolynomial Q ℂ

def Recovers (K : PairChart P J C) (u : P → ℂ)
    (y : J → ℂ) (z : C → ℂ) : Prop :=
  eval u K.den ≠ 0 ∧
    ∀ w,eval u (K.num w)=eval u K.den*Sum.elim y z w

abbrev FullParam (P J : Type) (e : Fin d ↪ C) :=
  KernelPivotChart.Param (P ⊕ J) e

noncomputable def fullRows [Fintype J] (F : Family P J C d)
    (l : Fin d) (b : C) : MvPolynomial (P ⊕ J) ℂ :=
  ∑ a,rename Sum.inl (F l a b)*X (.inr a)

theorem fullRows_eval [Fintype J] (F : Family P J C d)
    (x : P → ℂ) (y : J → ℂ) :
    (fun l b => eval (Sum.elim x y) (fullRows F l b)) =
      MultiRadialSelection.rows (evalFamily F x) y := by
  funext l b
  have H : Sum.elim x y ∘ Sum.inl=x := rfl
  simp [fullRows,evalFamily,MultiRadialSelection.rows,eval_rename,H]

noncomputable def fullChart [Fintype J] [Fintype C]
    (F : Family P J C d) (r : Fin d ↪ Fin d) (e : Fin d ↪ C) :
    PairChart (FullParam P J e) J C where
  den := KernelPivotChart.den (fullRows F) r e
  num := fun w => match w with
    | .inl a => KernelPivotChart.den (fullRows F) r e*X (.inl (.inr a))
    | .inr b => KernelPivotChart.numerator (fullRows F) r e b

/-- The full-row-rank branch uses all y coordinates and only the
unselected z coordinates. -/
theorem full_recovers [Fintype J] [Fintype C]
    (F : Family P J C d) (x : P → ℂ) (y : J → ℂ) (z : C → ℂ)
    (r : Fin d ↪ Fin d) (e : Fin d ↪ C)
    (hz : (MultiRadialSelection.rows (evalFamily F x) y).mulVec z=0)
    (hp : ((MultiRadialSelection.rows (evalFamily F x) y).submatrix r e).det ≠ 0) :
    ∃ u : FullParam P J e → ℂ,
      (∀ p : P,u (.inl (.inl p))=x p) ∧ Recovers (fullChart F r e) u y z := by
  let v := Sum.elim x y
  have hR : (fun l b => eval v (fullRows F l b))=
      MultiRadialSelection.rows (evalFamily F x) y := fullRows_eval F x y
  have hker : Matrix.mulVec (fun l b => eval v (fullRows F l b)) z=0 := by
    rw [hR]
    exact hz
  have hdet : Matrix.det (fun i j : Fin d => eval v (fullRows F (r i) (e j))) ≠ 0 := by
    change (Matrix.submatrix (fun l b => eval v (fullRows F l b)) r e).det ≠ 0
    rw [hR]
    exact hp
  obtain ⟨hD,hN⟩ := KernelPivotChart.numerator_recovers (fullRows F) r e v z hker hdet
  refine ⟨KernelPivotChart.pack e v z,fun _ => rfl,hD,?_⟩
  rintro (a|b)
  · simp [fullChart,KernelPivotChart.pack,v]
  · exact hN b

abbrev YParam (P : Type) {j : ℕ} (eY : Fin d ↪ J) :=
  KernelPivotChart.Param (P ⊕ Fin j) eY

abbrev DefParam (P : Type) {j : ℕ} (eY : Fin d ↪ J) (eZ : Fin j ↪ C) :=
  KernelPivotChart.Param (YParam (j:=j) P eY) eZ

noncomputable def missingPoly {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (b : C) (a : J) :
    MvPolynomial (P ⊕ Fin j) ℂ :=
  rename Sum.inl (F k a b)-
    ∑ i,X (.inr i)*rename Sum.inl (F (e i) a b)

theorem missingPoly_eval {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (x : P → ℂ) (lambda : Fin j → ℂ) :
    (fun b a => eval (Sum.elim x lambda) (missingPoly F e k b a)) =
      MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda := by
  funext b a
  have H : Sum.elim x lambda ∘ Sum.inl=x := rfl
  simp [missingPoly,evalFamily,MultiRadialSelection.missingMatrix,eval_rename,H]

/-- Clear the first pivot determinant in every row used by the
second pivot. The coefficients are polynomial in the same parameters. -/
noncomputable def scaledRows [Fintype J] {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (l : Fin d) (b : C) : MvPolynomial (YParam (j:=j) P eY) ℂ :=
  ∑ a,rename (fun p => Sum.inl (Sum.inl p)) (F l a b)*
    KernelPivotChart.numerator (missingPoly F e k) rY eY a

theorem scaledRows_eval [Fintype J] {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (x : P → ℂ) (lambda : Fin j → ℂ) (y : J → ℂ)
    (hN : ∀ a,eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (KernelPivotChart.numerator (missingPoly F e k) rY eY a)=
        eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
          (KernelPivotChart.den (missingPoly F e k) rY eY)*y a) :
    (fun l b => eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (scaledRows F e k rY eY l b)) =
      eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
        (KernelPivotChart.den (missingPoly F e k) rY eY) •
        MultiRadialSelection.rows (evalFamily F x) y := by
  funext l b
  have H : KernelPivotChart.pack eY (Sum.elim x lambda) y ∘
      (fun p => Sum.inl (Sum.inl p))=x := rfl
  change eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (scaledRows F e k rY eY l b)=
    eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (KernelPivotChart.den (missingPoly F e k) rY eY)*
      (∑ a,eval x (F l a b)*y a)
  simp only [scaledRows,map_sum,map_mul,eval_rename,H,hN]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def deficientChart [Fintype J] [Fintype C] {j : ℕ}
    (F : Family P J C d) (e : Fin j ↪ Fin d) (k : Fin d)
    (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (rZ : Fin j ↪ Fin d) (eZ : Fin j ↪ C) :
    PairChart (DefParam P eY eZ) J C :=
  let DY := KernelPivotChart.den (missingPoly F e k) rY eY
  let DZ := KernelPivotChart.den (scaledRows F e k rY eY) rZ eZ
  { den := rename Sum.inl DY*DZ
    num := fun w => match w with
      | .inl a => rename Sum.inl
          (KernelPivotChart.numerator (missingPoly F e k) rY eY a)*DZ
      | .inr b => rename Sum.inl DY*
          KernelPivotChart.numerator (scaledRows F e k rY eY) rZ eZ b }

/-- Recover the original y and z, using the two actual pivots.
The second pivot remains nonzero after multiplication of its entries
by the nonzero first determinant. -/
theorem deficient_recovers [Fintype J] [Fintype C] {j : ℕ}
    (F : Family P J C d) (e : Fin j ↪ Fin d) (k : Fin d)
    (x : P → ℂ) (lambda : Fin j → ℂ) (y : J → ℂ) (z : C → ℂ)
    (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (rZ : Fin j ↪ Fin d) (eZ : Fin j ↪ C)
    (hy : (MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda).mulVec y=0)
    (hY : ((MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda).submatrix rY eY).det ≠ 0)
    (hz : (MultiRadialSelection.rows (evalFamily F x) y).mulVec z=0)
    (hZ : ((MultiRadialSelection.rows (evalFamily F x) y).submatrix rZ eZ).det ≠ 0) :
    ∃ u : DefParam P eY eZ → ℂ,
      (∀ p : P,u (.inl (.inl (.inl p)))=x p) ∧
        Recovers (deficientChart F e k rY eY rZ eZ) u y z := by
  let v := Sum.elim x lambda
  let w := KernelPivotChart.pack eY v y
  let DY := KernelPivotChart.den (missingPoly F e k) rY eY
  have hM : (fun b a => eval v (missingPoly F e k b a))=
      MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda :=
    missingPoly_eval F e k x lambda
  have hkerY : Matrix.mulVec (fun b a => eval v (missingPoly F e k b a)) y=0 := by
    rw [hM]
    exact hy
  have hdetY : Matrix.det (fun i l : Fin d => eval v (missingPoly F e k (rY i) (eY l))) ≠ 0 := by
    change (Matrix.submatrix (fun b a => eval v (missingPoly F e k b a)) rY eY).det ≠ 0
    rw [hM]
    exact hY
  obtain ⟨hdY,hnY⟩ := KernelPivotChart.numerator_recovers (missingPoly F e k) rY eY v y hkerY hdetY
  have hR : (fun l b => eval w (scaledRows F e k rY eY l b))=
      eval w DY • MultiRadialSelection.rows (evalFamily F x) y :=
    scaledRows_eval F e k rY eY x lambda y hnY
  have hkerZ : Matrix.mulVec (fun l b => eval w (scaledRows F e k rY eY l b)) z=0 := by
    rw [hR,Matrix.smul_mulVec,hz,smul_zero]
  have hdetZ : Matrix.det (fun i l : Fin j => eval w (scaledRows F e k rY eY (rZ i) (eZ l))) ≠ 0 := by
    have H : (fun i l : Fin j => eval w (scaledRows F e k rY eY (rZ i) (eZ l)))=
        eval w DY • (MultiRadialSelection.rows (evalFamily F x) y).submatrix rZ eZ := by
      funext i l
      exact congrFun (congrFun hR (rZ i)) (eZ l)
    rw [H,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hdY) hZ
  obtain ⟨hdZ,hnZ⟩ := KernelPivotChart.numerator_recovers
    (scaledRows F e k rY eY) rZ eZ w z hkerZ hdetZ
  let u := KernelPivotChart.pack eZ w z
  let DZ := KernelPivotChart.den (scaledRows F e k rY eY) rZ eZ
  have hlift : u ∘ Sum.inl=w := rfl
  have hD : eval u (deficientChart F e k rY eY rZ eZ).den=eval w DY*eval u DZ := by
    simp only [deficientChart,map_mul,eval_rename,hlift,DY,DZ]
  refine ⟨u,fun _ => rfl,?_,?_⟩
  · rw [hD]
    exact mul_ne_zero hdY hdZ
  · rintro (a|b)
    · rw [hD]
      change eval u (rename Sum.inl
        (KernelPivotChart.numerator (missingPoly F e k) rY eY a)*DZ)=
          (eval w DY*eval u DZ)*y a
      rw [map_mul,eval_rename,hlift,hnY]
      ring
    · rw [hD]
      change eval u (rename Sum.inl DY*
        KernelPivotChart.numerator (scaledRows F e k rY eY) rZ eZ b)=
          (eval w DY*eval u DZ)*z b
      rw [map_mul,eval_rename,hlift,hnZ]
      ring


end ResearchVerification.Friedland.MultiRadialPairCharts

end

-- ResearchVerification.Friedland.MultiRadialFiniteCover
section


/-! Finite chart patterns for all pairs on the intrinsic minimum
contraction rank stratum. Each chart is rearranged to a common
P summand and its private free coordinates. No new copy of the
original matrix-family parameters is introduced for another pair. -/

namespace ResearchVerification.Friedland.MultiRadialFiniteCover

open MvPolynomial MultiRadialPairCharts
open scoped BigOperators

abbrev FullPattern (C : Type) (d : ℕ) :=
  (Fin d ↪ Fin d) × (Fin d ↪ C)

abbrev DefPattern (J C : Type) (d : ℕ) :=
  Σ j : Fin d,
    (Fin j.val ↪ Fin d) × Fin d ×
      (Fin d ↪ C) × (Fin d ↪ J) ×
      (Fin j.val ↪ Fin d) × (Fin j.val ↪ C)

abbrev Pattern (J C : Type) (d : ℕ) :=
  FullPattern C d ⊕ DefPattern J C d

variable {P J C : Type} {d : ℕ}

def Param (P : Type) : Pattern J C d → Type
  | .inl (_,e) => FullParam P J e
  | .inr ⟨j,_,_,_,eY,_,eZ⟩ => DefParam (d:=d) (j:=j.val) P eY eZ

def Free : Pattern J C d → Type
  | .inl (_,e) => J ⊕ KernelPivotChart.Outside e
  | .inr ⟨j,_,_,_,eY,_,eZ⟩ =>
    Fin j.val ⊕ (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ)

noncomputable instance [Fintype J] [Fintype C]
    (p : Pattern J C d) : Fintype (Free p) := by
  classical
  rcases p with ⟨r,e⟩|⟨j,e,k,rY,eY,rZ,eZ⟩
  · exact inferInstanceAs (Fintype (J ⊕ KernelPivotChart.Outside e))
  · exact inferInstanceAs (Fintype (Fin j.val ⊕
      (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ)))

def rearrange (P : Type) (p : Pattern J C d) : Param P p ≃ P ⊕ Free p :=
  match p with
  | .inl (_,e) => Equiv.sumAssoc P J (KernelPivotChart.Outside e)
  | .inr ⟨j,_,_,_,eY,_,eZ⟩ =>
      (Equiv.sumAssoc (P ⊕ Fin j.val) (KernelPivotChart.Outside eY)
        (KernelPivotChart.Outside eZ)).trans
        (Equiv.sumAssoc P (Fin j.val)
          (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ))

noncomputable def original [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Pattern J C d) : PairChart (Param P p) J C :=
  match p with
  | .inl (r,e) => fullChart F r e
  | .inr ⟨_,e,k,rY,eY,rZ,eZ⟩ => deficientChart F e k rY eY rZ eZ

noncomputable def chart [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Pattern J C d) : PairChart (P ⊕ Free p) J C where
  den := rename (rearrange P p) (original F p).den
  num := fun w => rename (rearrange P p) ((original F p).num w)

/-- Transfer a genuine recovery, keeping the actual original
parameters fixed and retaining only the local free coordinates. -/
theorem rearranged_recovers [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Pattern J C d) (x : P → ℂ)
    (u : Param P p → ℂ) (y : J → ℂ) (z : C → ℂ)
    (hx : ∀ a,u ((rearrange P p).symm (.inl a))=x a)
    (hu : Recovers (original F p) u y z) :
    ∃ v : Free p → ℂ,Recovers (chart F p) (Sum.elim x v) y z := by
  let E := rearrange P p
  let v : Free p → ℂ := fun a => u (E.symm (.inr a))
  have H : Sum.elim x v ∘ E=u := by
    funext a
    obtain ⟨b,rfl⟩ := E.symm.surjective a
    cases b with
    | inl b =>
      change Sum.elim x v (E (E.symm (.inl b)))=u (E.symm (.inl b))
      rw [E.apply_symm_apply]
      exact (hx b).symm
    | inr b =>
      change Sum.elim x v (E (E.symm (.inr b)))=u (E.symm (.inr b))
      rw [E.apply_symm_apply]
      rfl
  refine ⟨v,?_,?_⟩
  · simpa only [chart,eval_rename,H,E] using hu.1
  · intro a
    simpa only [chart,eval_rename,H,E] using hu.2 a

/-- Every bad pair on the intrinsic minrank stratum is covered by
one of the finite family of charts with the original x summand fixed. -/
theorem covers [Fintype J] [Fintype C]
    (F : Family P J C d) (x : P → ℂ)
    (hmin : MultiRadialSelection.Minrank (evalFamily F x))
    (y : J → ℂ) (z : C → ℂ)
    (hz : (MultiRadialSelection.rows (evalFamily F x) y).mulVec z=0) :
    ∃ (p : Pattern J C d) (v : Free p → ℂ),
      Recovers (chart F p) (Sum.elim x v) y z := by
  classical
  let R := MultiRadialSelection.rows (evalFamily F x) y
  have hR : R.rank ≤ d := by simpa only [Fintype.card_fin] using R.rank_le_card_height
  by_cases hfull : R.rank=d
  · obtain ⟨r,e,hp,_⟩ := MultiRadialSelection.full_branch (evalFamily F x) y z hfull hz
    obtain ⟨u,hu,hrec⟩ := full_recovers F x y z r e hz hp
    let p : Pattern J C d := .inl (r,e)
    obtain ⟨v,hv⟩ := rearranged_recovers F p x u y z hu hrec
    exact ⟨p,v,hv⟩
  · have hdef : R.rank<d := by omega
    obtain ⟨e,k,lambda,rY,eY,rZ,eZ,_,hy,hY,_,hZ⟩ :=
      MultiRadialSelection.deficient_branch (evalFamily F x) hmin y z hdef hz
    obtain ⟨u,hu,hrec⟩ := deficient_recovers F e k x lambda y z
      rY eY rZ eZ hy hY hz hZ
    let p : Pattern J C d := .inr ⟨⟨R.rank,hdef⟩,e,k,rY,eY,rZ,eZ⟩
    obtain ⟨v,hv⟩ := rearranged_recovers F p x u y z hu hrec
    exact ⟨p,v,hv⟩

open scoped Classical in
theorem outside_card {A : Type} [Fintype A] {k : ℕ} (e : Fin k ↪ A) :
    Fintype.card (KernelPivotChart.Outside e)=Fintype.card A-k := by
  rw [Fintype.card_subtype_compl (fun a : A => a ∈ Set.range e)]
  have H := Fintype.card_congr (Equiv.ofInjective e e.injective)
  rw [Fintype.card_fin] at H
  rw [← H]

open scoped Classical in
/-- The private coordinate count is exactly m+n-d for either
branch. The d eliminated coordinates never reappear as free
entries of a matrix inverse. -/
theorem free_card [Fintype J] [Fintype C]
    (p : Pattern J C d) (hJ : d ≤ Fintype.card J) (hC : d ≤ Fintype.card C) :
    Fintype.card (Free p)=Fintype.card J+Fintype.card C-d := by
  rcases p with ⟨r,e⟩|⟨j,e,k,rY,eY,rZ,eZ⟩
  · change Fintype.card (J ⊕ KernelPivotChart.Outside e)=_
    have h := outside_card e
    rw [Fintype.card_sum]
    simp only [← Nat.card_eq_fintype_card] at h ⊢ hJ hC
    omega
  · change Fintype.card (Fin j.val ⊕
      (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ))=_
    have hY := outside_card eY
    have hZ := outside_card eZ
    have hj := j.isLt
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    simp only [← Nat.card_eq_fintype_card] at hY hZ ⊢ hJ hC
    omega


end ResearchVerification.Friedland.MultiRadialFiniteCover

end

-- ResearchVerification.Friedland.MultiRadialIncidence
section



/-! Simultaneous radial incidence on the intrinsic minrank stratum.
Each factor pair has its own finite pivot choice and free variables,
but the polynomial-family variables P are shared across ALL pairs.
The cover therefore has N+E*(m+n-d) parameters, not E*N.
A single nonzero polynomial excludes the entire covered locus
whenever N<d*E. This is the multi-equation incidence component
of the square H2 proof, not the whole grouped detector theorem. -/

namespace ResearchVerification.Friedland.MultiRadialIncidence

open MvPolynomial RationalIncidence MultiRadialPairCharts
open scoped BigOperators

variable {P J C R : Type} {d : ℕ}

abbrev Patterns (R J C : Type) (d : ℕ) :=
  R → MultiRadialFiniteCover.Pattern J C d

abbrev Params (P : Type) (p : Patterns R J C d) :=
  P ⊕ (Σ r : R,MultiRadialFiniteCover.Free (p r))

def lift (p : Patterns R J C d) (r : R) :
    P ⊕ MultiRadialFiniteCover.Free (p r) → Params P p :=
  Sum.elim Sum.inl (fun a => .inr ⟨r,a⟩)

noncomputable def denAt [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (r : R) :
    MvPolynomial (Params P p) ℂ :=
  rename (lift p r) (MultiRadialFiniteCover.chart F (p r)).den

noncomputable def numAt [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (r : R) (w : J ⊕ C) :
    MvPolynomial (Params P p) ℂ :=
  rename (lift p r) ((MultiRadialFiniteCover.chart F (p r)).num w)

noncomputable def den [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) :
    MvPolynomial (Params P p) ℂ :=
  ∏ r,denAt F p r

noncomputable def otherDen [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (r : R) :
    MvPolynomial (Params P p) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase r,denAt F p s

noncomputable def output [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (q : R × (J ⊕ C)) :
    Localization.Away (den F p) :=
  algebraMap (MvPolynomial (Params P p) ℂ) (Localization.Away (den F p))
    (numAt F p q.1 q.2*otherDen F p q.1)*
      IsLocalization.Away.invSelf (den F p)

def pack (p : Patterns R J C d) (x : P → ℂ)
    (v : ∀ r,MultiRadialFiniteCover.Free (p r) → ℂ) :
    Params P p → ℂ :=
  Sum.elim x (fun q => v q.1 q.2)

theorem recover [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (x : P → ℂ)
    (v : ∀ r,MultiRadialFiniteCover.Free (p r) → ℂ)
    (Y : R → J → ℂ) (Z : R → C → ℂ)
    (hr : ∀ r,Recovers (MultiRadialFiniteCover.chart F (p r))
      (Sum.elim x (v r)) (Y r) (Z r)) :
    ∃ h : eval (pack p x v) (den F p) ≠ 0,
      ∀ q : R × (J ⊕ C),
        specialize (den F p) (pack p x v) h (output F p q)=
          Sum.elim (Y q.1) (Z q.1) q.2 := by
  classical
  let u := pack p x v
  let D := den F p
  have hlift (r : R) : u ∘ lift p r=Sum.elim x (v r) := by
    funext a
    cases a <;> rfl
  have hden (r : R) : eval u (denAt F p r) ≠ 0 := by
    simpa only [denAt,eval_rename,hlift] using (hr r).1
  have hnum (r : R) (a : J ⊕ C) :
      eval u (numAt F p r a)=
        eval u (denAt F p r)*Sum.elim (Y r) (Z r) a := by
    simpa only [numAt,denAt,eval_rename,hlift] using (hr r).2 a
  have hD : eval u D ≠ 0 := by
    change eval u (den F p) ≠ 0
    rw [den,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hden r)
  refine ⟨hD,?_⟩
  rintro ⟨r,a⟩
  have hp : otherDen F p r*denAt F p r=D := by
    change otherDen F p r*denAt F p r=den F p
    unfold otherDen den
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
  have he := congrArg (eval u) hp
  rw [map_mul] at he
  have hi := congrArg (specialize D u hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_one] at hi
  change specialize D u hD
    (algebraMap (MvPolynomial (Params P p) ℂ) (Localization.Away D)
      (numAt F p r a*otherDen F p r)*IsLocalization.Away.invSelf D)=_
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_mul,hnum]
  calc
    _ = Sum.elim (Y r) (Z r) a*
        ((eval u (otherDen F p r)*eval u (denAt F p r))*
          specialize D u hD (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [he,hi,mul_one]

open scoped Classical in
theorem card_params [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (p : Patterns R J C d) (hJ : d ≤ Fintype.card J)
    (hC : d ≤ Fintype.card C) :
    Fintype.card (Params P p)=Fintype.card P+
      Fintype.card R*(Fintype.card J+Fintype.card C-d) := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp [MultiRadialFiniteCover.free_card,hJ,hC]

/-- Exact multiradial incidence exclusion with the original
parameters chosen AFTER the common open factor tuple. The minrank
condition is intrinsic to the evaluated family, not a condition on
the excluded tuple of pairs. -/
theorem multi_radial_relation [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (F : Family P J C d) (hJ : d ≤ Fintype.card J)
    (hC : d ≤ Fintype.card C)
    (hd : Fintype.card P<Fintype.card R*d) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ (x : P → ℂ) (v : R × (J ⊕ C) → ℂ),
        MultiRadialSelection.Minrank (evalFamily F x) →
        (∀ r,(MultiRadialSelection.rows (evalFamily F x)
          (fun a => v (r,.inl a))).mulVec (fun b => v (r,.inr b))=0) →
        eval v Q=0 := by
  classical
  let K := {p : Patterns R J C d // den F p ≠ 0}
  let : Fintype K := Fintype.ofFinite _
  let I (p : K) := Params P p.val
  let : ∀ p : K,Fintype (I p) := fun p =>
    inferInstanceAs (Fintype (Params P p.val))
  have hcard (p : K) : Fintype.card (I p)<Fintype.card (R × (J ⊕ C)) := by
    change Fintype.card (Params P p.val)<Fintype.card (R × (J ⊕ C))
    rw [card_params p.val hJ hC,Fintype.card_prod,Fintype.card_sum]
    have h : Fintype.card R*(Fintype.card J+Fintype.card C)=
        Fintype.card R*(Fintype.card J+Fintype.card C-d)+Fintype.card R*d := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨Q,hQ,hzero⟩ := finite_chart_relation I
    (fun p => den F p.val) (fun p => p.property)
    (fun p => output F p.val) hcard
  refine ⟨Q,hQ,?_⟩
  intro x v hmin hz
  choose p w hw using fun r : R => MultiRadialFiniteCover.covers
    F x hmin (fun a => v (r,.inl a)) (fun b => v (r,.inr b)) (hz r)
  obtain ⟨hD,H⟩ := recover F p x w
    (fun r a => v (r,.inl a)) (fun r b => v (r,.inr b)) hw
  have hpoly : den F p ≠ 0 := by
    intro h
    apply hD
    rw [h,map_zero]
  let k : K := ⟨p,hpoly⟩
  have hfun : (fun q => specialize (den F p) (pack p x w) hD
      (output F p q))=v := by
    funext q
    rcases q with ⟨r,a|b⟩
    · exact H (r,.inl a)
    · exact H (r,.inr b)
  have Hzero := hzero k (pack p x w) hD
  change eval (fun q => specialize (den F p) (pack p x w) hD (output F p q)) Q=0 at Hzero
  rwa [hfun] at Hzero


end ResearchVerification.Friedland.MultiRadialIncidence

end

-- ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial
section


/-! Generic projective charts for an actual linear family of tensors.
A family with N coefficients has N-1 projective parameters, even
when its tensors are constrained by own marks. The intrinsic minrank
premise is imposed only on the nonzero residual tensors, not on
every member of the linear space. This permits a common-open
injection result on a fixed selected subspace of dimension <=dE. -/

namespace ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial

open MvPolynomial MultiRadialPairCharts
open scoped BigOperators

variable {K J C R : Type} {d : ℕ}

abbrev Coeff (K J C : Type) (d : ℕ) := K → Fin d → J → C → ℂ
abbrev Param (q : K) := {k : K // k ≠ q}

noncomputable def coord (q k : K) : MvPolynomial (Param q) ℂ := by
  classical
  exact if h : k ≠ q then X ⟨k,h⟩ else 1

noncomputable def value [Fintype K] (B : Coeff K J C d)
    (f : K → ℂ) (l : Fin d) (i : J) (j : C) : ℂ :=
  ∑ k,f k*B k l i j

noncomputable def chart [Fintype K] (B : Coeff K J C d) (q : K) :
    Family (Param q) J C d :=
  fun l i j => ∑ k,coord q k*MvPolynomial.C (B k l i j)

theorem coord_eval (f : K → ℂ) (q : K) (hq : f q ≠ 0) (k : K) :
    eval (fun a : Param q => f a.val/f q) (coord q k)=f k/f q := by
  classical
  by_cases h : k=q
  · subst k
    simp [coord,hq]
  · simp [coord,h]

theorem chart_eval [Fintype K] (B : Coeff K J C d)
    (f : K → ℂ) (q : K) (hq : f q ≠ 0) :
    evalFamily (chart B q) (fun a : Param q => f a.val/f q)=
      fun l i j => (f q)⁻¹*value B f l i j := by
  funext l i j
  simp only [evalFamily,chart,map_sum,map_mul,eval_C,coord_eval f q hq,
    value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scale_minrank [Fintype J]
    (F : Fin d → J → C → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hf : MultiRadialSelection.Minrank F) :
    MultiRadialSelection.Minrank (fun l i j => c*F l i j) := by
  intro a ha
  have he : MultiRadialSelection.combination (fun l i j => c*F l i j) a =
      c • MultiRadialSelection.combination F a := by
    ext j i
    change (∑ l,a l*(c*F l i j))=c*(∑ l,a l*F l i j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc)]
  exact hf a ha

theorem scale_radial [Fintype J] [Fintype C]
    (F : Fin d → J → C → ℂ) (c : ℂ) (y : J → ℂ) (z : C → ℂ)
    (h : (MultiRadialSelection.rows F y).mulVec z=0) :
    (MultiRadialSelection.rows (fun l i j => c*F l i j) y).mulVec z=0 := by
  have he : MultiRadialSelection.rows (fun l i j => c*F l i j) y =
      c • MultiRadialSelection.rows F y := by
    ext l j
    change (∑ i,c*F l i j*y i)=c*(∑ i,F l i j*y i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,Matrix.smul_mulVec,h,smul_zero]

open scoped Classical in
theorem param_card [Fintype K] (q : K) :
    Fintype.card (Param q)=Fintype.card K-1 := by
  change Fintype.card {k : K // k ≠ q}=_
  rw [Fintype.card_subtype_compl (fun k : K => k=q),Fintype.card_subtype_eq]

/-- The projective bad coefficient locus is excluded by one common
nonzero polynomial on the E actual radial factor pairs. N=dE is
allowed because the common scale has been removed. -/
theorem projective_open [Fintype K] [Fintype J] [Fintype C] [Fintype R]
    (B : Coeff K J C d)
    (hJ : d ≤ Fintype.card J) (hC : d ≤ Fintype.card C)
    (hN : Fintype.card K ≤ Fintype.card R*d) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ (v : R × (J ⊕ C) → ℂ),eval v Q ≠ 0 →
        ∀ f : K → ℂ,MultiRadialSelection.Minrank (value B f) →
          (∀ r,(MultiRadialSelection.rows (value B f)
            (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0) →
          f=0 := by
  classical
  have hb (q : K) : Fintype.card (Param q)<Fintype.card R*d := by
    rw [param_card]
    have hpos : 0<Fintype.card K := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  choose P hP hbad using fun q : K =>
    MultiRadialIncidence.multi_radial_relation (R:=R) (chart B q) hJ hC (hb q)
  refine ⟨∏ q,P q,Finset.prod_ne_zero_iff.mpr (fun q _ => hP q),?_⟩
  intro v hv f hmin hrad
  rw [map_prod] at hv
  by_contra hf
  have hex : ∃ q,f q ≠ 0 := by
    by_contra! H
    exact hf (funext H)
  obtain ⟨q,hq⟩ := hex
  let u : Param q → ℂ := fun a => f a.val/f q
  have he := chart_eval B f q hq
  have hm : MultiRadialSelection.Minrank (evalFamily (chart B q) u) := by
    change MultiRadialSelection.Minrank (evalFamily (chart B q)
      (fun a : Param q => f a.val/f q))
    rw [he]
    exact scale_minrank _ _ (inv_ne_zero hq) hmin
  have hr (r : R) : (MultiRadialSelection.rows (evalFamily (chart B q) u)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
    change (MultiRadialSelection.rows
      (evalFamily (chart B q) (fun a : Param q => f a.val/f q))
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0
    rw [he]
    exact scale_radial _ _ _ _ (hrad r)
  exact (Finset.prod_ne_zero_iff.mp hv q (Finset.mem_univ q))
    (hbad q u v hm hr)


end ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial

end

-- ResearchVerification.Friedland.SquareH2.PairLocalMinrank
section





/-! A sufficient pair-local corank gate using actual shared radial
pairs. When the external budget alone excludes scalar matrices
of rank <=1, the exceptional common-factor rank strata are not
needed: zero first contraction is excluded by the exact finite
support of first-rank-one tensors. A nonzero residual pair then
has intrinsic contraction minrank >=2.

This is an alternative sufficient gate, not an assertion that the
weaker carrier-count-only local pair theorem is proved. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalMinrank

open PairOwnConormal PairRankOneExclusion MvPolynomial
open scoped BigOperators

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

abbrev Points (I U R : Type) := R × (Axis I U ⊕ Axis I U)

def Radial (v : Points I U R → ℂ) (F : Tensor I U) : Prop :=
  ∀ r l,(∑ i,∑ j,F (l,i,j)*v (r,.inl i)*v (r,.inr j))=0

def contraction (F : Tensor I U) (a : Fin 2 → ℂ) :
    Matrix (Axis I U) (Axis I U) ℂ :=
  fun i j => ∑ l,a l*F (l,i,j)

omit [Fintype I] [Fintype U] [Fintype R] in
/-- A zero contraction at a nonzero direction makes the two
actual slices proportional, including either zero slice. -/
theorem zero_contraction (F : Tensor I U) (a : Fin 2 → ℂ)
    (ha : a ≠ 0) (hz : contraction F a=0) :
    ∃ b c : ℂ,∃ Q : Axis I U × Axis I U → ℂ,
      (b ≠ 0 ∨ c ≠ 0) ∧
      (∀ i j,F (0,i,j)=b*Q (i,j)) ∧
      (∀ i j,F (1,i,j)=c*Q (i,j)) := by
  have h (i j : Axis I U) :
      a 0*F (0,i,j)+a 1*F (1,i,j)=0 := by
    have H := congrArg (fun M : Matrix (Axis I U) (Axis I U) ℂ => M i j) hz
    simpa only [contraction,Fin.sum_univ_two,Matrix.zero_apply] using H
  by_cases h1 : a 1=0
  · have h0 : a 0 ≠ 0 := by
      intro H
      apply ha
      funext l
      fin_cases l
      · exact H
      · exact h1
    refine ⟨0,1,fun p => F (1,p.1,p.2),Or.inr one_ne_zero,?_,?_⟩
    · intro i j
      have H := h i j
      rw [h1,zero_mul,add_zero] at H
      rw [zero_mul]
      exact (mul_eq_zero.mp H).resolve_left h0
    · intro i j
      rw [one_mul]
  · refine ⟨1,-a 0/a 1,fun p => F (0,p.1,p.2),Or.inl one_ne_zero,?_,?_⟩
    · intro i j
      rw [one_mul]
    · intro i j
      calc
        F (1,i,j) = (-a 0*F (0,i,j))/a 1 := by
          apply (eq_div_iff h1).mpr
          linear_combination h i j
        _ = (-a 0/a 1)*F (0,i,j) := by ring

omit [Fintype R] in
theorem contraction_radial (F : Tensor I U) (v : Points I U R → ℂ)
    (h : Radial v F) (a : Fin 2 → ℂ) (r : R) :
    (∑ i,∑ j,contraction F a i j*v (r,.inl i)*v (r,.inr j))=0 := by
  simp only [contraction,Fin.sum_univ_two,add_mul,Finset.sum_add_distrib]
  have H (l : Fin 2) :
      (∑ i : Axis I U,∑ j : Axis I U,
        a l*F (l,i,j)*v (r,.inl i)*v (r,.inr j))=0 := by
    calc
      _ = a l*(∑ i,∑ j,F (l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [h r l,mul_zero]
  rw [H 0,H 1,add_zero]

/-- The open sparse detector kills every proportional pair with
the literal own-mark equations, after selecting its actual support. -/
theorem rank_one_open (t : I → ℂ)
    (hcard : ∀ g : Option I,Nat.card (Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F →
          ∀ a : Fin 2 → ℂ,a ≠ 0 → contraction F a=0 → F=0 := by
  classical
  obtain ⟨P,hP,hdet⟩ := SparseRadialExclusion.simultaneous_sparse_open
    (J:=Axis I U) (C:=Axis I U) (R:=R)
  refine ⟨P,hP,?_⟩
  intro v hv F hF hr a ha hz
  obtain ⟨b,c,Q,hbc,h0,h1⟩ := zero_contraction F a ha hz
  obtain ⟨g,hg⟩ := rank_one_support t F hF b c Q hbc h0 h1
  let S : Finset (Axis I U × Axis I U) := Finset.univ.filter (good t g)
  let he : {p : Axis I U × Axis I U // p ∈ S} ≃ Support (U:=U) t g := {
    toFun := fun p => ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
    invFun := fun p => ⟨p.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hS : S.card ≤ Fintype.card R := by
    calc
      S.card = Nat.card {p : Axis I U × Axis I U // p ∈ S} := by
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      _ = Nat.card (Support (U:=U) t g) := Nat.card_congr he
      _ ≤ _ := hcard g
  have hQ (r : R) : (∑ p : Axis I U × Axis I U,
      Q p*v (r,.inl p.1)*v (r,.inr p.2))=0 := by
    rcases hbc with hb|hc
    · have H := hr r 0
      simp_rw [h0] at H
      have HH : b*(∑ p : Axis I U × Axis I U,
          Q p*v (r,.inl p.1)*v (r,.inr p.2))=0 := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      exact (mul_eq_zero.mp HH).resolve_left hb
    · have H := hr r 1
      simp_rw [h1] at H
      have HH : c*(∑ p : Axis I U × Axis I U,
          Q p*v (r,.inl p.1)*v (r,.inr p.2))=0 := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      exact (mul_eq_zero.mp HH).resolve_left hc
  have hzero : Q=0 := hdet v hv S Q hS
    (fun p hp => hg p (fun h => hp (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩))) hQ
  funext p
  obtain ⟨l,i,j⟩ := p
  fin_cases l
  · change F (0,i,j)=0
    simp [h0,hzero]
  · change F (1,i,j)=0
    simp [h1,hzero]

/-- Common-open intrinsic minrank >=2 for every nonzero actual
pair conormal satisfying the external radial equations. -/
theorem minrank_open (t : I → ℂ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hcard : ∀ g : Option I,Nat.card (Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ P : MvPolynomial (Points I U R) ℂ,P ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          MultiRadialSelection.Minrank (fun l i j => F (l,i,j)) := by
  obtain ⟨A,hA,hgood⟩ := AmbientMinrank.radial_minrank_open
    (J:=Axis I U) (C:=Axis I U) (R:=R) 1 (by omega)
    (by omega) (by omega) (by simpa only [one_mul] using hamb)
  obtain ⟨B,hB,hsparse⟩ := rank_one_open (R:=R) t hcard
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hr hn a ha
  rw [map_mul] at hv
  have he : MultiRadialSelection.combination (fun l i j => F (l,i,j)) a =
      (contraction F a).transpose := rfl
  rw [he,Matrix.rank_transpose]
  by_contra! h
  have hz : contraction F a=0 :=
    hgood v (left_ne_zero_of_mul hv) (contraction F a) (by omega)
      (contraction_radial F v hr a)
  exact hn (hsparse v (right_ne_zero_of_mul hv) F hF hr a ha hz)


end ResearchVerification.Friedland.SquareH2.PairLocalMinrank

end

-- ResearchVerification.Friedland.SchurRank
section


/-! Exact rank identities for actual rectangular block matrices.
These are the linear-algebraic part of the structured rank-stratum
and two-plane pencil arguments; no genericity hypothesis is used. -/

namespace ResearchVerification.Friedland.SchurRank

open Matrix
open scoped BigOperators Matrix

variable {K I J U V : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]

omit [Fintype I] [Fintype U] in
/-- The two restrictions of a block matrix applied to an actual vector. -/
theorem block_inl (A : Matrix I J K) (B : Matrix I V K)
    (C : Matrix U J K) (D : Matrix U V K) (x : J ⊕ V → K) (i : I) :
    (fromBlocks A B C D).mulVec x (.inl i) =
      A.mulVec (fun j => x (.inl j)) i + B.mulVec (fun j => x (.inr j)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

omit [Fintype I] [Fintype U] in
theorem block_inr (A : Matrix I J K) (B : Matrix I V K)
    (C : Matrix U J K) (D : Matrix U V K) (x : J ⊕ V → K) (i : U) :
    (fromBlocks A B C D).mulVec x (.inr i) =
      C.mulVec (fun j => x (.inl j)) i + D.mulVec (fun j => x (.inr j)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

omit [Fintype I] [Fintype U] in
/-- Block diagonal rank is additive, including rectangular and empty
blocks. Prove a linear equivalence of the actual range spaces. -/
theorem diagonal_rank (A : Matrix I J K) (D : Matrix U V K) :
    (fromBlocks A (0 : Matrix I V K) (0 : Matrix U J K) D).rank =
      A.rank+D.rank := by
  let M := fromBlocks A (0 : Matrix I V K) (0 : Matrix U J K) D
  let E := LinearEquiv.sumArrowLequivProdArrow I U K K
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range D.mulVecLin
  let S := LinearMap.range M.mulVecLin
  have hleft (x : S) : (E x.val).1 ∈ P := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun j => v (.inl j),?_⟩
    funext i
    have H := congrFun hv (.inl i)
    change M.mulVec v (.inl i)=x.val (.inl i) at H
    change A.mulVec (fun j => v (.inl j)) i=x.val (.inl i)
    simpa only [M,block_inl,zero_mulVec,Pi.zero_apply,add_zero] using H
  have hright (x : S) : (E x.val).2 ∈ Q := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun j => v (.inr j),?_⟩
    funext i
    have H := congrFun hv (.inr i)
    change M.mulVec v (.inr i)=x.val (.inr i) at H
    change D.mulVec (fun j => v (.inr j)) i=x.val (.inr i)
    simpa only [M,block_inr,zero_mulVec,Pi.zero_apply,zero_add] using H
  let f : S →ₗ[K] P × Q := {
    toFun := fun x => (⟨(E x.val).1,hleft x⟩,⟨(E x.val).2,hright x⟩)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply E.injective
    apply Prod.ext
    · exact congrArg (fun z : P × Q => z.1.val) h
    · exact congrArg (fun z : P × Q => z.2.val) h
  have hsurj : Function.Surjective f := by
    rintro ⟨a,d⟩
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨y,hy⟩ := d.property
    let v : J ⊕ V → K := Sum.elim x y
    refine ⟨⟨M.mulVecLin v,⟨v,rfl⟩⟩,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change M.mulVec v (.inl i)=a.val i
      simpa only [M,block_inl,v,Sum.elim_inl,zero_mulVec,Pi.zero_apply,add_zero,Matrix.mulVecLin_apply] using congrFun hx i
    · apply Subtype.ext
      funext i
      change M.mulVec v (.inr i)=d.val i
      simpa only [M,block_inr,v,Sum.elim_inr,zero_mulVec,Pi.zero_apply,zero_add,Matrix.mulVecLin_apply] using congrFun hy i
  change Module.finrank K S=Module.finrank K P+Module.finrank K Q
  exact (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq.trans Module.finrank_prod

omit [Fintype I] [Fintype U] in
/-- A triangular block matrix has rank at least the sum of the
two diagonal ranks. Off-diagonal entries need not be independent. -/
theorem upper_rank_ge (A : Matrix I J K) (B : Matrix I V K) (D : Matrix U V K) :
    A.rank+D.rank ≤ (fromBlocks A B (0 : Matrix U J K) D).rank := by
  let M := fromBlocks A B (0 : Matrix U J K) D
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range D.mulVecLin
  let S := LinearMap.range M.mulVecLin
  have hright (x : S) : (fun i : U => x.val (.inr i)) ∈ Q := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun j => v (.inr j),?_⟩
    funext i
    have H := congrFun hv (.inr i)
    change M.mulVec v (.inr i)=x.val (.inr i) at H
    change D.mulVec (fun j => v (.inr j)) i=x.val (.inr i)
    simpa only [M,block_inr,zero_mulVec,Pi.zero_apply,zero_add] using H
  let f : S →ₗ[K] Q := {
    toFun := fun x => ⟨fun i => x.val (.inr i),hright x⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hf : Function.Surjective f := by
    intro d
    obtain ⟨y,hy⟩ := d.property
    let v : J ⊕ V → K := Sum.elim 0 y
    refine ⟨⟨M.mulVecLin v,⟨v,rfl⟩⟩,?_⟩
    apply Subtype.ext
    funext i
    change M.mulVec v (.inr i)=d.val i
    simpa only [M,block_inr,v,Sum.elim_inr,zero_mulVec,Pi.zero_apply,zero_add,Matrix.mulVecLin_apply] using congrFun hy i
  have hin (a : P) : Sum.elim a.val (0 : U → K) ∈ S := by
    obtain ⟨x,hx⟩ := a.property
    refine ⟨Sum.elim x 0,?_⟩
    funext i
    rcases i with i|i
    · change M.mulVec (Sum.elim x 0) (.inl i)=a.val i
      change (fromBlocks A B (0 : Matrix U J K) D).mulVec (Sum.elim x 0) (.inl i)=a.val i
      rw [block_inl]
      change A.mulVec x i+B.mulVec (0 : V → K) i=a.val i
      rw [mulVec_zero,Pi.zero_apply,add_zero]
      simpa only [Matrix.mulVecLin_apply] using congrFun hx i
    · change M.mulVec (Sum.elim x 0) (.inr i)=0
      change (fromBlocks A B (0 : Matrix U J K) D).mulVec (Sum.elim x 0) (.inr i)=0
      rw [block_inr]
      change (0 : Matrix U J K).mulVec x i+D.mulVec (0 : V → K) i=0
      simp
  let g : P →ₗ[K] S := {
    toFun := fun a => ⟨Sum.elim a.val 0,hin a⟩
    map_add' := by intro a b; apply Subtype.ext; funext i; cases i <;> simp
    map_smul' := by intro c a; apply Subtype.ext; funext i; cases i <;> simp }
  have hg (a : P) : g a ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    rfl
  let g' : P →ₗ[K] LinearMap.ker f := g.codRestrict _ hg
  have hinj : Function.Injective g' := by
    intro a b h
    apply Subtype.ext
    funext i
    exact congrArg (fun x : LinearMap.ker f => x.val.val (.inl i)) h
  have H := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at H
  have H' := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank K P+Module.finrank K Q ≤ Module.finrank K S
  omega

/-- Exact Schur rank identity for any invertible square pivot,
not only a generically invertible one. -/
theorem schur_rank [DecidableEq I] [DecidableEq U] [DecidableEq V]
    (A : Matrix I I K) (B : Matrix I V K) (C : Matrix U I K)
    (D : Matrix U V K) [Invertible A] :
    (fromBlocks A B C D).rank =
      Fintype.card I+(D-C*⅟A*B).rank := by
  let L : Matrix (I ⊕ U) (I ⊕ U) K := fromBlocks 1 0 (C*⅟A) 1
  let R : Matrix (I ⊕ V) (I ⊕ V) K := fromBlocks 1 (⅟A*B) 0 1
  let N := fromBlocks A (0 : Matrix I V K) (0 : Matrix U I K) (D-C*⅟A*B)
  have hL : L.det ≠ 0 := by
    dsimp [L]
    rw [det_fromBlocks_zero₁₂,det_one,det_one,one_mul]
    exact one_ne_zero
  have hR : R.det ≠ 0 := by
    dsimp [R]
    rw [det_fromBlocks_zero₂₁,det_one,det_one,one_mul]
    exact one_ne_zero
  have H : fromBlocks A B C D=L*N*R :=
    fromBlocks_eq_of_invertible₁₁ A B C D
  rw [H,rank_mul_eq_left_of_det_ne_zero R _ hR,
    rank_mul_eq_right_of_det_ne_zero L _ hL]
  change (fromBlocks A (0 : Matrix I V K) (0 : Matrix U I K) (D-C*⅟A*B)).rank=_
  rw [diagonal_rank,rank_of_isUnit A (isUnit_of_invertible A)]


end ResearchVerification.Friedland.SchurRank

end

-- ResearchVerification.Friedland.PencilBlockRank
section


/-! Actual block-pencil rank bound from the two-plane incidence proof.
The scalar coefficient matrix is arbitrary. Similarity on its first
index does not change the rank, and an eigenvector splits off one
genuine diagonal block B - mu A. -/

namespace ResearchVerification.Friedland.PencilBlockRank

open Matrix
open scoped BigOperators Matrix Kronecker

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]

noncomputable def pencil (T : Matrix I I ℂ) (A B : Matrix J C ℂ) :
    Matrix (I × J) (I × C) ℂ := (1 : Matrix I I ℂ) ⊗ₖ B-T ⊗ₖ A

theorem conjugate_eq (T S V : Matrix I I ℂ) (A B : Matrix J C ℂ)
    (hVS : V*S=1) :
    (V ⊗ₖ (1 : Matrix J J ℂ))*pencil T A B*(S ⊗ₖ (1 : Matrix C C ℂ)) =
      pencil (V*T*S) A B := by
  simp only [pencil,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,hVS]

theorem conjugate_rank (T S V : Matrix I I ℂ) (A B : Matrix J C ℂ)
    (hVS : V*S=1) (hSV : S*V=1) :
    (pencil (V*T*S) A B).rank=(pencil T A B).rank := by
  have le_rank (M U W : Matrix I I ℂ) (h : W*U=1) :
      (pencil (W*M*U) A B).rank ≤ (pencil M A B).rank := by
    rw [← conjugate_eq M U W A B h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  apply le_antisymm (le_rank T S V hVS)
  have H : S*(V*T*S)*V=T := by
    calc
      _ = ((S*V)*T)*(S*V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSV,Matrix.one_mul,Matrix.mul_one]
  have hh := le_rank (V*T*S) V S hSV
  rwa [H] at hh

omit [Fintype I] [Fintype J] [Fintype C] [DecidableEq J] [DecidableEq C] in
theorem reindex_eq {I' : Type} [DecidableEq I'] (e : I' ≃ I)
    (T : Matrix I I ℂ) (A B : Matrix J C ℂ) :
    pencil (T.submatrix e e) A B =
      (pencil T A B).submatrix (e.prodCongr (Equiv.refl J)) (e.prodCongr (Equiv.refl C)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pencil,Matrix.one_apply,Matrix.submatrix_apply,e.injective.eq_iff]

def splitEquiv (I J : Type) : J ⊕ (I × J) ≃ (Unit ⊕ I) × J where
  toFun
    | .inl j => (.inl (),j)
    | .inr (i,j) => (.inr i,j)
  invFun
    | (.inl _,j) => .inl j
    | (.inr i,j) => .inr (i,j)
  left_inv := by rintro (j|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨⟨⟩|i,j⟩ <;> rfl

omit [Fintype J] [DecidableEq J] [DecidableEq C] in
/-- Exact rank increment at an invariant one-dimensional first block. -/
theorem upper_step (T : Matrix (Unit ⊕ I) (Unit ⊕ I) ℂ)
    (A B : Matrix J C ℂ) (mu : ℂ)
    (hmu : T (.inl ()) (.inl ())=mu)
    (hzero : ∀ i : I,T (.inr i) (.inl ())=0) :
    (B-mu • A).rank+(pencil (T.submatrix Sum.inr Sum.inr) A B).rank ≤
      (pencil T A B).rank := by
  let D := T.submatrix Sum.inr Sum.inr
  let U : Matrix J (I × C) ℂ := fun j k => -T (.inl ()) (.inr k.1)*A j k.2
  have H : (pencil T A B).submatrix (splitEquiv I J) (splitEquiv I C) =
      fromBlocks (B-mu • A) U (0 : Matrix (I × J) C ℂ) (pencil D A B) := by
    ext i j
    rcases i with i|⟨k,i⟩ <;> rcases j with j|⟨l,j⟩
    · simp [pencil,splitEquiv,hmu]
    · change (pencil T A B) (.inl (),i) (.inr l,j)=U i (l,j)
      simp [pencil,U]
    · simp [pencil,splitEquiv,hzero]
    · simp [pencil,splitEquiv,Matrix.one_apply,D]
  have hr := SchurRank.upper_rank_ge (B-mu • A) U (pencil D A B)
  rw [← H,Matrix.rank_submatrix] at hr
  exact hr

/-- For an arbitrary scalar q by q matrix T, the block pencil has
rank at least q*p if every nonzero pencil contraction B-mu A has
rank at least p. The proof is induction using an actual eigenvector,
not the assertion that off-diagonal blocks are independent. -/
theorem lower_bound (q p : ℕ) (A B : Matrix J C ℂ)
    (hp : ∀ mu : ℂ,p ≤ (B-mu • A).rank)
    (T : Matrix (Fin q) (Fin q) ℂ) :
    q*p ≤ (pencil T A B).rank := by
  classical
  induction q with
  | zero => simp
  | succ q ih =>
    let F : Module.End ℂ (Fin (q+1) → ℂ) := T.mulVecLin
    obtain ⟨mu,hmu⟩ := Module.End.exists_eigenvalue F
    obtain ⟨v,hv⟩ := hmu.exists_hasEigenvector
    have hEq := hv.apply_eq_smul
    have hv0 : ∃ i,v i ≠ 0 := by
      by_contra! h
      exact hv.2 (funext h)
    obtain ⟨i,hi⟩ := hv0
    let e0 : Unit ⊕ Fin q ≃ Fin (q+1) := Fintype.equivOfCardEq (by
      simp [Nat.add_comm])
    let e := e0.trans (Equiv.swap (e0 (.inl ())) i)
    have he : e (.inl ())=i := by simp [e]
    let T₀ := T.submatrix e e
    let w : Unit ⊕ Fin q → ℂ := fun j => v (e j)
    have hw : w (.inl ()) ≠ 0 := by simpa [w,he] using hi
    have hact (j : Unit ⊕ Fin q) : T₀.mulVec w j=mu*w j := by
      change (∑ k : Unit ⊕ Fin q,T (e j) (e k)*v (e k))=mu*v (e j)
      rw [e.sum_comp (fun k => T (e j) k*v k)]
      exact congrFun hEq (e j)
    let A₀ : Matrix Unit Unit ℂ := fun _ _ => w (.inl ())
    let C₀ : Matrix (Fin q) Unit ℂ := fun j _ => w (.inr j)
    let S : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℂ :=
      fromBlocks A₀ 0 C₀ 1
    have hS : IsUnit S.det := by
      apply isUnit_iff_ne_zero.mpr
      change (fromBlocks A₀ (0 : Matrix Unit (Fin q) ℂ) C₀ (1 : Matrix (Fin q) (Fin q) ℂ)).det ≠ 0
      rw [det_fromBlocks_zero₁₂,det_one,mul_one,det_unique]
      exact hw
    let V := S⁻¹
    have hVS : V*S=1 := Matrix.nonsing_inv_mul S hS
    have hSV : S*V=1 := Matrix.mul_nonsing_inv S hS
    let T' := V*T₀*S
    have hcolS (j : Unit ⊕ Fin q) : S j (.inl ())=w j := by
      cases j <;> rfl
    have hprod (j : Unit ⊕ Fin q) : (T₀*S) j (.inl ())=mu*S j (.inl ()) := by
      rw [Matrix.mul_apply,hcolS]
      simp_rw [hcolS]
      exact hact j
    have hcol (j : Unit ⊕ Fin q) : T' j (.inl ())=mu*(1 : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℂ) j (.inl ()) := by
      change (V*T₀*S) j (.inl ())=_
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [hprod]
      calc
        _ = mu*(∑ k,V j k*S k (.inl ())) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [← Matrix.mul_apply,hVS]
    have hd : T' (.inl ()) (.inl ())=mu := by simpa using hcol (.inl ())
    have hz (j : Fin q) : T' (.inr j) (.inl ())=0 := by
      simpa [Matrix.one_apply] using hcol (.inr j)
    have H := upper_step T' A B mu hd hz
    have H' := ih (T'.submatrix Sum.inr Sum.inr)
    have hr₀ : (pencil T₀ A B).rank=(pencil T A B).rank := by
      rw [show T₀=T.submatrix e e from rfl,reindex_eq,Matrix.rank_submatrix]
    have hr' : (pencil T' A B).rank=(pencil T A B).rank :=
      (conjugate_rank T₀ S V A B hVS hSV).trans hr₀
    rw [hr'] at H
    have Hmu := hp mu
    rw [Nat.succ_mul]
    omega


end ResearchVerification.Friedland.PencilBlockRank

end

-- ResearchVerification.Friedland.SquareH2.GroupBasisPivot
section



/-! First pivot stage of the existing sharp pair group incidence
proof (pencil-group-pivot-cover, 2026-12-10, step 2).
The q failed labels are selected from h actual basis labels.
Their actual image-dependence coefficients cost q*h variables;
the leading square pencil has rank at least q*p. Solving that
many coordinates leaves h*m-q*p free coordinates. The old
polynomial parameter family is retained unchanged. -/

namespace ResearchVerification.Friedland.SquareH2.GroupBasisPivot

open MvPolynomial Matrix KernelPivotChart
open scoped BigOperators

variable {P I J : Type} {q h : ℕ}

noncomputable def block (A B : Matrix I J ℂ)
    (e : Fin q ↪ Fin h) (a : Fin q × Fin h → ℂ) :
    Matrix (Fin q × I) (Fin h × J) ℂ :=
  fun r c => (if e r.1 = c.1 then B r.2 c.2 else 0)-a (r.1,c.1)*A r.2 c.2

def basisColumns (e : Fin q ↪ Fin h) : Fin q × J → Fin h × J :=
  fun c => (e c.1,c.2)

/-- Restrict to the actual q selected basis blocks. This is the
genuine square block pencil, not a claim of independent entries. -/
theorem leading_eq (A B : Matrix I J ℂ) (e : Fin q ↪ Fin h)
    (a : Fin q × Fin h → ℂ) :
    (block A B e a).submatrix id (basisColumns e)=
      PencilBlockRank.pencil (fun i j : Fin q => a (i,e j)) A B := by
  classical
  ext r c
  obtain ⟨i,k⟩ := r
  obtain ⟨j,l⟩ := c
  by_cases he : i=j
  · subst j
    simp [block,basisColumns,PencilBlockRank.pencil]
    rfl
  · simp [block,basisColumns,PencilBlockRank.pencil,e.injective.eq_iff,he]
    rfl

theorem block_rank [Fintype I] [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin q ↪ Fin h) (a : Fin q × Fin h → ℂ)
    (p : ℕ) (hp : ∀ mu : ℂ,p ≤ (B-mu • A).rank) :
    q*p ≤ (block A B e a).rank := by
  classical
  calc
    q*p ≤ (PencilBlockRank.pencil (fun i j : Fin q => a (i,e j)) A B).rank :=
      PencilBlockRank.lower_bound q p A B hp (fun i j => a (i,e j))
    _ = ((block A B e a).submatrix id (basisColumns e)).rank := by
      rw [leading_eq]
    _ ≤ (block A B e a).rank := Matrix.rank_submatrix_le _ _ _

/-- The actual failed-label relations are exactly the homogeneous
system to which the selected-minor recovery is applied. -/
theorem kernel_of_relations [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin q ↪ Fin h) (a : Fin q × Fin h → ℂ)
    (Y : Fin h → J → ℂ)
    (hr : ∀ l : Fin q,B.mulVec (Y (e l))=
      fun i => ∑ k : Fin h,a (l,k)*A.mulVec (Y k) i) :
    (block A B e a).mulVec (fun c => Y c.1 c.2)=0 := by
  classical
  funext r
  obtain ⟨l,i⟩ := r
  change (∑ c : Fin h × J,
      ((if e l=c.1 then B i c.2 else 0)-a (l,c.1)*A i c.2)*Y c.1 c.2)=0
  rw [Fintype.sum_prod_type]
  simp only [sub_mul,Finset.sum_sub_distrib]
  have hb : (∑ k : Fin h,∑ j : J,
      (if e l=k then B i j else 0)*Y k j)=B.mulVec (Y (e l)) i := by
    rw [Finset.sum_eq_single (e l)]
    · simp [Matrix.mulVec,dotProduct]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have ha : (∑ k : Fin h,∑ j : J,a (l,k)*A i j*Y k j)=
      ∑ k : Fin h,a (l,k)*A.mulVec (Y k) i := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [hb,ha,congrFun (hr l) i,sub_self]

abbrev OldParam (P : Type) (q h : ℕ) := P ⊕ (Fin q × Fin h)

noncomputable def blockPoly (A B : I → J → MvPolynomial P ℂ)
    (e : Fin q ↪ Fin h) (r : Fin q × I) (c : Fin h × J) :
    MvPolynomial (OldParam P q h) ℂ :=
  (if e r.1=c.1 then rename Sum.inl (B r.2 c.2) else 0)-
    X (.inr (r.1,c.1))*rename Sum.inl (A r.2 c.2)

theorem eval_blockPoly (A B : I → J → MvPolynomial P ℂ)
    (e : Fin q ↪ Fin h) (x : P → ℂ) (a : Fin q × Fin h → ℂ) :
    (fun r c => eval (Sum.elim x a) (blockPoly A B e r c))=
      block (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) e a := by
  funext r c
  have H : Sum.elim x a ∘ Sum.inl=x := rfl
  by_cases he : e r.1=c.1 <;>
    simp [blockPoly,block,he,eval_rename,H]

/-- Recover every actual basis y coordinate from the same old
parameters, the q*h failed-label coefficients and the unselected
coordinates. The selected qp coordinates are never counted twice. -/
theorem covers_basis [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ)
    (e : Fin q ↪ Fin h) (x : P → ℂ) (a : Fin q × Fin h → ℂ)
    (Y : Fin h → J → ℂ) (p : ℕ)
    (hp : ∀ mu : ℂ,p ≤ Matrix.rank
      (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hr : ∀ l : Fin q,
      Matrix.mulVec (fun i j => eval x (B i j)) (Y (e l))=
        fun i => ∑ k : Fin h,a (l,k)*
          Matrix.mulVec (fun i j => eval x (A i j)) (Y k) i) :
    ∃ (r : Fin (q*p) ↪ Fin q × I) (c : Fin (q*p) ↪ Fin h × J),
      let w := pack c (Sum.elim x a) (fun v => Y v.1 v.2)
      eval w (den (blockPoly A B e) r c) ≠ 0 ∧
        ∀ v,eval w (numerator (blockPoly A B e) r c v)=
          eval w (den (blockPoly A B e) r c)*Y v.1 v.2 := by
  classical
  let A₀ : Matrix I J ℂ := fun i j => eval x (A i j)
  let B₀ : Matrix I J ℂ := fun i j => eval x (B i j)
  let M := block A₀ B₀ e a
  let y : Fin h × J → ℂ := fun v => Y v.1 v.2
  have he : (fun r c => eval (Sum.elim x a) (blockPoly A B e r c))=M :=
    eval_blockPoly A B e x a
  have hk : M.mulVec y=0 := kernel_of_relations A₀ B₀ e a Y hr
  have hp' (mu : ℂ) : p ≤ (B₀-mu • A₀).rank := hp mu
  have hm : q*p ≤ M.rank := block_rank A₀ B₀ e a p hp'
  obtain ⟨r,c,hd⟩ := RankPivotSelection.exists_minor M (q*p) hm
  have hker : Matrix.mulVec
      (fun r c => eval (Sum.elim x a) (blockPoly A B e r c)) y=0 := by
    rw [he]
    exact hk
  have hdet : Matrix.det (fun i j : Fin (q*p) =>
      eval (Sum.elim x a) (blockPoly A B e (r i) (c j))) ≠ 0 := by
    change (Matrix.submatrix
      (fun i j => eval (Sum.elim x a) (blockPoly A B e i j)) r c).det ≠ 0
    rw [he]
    exact hd
  obtain ⟨hn,hrec⟩ := KernelPivotChart.numerator_recovers
    (blockPoly A B e) r c (Sum.elim x a) y hker hdet
  exact ⟨r,c,hn,hrec⟩

set_option maxHeartbeats 800000 in
open scoped Classical in
theorem param_card [Fintype P] [Fintype J] {p : ℕ}
    (c : Fin (q*p) ↪ Fin h × J) :
    Nat.card (Param (OldParam P q h) c)=
      Fintype.card P+q*h+(h*Fintype.card J-q*p) := by
  have H := KernelPivotChart.card_param (P:=OldParam P q h) c
  simp only [← Nat.card_eq_fintype_card] at H ⊢
  simpa only [OldParam,Nat.card_sum,Nat.card_prod,Nat.card_fin] using H


end ResearchVerification.Friedland.SquareH2.GroupBasisPivot

end

-- ResearchVerification.Friedland.SquareH2.AffinePivotChart
section


/-! Nonhomogeneous extension of the verified kernel pivot chart.
The target vector is polynomial in the OLD parameters; it is not
counted as a new independent vector. This is needed for actual
nonbasis y labels in the sharp pair group incidence proof. -/

namespace ResearchVerification.Friedland.SquareH2.AffinePivotChart

open MvPolynomial KernelPivotChart
open scoped BigOperators

variable {I J P : Type}

noncomputable def rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (i : Fin k) :
    MvPolynomial (Param P e) ℂ :=
  rename Sum.inl (b (r i))+KernelPivotChart.rhs A r e i

noncomputable def numerator [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (j : J) :
    MvPolynomial (Param P e) ℂ := by
  classical
  exact if h : j ∈ Set.range e then
    Matrix.cramer (pivot A r e) (rhs A b r e) (Classical.choose h)
  else den A r e*freeVar e j

theorem eval_rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) (i : Fin k) :
    eval (pack e x v) (rhs A b r e i)=
      eval x (b (r i))-(∑ j,eval x (A (r i) j)*freeVec e v j) := by
  have H : pack e x v ∘ Sum.inl=x := rfl
  rw [rhs,map_add,eval_rename,H,KernelPivotChart.eval_rhs,sub_eq_add_neg]

/-- Select the actual original square subsystem. The remaining
coordinates enter its right-hand side with the correct sign. -/
theorem pivot_system [Fintype J] {k : ℕ}
    (M : Matrix I J ℂ) (b : I → ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (v : J → ℂ) (hv : M.mulVec v=b) :
    (M.submatrix r e).mulVec (fun i => v (e i)) =
      fun i => b (r i)-(∑ j,M (r i) j*freeVec e v j) := by
  classical
  let z : J → ℂ := fun j => ∑ i : Fin k,if e i=j then v (e i) else 0
  have hsplit : v=freeVec e v+z := free_split e v
  funext i
  have hb := congrFun hv (r i)
  change M.mulVec v (r i)=b (r i) at hb
  have hh : M.mulVec v (r i)=
      M.mulVec (freeVec e v) (r i)+M.mulVec z (r i) := by
    calc
      _ = M.mulVec (freeVec e v+z) (r i) :=
        congrArg (fun u : J → ℂ => M.mulVec u (r i)) hsplit
      _ = _ := by
        simp only [Matrix.mulVec,dotProduct,Pi.add_apply,mul_add,
          Finset.sum_add_distrib]
  have hz : M.mulVec z (r i)=
      (M.submatrix r e).mulVec (fun i => v (e i)) i :=
    TensorBorderGlue.mulVec_column_extension M e (fun i => v (e i)) (r i)
  rw [hh,hz] at hb
  change (∑ j,M (r i) j*freeVec e v j)+
      (M.submatrix r e).mulVec (fun i => v (e i)) i=b (r i) at hb
  linear_combination hb

/-- All original solution coordinates are recovered with the
same nonzero determinant, including the rank-zero pivot. -/
theorem numerator_recovers [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=fun i => eval x (b i))
    (hd : Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) ≠ 0) :
    eval (pack e x v) (den A r e) ≠ 0 ∧
      ∀ j,eval (pack e x v) (numerator A b r e j)=
        eval (pack e x v) (den A r e)*v j := by
  classical
  let w := pack e x v
  let D := den A r e
  have hD : eval w D ≠ 0 := by
    change eval (pack e x v) (den A r e) ≠ 0
    rw [eval_den]
    exact hd
  let B : Matrix (Fin k) (Fin k) ℂ := fun i j => eval x (A (r i) (e j))
  let b₀ (i : Fin k) : ℂ :=
    eval x (b (r i))-(∑ j,eval x (A (r i) j)*freeVec e v j)
  have hsys : B.mulVec (fun i => v (e i))=b₀ :=
    pivot_system (fun i j => eval x (A i j)) (fun i => eval x (b i)) r e v hv
  refine ⟨hD,?_⟩
  intro j
  change eval w (numerator A b r e j)=eval w D*v j
  by_cases hj : j ∈ Set.range e
  · simp only [numerator,dif_pos hj]
    rw [eval_cramer]
    have hb : (fun i => eval w (rhs A b r e i))=b₀ := by
      funext i
      exact eval_rhs A b r e x v i
    have hB : (pivot A r e).map (eval w)=B := eval_pivot A r e x v
    have hDet : eval w D=B.det := eval_den A r e x v
    rw [hB,hb,cramer_of_solution B (fun i => v (e i)) b₀ hsys,
      Classical.choose_spec hj,hDet]
  · simp [numerator,hj,w,D,map_mul,eval_free,freeVec]

/-- The rank hypothesis supplies a genuine selected pivot, without
any new variables other than the unselected solution coordinates. -/
theorem recover_of_rank [Fintype I] [Fintype J]
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=fun i => eval x (b i))
    (k : ℕ) (hk : k ≤ Matrix.rank (fun i j => eval x (A i j))) :
    ∃ (r : Fin k ↪ I) (e : Fin k ↪ J),
      eval (pack e x v) (den A r e) ≠ 0 ∧
        ∀ j,eval (pack e x v) (numerator A b r e j)=
          eval (pack e x v) (den A r e)*v j := by
  let M : Matrix I J ℂ := fun i j => eval x (A i j)
  obtain ⟨r,e,h⟩ := RankPivotSelection.exists_minor M k hk
  obtain ⟨hD,hN⟩ := numerator_recovers A b r e x v hv h
  exact ⟨r,e,hD,hN⟩


end ResearchVerification.Friedland.SquareH2.AffinePivotChart

end

-- ResearchVerification.Friedland.SquareH2.ParallelAffinePivot
section



/-! Parallel affine recovery on a shared old parameter domain.
This is the denominator bookkeeping needed for steps 3 and 4 of
pencil-group-pivot-cover. Each actual dependent label uses its own
selected pivot and free coordinates, but the old parameters occur
only once. The target of each affine system is polynomial in those
old parameters, so it costs no independent vector of its own. -/

namespace ResearchVerification.Friedland.SquareH2.ParallelAffinePivot

open MvPolynomial
open scoped BigOperators

variable {R J P : Type} {I : R → Type} {k : R → ℕ}

abbrev Rows (I : R → Type) (k : R → ℕ) := ∀ r,Fin (k r) ↪ I r
abbrev Cols (J : Type) (k : R → ℕ) := ∀ r : R,Fin (k r) ↪ J
abbrev Params (P : Type) (e : Cols J k) :=
  P ⊕ (Σ r : R,KernelPivotChart.Outside (e r))

abbrev MatPoly (I : R → Type) (J P : Type) :=
  ∀ r,I r → J → MvPolynomial P ℂ

abbrev RhsPoly (I : R → Type) (P : Type) :=
  ∀ r,I r → MvPolynomial P ℂ

def lift (e : Cols J k) (r : R) :
    KernelPivotChart.Param P (e r) → Params P e :=
  Sum.elim Sum.inl (fun a => .inr ⟨r,a⟩)

def pack (e : Cols J k) (x : P → ℂ) (y : R → J → ℂ) :
    Params P e → ℂ :=
  Sum.elim x (fun q => y q.1 q.2.val)

noncomputable def denAt (A : MatPoly I J P) (r : Rows I k)
    (e : Cols J k) (t : R) : MvPolynomial (Params P e) ℂ :=
  rename (lift e t) (KernelPivotChart.den (A t) (r t) (e t))

noncomputable def numAt [Fintype J] (A : MatPoly I J P) (b : RhsPoly I P)
    (r : Rows I k) (e : Cols J k) (t : R) (j : J) :
    MvPolynomial (Params P e) ℂ :=
  rename (lift e t) (AffinePivotChart.numerator (A t) (b t) (r t) (e t) j)

noncomputable def den [Fintype R] (A : MatPoly I J P)
    (r : Rows I k) (e : Cols J k) : MvPolynomial (Params P e) ℂ :=
  ∏ t,denAt A r e t

noncomputable def otherDen [Fintype R] (A : MatPoly I J P)
    (r : Rows I k) (e : Cols J k) (t : R) :
    MvPolynomial (Params P e) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase t,denAt A r e s

noncomputable def numerator [Fintype R] [Fintype J]
    (A : MatPoly I J P) (b : RhsPoly I P) (r : Rows I k)
    (e : Cols J k) (t : R) (j : J) :
    MvPolynomial (Params P e) ℂ :=
  numAt A b r e t j*otherDen A r e t

/-- All selected pivot equations use the same old specialization.
The recovered coordinates have one common nonzero denominator. -/
theorem recover [Fintype R] [Fintype J]
    (A : MatPoly I J P) (b : RhsPoly I P)
    (r : Rows I k) (e : Cols J k) (x : P → ℂ) (y : R → J → ℂ)
    (hy : ∀ t,Matrix.mulVec (fun i j => eval x (A t i j)) (y t)=
      fun i => eval x (b t i))
    (hd : ∀ t,Matrix.det (fun i j : Fin (k t) =>
      eval x (A t (r t i) (e t j))) ≠ 0) :
    eval (pack e x y) (den A r e) ≠ 0 ∧
      ∀ t j,eval (pack e x y) (numerator A b r e t j)=
        eval (pack e x y) (den A r e)*y t j := by
  classical
  let u := pack e x y
  have hl (t : R) : u ∘ lift e t=KernelPivotChart.pack (e t) x (y t) := by
    funext a
    cases a <;> rfl
  have H (t : R) := AffinePivotChart.numerator_recovers
    (A t) (b t) (r t) (e t) x (y t) (hy t) (hd t)
  have hden (t : R) : eval u (denAt A r e t) ≠ 0 := by
    simpa only [denAt,eval_rename,hl] using (H t).1
  have hnum (t : R) (j : J) : eval u (numAt A b r e t j)=
      eval u (denAt A r e t)*y t j := by
    simpa only [numAt,denAt,eval_rename,hl] using (H t).2 j
  have hD : eval u (den A r e) ≠ 0 := by
    rw [den,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun t _ => hden t)
  refine ⟨hD,?_⟩
  intro t j
  have hp : otherDen A r e t*denAt A r e t=den A r e := by
    unfold otherDen den
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ t)
  have he := congrArg (eval u) hp
  rw [map_mul] at he
  change eval u (numerator A b r e t j)=eval u (den A r e)*y t j
  rw [numerator,map_mul,hnum]
  calc
    _ = (eval u (otherDen A r e t)*eval u (denAt A r e t))*y t j := by ring
    _ = _ := by rw [he]

/-- Choose each actual pivot from its own evaluated matrix, without
enlarging the shared parameter space. -/
theorem covers [Fintype R] [Fintype J] [∀ t,Fintype (I t)]
    (A : MatPoly I J P) (b : RhsPoly I P)
    (x : P → ℂ) (y : R → J → ℂ)
    (hy : ∀ t,Matrix.mulVec (fun i j => eval x (A t i j)) (y t)=
      fun i => eval x (b t i))
    (hk : ∀ t,k t ≤ Matrix.rank (fun i j => eval x (A t i j))) :
    ∃ (r : Rows I k) (e : Cols J k),
      eval (pack e x y) (den A r e) ≠ 0 ∧
        ∀ t j,eval (pack e x y) (numerator A b r e t j)=
          eval (pack e x y) (den A r e)*y t j := by
  classical
  choose r e hp using fun t => RankPivotSelection.exists_minor
    ((fun i j => eval x (A t i j)) : Matrix (I t) J ℂ) (k t) (hk t)
  exact ⟨r,e,recover A b r e x y hy hp⟩

open scoped Classical in
theorem param_card [Fintype P] [Fintype R] [Fintype J]
    (e : Cols J k) :
    Fintype.card (Params P e)=Fintype.card P+
      ∑ t : R,(Fintype.card J-k t) := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact MultiRadialFiniteCover.outside_card (e t)

/-- Carry any already reconstructed polynomial numerator through
the new denominator, retaining exactly its original value. -/
theorem carry_old (e : Cols J k) (x : P → ℂ) (y : R → J → ℂ)
    (D N : MvPolynomial P ℂ) (T : MvPolynomial (Params P e) ℂ)
    (v : ℂ) (hD : eval x D ≠ 0) (hT : eval (pack e x y) T ≠ 0)
    (hN : eval x N=eval x D*v) :
    eval (pack e x y) (rename Sum.inl D*T) ≠ 0 ∧
      eval (pack e x y) (rename Sum.inl N*T)=
        eval (pack e x y) (rename Sum.inl D*T)*v := by
  have he : pack e x y ∘ Sum.inl=x := rfl
  simp only [map_mul,eval_rename,he]
  refine ⟨mul_ne_zero hD hT,?_⟩
  rw [hN]
  ring


end ResearchVerification.Friedland.SquareH2.ParallelAffinePivot

end

-- ResearchVerification.Friedland.SquareH2.GroupBasisSelection
section


/-! Nested independent label selection for step 1 of the original
sharp pair-group incidence proof. First choose a basis from failed
labels, then extend it inside the whole original label family.
Every other failed label is outside the extended basis. This proves
the exact carrier count s-q <= g-h without an independence
assumption about the original list. -/

namespace ResearchVerification.Friedland.SquareH2.GroupBasisSelection

open Set Submodule
open scoped BigOperators

variable {L I : Type} [Fintype L]

structure Selected (v : L → I → ℂ) (S : Finset L) where
  small : Finset L
  large : Finset L
  small_subset : small ⊆ S
  nested : small ⊆ large
  large_indep : LinearIndepOn ℂ v (large : Set L)
  small_span : v '' (S : Set L) ⊆ Submodule.span ℂ (v '' (small : Set L))
  large_span : Set.range v ⊆ Submodule.span ℂ (v '' (large : Set L))
  exact_failed : ∀ i ∈ large, i ∈ S ↔ i ∈ small

/-- Existence of nested actual independent label sets. Repeated
vectors and zero vectors are allowed in the original family. -/
theorem exists_selected (v : L → I → ℂ) (S : Finset L) :
    Nonempty (Selected v S) := by
  classical
  have h0 : LinearIndepOn ℂ v (∅ : Set L) := linearIndepOn_empty ℂ v
  obtain ⟨T,hTS,_,hTspan,hT⟩ :=
    exists_linearIndepOn_extension h0 (Set.empty_subset (S : Set L))
  obtain ⟨U,_,hTU,hUspan,hU⟩ :=
    exists_linearIndepOn_extension hT (Set.subset_univ T)
  let small : Finset L := T.toFinset
  let large : Finset L := U.toFinset
  have hs : (small : Set L)=T := by simp [small]
  have hu : (large : Set L)=U := by simp [large]
  have hex : ∀ i ∈ U, i ∈ (S : Set L) ↔ i ∈ T := by
    intro i hi
    constructor
    · intro hiS
      by_contra hiT
      have hsub : T ⊆ U \ {i} := by
        intro a ha
        refine ⟨hTU ha,?_⟩
        intro ha'
        have he : a=i := Set.mem_singleton_iff.mp ha'
        exact hiT (he ▸ ha)
      have hmem : v i ∈ Submodule.span ℂ (v '' (U \ {i})) :=
        (Submodule.span_mono (Set.image_mono hsub))
          (hTspan ⟨i,hiS,rfl⟩)
      exact (hU.notMem_span hi) hmem
    · intro ht
      exact hTS ht
  refine ⟨⟨small,large,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    apply hTS
    change i ∈ (small : Set L) at hi
    rwa [hs] at hi
  · intro i hi
    change i ∈ (large : Set L)
    rw [hu]
    apply hTU
    change i ∈ (small : Set L) at hi
    rwa [hs] at hi
  · rwa [hu]
  · rwa [hs]
  · rw [hu]
    simpa only [Set.image_univ] using hUspan
  · intro i hi
    change i ∈ (large : Set L) at hi
    rw [hu] at hi
    change i ∈ (S : Set L) ↔ i ∈ (small : Set L)
    rw [hs]
    exact hex i hi

omit [Fintype L] in
theorem small_indep (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) : LinearIndepOn ℂ v (b.small : Set L) :=
  b.large_indep.mono b.nested

/-- The failed labels not in the failed basis all lie outside the
large basis. This is the sharp combinatorial count in step 5. -/
theorem omitted_failed_card (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) :
    S.card-b.small.card ≤ Fintype.card L-b.large.card := by
  classical
  have h : S \ b.small ⊆ Finset.univ \ b.large := by
    intro i hi
    obtain ⟨hiS,hiT⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hiU
    exact hiT ((b.exact_failed i hiU).mp hiS)
  have hc := Finset.card_le_card h
  rw [Finset.card_sdiff_of_subset b.small_subset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hc
  exact hc

omit [Fintype L] in
/-- Coefficients of every original label in the selected large basis. -/
theorem large_coefficients (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) (i : L) :
    ∃ a : b.large → ℂ, ∀ k,
      v i k=∑ l : b.large,a l*v l.val k := by
  classical
  let w : b.large → I → ℂ := fun l => v l.val
  have hr : Set.range w=v '' (b.large : Set L) := by
    ext f
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l.val,l.property,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨⟨l,hl⟩,rfl⟩
  have hm : v i ∈ Submodule.span ℂ (Set.range w) := by
    rw [hr]
    exact b.large_span (Set.mem_range_self i)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hm
  refine ⟨a,?_⟩
  intro k
  have H := congrFun ha k
  simpa [w] using H.symm

omit [Fintype L] in
/-- Failed labels use only the smaller selected basis. -/
theorem small_coefficients (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) (i : L) (hi : i ∈ S) :
    ∃ a : b.small → ℂ, ∀ k,
      v i k=∑ l : b.small,a l*v l.val k := by
  classical
  let w : b.small → I → ℂ := fun l => v l.val
  have hr : Set.range w=v '' (b.small : Set L) := by
    ext f
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l.val,l.property,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨⟨l,hl⟩,rfl⟩
  have hm : v i ∈ Submodule.span ℂ (Set.range w) := by
    rw [hr]
    exact b.small_span ⟨i,hi,rfl⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hm
  refine ⟨a,?_⟩
  intro k
  have H := congrFun ha k
  simpa [w] using H.symm

/-- Reindex a finite selected label set by its exact cardinality. -/
noncomputable def labelEquiv (T : Finset L) : Fin T.card ≃ T :=
  Fintype.equivOfCardEq (by simp)

noncomputable def labels (T : Finset L) : Fin T.card ↪ L :=
  ⟨fun i => (labelEquiv T i).val,
    fun _ _ H => (labelEquiv T).injective (Subtype.ext H)⟩

omit [Fintype L] in
theorem labels_range (T : Finset L) :
    Set.range (labels T)= (T : Set L) := by
  ext l
  constructor
  · rintro ⟨i,rfl⟩
    exact (labelEquiv T i).property
  · intro hl
    refine ⟨(labelEquiv T).symm ⟨l,hl⟩,?_⟩
    change ((labelEquiv T) ((labelEquiv T).symm ⟨l,hl⟩)).val=l
    rw [Equiv.apply_symm_apply]

noncomputable def smallToLarge (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) : Fin b.small.card ↪ Fin b.large.card :=
  ⟨fun i => (labelEquiv b.large).symm
      ⟨(labels b.small) i,b.nested (labelEquiv b.small i).property⟩,
    fun _ _ H => (labels b.small).injective
      (congrArg (fun a : b.large => a.val) ((labelEquiv b.large).symm.injective H))⟩

omit [Fintype L] in
theorem smallToLarge_apply (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) (i : Fin b.small.card) :
    labels b.large (smallToLarge v S b i)=labels b.small i := by
  change ((labelEquiv b.large) ((labelEquiv b.large).symm
    ⟨labels b.small i,b.nested (labelEquiv b.small i).property⟩)).val=labels b.small i
  rw [Equiv.apply_symm_apply]


end ResearchVerification.Friedland.SquareH2.GroupBasisSelection

end

-- ResearchVerification.Friedland.SquareH2.GroupNonbasisPivot
section



/-! Step 3 of the sharp pair-group proof. The selected basis vectors
have already been recovered with one polynomial denominator D.
For each nonbasis label introduce only its actual h or q image
coefficients and solve the affine equations against the SAME A.
No new independent copy of a basis vector or inverse matrix is
introduced. Every reconstructed y has a single common denominator. -/

namespace ResearchVerification.Friedland.SquareH2.GroupNonbasisPivot

open MvPolynomial Matrix
open scoped BigOperators

variable {P I J R B : Type} {K : R → Type} {N : ℕ}

abbrev OldParam (P : Type) (K : R → Type) := P ⊕ (Σ r : R,K r)
abbrev RowPivot (R I : Type) (N : ℕ) := ∀ _r : R,Fin N ↪ I
abbrev ColPivot (R J : Type) (N : ℕ) := ∀ _r : R,Fin N ↪ J

abbrev Params (P : Type) (K : R → Type) (e : ColPivot R J N) :=
  ParallelAffinePivot.Params (OldParam P K) e

def coeffPack (x : P → ℂ) (a : ∀ r,K r → ℂ) : OldParam P K → ℂ :=
  Sum.elim x (fun u => a u.1 u.2)

def pack (e : ColPivot R J N) (x : P → ℂ)
    (a : ∀ r,K r → ℂ) (y : R → J → ℂ) : Params P K e → ℂ :=
  ParallelAffinePivot.pack e (coeffPack x a) y

def liftOld (e : ColPivot R J N) (p : P) : Params P K e :=
  .inl (.inl p)

noncomputable def matrixPoly (A : I → J → MvPolynomial P ℂ)
    (D : MvPolynomial P ℂ) (_r : R) (i : I) (j : J) :
    MvPolynomial (OldParam P K) ℂ :=
  rename Sum.inl (D*A i j)

noncomputable def rhsPoly [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (Y : B → J → MvPolynomial P ℂ)
    (idx : ∀ r,K r → B) (r : R) (i : I) :
    MvPolynomial (OldParam P K) ℂ :=
  ∑ k,X (.inr ⟨r,k⟩)*∑ j,rename Sum.inl (A i j*Y (idx r k) j)

theorem eval_matrix (A : I → J → MvPolynomial P ℂ)
    (D : MvPolynomial P ℂ) (x : P → ℂ) (a : ∀ r,K r → ℂ) (r : R) :
    (fun i j => eval (coeffPack x a) (matrixPoly A D r i j)) =
      eval x D • ((fun i j => eval x (A i j)) : Matrix I J ℂ) := by
  funext i j
  have H : coeffPack x a ∘ Sum.inl=x := rfl
  simp [matrixPoly,eval_rename,H]

theorem eval_rhs [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (idx : ∀ r,K r → B)
    (x : P → ℂ) (a : ∀ r,K r → ℂ) (v : B → J → ℂ)
    (hv : ∀ k j,eval x (Y k j)=eval x D*v k j) (r : R) (i : I) :
    eval (coeffPack x a) (rhsPoly A Y idx r i)=
      eval x D*∑ k,a r k*Matrix.mulVec (fun i j => eval x (A i j)) (v (idx r k)) i := by
  have H : coeffPack x a ∘ Sum.inl=x := rfl
  simp only [rhsPoly,map_sum,map_mul,eval_X,eval_rename,H,hv,
    Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  change a r k*(eval x (A i j)*(eval x D*v (idx r k) j))=_
  ring

noncomputable def newDen [Fintype R]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (r : RowPivot R I N) (e : ColPivot R J N) :
    MvPolynomial (Params P K e) ℂ :=
  rename (liftOld e) D*ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e

noncomputable def basisNum [Fintype R]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (r : RowPivot R I N)
    (e : ColPivot R J N) (l : B) (j : J) :
    MvPolynomial (Params P K e) ℂ :=
  rename (liftOld e) (Y l j)*ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e

noncomputable def otherNum [Fintype R] [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (idx : ∀ r,K r → B)
    (r : RowPivot R I N) (e : ColPivot R J N) (l : R) (j : J) :
    MvPolynomial (Params P K e) ℂ :=
  rename (liftOld e) D*
    ParallelAffinePivot.numerator (matrixPoly (K:=K) A D)
      (rhsPoly A Y idx) r e l j

/-- All the old basis coordinates and all the actual nonbasis
coordinates are recovered simultaneously with the new denominator.
The rank-N hypothesis is on the actual original A, not on a matrix
of freely chosen new entries. -/
theorem covers [Fintype R] [Fintype I] [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (idx : ∀ r,K r → B)
    (x : P → ℂ) (a : ∀ r,K r → ℂ) (v : B → J → ℂ) (y : R → J → ℂ)
    (hD : eval x D ≠ 0) (hv : ∀ l j,eval x (Y l j)=eval x D*v l j)
    (hA : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hy : ∀ r,Matrix.mulVec (fun i j => eval x (A i j)) (y r)=
      fun i => ∑ k,a r k*Matrix.mulVec (fun i j => eval x (A i j)) (v (idx r k)) i) :
    ∃ (r : RowPivot R I N) (e : ColPivot R J N),
      let u := pack e x a y
      eval u (newDen (K:=K) A D r e) ≠ 0 ∧
      (∀ l j,eval u (basisNum (K:=K) A D Y r e l j)=
        eval u (newDen (K:=K) A D r e)*v l j) ∧
      (∀ l j,eval u (otherNum A D Y idx r e l j)=
        eval u (newDen (K:=K) A D r e)*y l j) := by
  classical
  let x₁ := coeffPack x a
  let M : Matrix I J ℂ := fun i j => eval x (A i j)
  have hM (r : R) :
      (fun i j => eval x₁ (matrixPoly A D r i j)) =
        eval x D • M :=
    eval_matrix A D x a r
  have hsys (r : R) : Matrix.mulVec
      (fun i j => eval x₁ (matrixPoly A D r i j)) (y r)=
        fun i => eval x₁ (rhsPoly A Y idx r i) := by
    have hMy : M.mulVec (y r)=
        fun i => ∑ k,a r k*M.mulVec (v (idx r k)) i := hy r
    rw [hM r,Matrix.smul_mulVec,hMy]
    funext i
    exact (eval_rhs A D Y idx x a v hv r i).symm
  have hrank (r : R) : N ≤ Matrix.rank
      (fun i j => eval x₁ (matrixPoly A D r i j)) := by
    rw [hM r,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hD)]
    exact hA
  obtain ⟨r,e,hT,hnum⟩ := ParallelAffinePivot.covers
    (k:=fun _ : R => N) (matrixPoly A D) (rhsPoly A Y idx) x₁ y hsys hrank
  let u := pack e x a y
  have hL : u ∘ liftOld e=x := rfl
  have hT' : eval u (ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e) ≠ 0 := hT
  have hnew : eval u (newDen (K:=K) A D r e) ≠ 0 := by
    simp only [newDen,map_mul,eval_rename,hL]
    exact mul_ne_zero hD hT'
  refine ⟨r,e,hnew,?_,?_⟩
  · intro l j
    change eval u (basisNum (K:=K) A D Y r e l j)=
      eval u (newDen (K:=K) A D r e)*v l j
    simp only [basisNum,newDen,map_mul,eval_rename,hL,hv]
    ring
  · intro l j
    change eval u (otherNum A D Y idx r e l j)=
      eval u (newDen (K:=K) A D r e)*y l j
    simp only [otherNum,newDen,map_mul,eval_rename,hL]
    have H := hnum l j
    change eval u (ParallelAffinePivot.numerator (matrixPoly (K:=K) A D)
      (rhsPoly A Y idx) r e l j)=
        eval u (ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e)*y l j at H
    rw [H]
    ring

open scoped Classical in
/-- The old parameter set occurs only once. The count for the
nonbasis labels is precisely their coefficient counts plus
m-N private coordinates per label. -/
theorem param_card [Fintype P] [Fintype R] [Fintype J] [∀ r,Fintype (K r)]
    (e : ColPivot R J N) :
    Nat.card (Params P K e)=
      Fintype.card P+(∑ r,Fintype.card (K r))+
        Fintype.card R*(Fintype.card J-N) := by
  have H := ParallelAffinePivot.param_card (P:=OldParam P K) e
  calc
    Nat.card (Params P K e)=Fintype.card (Params P K e) :=
      Nat.card_eq_fintype_card
    _ = Fintype.card (OldParam P K)+∑ _ : R,(Fintype.card J-N) := H
    _ = _ := by simp [OldParam,Fintype.card_sum,Fintype.card_sigma]


end ResearchVerification.Friedland.SquareH2.GroupNonbasisPivot

end

-- ResearchVerification.Friedland.SquareH2.GroupZPivot
section


/-! Step 4 of the original sharp pair-group proof.
The z_i equations contain the h actual independent A y_j rows
and one actual B y_i row. For a failed label the selected rank
is h; otherwise it is h+1. All y coordinates are reconstructed
with the same previous denominator and are carried forward
unchanged through the simultaneous selected z pivots. -/

namespace ResearchVerification.Friedland.SquareH2.GroupZPivot

open MvPolynomial Matrix
open scoped BigOperators

variable {P I J L : Type} {h : ℕ}

abbrev Row (h : ℕ) := Fin h ⊕ Unit

noncomputable def count (S : Finset L) (l : L) : ℕ := by
  classical
  exact h+if l ∈ S then 0 else 1

noncomputable def actualRows [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin h ↪ L) (y : L → J → ℂ) (l : L) :
    Matrix (Row h) I ℂ :=
  fun w i => w.elim (fun k => A.mulVec (y (e k)) i)
    (fun _ => B.mulVec (y l) i)

/-- The selected h rows are independent, and the last row
increases rank precisely in the nonfailed branch needed here. -/
theorem rank_bound [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) (e : Fin h ↪ L) (y : L → J → ℂ)
    (S : Finset L) (l : L)
    (hi : LinearIndependent ℂ (fun k : Fin h => A.mulVec (y (e k))))
    (hgood : l ∉ S → B.mulVec (y l) ∉ Submodule.span ℂ
      (Set.range (fun k : Fin h => A.mulVec (y (e k))))) :
    count (h:=h) S l ≤ (actualRows A B e y l).rank := by
  classical
  let U := Submodule.span ℂ (Set.range (fun k : Fin h => A.mulVec (y (e k))))
  let V := Submodule.span ℂ (Set.range (actualRows A B e y l).row)
  have hU : Module.finrank ℂ U=h := by
    change Module.finrank ℂ (Submodule.span ℂ
      (Set.range (fun k : Fin h => A.mulVec (y (e k)))))=h
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  have huv : U ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨.inl k,rfl⟩
  have hv : Module.finrank ℂ V=(actualRows A B e y l).rank :=
    (Matrix.rank_eq_finrank_span_row _).symm
  by_cases hs : l ∈ S
  · have hh := Submodule.finrank_mono huv
    rw [hU,hv] at hh
    simpa [count,hs] using hh
  · have hlt : U < V := by
      apply lt_of_le_of_ne huv
      intro he
      apply hgood hs
      change B.mulVec (y l) ∈ U
      rw [he]
      exact Submodule.subset_span ⟨.inr (),rfl⟩
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hU,hv] at hh
    simpa [count,hs,Nat.succ_le_iff] using hh

theorem kernel [Fintype I] [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin h ↪ L) (y : L → J → ℂ) (z : L → I → ℂ)
    (hA : ∀ k l,dotProduct (A.mulVec (y (e k))) (z l)=0)
    (hB : ∀ l,dotProduct (B.mulVec (y l)) (z l)=0) (l : L) :
    (actualRows A B e y l).mulVec (z l)=0 := by
  funext w
  rcases w with k|u
  · exact hA k l
  · exact hB l

noncomputable def rowsPoly [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (Y : L → J → MvPolynomial P ℂ)
    (e : Fin h ↪ L) (l : L) (w : Row h) (i : I) :
    MvPolynomial P ℂ :=
  w.elim (fun k => ∑ j,A i j*Y (e k) j)
    (fun _ => ∑ j,B i j*Y l j)

theorem eval_rows [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L)
    (x : P → ℂ) (y : L → J → ℂ)
    (hY : ∀ l j,eval x (Y l j)=eval x D*y l j) (l : L) :
    (fun w i => eval x (rowsPoly A B Y e l w i))=
      eval x D • actualRows (fun i j => eval x (A i j))
        (fun i j => eval x (B i j)) e y l := by
  funext w i
  rcases w with k|u
  · change eval x (∑ j,A i j*Y (e k) j)=
      eval x D*(∑ j,eval x (A i j)*y (e k) j)
    simp only [map_sum,map_mul,hY,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · change eval x (∑ j,B i j*Y l j)=
      eval x D*(∑ j,eval x (B i j)*y l j)
    simp only [map_sum,map_mul,hY,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

abbrev RowPivot (S : Finset L) := ∀ l : L,Fin (count (h:=h) S l) ↪ Row h
abbrev ColPivot (I : Type) (S : Finset L) := ∀ l : L,Fin (count (h:=h) S l) ↪ I

abbrev Params (P : Type) (S : Finset L) (c : ColPivot (h:=h) I S) :=
  ParallelAffinePivot.Params P c

noncomputable def den [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L) (S : Finset L)
    (r : RowPivot (h:=h) S) (c : ColPivot (h:=h) I S) :
    MvPolynomial (Params P S c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.den (rowsPoly A B Y e) r c

noncomputable def yNum [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (Y : L → J → MvPolynomial P ℂ)
    (e : Fin h ↪ L) (S : Finset L) (r : RowPivot (h:=h) S)
    (c : ColPivot (h:=h) I S) (l : L) (j : J) :
    MvPolynomial (Params P S c) ℂ :=
  rename Sum.inl (Y l j)*ParallelAffinePivot.den (rowsPoly A B Y e) r c

noncomputable def zNum [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L) (S : Finset L)
    (r : RowPivot (h:=h) S) (c : ColPivot (h:=h) I S) (l : L) (i : I) :
    MvPolynomial (Params P S c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.numerator
    (rowsPoly A B Y e) (fun _ _ => 0) r c l i

/-- The last pivot stage recovers all actual y and z coordinates.
Its new variables are only the unselected z coordinates. -/
theorem covers [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L) (S : Finset L)
    (x : P → ℂ) (y : L → J → ℂ) (z : L → I → ℂ)
    (hD : eval x D ≠ 0) (hY : ∀ l j,eval x (Y l j)=eval x D*y l j)
    (hi : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x (A i j)) (y (e k))))
    (hgood : ∀ l, l ∉ S →
      Matrix.mulVec (fun i j => eval x (B i j)) (y l) ∉
        Submodule.span ℂ (Set.range (fun k : Fin h =>
          Matrix.mulVec (fun i j => eval x (A i j)) (y (e k)))))
    (hA : ∀ k l,dotProduct
      (Matrix.mulVec (fun i j => eval x (A i j)) (y (e k))) (z l)=0)
    (hB : ∀ l,dotProduct
      (Matrix.mulVec (fun i j => eval x (B i j)) (y l)) (z l)=0) :
    ∃ (r : RowPivot (h:=h) S) (c : ColPivot (h:=h) I S),
      let u := ParallelAffinePivot.pack c x z
      eval u (den A B D Y e S r c) ≠ 0 ∧
      (∀ l j,eval u (yNum A B Y e S r c l j)=
        eval u (den A B D Y e S r c)*y l j) ∧
      (∀ l i,eval u (zNum A B D Y e S r c l i)=
        eval u (den A B D Y e S r c)*z l i) := by
  classical
  let A₀ : Matrix I J ℂ := fun i j => eval x (A i j)
  let B₀ : Matrix I J ℂ := fun i j => eval x (B i j)
  have hm (l : L) : (fun w i => eval x (rowsPoly A B Y e l w i))=
      eval x D • actualRows A₀ B₀ e y l := eval_rows A B D Y e x y hY l
  have hker (l : L) : Matrix.mulVec
      (fun w i => eval x (rowsPoly A B Y e l w i)) (z l)=
        (fun _ : Row h => eval x (0 : MvPolynomial P ℂ)) := by
    rw [hm l,Matrix.smul_mulVec,kernel A₀ B₀ e y z hA hB l,smul_zero]
    funext w
    exact (map_zero (eval x)).symm
  have hrank (l : L) : count (h:=h) S l ≤ Matrix.rank
      (fun w i => eval x (rowsPoly A B Y e l w i)) := by
    rw [hm l,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hD)]
    exact rank_bound A₀ B₀ e y S l hi (hgood l)
  obtain ⟨r,c,hT,hN⟩ := ParallelAffinePivot.covers (k:=count (h:=h) S)
    (rowsPoly A B Y e) (fun _ _ => 0) x z hker hrank
  let u := ParallelAffinePivot.pack c x z
  have hL : u ∘ Sum.inl=x := rfl
  have hD' : eval u (den A B D Y e S r c) ≠ 0 := by
    simp only [den,map_mul,eval_rename,hL]
    exact mul_ne_zero hD hT
  refine ⟨r,c,hD',?_,?_⟩
  · intro l j
    change eval u (yNum A B Y e S r c l j)=
      eval u (den A B D Y e S r c)*y l j
    simp only [yNum,den,map_mul,eval_rename,hL,hY]
    ring
  · intro l i
    change eval u (zNum A B D Y e S r c l i)=
      eval u (den A B D Y e S r c)*z l i
    simp only [zNum,den,map_mul,eval_rename,hL]
    rw [hN l i]
    ring

open scoped Classical in
theorem param_card [Fintype P] [Fintype L] [Fintype I]
    (S : Finset L) (c : ColPivot (h:=h) I S) :
    Nat.card (Params P S c)=Fintype.card P+
      ∑ l : L,(Fintype.card I-count (h:=h) S l) := by
  have H := ParallelAffinePivot.param_card (P:=P) c
  simpa only [← Nat.card_eq_fintype_card] using H


end ResearchVerification.Friedland.SquareH2.GroupZPivot

end

-- ResearchVerification.Friedland.SquareH2.GroupParameterBudget
section


/-! Exact natural-number accounting for the three successive
actual pivot stages of the sharp coupled group proof.
There are no hidden independent tensor, matrix inverse or repeated
basis parameters. The previously verified integer codimension
inequality gives the required bound after all truncations are
justified by the genuine rank and carrier constraints. -/

namespace ResearchVerification.Friedland.SquareH2.GroupParameterBudget

def cost (K g m n N p h q s : ℕ) : ℕ :=
  K+q*h+(h*m-q*p)+(s-q)*q+(g-h-(s-q))*h+
    (g-h)*(m-N)+s*(n-h)+(g-s)*(n-(h+1))

theorem cost_bound (K g m n N p h q s : ℕ)
    (hg : 2 ≤ g) (hh : h ≤ g) (hqh : q ≤ h)
    (hqs : q ≤ s) (hs : s ≤ g) (hfail : s-q ≤ g-h)
    (hN : 2*g-1 ≤ N) (hNm : N ≤ m) (hNn : N ≤ n)
    (hp : g+1 ≤ p) (hpm : p ≤ m) :
    cost K g m n N p h q s+g*(g+1) ≤ K+g*(m+n) := by
  have hqp : q*p ≤ h*m := Nat.mul_le_mul hqh hpm
  have hh' : h+1 ≤ n := by omega
  have h₂ : ((cost K g m n N p h q s : ℕ):ℤ)=
      (K:ℤ)+q*h+(h*m-q*p)+(s-q)*q+(g-h-(s-q))*h+
        (g-h)*(m-N)+s*(n-h)+(g-s)*(n-(h+1)) := by
    unfold cost
    push_cast [Nat.cast_sub hqp,Nat.cast_sub hqs,Nat.cast_sub hh,
      Nat.cast_sub hfail,Nat.cast_sub hNm,Nat.cast_sub hs,
      Nat.cast_sub hh',Nat.cast_sub (show h ≤ n by omega)]
    ring
  have hg' : (2:ℤ) ≤ g := by exact_mod_cast hg
  have hh₁ : (h:ℤ) ≤ g := by exact_mod_cast hh
  have hq₁ : (q:ℤ) ≤ h := by exact_mod_cast hqh
  have hq₂ : (q:ℤ) ≤ s := by exact_mod_cast hqs
  have hs' : (s:ℤ) ≤ g := by exact_mod_cast hs
  have hN' : 2*(g:ℤ)-1 ≤ N := by
    have H : ((2*g-1 : ℕ):ℤ) ≤ N := by exact_mod_cast hN
    push_cast [Nat.cast_sub (show 1 ≤ 2*g by omega)] at H
    exact H
  have hp' : (g:ℤ)+1 ≤ p := by exact_mod_cast hp
  have H := PairIncidenceArithmetic.pencil_codimension
    (g:ℤ) (N:ℤ) (p:ℤ) (h:ℤ) (q:ℤ) (s:ℤ)
    hg' hh₁ (by positivity) hq₁ hq₂ hs' hN' hp'
  have hhcast : ((cost K g m n N p h q s : ℕ):ℤ)+g*(g+1) ≤
      (K:ℤ)+g*(m+n) := by
    rw [h₂]
    nlinarith only [H]
  exact_mod_cast hhcast


end ResearchVerification.Friedland.SquareH2.GroupParameterBudget

end

-- ResearchVerification.Friedland.SquareH2.GroupChartComposition
section





/-! Compose the three actual pivot stages of the sharp coupled-group
incidence proof. All choices of labels and pivots are discrete;
only the original tensor parameters and the genuine free
coordinates are polynomial variables. This module constructs the
full chart for a selected layout and proves recovery. Selection
of the layout and its exact count are separate interfaces. -/

namespace ResearchVerification.Friedland.SquareH2.GroupChartComposition

open MvPolynomial Matrix
open scoped BigOperators

variable {P I J L : Type} {h q N p : ℕ}

abbrev Others (e : Fin h ↪ L) := KernelPivotChart.Outside e

structure Layout (L : Type) (h q : ℕ) where
  basis : Fin h ↪ L
  failedBasis : Fin q ↪ Fin h
  failed : Finset L

noncomputable def coeffCount (l : Layout L h q) (i : Others l.basis) : ℕ := by
  classical
  exact if i.val ∈ l.failed then q else h

abbrev Coeff (l : Layout L h q) (i : Others l.basis) :=
  Fin (coeffCount l i)

noncomputable def basisAt (l : Layout L h q) (i : Others l.basis)
    (k : Coeff l i) : Fin h := by
  classical
  by_cases hi : i.val ∈ l.failed
  · exact l.failedBasis (Fin.cast (by simp [coeffCount,hi]) k)
  · exact Fin.cast (by simp [coeffCount,hi]) k

abbrev R0 (I : Type) (q p : ℕ) := Fin (q*p) ↪ Fin q × I
abbrev C0 (J : Type) (h q p : ℕ) := Fin (q*p) ↪ Fin h × J

abbrev P0 (P : Type) (c : C0 J h q p) :=
  KernelPivotChart.Param (GroupBasisPivot.OldParam P q h) c

def firstLift (c : C0 J h q p) (x : P) : P0 P c := .inl (.inl x)

noncomputable def firstA (A : I → J → MvPolynomial P ℂ)
    (c : C0 J h q p) (i : I) (j : J) : MvPolynomial (P0 P c) ℂ :=
  rename (firstLift c) (A i j)

noncomputable def firstDen (A B : I → J → MvPolynomial P ℂ)
    (l : Layout L h q) (r : R0 I q p) (c : C0 J h q p) :
    MvPolynomial (P0 P c) ℂ :=
  KernelPivotChart.den (GroupBasisPivot.blockPoly A B l.failedBasis) r c

noncomputable def firstNum [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (r : R0 I q p) (c : C0 J h q p) (k : Fin h) (j : J) :
    MvPolynomial (P0 P c) ℂ :=
  KernelPivotChart.numerator (GroupBasisPivot.blockPoly A B l.failedBasis) r c (k,j)

abbrev R1 (I : Type) (l : Layout L h q) (N : ℕ) :=
  GroupNonbasisPivot.RowPivot (Others l.basis) I N
abbrev C1 (J : Type) (l : Layout L h q) (N : ℕ) :=
  GroupNonbasisPivot.ColPivot (Others l.basis) J N

abbrev P1 (P : Type) (l : Layout L h q) (c : C0 J h q p) (e : C1 J l N) :=
  GroupNonbasisPivot.Params (P0 P c) (Coeff l) e

noncomputable def secondA (A : I → J → MvPolynomial P ℂ)
    (l : Layout L h q) (c : C0 J h q p) (e : C1 J l N)
    (i : I) (j : J) : MvPolynomial (P1 P l c e) ℂ :=
  rename (GroupNonbasisPivot.liftOld (K:=Coeff l) e) (firstA A c i j)

noncomputable def secondDen [Fintype L]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (r : R0 I q p) (c : C0 J h q p) (s : R1 I l N) (e : C1 J l N) :
    MvPolynomial (P1 P l c e) ℂ := by
  classical
  exact GroupNonbasisPivot.newDen (K:=Coeff l) (firstA A c) (firstDen A B l r c) s e

noncomputable def secondNum [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (r : R0 I q p) (c : C0 J h q p) (s : R1 I l N) (e : C1 J l N)
    (i : L) (j : J) : MvPolynomial (P1 P l c e) ℂ := by
  classical
  exact if hi : i ∈ Set.range l.basis then
    GroupNonbasisPivot.basisNum (K:=Coeff l) (firstA A c)
      (firstDen A B l r c) (firstNum A B l r c) s e (Classical.choose hi) j
  else GroupNonbasisPivot.otherNum (firstA A c) (firstDen A B l r c)
    (firstNum A B l r c) (basisAt l) s e ⟨i,hi⟩ j

abbrev R2 (l : Layout L h q) := GroupZPivot.RowPivot (h:=h) l.failed
abbrev C2 (I : Type) (l : Layout L h q) := GroupZPivot.ColPivot (h:=h) I l.failed

abbrev P2 (P : Type) (l : Layout L h q) (c : C0 J h q p)
    (e : C1 J l N) (v : C2 I l) :=
  GroupZPivot.Params (P1 P l c e) l.failed v

/-- All three pivot choices are finite data, not real or complex
parameters. -/
abbrev PivotData (I J : Type) (l : Layout L h q) (p N : ℕ) :=
  (R0 I q p × C0 J h q p) × ((R1 I l N × C1 J l N) × (R2 l × C2 I l))

abbrev Params (P : Type) (l : Layout L h q) (w : PivotData I J l p N) :=
  P2 P l w.1.2 w.2.1.2 w.2.2.2

def oldLift (l : Layout L h q) (w : PivotData I J l p N) (a : P) :
    Params P l w :=
  .inl (GroupNonbasisPivot.liftOld (K:=Coeff l) w.2.1.2 (firstLift w.1.2 a))

noncomputable def finalDen [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (w : PivotData I J l p N) : MvPolynomial (Params P l w) ℂ :=
  GroupZPivot.den (secondA A l w.1.2 w.2.1.2)
    (secondA B l w.1.2 w.2.1.2)
    (secondDen A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
    (secondNum A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
    l.basis l.failed w.2.2.1 w.2.2.2

noncomputable def finalNum [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (w : PivotData I J l p N) (a : L × (J ⊕ I)) :
    MvPolynomial (Params P l w) ℂ :=
  a.2.elim
    (fun j => GroupZPivot.yNum (secondA A l w.1.2 w.2.1.2)
      (secondA B l w.1.2 w.2.1.2)
      (secondNum A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
      l.basis l.failed w.2.2.1 w.2.2.2 a.1 j)
    (fun i => GroupZPivot.zNum (secondA A l w.1.2 w.2.1.2)
      (secondA B l w.1.2 w.2.1.2)
      (secondDen A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
      (secondNum A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
      l.basis l.failed w.2.2.1 w.2.2.2 a.1 i)

def actual (y : L → J → ℂ) (z : L → I → ℂ)
    (a : L × (J ⊕ I)) : ℂ := a.2.elim (y a.1) (z a.1)

noncomputable def firstPack (l : Layout L h q) (c : C0 J h q p)
    (x : P → ℂ) (a : Fin q × Fin h → ℂ) (y : L → J → ℂ) : P0 P c → ℂ :=
  KernelPivotChart.pack c (Sum.elim x a) (fun v => y (l.basis v.1) v.2)

set_option maxHeartbeats 1500000 in
/-- The actual complete chart recovers every original y and z of
one incident group when the chosen basis/failed-basis relations
are supplied. It uses the same original tensor specialization. -/
theorem covers_shared [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (x : P → ℂ) (a : Fin q × Fin h → ℂ) (b : ∀ t : Others l.basis,Coeff l t → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hA : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hB : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hrel : ∀ k : Fin q,Matrix.mulVec (fun i j => eval x (B i j))
      (y (l.basis (l.failedBasis k)))=fun i => ∑ t : Fin h,a (k,t)*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis t)) i)
    (hnon : ∀ r : Others l.basis,Matrix.mulVec (fun i j => eval x (A i j))
      (y r.val)=fun i => ∑ k,b r k*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis (basisAt l r k))) i)
    (hi : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k))))
    (hgood : ∀ r,r ∉ l.failed → Matrix.mulVec (fun i j => eval x (B i j))
      (y r) ∉ Submodule.span ℂ (Set.range (fun k : Fin h =>
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k)))))
    (hyz : ∀ k r,dotProduct (Matrix.mulVec (fun i j => eval x (A i j))
      (y (l.basis k))) (z r)=0)
    (hzz : ∀ r,dotProduct (Matrix.mulVec (fun i j => eval x (B i j)) (y r)) (z r)=0) :
    ∃ (w : PivotData I J l p N) (u : Params P l w → ℂ),
      (∀ t : P,u (oldLift l w t)=x t) ∧
      eval u (finalDen A B l w) ≠ 0 ∧
        ∀ v,eval u (finalNum A B l w v)=eval u (finalDen A B l w)*actual y z v := by
  classical
  obtain ⟨r,c,hD0,hY0⟩ := GroupBasisPivot.covers_basis A B l.failedBasis x a
    (fun k => y (l.basis k)) p hB hrel
  let x0 := firstPack l c x a y
  have hl0 : x0 ∘ firstLift c=x := rfl
  have he0 (T : I → J → MvPolynomial P ℂ) :
      (fun i j => eval x0 (firstA T c i j))=fun i j => eval x (T i j) := by
    funext i j
    simp only [firstA,eval_rename,hl0]
  have hrank0 : N ≤ Matrix.rank (fun i j => eval x0 (firstA A c i j)) := by
    rw [he0 A]
    exact hA
  have hnon0 : ∀ r : Others l.basis,
      Matrix.mulVec (fun i j => eval x0 (firstA A c i j)) (y r.val)=
      fun i => ∑ k,b r k*Matrix.mulVec (fun i j => eval x0 (firstA A c i j))
        (y (l.basis (basisAt l r k))) i := by
    simpa only [he0 A] using hnon
  obtain ⟨s,e,hD1,hB1,hN1⟩ := GroupNonbasisPivot.covers
    (firstA A c) (firstDen A B l r c) (firstNum A B l r c) (basisAt l)
    x0 b (fun k => y (l.basis k)) (fun t => y t.val)
    hD0 (fun k j => hY0 (k,j)) hrank0 hnon0
  let x1 := GroupNonbasisPivot.pack e x0 b (fun t => y t.val)
  have hl1 : x1 ∘ GroupNonbasisPivot.liftOld (K:=Coeff l) e=x0 := rfl
  have hY1 (i : L) (j : J) :
      eval x1 (secondNum A B l r c s e i j)=
        eval x1 (secondDen A B l r c s e)*y i j := by
    by_cases hh : i ∈ Set.range l.basis
    · simp only [secondNum,dif_pos hh]
      have H := hB1 (Classical.choose hh) j
      rw [Classical.choose_spec hh] at H
      exact H
    · simp only [secondNum,dif_neg hh]
      exact hN1 ⟨i,hh⟩ j
  have he1 (T : I → J → MvPolynomial P ℂ) :
      (fun i j => eval x1 (secondA T l c e i j))=fun i j => eval x (T i j) := by
    funext i j
    simp only [secondA,eval_rename,hl1]
    exact congrFun (congrFun (he0 T) i) j
  have hi1 : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x1 (secondA A l c e i j)) (y (l.basis k))) := by
    simpa only [he1 A] using hi
  have hg1 : ∀ t,t ∉ l.failed →
      Matrix.mulVec (fun i j => eval x1 (secondA B l c e i j)) (y t) ∉
        Submodule.span ℂ (Set.range (fun k : Fin h =>
          Matrix.mulVec (fun i j => eval x1 (secondA A l c e i j)) (y (l.basis k)))) := by
    simpa only [he1 A,he1 B] using hgood
  have hyz1 : ∀ k t,dotProduct
      (Matrix.mulVec (fun i j => eval x1 (secondA A l c e i j)) (y (l.basis k))) (z t)=0 := by
    simpa only [he1 A] using hyz
  have hzz1 : ∀ t,dotProduct
      (Matrix.mulVec (fun i j => eval x1 (secondA B l c e i j)) (y t)) (z t)=0 := by
    simpa only [he1 B] using hzz
  obtain ⟨s2,e2,hD2,hY2,hZ2⟩ := GroupZPivot.covers
    (secondA A l c e) (secondA B l c e) (secondDen A B l r c s e)
    (secondNum A B l r c s e) l.basis l.failed x1 y z
    hD1 hY1 hi1 hg1 hyz1 hzz1
  let w : PivotData I J l p N := ((r,c),((s,e),(s2,e2)))
  let u := ParallelAffinePivot.pack e2 x1 z
  refine ⟨w,u,?_,hD2,?_⟩
  · intro t
    rfl
  rintro ⟨i,j|j⟩
  · exact hY2 i j
  · exact hZ2 i j

theorem covers [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (x : P → ℂ) (a : Fin q × Fin h → ℂ) (b : ∀ t : Others l.basis,Coeff l t → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hA : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hB : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hrel : ∀ k : Fin q,Matrix.mulVec (fun i j => eval x (B i j))
      (y (l.basis (l.failedBasis k)))=fun i => ∑ t : Fin h,a (k,t)*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis t)) i)
    (hnon : ∀ r : Others l.basis,Matrix.mulVec (fun i j => eval x (A i j))
      (y r.val)=fun i => ∑ k,b r k*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis (basisAt l r k))) i)
    (hi : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k))))
    (hgood : ∀ r,r ∉ l.failed → Matrix.mulVec (fun i j => eval x (B i j))
      (y r) ∉ Submodule.span ℂ (Set.range (fun k : Fin h =>
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k)))))
    (hyz : ∀ k r,dotProduct (Matrix.mulVec (fun i j => eval x (A i j))
      (y (l.basis k))) (z r)=0)
    (hzz : ∀ r,dotProduct (Matrix.mulVec (fun i j => eval x (B i j)) (y r)) (z r)=0) :
    ∃ (w : PivotData I J l p N) (u : Params P l w → ℂ),
      eval u (finalDen A B l w) ≠ 0 ∧
        ∀ v,eval u (finalNum A B l w v)=eval u (finalDen A B l w)*actual y z v := by
  obtain ⟨w,u,_,hd,hn⟩ := covers_shared A B l x a b y z
    hA hB hrel hnon hi hgood hyz hzz
  exact ⟨w,u,hd,hn⟩


end ResearchVerification.Friedland.SquareH2.GroupChartComposition

end

-- ResearchVerification.Friedland.SquareH2.GroupLayoutSelection
section


/-! Select the finite layout required by the composed group chart
from the actual long factors, including the failed-label count.
This is not a generic independence assumption on the list Ay_i. -/

namespace ResearchVerification.Friedland.SquareH2.GroupLayoutSelection

open GroupBasisSelection GroupChartComposition Matrix
open scoped BigOperators

variable {L I J : Type} [Fintype L] [Fintype J]

noncomputable def failed (A B : Matrix I J ℂ) (y : L → J → ℂ) : Finset L := by
  classical
  exact Finset.univ.filter (fun l => B.mulVec (y l) ∈
    Submodule.span ℂ (Set.range (fun t : L => A.mulVec (y t))))

theorem mem_failed (A B : Matrix I J ℂ) (y : L → J → ℂ) (l : L) :
    l ∈ failed A B y ↔ B.mulVec (y l) ∈
      Submodule.span ℂ (Set.range (fun t : L => A.mulVec (y t))) := by
  classical
  simp [failed]

structure Witness (A B : Matrix I J ℂ) (y : L → J → ℂ) where
  h : ℕ
  q : ℕ
  layout : Layout L h q
  a : Fin q × Fin h → ℂ
  b : ∀ t : Others layout.basis,Coeff layout t → ℂ
  hBound : h ≤ Fintype.card L
  qBound : q ≤ h
  qFailed : q ≤ layout.failed.card
  outsideFailed : Nat.card {t : Others layout.basis // t.val ∈ layout.failed}
    = layout.failed.card-q
  indep : LinearIndependent ℂ (fun k : Fin h => A.mulVec (y (layout.basis k)))
  relation : ∀ k : Fin q,B.mulVec (y (layout.basis (layout.failedBasis k)))=
    fun i => ∑ t : Fin h,a (k,t)*A.mulVec (y (layout.basis t)) i
  nonbasis : ∀ r : Others layout.basis,A.mulVec (y r.val)=
    fun i => ∑ k,b r k*A.mulVec (y (layout.basis (basisAt layout r k))) i
  good : ∀ r,r ∉ layout.failed → B.mulVec (y r) ∉
    Submodule.span ℂ (Set.range (fun k : Fin h => A.mulVec (y (layout.basis k))))

/-- Every actual pair of slice maps has a suitable finite layout.
All coefficients are actual linear representations, not independent
vectors that are later asserted to be compatible. -/
theorem exists_witness (A B : Matrix I J ℂ) (y : L → J → ℂ) :
    Nonempty (Witness A B y) := by
  classical
  let v (l : L) := A.mulVec (y l)
  let S := failed A B y
  obtain ⟨s⟩ := exists_selected v S
  let h := s.large.card
  let q := s.small.card
  let l : Layout L h q :=
    ⟨labels s.large,smallToLarge v S s,S⟩
  let w : Fin h → I → ℂ := fun k => v (l.basis k)
  have hw : Set.range w=v '' (s.large : Set L) := by
    change Set.range (v ∘ labels s.large)=_
    rw [Set.range_comp,labels_range]
  have hspan : Submodule.span ℂ (Set.range w)=
      Submodule.span ℂ (Set.range v) := by
    rw [hw]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨t,_,rfl⟩
      exact Set.mem_range_self t
    · exact Submodule.span_le.mpr s.large_span
  have hi : LinearIndependent ℂ w := by
    have H : LinearIndependent ℂ (fun t : s.large => v t.val) := s.large_indep
    exact H.comp (labelEquiv s.large) (labelEquiv s.large).injective
  have hrel (k : Fin q) :
      ∃ a : Fin h → ℂ,B.mulVec (y (l.basis (l.failedBasis k)))=
        fun i => ∑ t : Fin h,a t*w t i := by
    have hlabel : l.basis (l.failedBasis k)=labels s.small k :=
      smallToLarge_apply v S s k
    have hm : l.basis (l.failedBasis k) ∈ S := by
      rw [hlabel]
      exact s.small_subset (labelEquiv s.small k).property
    have hmem : B.mulVec (y (l.basis (l.failedBasis k))) ∈
        Submodule.span ℂ (Set.range w) := by
      rw [hspan]
      exact (mem_failed A B y _).mp hm
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hmem
    refine ⟨a,?_⟩
    funext i
    simpa using (congrFun ha i).symm
  choose a ha using hrel
  have hn (r : Others l.basis) :
      ∃ b : Coeff l r → ℂ,v r.val=fun i =>
        ∑ k,b k*w (basisAt l r k) i := by
    let wr : Coeff l r → I → ℂ := fun k => w (basisAt l r k)
    have hmem : v r.val ∈ Submodule.span ℂ (Set.range wr) := by
      by_cases hr : r.val ∈ S
      · have hsub : v '' (s.small : Set L) ⊆ Set.range wr := by
          rintro _ ⟨t,ht,rfl⟩
          have ht' : t ∈ Set.range (labels s.small) := by
            rw [labels_range]
            exact ht
          obtain ⟨k,hk⟩ := ht'
          let k' : Coeff l r := Fin.cast
            (by change q=coeffCount l r; simp [coeffCount,l,hr]) k
          refine ⟨k',?_⟩
          have hb : basisAt l r k'=l.failedBasis k := by
            simp [basisAt,coeffCount,l,hr,k']
            apply Fin.ext
            rfl
          change v (l.basis (basisAt l r k'))=v t
          rw [hb,show l.basis (l.failedBasis k)=labels s.small k from
            smallToLarge_apply v S s k,hk]
        exact (Submodule.span_mono hsub) (s.small_span ⟨r.val,hr,rfl⟩)
      · have hsub : v '' (s.large : Set L) ⊆ Set.range wr := by
          rintro _ ⟨t,ht,rfl⟩
          have ht' : t ∈ Set.range (labels s.large) := by
            rw [labels_range]
            exact ht
          obtain ⟨k,hk⟩ := ht'
          let k' : Coeff l r := Fin.cast
            (by change h=coeffCount l r; simp [coeffCount,l,hr]) k
          refine ⟨k',?_⟩
          have hb : basisAt l r k'=k := by
            simp [basisAt,coeffCount,l,hr,k']
            apply Fin.ext
            rfl
          change v (l.basis (basisAt l r k'))=v t
          rw [hb]
          exact congrArg v hk
        exact (Submodule.span_mono hsub) (s.large_span (Set.mem_range_self r.val))
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hmem
    refine ⟨b,?_⟩
    funext i
    simpa [wr] using (congrFun hb i).symm
  choose b hb using hn
  have houtside (t : L) : t ∉ Set.range l.basis ↔ t ∉ s.large := by
    change t ∉ Set.range (labels s.large) ↔ _
    rw [labels_range]
    rfl
  let F := {r : Others l.basis // r.val ∈ l.failed}
  let e : F ≃ (S \ s.small : Finset L) := {
    toFun := fun r => ⟨r.val.val,Finset.mem_sdiff.mpr
      ⟨r.property,fun H => (houtside r.val.val).mp r.val.property (s.nested H)⟩⟩
    invFun := fun r => ⟨⟨r.val,(houtside r.val).mpr (fun H =>
      (Finset.mem_sdiff.mp r.property).2
        ((s.exact_failed r.val H).mp (Finset.mem_sdiff.mp r.property).1))⟩,
      (Finset.mem_sdiff.mp r.property).1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcount : Nat.card F=S.card-q := by
    calc
      Nat.card F=Nat.card (S \ s.small : Finset L) := Nat.card_congr e
      _ = (S \ s.small).card := by
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      _ = _ := Finset.card_sdiff_of_subset s.small_subset
  refine ⟨⟨h,q,l,fun k => a k.1 k.2,b,Finset.card_le_univ _,
    Finset.card_le_card s.nested,Finset.card_le_card s.small_subset,
    hcount,hi,?_,?_,?_⟩⟩
  · intro k
    exact ha k
  · intro r
    exact hb r
  · intro r hr H
    apply hr
    apply (mem_failed A B y r).mpr
    change B.mulVec (y r) ∈ Submodule.span ℂ (Set.range v)
    rwa [← hspan]


end ResearchVerification.Friedland.SquareH2.GroupLayoutSelection

end

-- ResearchVerification.Friedland.SquareH2.GroupChartCover
section



/-! Complete finite chart interface for one actual sharp coupled
pair group. Its private parameter cost is at most
g(m+n)-g(g+1). The original family variables occur only once.
The last theorem excludes one group when the old parameter
dimension is strictly smaller than g(g+1); combining disjoint
groups on a shared tensor domain is the next assembly interface. -/

namespace ResearchVerification.Friedland.SquareH2.GroupChartCover

open MvPolynomial Matrix GroupChartComposition
open scoped BigOperators

variable {P I J L : Type} {h q N p : ℕ}

open scoped Classical in
theorem sum_ite_card {T : Type} [Fintype T] (F : T → Prop) [DecidablePred F] (a b : ℕ) :
    (∑ t : T,if F t then a else b)=
      Nat.card {t : T // F t}*a+
        (Fintype.card T-Nat.card {t : T // F t})*b := by
  classical
  let S := Finset.univ.filter F
  let E : (S : Type) ≃ {t : T // F t} := {
    toFun := fun t => ⟨t.val,(Finset.mem_filter.mp t.property).2⟩
    invFun := fun t => ⟨t.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc : S.card=Nat.card {t : T // F t} := by
    calc
      S.card=Nat.card (S : Type) := by simp [Nat.card_eq_fintype_card]
      _ = _ := Nat.card_congr E
  have hsum := Finset.card_filter_add_card_filter_not (s:=Finset.univ) F
  change S.card+(Finset.univ.filter (fun t => ¬ F t)).card=Fintype.card T at hsum
  have hcomp : (Finset.univ.filter (fun t => ¬ F t)).card=
      Fintype.card T-Nat.card {t : T // F t} := by omega
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change S.card*a+(Finset.univ.filter (fun t => ¬ F t)).card*b=_
  rw [hc,hcomp]

open scoped Classical in
theorem others_card [Fintype L] (l : Layout L h q) :
    Fintype.card (Others l.basis)=Fintype.card L-h :=
  MultiRadialFiniteCover.outside_card l.basis

open scoped Classical in
theorem coeff_card [Fintype L] (l : Layout L h q)
    (hf : Nat.card {r : Others l.basis // r.val ∈ l.failed}=l.failed.card-q) :
    (∑ r : Others l.basis,Fintype.card (Coeff l r))=
      (l.failed.card-q)*q+(Fintype.card L-h-(l.failed.card-q))*h := by
  classical
  have H (r : Others l.basis) : Fintype.card (Coeff l r)=
      if r.val ∈ l.failed then q else h := by
    change Fintype.card (Fin (coeffCount l r))=_
    rw [Fintype.card_fin]
    by_cases hr : r.val ∈ l.failed <;> simp [coeffCount,hr]
  calc
    _ = ∑ r : Others l.basis,if r.val ∈ l.failed then q else h :=
      Finset.sum_congr rfl (fun r _ => H r)
    _ = _ := by
      have hh := sum_ite_card (fun r : Others l.basis => r.val ∈ l.failed) q h
      rw [hf,others_card] at hh
      exact hh

open scoped Classical in
theorem z_card [Fintype L] [Fintype I] (l : Layout L h q) :
    (∑ r : L,(Fintype.card I-GroupZPivot.count (h:=h) l.failed r))=
      l.failed.card*(Fintype.card I-h)+
        (Fintype.card L-l.failed.card)*(Fintype.card I-(h+1)) := by
  classical
  have H (r : L) : Fintype.card I-GroupZPivot.count (h:=h) l.failed r=
      if r ∈ l.failed then Fintype.card I-h else Fintype.card I-(h+1) := by
    by_cases hr : r ∈ l.failed <;> simp [GroupZPivot.count,hr]
  have hc : Nat.card {r : L // r ∈ l.failed}=l.failed.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  calc
    _ = ∑ r : L,if r ∈ l.failed then Fintype.card I-h else Fintype.card I-(h+1) :=
      Finset.sum_congr rfl (fun r _ => H r)
    _ = _ := by
      have hh := sum_ite_card (fun r : L => r ∈ l.failed)
        (Fintype.card I-h) (Fintype.card I-(h+1))
      rw [hc] at hh
      exact hh

set_option maxHeartbeats 1500000 in
open scoped Classical in
theorem param_card [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (l : Layout L h q) (w : PivotData I J l p N)
    (hf : Nat.card {r : Others l.basis // r.val ∈ l.failed}=l.failed.card-q) :
    Nat.card (Params P l w)=GroupParameterBudget.cost (Fintype.card P)
      (Fintype.card L) (Fintype.card J) (Fintype.card I) N p h q l.failed.card := by
  classical
  have h0 := GroupBasisPivot.param_card (P:=P) w.1.2
  have h1 := GroupNonbasisPivot.param_card (P:=P0 P w.1.2) (K:=Coeff l) w.2.1.2
  have h2 := GroupZPivot.param_card (P:=P1 P l w.1.2 w.2.1.2) l.failed w.2.2.2
  have H0 : Nat.card (P0 P w.1.2)=Fintype.card P+q*h+
      (h*Fintype.card J-q*p) := h0
  have H1 : Nat.card (P1 P l w.1.2 w.2.1.2)=
      Nat.card (P0 P w.1.2)+(∑ r : Others l.basis,Fintype.card (Coeff l r))+
        Fintype.card (Others l.basis)*(Fintype.card J-N) := by
    simpa only [← Nat.card_eq_fintype_card] using h1
  have H2 : Nat.card (Params P l w)=
      Nat.card (P1 P l w.1.2 w.2.1.2)+
        ∑ r : L,(Fintype.card I-GroupZPivot.count (h:=h) l.failed r) := by
    simpa only [← Nat.card_eq_fintype_card] using h2
  rw [H2,H1,H0,coeff_card l hf,z_card l,others_card]
  unfold GroupParameterBudget.cost
  ring

noncomputable instance layoutFintype [Fintype L] : Fintype (Layout L h q) := by
  classical
  let f (l : Layout L h q) := (l.basis,l.failedBasis,l.failed)
  have hf : Function.Injective f := by
    intro a b H
    cases a
    cases b
    simp only [f,Prod.mk.injEq] at H
    obtain ⟨rfl,rfl,rfl⟩ := H
    rfl
  let : Finite (Layout L h q) := Finite.of_injective f hf
  exact Fintype.ofFinite _

abbrev Pattern (L I J : Type) [Fintype L] (N p : ℕ) :=
  Σ h : Fin (Fintype.card L+1),Σ q : Fin (Fintype.card L+1),
    Σ l : Layout L h.val q.val,PivotData I J l p N

abbrev Param (P : Type) [Fintype L] (w : Pattern L I J N p) :=
  Params P w.2.2.1 w.2.2.2

noncomputable instance paramFintype [Fintype P] [Fintype L] [Fintype J] [Fintype I]
    (w : Pattern L I J N p) : Fintype (Param P w) := by
  classical
  exact Fintype.ofFinite _

noncomputable def den [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p) :
    MvPolynomial (Param P w) ℂ :=
  finalDen A B w.2.2.1 w.2.2.2

noncomputable def num [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p)
    (v : L × (J ⊕ I)) : MvPolynomial (Param P w) ℂ :=
  finalNum A B w.2.2.1 w.2.2.2 v

/-- The literal coupled equations on all pairs of labels. -/
def Incident [Fintype I] [Fintype J] (A B : Matrix I J ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ) : Prop :=
  (∀ i j,dotProduct (A.mulVec (y i)) (z j)=0) ∧
    (∀ i,dotProduct (B.mulVec (y i)) (z i)=0)

set_option maxHeartbeats 2000000 in
/-- Actual group coverage, including the finite choice of every
basis label and minor and the exact parameter bound. -/
theorem covers_shared [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (x : P → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hg : 2 ≤ Fintype.card L)
    (hN : 2*Fintype.card L-1 ≤ N) (hp : Fintype.card L+1 ≤ p)
    (ha : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hb : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hi : Incident (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) y z) :
    ∃ (w : Pattern L I J N p) (u : Param P w → ℂ),
      Nat.card (Param P w)+Fintype.card L*(Fintype.card L+1) ≤
        Fintype.card P+Fintype.card L*(Fintype.card J+Fintype.card I) ∧
      (∀ t : P,u (GroupChartComposition.oldLift w.2.2.1 w.2.2.2 t)=x t) ∧
      eval u (den A B w) ≠ 0 ∧
        ∀ v,eval u (num A B w v)=eval u (den A B w)*actual y z v := by
  classical
  let A₀ : Matrix I J ℂ := fun i j => eval x (A i j)
  let B₀ : Matrix I J ℂ := fun i j => eval x (B i j)
  obtain ⟨s⟩ := GroupLayoutSelection.exists_witness A₀ B₀ y
  obtain ⟨w,u,hX,hD,hnum⟩ := GroupChartComposition.covers_shared A B s.layout x s.a s.b y z
    ha hb s.relation s.nonbasis s.indep s.good
    (fun i j => hi.1 (s.layout.basis i) j) hi.2
  let W : Pattern L I J N p :=
    ⟨⟨s.h,Nat.lt_succ_of_le s.hBound⟩,
      ⟨s.q,Nat.lt_succ_of_le (s.qBound.trans s.hBound)⟩,s.layout,w⟩
  refine ⟨W,u,?_,hX,hD,hnum⟩
  change Nat.card (Params P s.layout w)+_ ≤ _
  rw [param_card s.layout w s.outsideFailed]
  have hNm : N ≤ Fintype.card J := ha.trans (Matrix.rank_le_card_width A₀)
  have hNn : N ≤ Fintype.card I := ha.trans (Matrix.rank_le_card_height A₀)
  have hpm : p ≤ Fintype.card J := (hb 0).trans (Matrix.rank_le_card_width _)
  have hfail : s.layout.failed.card-s.q ≤ Fintype.card L-s.h := by
    have H : Nat.card {r : Others s.layout.basis // r.val ∈ s.layout.failed} ≤
        Nat.card (Others s.layout.basis) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [s.outsideFailed,Nat.card_eq_fintype_card,others_card] at H
    exact H
  exact GroupParameterBudget.cost_bound _ _ _ _ _ _ _ _ _ hg s.hBound s.qBound
    s.qFailed (Finset.card_le_univ _) hfail hN hNm hNn hp hpm

theorem covers [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (x : P → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hg : 2 ≤ Fintype.card L)
    (hN : 2*Fintype.card L-1 ≤ N) (hp : Fintype.card L+1 ≤ p)
    (ha : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hb : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hi : Incident (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) y z) :
    ∃ (w : Pattern L I J N p) (u : Param P w → ℂ),
      Nat.card (Param P w)+Fintype.card L*(Fintype.card L+1) ≤
        Fintype.card P+Fintype.card L*(Fintype.card J+Fintype.card I) ∧
      eval u (den A B w) ≠ 0 ∧
        ∀ v,eval u (num A B w v)=eval u (den A B w)*actual y z v := by
  obtain ⟨w,u,hc,_,hD,hn⟩ := covers_shared A B x y z hg hN hp ha hb hi
  exact ⟨w,u,hc,hD,hn⟩

noncomputable def output [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p)
    (v : L × (J ⊕ I)) : Localization.Away (den A B w) :=
  algebraMap (MvPolynomial (Param P w) ℂ) (Localization.Away (den A B w))
      (num A B w v)*IsLocalization.Away.invSelf (den A B w)

theorem output_recovers [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p)
    (u : Param P w → ℂ) (hD : eval u (den A B w) ≠ 0)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hn : ∀ v,eval u (num A B w v)=eval u (den A B w)*actual y z v) :
    (fun v => RationalIncidence.specialize (den A B w) u hD (output A B w v))=
      actual y z := by
  funext v
  have h := congrArg (RationalIncidence.specialize (den A B w) u hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away (den A B w)) (den A B w))
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_one] at h
  simp only [output,map_mul,ScalarRadialIncidence.specialize_poly,hn]
  calc
    _ = actual y z v*(eval u (den A B w)*
        RationalIncidence.specialize (den A B w) u hD
          (IsLocalization.Away.invSelf (den A B w))) := by ring
    _ = _ := by rw [h,mul_one]

set_option maxHeartbeats 2000000 in
/-- One nonzero polynomial excludes all actual coupled-group
incidences under the exact strict parameter deficit. -/
theorem exclusion [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (N p : ℕ)
    (hg : 2 ≤ Fintype.card L) (hN : 2*Fintype.card L-1 ≤ N)
    (hp : Fintype.card L+1 ≤ p)
    (hbudget : Fintype.card P < Fintype.card L*(Fintype.card L+1)) :
    ∃ Q : MvPolynomial (L × (J ⊕ I)) ℂ,Q ≠ 0 ∧
      ∀ (x : P → ℂ) (y : L → J → ℂ) (z : L → I → ℂ),
        N ≤ Matrix.rank (fun i j => eval x (A i j)) →
        (∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j))) →
        Incident (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) y z →
        eval (actual y z) Q=0 := by
  classical
  let K := {w : Pattern L I J N p // den A B w ≠ 0 ∧
    Nat.card (Param P w) < Fintype.card (L × (J ⊕ I))}
  let : Fintype K := Fintype.ofFinite _
  let I₀ (w : K) := Param P w.val
  let : ∀ w : K,Fintype (I₀ w) := fun w => paramFintype w.val
  obtain ⟨Q,hQ,hzero⟩ := RationalIncidence.finite_chart_relation I₀
    (fun w => den A B w.val) (fun w => w.property.1)
    (fun w => output A B w.val) (fun w => by
      rw [← Nat.card_eq_fintype_card]
      exact w.property.2)
  refine ⟨Q,hQ,?_⟩
  intro x y z ha hb hi
  obtain ⟨w,u,hc,hD,hn⟩ := covers A B x y z hg hN hp ha hb hi
  have hd : den A B w ≠ 0 := by
    intro hz
    apply hD
    rw [hz,map_zero]
  have hlt : Nat.card (Param P w) < Fintype.card (L × (J ⊕ I)) := by
    rw [Fintype.card_prod,Fintype.card_sum]
    omega
  let k : K := ⟨w,hd,hlt⟩
  have H := hzero k u hD
  change eval (fun v => RationalIncidence.specialize (den A B w) u hD
      (output A B w v)) Q=0 at H
  rwa [output_recovers A B w u hD y z hn] at H


end ResearchVerification.Friedland.SquareH2.GroupChartCover

end

-- ResearchVerification.Friedland.PairOwnActual
section



/-! Connect the normalized two-plane coordinate space to the literal
three tangent arms at the actual own points. The equivalence includes
every long-arm variation, not only sampled coordinate equations. -/

namespace ResearchVerification.Friedland.PairOwnActual

open PairOwnConormal GroupedCollisionGlue EvenBorderWitness
open scoped BigOperators

variable {I U : Type} [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq U]

def ownX (t : I → ℂ) (i : I) (s : Fin 2) : ℂ :=
  if s=0 then 1 else t i

noncomputable def ownY (i : I) : Axis I U → ℂ := unit (.inl i)

theorem eval_units (F : Tensor I U) (u : Fin 2 → ℂ)
    (j k : Axis I U) :
    eval3 F u (unit j) (unit k)=∑ s,u s*F (s,j,k) := by
  rw [OddBorderWitness.eval_second]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  simp [unit,mul_ite]

theorem eval_own_left (F : Tensor I U) (t : I → ℂ) (i : I)
    (v : Axis I U → ℂ) :
    eval3 F (ownX t i) v (ownY i)=
      ∑ j,v j*(F (0,j,.inl i)+t i*F (1,j,.inl i)) := by
  rw [ownY,OddBorderWitness.eval_third,Fin.sum_univ_two]
  simp only [ownX,if_true,Fin.isValue,one_mul,show (1:Fin 2) ≠ 0 by decide,if_false]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_own_right (F : Tensor I U) (t : I → ℂ) (i : I)
    (w : Axis I U → ℂ) :
    eval3 F (ownX t i) (ownY i) w=
      ∑ k,w k*(F (0,.inl i,k)+t i*F (1,.inl i,k)) := by
  rw [ownY,OddBorderWitness.eval_second,Fin.sum_univ_two]
  simp only [ownX,if_true,Fin.isValue,one_mul,show (1:Fin 2) ≠ 0 by decide,if_false]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The actual normalized conormal equations are exactly the
previously proved coordinate normal-form conditions. -/
theorem conditions_iff (t : I → ℂ) (F : Tensor I U) :
    Conditions t F ↔ Conormal (ownX t) (ownY (U:=U)) ownY F := by
  constructor
  · rintro ⟨hd,hrow,hcol⟩
    refine ⟨?_,?_,?_⟩
    · intro i u
      rw [ownY,eval_units]
      simp [hd]
    · intro i v
      rw [eval_own_left]
      simp [hcol]
    · intro i w
      rw [eval_own_right]
      simp [hrow]
  · rintro ⟨hrad,hleft,hright⟩
    refine ⟨?_,?_,?_⟩
    · intro i s
      have H := hrad i (unit s)
      rw [ownY,eval_units] at H
      simpa [unit,ite_mul] using H
    · intro i k
      have H := hright i (unit k)
      rw [eval_own_right] at H
      simpa [unit,ite_mul] using H
    · intro j i
      have H := hleft i (unit j)
      rw [eval_own_left] at H
      simpa [unit,ite_mul] using H


end ResearchVerification.Friedland.PairOwnActual

end

-- ResearchVerification.Friedland.SquareH2.PairLocalRealization
section





/-! The actual local pair witness in the common global parameter
space. Own labels, external labels and outgoing labels partition
the original point set. All factors are assigned to original
labels, and no extra radial pair is introduced. The sender
direction can be fixed to the first coordinate unit in every
outgoing group, and the other basis direction to the second. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalRealization

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank
open GroupedCollisionGlue GroupedPolynomialAssembly PairOwnActual
open scoped BigOperators Classical

variable {I J R G K U E O : Type} {L : O → Type}

abbrev Labels (K E : Type) (L : O → Type) := K ⊕ (E ⊕ (Σ o,L o))

def own (e : Labels K E L ≃ R) (i : K) : R := e (.inl i)
def external (e : Labels K E L ≃ R) (i : E) : R := e (.inr (.inl i))
def outgoing (e : Labels K E L ≃ R) (o : O) (i : L o) : R :=
  e (.inr (.inr ⟨o,i⟩))

noncomputable def dir (s : Fin 2) : Fin 2 → ℂ :=
  EvenBorderWitness.unit s

theorem dir_zero_nonzero : dir 0 ≠ 0 := by
  intro h
  have H := congrFun h (0 : Fin 2)
  simp [dir,EvenBorderWitness.unit] at H

theorem dir_pencil (c : ℂ) : (fun l => dir 1 l-c*dir 0 l) ≠ 0 := by
  intro h
  have H := congrFun h (1 : Fin 2)
  norm_num [dir,EvenBorderWitness.unit] at H

noncomputable def recvSlope (label : Labels K E L ≃ R) (group : R → G)
    (t : K → ℂ) (g : G) : ℂ := by
  classical
  exact if h : ∃ i,group (own label i)=g then t (Classical.choose h) else 0

theorem recv_own (label : Labels K E L ≃ R) (group : R → G) (t : K → ℂ)
    (ht : ∀ i j,group (own label i)=group (own label j) → t i=t j) (i : K) :
    recvSlope label group t (group (own label i))=t i := by
  classical
  have H : ∃ j,group (own label j)=group (own label i) := ⟨i,rfl⟩
  simp only [recvSlope,dif_pos H]
  exact ht _ _ (Classical.choose_spec H)

theorem dot_eq_eval [Fintype K] [Fintype U] (F : Tensor K U)
    (s : Fin 2) (y z : Axis K U → ℂ) :
    dotProduct ((MultiRadialSelection.combination (fun l i j => F (l,i,j))
      (dir s)).mulVec y) z=eval3 F (dir s) y z := by
  classical
  have H : MultiRadialSelection.combination (fun l i j => F (l,i,j)) (dir s)=
      (fun j i => F (s,i,j)) := by
    ext j i
    simp [MultiRadialSelection.combination,dir,EvenBorderWitness.unit,ite_mul]
  rw [H]
  change (∑ j : Axis K U,(∑ i : Axis K U,F (s,i,j)*y i)*z j)=_
  rw [show dir s=EvenBorderWitness.unit s from rfl,EvenBorderWitness.eval_first]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem eval_difference [Fintype K] [Fintype U]
    (F : Tensor K U) (d : Fin 2 → ℂ) (y z : Axis K U → ℂ) (a b : ℂ) :
    eval3 F (fun l => a*d l-b*d l) y z=(a-b)*eval3 F d y z := by
  unfold eval3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 2000000 in
/-- Turn the normalized pair detector into an ACTUAL global local
matrix witness. The group equality and distinct sender scales
are exactly those of the original collision construction. -/
theorem realize [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [Fintype U] [Fintype E] [Fintype O] [∀ o,Fintype (L o)]
    (block : I → ℕ) (owner : R → ℕ) (group : R → G) (scale : R → ℂ)
    (b : ℕ) (first : Fin 2 ≃ {i : I // block i=b}) (axis : Axis K U ≃ J)
    (label : Labels K E L ≃ R) (t : K → ℂ)
    (hown : ∀ i,owner (own label i)=b)
    (hout : ∀ o (i : L o),owner (outgoing label o i)=b+1)
    (hgroup : ∀ o (i j : L o),group (outgoing label o i)=group (outgoing label o j))
    (hscale : Function.Injective scale)
    (hslopes : ∀ i j,group (own label i)=group (own label j) → t i=t j)
    (hdet : ∃ (v : Points K U E → ℂ) (y z : ∀ o,L o → Axis K U → ℂ),
      ∀ F : Tensor K U,Conditions t F → Radial v F →
        (∀ o,GroupChartCover.Incident
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (dir 0))
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (dir 1))
          (y o) (z o)) → F=0) :
    ∃ v : P I J J R G → ℂ,
      Function.Surjective ((localMatrix (J:=J) (C:=J)
        block owner group scale b).map (eval v)).mulVec := by
  classical
  obtain ⟨v,y,z,hkill⟩ := hdet
  let Y (q : R) (i : Axis K U) : ℂ :=
    match label.symm q with
    | .inl j => ownY (U:=U) j i
    | .inr (.inl j) => v (j,.inl i)
    | .inr (.inr j) => y j.1 j.2 i
  let Z (q : R) (i : Axis K U) : ℂ :=
    match label.symm q with
    | .inl j => ownY (U:=U) j i
    | .inr (.inl j) => v (j,.inr i)
    | .inr (.inr j) => z j.1 j.2 i
  let w : P I J J R G → ℂ := fun q => match q with
    | .inl (.inl (g,i)) => if hi : block i=b then
        ownX (recvSlope label group t) g (first.symm ⟨i,hi⟩) else 0
    | .inl (.inr (_,i)) => if hi : block i=b then dir 0 (first.symm ⟨i,hi⟩) else 0
    | .inr (q,.inl j) => Y q (axis.symm j)
    | .inr (q,.inr j) => Z q (axis.symm j)
  let X (q : R) (l : Fin 2) := eval w (xp block owner group scale q (first l).val)
  have hY (q : R) : (fun i => eval w (yp q (axis i)))=Y q := by
    funext i
    simp [yp,w]
  have hZ (q : R) : (fun i => eval w (zp q (axis i)))=Z q := by
    funext i
    simp [zp,w]
  have hXown (i : K) : X (own label i)=ownX t i := by
    funext l
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hown i,hb,w,H,ownX,recv_own label group t hslopes i]
  have hXout (o : O) (i : L o) (l : Fin 2) :
      X (outgoing label o i) l=scale (outgoing label o i)*dir 0 l := by
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hout o i,hb,w,H]
  have hYown (i : K) : Y (own label i)=ownY (U:=U) i := by
    funext j
    simp [Y,own]
  have hZown (i : K) : Z (own label i)=ownY (U:=U) i := by
    funext j
    simp [Z,own]
  have hYext (i : E) : Y (external label i)=fun j => v (i,.inl j) := by
    funext j
    simp [Y,external]
  have hZext (i : E) : Z (external label i)=fun j => v (i,.inr j) := by
    funext j
    simp [Z,external]
  have hYout (o : O) (i : L o) : Y (outgoing label o i)=y o i := by
    funext j
    simp [Y,outgoing]
  have hZout (o : O) (i : L o) : Z (outgoing label o i)=z o i := by
    funext j
    simp [Z,outgoing]
  refine ⟨w,ActualLocalMatrixBridge.surj block owner group scale b first axis w ?_⟩
  change ActualLocalMatrixBridge.Test owner group b X
    (fun q i => eval w (yp q (axis i))) (fun q i => eval w (zp q (axis i)))
  have hYY : (fun q i => eval w (yp q (axis i)))=Y := funext hY
  have hZZ : (fun q i => eval w (zp q (axis i)))=Z := funext hZ
  rw [hYY,hZZ]
  intro F hrad hlocal hcross
  have hF : Conditions t F := by
    apply (PairOwnActual.conditions_iff t F).mpr
    constructor
    · intro i d
      simpa only [hYown,hZown] using hrad (own label i) d
    · constructor
      · intro i d
        simpa only [hXown,hZown] using (hlocal (own label i) (hown i)).1 d
      · intro i d
        simpa only [hXown,hYown] using (hlocal (own label i) (hown i)).2 d
  have hR : Radial v F := by
    intro i l
    have H := hrad (external label i) (EvenBorderWitness.unit l)
    rw [hYext,hZext,EvenBorderWitness.eval_first] at H
    exact H
  apply hkill F hF hR
  intro o
  constructor
  · intro i j
    rw [dot_eq_eval]
    by_cases hij : i=j
    · subst j
      simpa only [hYout,hZout] using hrad (outgoing label o i) (dir 0)
    · have hl : outgoing label o j ≠ outgoing label o i := by
        intro H
        have H' := label.injective H
        apply hij
        have h' : (⟨o,j⟩ : Σ r,L r)=⟨o,i⟩ :=
          Sum.inr.inj (Sum.inr.inj H')
        have hj : j=i := by
          injection h'
        exact hj.symm
      have H := hcross (outgoing label o j) (outgoing label o i)
        (hout o j) (hout o i) (hgroup o j i)
      simp only [hYout,hZout,hXout,eval_difference] at H
      exact (mul_eq_zero.mp H).resolve_left
        (sub_ne_zero.mpr (fun he => hl (hscale he)))
  · intro i
    rw [dot_eq_eval]
    simpa only [hYout,hZout] using hrad (outgoing label o i) (dir 1)

/-- The precise final bounded-grid endpoint after all actual local
witnesses have been realized. The unproved schedule-existence
premise remains explicit. -/
theorem bounded_of_local_witnesses (a m n : ℕ)
    (block : Fin a → ℕ) (owner : Fin (SquareWidthAnchors.expected a m) → ℕ)
    (group : Fin (SquareWidthAnchors.expected a m) → G)
    (scale : Fin (SquareWidthAnchors.expected a m) → ℂ)
    (hb : ∀ i,block i<n)
    (hlocal : ∀ b : Fin n,∃ v : P (Fin a) (Fin m) (Fin m)
      (Fin (SquareWidthAnchors.expected a m)) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block owner group scale b.val).map (eval v)).mulVec) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply GenericSquareGrowth.bounded_of_spans
  exact GroupedPolynomialAssembly.assemble n block owner group scale hb hlocal


end ResearchVerification.Friedland.SquareH2.PairLocalRealization

end

