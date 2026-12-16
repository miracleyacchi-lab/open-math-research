import AxialMarks40
import ActualHessian38
import HessianAggregate38

/-! Two axial tests, applied to the same common preimage and to the
true support of the lifted tangent at each label. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r p H M n v : ℕ}

def transpose40 (a b : ℕ) : Pair31 b a →ₗ[ℂ] Pair31 a b where
  toFun y j k := y k j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def left40 (z : Marks25 r a b → ℂ) (i : Fin r) :
    (Fin a → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun x j k := z (i,.inr j) * x k
  map_add' x y := by funext j k;simp [mul_add]
  map_smul' s x := by funext j k;simp;ring

def LeftTest40 (p : ℕ) (z : Marks25 r a b → ℂ) : Prop :=
  ∀ (t : Fin p ↪ Fin r) (S : Submodule ℂ (Pair31 a b)), (∀ i, Radial25 z i ∈ S) →
    p*a + (r-p) ≤ finrank ℂ S +
      ∑ i, finrank ℂ (LinearMap.range (S.mkQ.comp (left40 z (t i))))

theorem left_test40 (hp : p≤b) (hN : r-p≤(b-p)*a) :
    Contact.Generic (LeftTest40 (r:=r) (a:=a) (b:=b) p) := by
  let f : Marks25 r b a ≃ Marks25 r a b := Equiv.prodCongr (Equiv.refl _) (Equiv.sumComm _ _)
  have hg : Contact.Generic (fun z : Marks25 r a b → ℂ => AxisTest40 p (z ∘ f)) := by
    obtain ⟨q,hq,h⟩ := right_test40 hp hN
    refine ⟨rename f q,?_,?_⟩
    · intro he
      exact hq ((rename_injective _ f.injective) (by simpa using he))
    · intro x hx
      apply h
      simpa only [eval_rename] using hx
  apply hg.mono
  intro z hz t S hR
  let J := transpose40 a b
  let Q := S.comap J
  have h₁ (i) : Radial25 (z ∘ f) i ∈ Q := by
    apply Submodule.mem_comap.mpr
    have he : J (Radial25 (z ∘ f) i)=Radial25 z i := by
      funext j k
      exact mul_comm _ _
    rw [he]
    exact hR i
  have h₂ : finrank ℂ Q ≤ finrank ℂ S := by
    let T := (J.comp Q.subtype).codRestrict S (fun q => q.property)
    apply LinearMap.finrank_le_finrank_of_injective (show Function.Injective T from ?_)
    intro x y he
    apply Subtype.ext
    funext k j
    exact congrFun (congrFun (congrArg (fun q : S => q.val) he) j) k
  have h₃ (i) :
      finrank ℂ (LinearMap.range (Q.mkQ.comp (right40 (z ∘ f) i))) =
        finrank ℂ (LinearMap.range (S.mkQ.comp (left40 z i))) := by
    let F := Q.mkQ.comp (right40 (z ∘ f) i)
    let G := S.mkQ.comp (left40 z i)
    have hh : LinearMap.ker F = LinearMap.ker G := by
      ext x
      have he : J (right40 (z ∘ f) i x) = left40 z i x := by
        funext j k
        exact mul_comm _ _
      unfold F G
      rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,
        LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
      change J (right40 (z ∘ f) i x) ∈ S ↔ left40 z i x ∈ S
      rw [he]
    have hF := F.finrank_range_add_finrank_ker
    have hG := G.finrank_range_add_finrank_ker
    rw [hh] at hF
    exact Nat.add_right_cancel (hF.trans hG.symm)
  have hh := hz t Q h₁
  simp_rw [h₃] at hh
  exact hh.trans (Nat.add_le_add_right h₂ _)

abbrev PVec40 (a b : ℕ) := (Fin a ⊕ Fin b → ℂ)
def first40 (P : Submodule ℂ (PVec40 a b)) : P →ₗ[ℂ] (Fin a → ℂ) :=
  LinearMap.pi fun j => (LinearMap.proj (.inl j)).comp P.subtype
def second40 (P : Submodule ℂ (PVec40 a b)) : P →ₗ[ℂ] (Fin b → ℂ) :=
  LinearMap.pi fun j => (LinearMap.proj (.inr j)).comp P.subtype

theorem axis_cost40 (P : Submodule ℂ (PVec40 a b))
    (S : Submodule ℂ (Pair31 a b)) (g : (Fin n → ℂ) →ₗ[ℂ] Pair31 a b)
    (A : P →ₗ[ℂ] (Fin v → ℂ)) (B : P →ₗ[ℂ] (Fin n → ℂ))
    (hm : finrank ℂ P = M+2)
    (hs : ∀ x ∈ LinearMap.ker A, g (B x) ∈ S)
    (hi : ∀ x ∈ LinearMap.ker A, B x = 0 → x = 0) :
    M+2 + finrank ℂ (LinearMap.range (S.mkQ.comp g)) ≤ n + finrank ℂ (LinearMap.range A) := by
  let G := S.mkQ.comp g
  let T : LinearMap.ker A →ₗ[ℂ] LinearMap.ker G :=
    (B.comp (LinearMap.ker A).subtype).codRestrict (LinearMap.ker G)
      (fun x => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero S).mpr (hs x x.property)))
  have hT : Function.Injective T := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine hi (x.val-y.val) ((LinearMap.ker A).sub_mem x.property y.property) ?_
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun w : LinearMap.ker G => w.val) hxy
  have h₁ := LinearMap.finrank_le_finrank_of_injective hT
  have h₂ := G.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h₂
  change M+2 + finrank ℂ (LinearMap.range G) ≤ _
  have h₃ := A.finrank_range_add_finrank_ker
  omega

theorem first_cost40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hm : finrank ℂ (support38 u z i) = M+2) :
    M+2 + finrank ℂ (LinearMap.range ((wordSpace31 u z).mkQ.comp (right40 (z ∘ Sum.inl) i))) ≤
      b + finrank ℂ (LinearMap.range (first40 (support38 u z i))) := by
  let P := support38 u z i
  refine axis_cost40 _ _ _ _ (second40 P) hm ?_ ?_
  · intro x hx
    have hz (k) : x.val (.inl k) = 0 := congrFun (LinearMap.mem_ker.mp hx) k
    have he : right40 (z ∘ Sum.inl) i (second40 P x) = arm38 z i x.val := by
      funext j k
      change _ = _ * x.val (.inl k) + _
      rw [hz,mul_zero,zero_add]
      rfl
    rw [he]
    exact x.property
  · intro x hx h
    apply Subtype.ext
    funext l
    cases l with
    | inl k => exact congrFun (LinearMap.mem_ker.mp hx) k
    | inr j => exact congrFun h j

theorem second_cost40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hm : finrank ℂ (support38 u z i) = M+2) :
    M+2 + finrank ℂ (LinearMap.range ((wordSpace31 u z).mkQ.comp (left40 (z ∘ Sum.inl) i))) ≤
      a + finrank ℂ (LinearMap.range (second40 (support38 u z i))) := by
  let P := support38 u z i
  refine axis_cost40 _ _ _ _ (first40 P) hm ?_ ?_
  · intro x hx
    have hz (j) : x.val (.inr j) = 0 := congrFun (LinearMap.mem_ker.mp hx) j
    have he : left40 (z ∘ Sum.inl) i (first40 P x) = arm38 z i x.val := by
      funext j k
      change _ = _ + x.val (.inr j) * _
      rw [hz,zero_mul,add_zero]
      rfl
    rw [he]
    exact x.property
  · intro x hx h
    apply Subtype.ext
    funext l
    cases l with
    | inl k => exact congrFun h k
    | inr j => exact congrFun (LinearMap.mem_ker.mp hx) j

#print axioms left_test40
#print axioms axis_cost40
#print axioms first_cost40
#print axioms second_cost40
end
end RectangularH3.FortyEight

/-! The chosen label is not assumed to be typical. Each axial test
limits *all* bad projections at once. The Hessian budget on outside
labels then actually supplies a common good label. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r p H M n v : ℕ}

def bad40 (v : ℕ) (f : Fin r → ℕ) :=
  Finset.univ.filter (fun i => f i < v)

theorem bad_card40 (f k : Fin r → ℕ)
    (hp : p ≤ r) (hH : H + p*v < p*(M+1))
    (ht : ∀ t : Fin p ↪ Fin r, p*n+(r-p) ≤ r+H+∑ i, k (t i))
    (hk : ∀ i, M+2+k i ≤ n+f i) : (bad40 v f).card < p := by
  by_contra! hn
  let t := (Fin.castLEEmb hn).trans (enumerate34 (bad40 v f))
  have h₁ (i) : M+2+k (t i) ≤ n+v := by
    have h : f (t i)<v := (Finset.mem_filter.mp
      (show t i ∈ bad40 v f from enumerate_mem34 _ _)).2
    exact (hk _).trans (Nat.add_le_add_left h.le n)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₁ i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul] at h₂
  linarith only [h₂,ht t,hH,Nat.sub_add_cancel hp]

theorem common_good40 (f g d : Fin r → ℕ) (I : Finset (Fin r))
    (hf : (bad40 v f).card < p) (hg : (bad40 v g).card < p)
    (hp : 8*p ≤ I.card)
    (hd : 8*(∑ i : ↥I, d i.val) < 3*(I.card*M)) :
    ∃ i, v≤f i ∧ v≤g i ∧ 2*d i < M := by
  let B := bad40 v f ∪ bad40 v g
  let J := I \ B
  have h₀ : B.card≤2*p := by
    have := Finset.card_union_le (bad40 v f) (bad40 v g)
    unfold B
    omega
  have h₁ : I.card ≤ J.card + B.card := Finset.card_le_card_sdiff_add_card
  by_contra! hn
  have h₂ (i) (hi : i ∈ J) : M≤2*d i := by
    have hb := Finset.mem_sdiff.mp hi
    have hx : v≤f i := by
      by_contra! h
      exact hb.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hy : v≤g i := by
      by_contra! h
      exact hb.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact hn _ hx hy
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at h₃
  have h₄ : ∑ i ∈ J, d i ≤ ∑ i : ↥I, d i.val := by
    rw [show (∑ i : ↥I, d i.val) = ∑ i ∈ I, d i from Finset.sum_attach I d]
    exact Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have h₅ := Nat.mul_le_mul_right M (show 3*I.card ≤ 4*J.card by omega)
  linarith only [hd,h₃,h₄,h₅]

theorem good_label40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (hs : finrank ℂ (wordSpace31 u z) = r+H)
    (hm : ∀ i, finrank ℂ (support38 u z i) = M+2)
    (hR : AxisTest40 p (z ∘ Sum.inl)) (hL : LeftTest40 p (z ∘ Sum.inl))
    (hH : H+p*v < p*(M+1)) (I : Finset (Fin r))
    (hp : 8*p ≤ I.card) (hd : 8*outsideRank38 u z I < 3*(I.card*M)) :
    ∃ i, v ≤ finrank ℂ (LinearMap.range (first40 (support38 u z i))) ∧
      v ≤ finrank ℂ (LinearMap.range (second40 (support38 u z i))) ∧
      2*finrank ℂ (LinearMap.range (localHessian38 u z i)) < M := by
  have h₀ : p ≤ r := by
    have h₁ : I.card ≤ r := by simpa only [Fintype.card_fin] using I.card_le_univ
    omega
  have hrad (i) : Radial25 (z ∘ Sum.inl) i ∈ wordSpace31 u z :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  refine common_good40 _ _ _ I ?_ ?_ hp hd
  · refine bad_card40 _ _ h₀ hH ?_ (fun i => first_cost40 u z i (hm i))
    intro t
    have h := hR t _ hrad
    rwa [hs] at h
  · refine bad_card40 _ _ h₀ hH ?_ (fun i => second_cost40 u z i (hm i))
    intro t
    have h := hL t _ hrad
    rwa [hs] at h

#print axioms bad_card40
#print axioms common_good40
#print axioms good_label40
end
end RectangularH3.FortyEight
