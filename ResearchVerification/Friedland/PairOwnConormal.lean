import ResearchVerification.Friedland.GroupedCollisionGlue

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
      · simp [raw,h,coeff,h.2]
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
  letI : Fintype (Same t) := Fintype.ofFinite _
  let e := LinearEquiv.ofBijective (pack (U:=U) t)
    ⟨pack_injective t,pack_surjective t⟩
  have H := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at H
  rw [H]
  simp only [Coord,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.card_eq_fintype_card]
  ring

#print axioms pack_injective
#print axioms pack_surjective
#print axioms finrank_eq

end ResearchVerification.Friedland.PairOwnConormal
