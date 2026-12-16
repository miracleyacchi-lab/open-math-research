import PairUnion33
import PairVariation33

/-! Actual coordinate splitting for the partner construction. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins
open scoped BigOperators Classical
variable {E S J : Type*}

def plane : Operator (E ⊕ S) where
  toFun x := Sum.elim (x ∘ Sum.inl) 0
  map_add' := by intro x y;funext i;cases i <;> simp
  map_smul' := by intro r x;funext i;cases i <;> simp

def baseIn : Middle E →ₗ[ℂ] Middle (E ⊕ S) where
  toFun x := Sum.elim x 0
  map_add' := by intro x y;funext i;cases i <;> simp
  map_smul' := by intro r x;funext i;cases i <;> simp

theorem plane_id (x : Middle (E ⊕ S)) : plane (plane x)=plane x := rfl
theorem plane_insert (x : Middle E) : plane (baseIn (S:=S) x)=baseIn x := rfl

theorem lift_erasure (y : J → Middle E)
    (hy : ∀ j,Submodule.span ℂ (y '' ({j}ᶜ : Set J))=⊤) :
    Deletable plane (fun j => baseIn (S:=S) (y j)) := by
  intro i L hπ hz
  have hl : Submodule.span ℂ (y '' ({i}ᶜ : Set J)) ≤ LinearMap.ker (L.comp baseIn) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hz j hj
  rw [hy] at hl
  apply LinearMap.ext
  intro x
  rw [←hπ,LinearMap.comp_apply]
  exact hl (show x ∘ Sum.inl ∈ (⊤ : Submodule ℂ (E → ℂ)) from trivial)

variable {k l m D δ : ℕ} (H : PairData k l m D δ) (t : Fin (m-δ) → ℂ)
abbrev Room := H.Seat ⊕ Fin δ

def chosen : Fin (m-δ) ⊕ Fin δ → Middle (Room H) :=
  Sum.elim (fun j => baseIn (H.middle t j)) (fun s => Sum.elim 0 (Pi.single s 1))

theorem chosen_fixed : OnPlane plane Sum.inl (chosen H t) := fun _ => rfl

theorem chosen_delete (hi : Function.Injective t) (hn : ∀ i,t i≠0) :
    Deletable plane (fun j => chosen H t (.inl j)) :=
  lift_erasure (H.middle t) (H.erased t hi hn)

theorem chosen_moments (hi : Function.Injective t) (p : Fin D) :
    ∑ j,row t (H.marker p) j • chosen H t (.inl j) = 0 := by
  have h := congrArg (baseIn (E:=H.Seat) (S:=Fin δ)) (H.zero_rows t hi p)
  rw [map_sum,map_zero] at h
  simp only [map_smul] at h
  exact h

theorem room_card : Fintype.card (Room H)=k+D+1 := by
  rw [Fintype.card_sum,Fintype.card_fin,H.seat_card]

#print axioms lift_erasure
#print axioms chosen_fixed
#print axioms chosen_delete
#print axioms chosen_moments
#print axioms room_card
end
end RectangularH3.Four.Jet

/-! Even the slope lists can be chosen separately. The comparison
mask is frozen at each original witness; no collision at that witness
can manufacture an unavailable row. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins MvPolynomial
variable {J S K P C : Type*} [AddCommGroup C] [Module ℂ C]
variable (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → C) (W : K → P → ℂ) (R : K → C)
    (p r w : ℕ)

def hMove (x : J ⊕ K → ℂ) :=
  (LinearMap.pi (hRow τ (x ∘ Sum.inr) Y Z W R)).prod
    (mask Sum.inl (t ∘ index τ) (x ∘ Sum.inl ∘ index τ) Y Z p r
      (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _))

def gMove (x : J ⊕ K → ℂ) :=
  (LinearMap.pi (gRow τ (x ∘ Sum.inl) Y Z W R)).prod
    (mask id T (x ∘ Sum.inr) W R w 0 (LinearMap.snd ℂ _ _) 0)

theorem hMove_end (x : J ⊕ K → ℂ) (hi : Function.Injective x)
    (h : ∀ f,hMove τ t Y Z W R p r x f=0 → f=0) :
    DetectH τ (x ∘ Sum.inl) (x ∘ Sum.inr) Y Z W R p r := by
  intro U V hn hh ha hc hd
  suffices hhf : ((U,V) : Double P C)=0 from Prod.ext_iff.mp hhf
  apply h
  apply Prod.ext
  · exact (hRow_zero _ _ _ _ _ _ _).mpr ⟨hn,hh,ha,hc⟩
  · exact mask_zero Sum.inl (t ∘ index τ) (x ∘ Sum.inl ∘ index τ) Y Z p r
      (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) (U,V)
      (fun _ _ hn he => hn (congrArg t (Sum.inl.inj (hi he)))) hd

theorem gMove_end (x : J ⊕ K → ℂ) (hi : Function.Injective x)
    (h : ∀ f,gMove τ T Y Z W R w x f=0 → f=0) :
    DetectG τ (x ∘ Sum.inl) (x ∘ Sum.inr) Y Z W R w := by
  intro U V hn hh hs hd
  suffices hhf : ((U,V) : Double P C)=0 from Prod.ext_iff.mp hhf
  apply h
  apply Prod.ext
  · exact (gRow_zero _ _ _ _ _ _ _).mpr ⟨hn,hh,hs⟩
  · exact mask_zero id T (x ∘ Sum.inr) W R w 0 (LinearMap.snd ℂ _ _) 0 (U,V)
      (fun _ _ hn he => hn (congrArg T (Sum.inr.inj (hi he)))) hd

theorem distinct {A : Type*} [Fintype A] :
    Contact.Generic (fun x : A → ℂ => Function.Injective x) := by
  classical
  have hg (i j : A) : Contact.Generic (fun x : A → ℂ => x i=x j → i=j) := by
    by_cases h : i=j
    · exact ⟨1,one_ne_zero,fun _ _ _ => h⟩
    refine ⟨X i - X j,sub_ne_zero.mpr (X_injective.ne h),?_⟩
    intro x hx he
    simp [he] at hx
  exact (Contact.generic_forall (fun i => Contact.generic_forall (hg i))).mono
    (fun _ h _ _ => h _ _)

variable [Fintype J] [Fintype S] [Fintype K] [Fintype P] [Module.Finite ℂ C]
theorem hMove_generic (hh : DetectH τ t T Y Z W R p r) :
    Contact.Generic (fun x : J ⊕ K → ℂ => DetectH τ (x ∘ Sum.inl) (x ∘ Sum.inr) Y Z W R p r) := by
  have hv (f : Double P C) : Vary (fun x : J ⊕ K → ℂ => hMove τ t Y Z W R p r x f) :=
    (hrow_vary τ Y Z W R f (Sum.inr : K → J ⊕ K)).prod
      (mask_vary Sum.inl (t ∘ index τ) Y Z p r
        (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) (Sum.inl ∘ index τ) f)
  have ho := Vary.universal (hMove τ t Y Z W R p r) hv (Sum.elim t T)
    ((hm_zero _ _ _ _ _ _ _ _ _).mp hh)
  exact (distinct.and ho).mono (fun x hx => hMove_end τ t Y Z W R p r x hx.1 hx.2)

omit [Fintype S] in
theorem gMove_generic (hg : DetectG τ t T Y Z W R w) :
    Contact.Generic (fun x : J ⊕ K → ℂ => DetectG τ (x ∘ Sum.inl) (x ∘ Sum.inr) Y Z W R w) := by
  have hv (f : Double P C) : Vary (fun x : J ⊕ K → ℂ => gMove τ T Y Z W R w x f) :=
    (grow_vary τ Y Z W R f (Sum.inl : J → J ⊕ K)).prod
      (mask_vary id T W R w 0 (LinearMap.snd ℂ _ _) 0 (Sum.inr : K → J ⊕ K) f)
  have ho := Vary.universal (gMove τ T Y Z W R w) hv (Sum.elim t T)
    ((gm_zero _ _ _ _ _ _ _ _).mp hg)
  exact (distinct.and ho).mono (fun x hx => gMove_end τ T Y Z W R w x hx.1 hx.2)

theorem slopes_meet (t' : J → ℂ) (T' : K → ℂ) (Y' : J ⊕ S → P → ℂ)
    (Z' : J ⊕ S → C) (W' : K → P → ℂ) (R' : K → C)
    (hh : DetectH τ t T Y Z W R p r) (hg : DetectG τ t' T' Y' Z' W' R' w) :
    ∃ (v : J → ℂ) (u : K → ℂ), Function.Injective v ∧ Function.Injective u ∧
      DetectH τ v u Y Z W R p r ∧ DetectG τ v u Y' Z' W' R' w := by
  let _ : Infinite ℂ := Infinite.of_injective (fun d : ℕ => (d : ℂ)) Nat.cast_injective
  obtain ⟨x,hi,h₀,h₁⟩ := (distinct.and ((hMove_generic _ _ _ _ _ _ _ _ _ hh).and
    (gMove_generic _ _ _ _ _ _ _ _ hg))).nonempty
  exact ⟨x ∘ Sum.inl,x ∘ Sum.inr,hi.comp Sum.inl_injective,hi.comp Sum.inr_injective,h₀,h₁⟩

#print axioms hMove_end
#print axioms gMove_end
#print axioms hMove_generic
#print axioms gMove_generic
#print axioms slopes_meet
end
end RectangularH3.Four.Jet

/-! Complete independence of the two slope lists in the actual
four-row grid criterion. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape.Opposite.Asym
open scoped Classical
variable {J S K P : Type*} [Fintype J] [Fintype S] [Fintype K] [Fintype P]
    {b c k l m D δ : ℕ}

theorem separate_grid (π : Operator P) (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → Middle P) (Z : J ⊕ S → Fin c → ℂ) (W : K → Middle P) (R : K → Fin c → ℂ)
    (p r w : ℕ) (t' : J → ℂ) (T' : K → ℂ) (Y' : J ⊕ S → Middle P)
    (Z' : J ⊕ S → Fin c → ℂ) (W' : K → Middle P) (R' : K → Fin c → ℂ)
    (hiτ : Function.Injective τ) (hp : ∀ x,π (π x)=π x) (hy : OnPlane π Sum.inl Y)
    (hy' : OnPlane π Sum.inl Y') (he : Deletable π (fun j => Y (.inl j))) (hw : Total W')
    (hh : DetectH τ t T Y Z W R p r) (hg : DetectG τ t' T' Y' Z' W' R' w)
    (hb : Fintype.card P=b) (hm : Fintype.card J+Fintype.card S=m)
    (hn : Fintype.card K=m+1) : GridSpan 4 b c (2*m+1) := by
  obtain ⟨v,u,hi,hj,hh',hg'⟩ := slopes_meet τ t T Y Z W R p r w t' T' Y' Z' W' R' hh hg
  obtain ⟨X,A,B,F,her,h₀,h₁⟩ := common_lists π τ v u Y Z W R p r w Y' Z' W' R'
    hp hy hy' hi hj he hw hh' hg'
  exact doubled τ v u p r w X B A F hi hiτ hj her h₁ h₀ hb hm hn

variable (H : PairData k l m D δ) (τ : Fin δ → Fin (m-δ))
def GoalH (c : ℕ) : Prop :=
  ∃ (t : Fin (m-δ) → ℂ) (T : Fin (m+1) → ℂ)
    (Z : Fin (m-δ) ⊕ Fin δ → Fin c → ℂ) (W : Fin (m+1) → Middle (Room H))
    (R : Fin (m+1) → Fin c → ℂ),
    Function.Injective t ∧ (∀ i,t i≠0) ∧ DetectH τ t T (chosen H t) Z W R (m/l+3) 3

def GoalG (c : ℕ) : Prop :=
  ∃ (t : Fin (m-δ) → ℂ) (T : Fin (m+1) → ℂ) (w : ℕ)
    (Y : Fin (m-δ) ⊕ Fin δ → Middle (Room H)) (Z : Fin (m-δ) ⊕ Fin δ → Fin c → ℂ)
    (W : Fin (m+1) → Middle (Room H)) (R : Fin (m+1) → Fin c → ℂ),
    OnPlane plane Sum.inl Y ∧ Total W ∧ DetectG τ t T Y Z W R w

theorem directed (hiτ : Function.Injective τ) (hb : b=k+D+1)
    (h : GoalH H τ c) (g : GoalG H τ c) : GridSpan 4 b c (2*m+1) := by
  obtain ⟨t,T,Z,W,R,hi,hn,hh⟩ := h
  obtain ⟨t',T',w,Y',Z',W',R',hy',hw,hg⟩ := g
  have h₁ := H.hd'
  have h₂ := H.hm
  exact separate_grid plane τ t T (chosen H t) Z W R (m/l+3) 3 w t' T' Y' Z' W' R'
    hiτ plane_id (chosen_fixed H t) hy' (chosen_delete H t hi hn) hw hh hg
    ((room_card H).trans hb.symm) (by simp only [Fintype.card_fin];omega) (Fintype.card_fin _)

theorem four_separate (left : ∀ k l m D δ : ℕ, ∀ H : PairData k l m D δ,
    ∃ τ : Fin δ → Fin (m-δ), Function.Injective τ ∧ GoalH H τ (m+1+l))
    (right : ∀ k l m D δ : ℕ, ∀ H : PairData k l m D δ,
    (k+1)*(l+1)+δ≤(D+3)*(m+1) →
    ∀ τ : Fin δ → Fin (m-δ), Function.Injective τ → GoalG H τ (m+1+l)) :
    ∀ b c, Strict 4 b c → GridSpan 4 b c (expected 4 b c) := by
  apply four_iff_paired.mpr
  rintro b c hs ⟨D,k,l,δ,hb,hc,he,hd,hd',hk,hl,hl',hg,hS,hu⟩
  have H : PairData k l (b+D) D δ := ⟨by omega,hk,hl,hl',hd,hd',hg,hS⟩
  obtain ⟨τ,hτ,h⟩ := left _ _ _ _ _ H
  rw [he,hc]
  exact directed H τ hτ hb h (right _ _ _ _ _ H hu τ hτ)

#print axioms separate_grid
#print axioms directed
#print axioms four_separate
end
end RectangularH3.Four.Jet
