import PairCollision30
import PairDerivative30

/-! Exact possible defect on the paired G fibre.  The ordinary middle
factors live in a proper subspace; there is no assumption that *all*
middle factors are full spark.  Only erasure of one regular is used. -/
namespace RectangularH3.Four.Jet
noncomputable section
open OneSided
variable {I J S P C A : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup C] [Module ℂ C]

abbrev Sheet (P C : Type*) [AddCommGroup C] [Module ℂ C] :=
  (P → ℂ) →ₗ[ℂ] C →ₗ[ℂ] ℂ

variable (x : I → A) (y : I → P → ℂ) (z : I → C)
    (F : Form A P C) (a b : A)
theorem cross (h : Annihilates F x y z) (i j : I) (u v : ℂ)
    (hi : x i=a+u • b) (hj : x j=a+v • b) (hne : u ≠ v ∨ i=j) :
    F a (y j) (z i)=0 ∧ F b (y j) (z i)=0 := by
  rcases hne with hn|rfl
  · have he := h.armB i (y j)
    have hf := h.armC j (z i)
    rw [hi] at he
    rw [hj] at hf
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul] at he hf
    have hz : F b (y j) (z i)=0 := by
      refine (mul_eq_zero.mp (show (u-v)*F b (y j) (z i)=0 from ?_)).resolve_left
        (sub_ne_zero.mpr hn)
      rw [sub_mul,sub_eq_zero]
      exact add_left_cancel (he.trans hf.symm)
    rw [hz,mul_zero,add_zero] at he
    exact ⟨he,hz⟩
  · exact ⟨h.armA i a,h.armA i b⟩

def Erased (v : J → P → ℂ) : Prop :=
  ∀ i, v i ∈ Submodule.span ℂ (v '' ({i}ᶜ : Set J))

theorem Erased.close {v : J → P → ℂ} (h : Erased v)
    (r : Sheet P C) (w : C) (i : J) (hz : ∀ j,j≠i → r (v j) w=0) :
    r (v i) w=0 := by
  let f : (P → ℂ) →ₗ[ℂ] ℂ := r.flip w
  have hk : Submodule.span ℂ (v '' ({i}ᶜ : Set J)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hz j hj
  exact hk (h i)

variable (τ : S → J) (t : J → ℂ)
def index (τ : S → J) : J ⊕ S → J := Sum.elim id τ

/-- At every regular or partner point the regular block is zero. For a
partner coordinate s both entries are zero except at the regular twin τ s;
there the actual B-arm leaves exactly the line (-t,1). -/
structure Shadow (A B : Sheet P C) (v : J ⊕ S → P → ℂ) (w : J ⊕ S → C) : Prop where
  regular : ∀ i j, A (v (.inl j)) (w i)=0 ∧ B (v (.inl j)) (w i)=0
  other : ∀ i s, i≠Sum.inl (τ s) → A (v (.inr s)) (w i)=0 ∧ B (v (.inr s)) (w i)=0
  line : ∀ s, A (v (.inr s)) (w (.inl (τ s))) +
    t (τ s) * B (v (.inr s)) (w (.inl (τ s)))=0

theorem shadow (ι : J ⊕ S → I) (h : Annihilates F x y z)
    (hx : ∀ i, x (ι i)=a+t (index τ i) • b)
    (hit : Function.Injective t) (hiτ : Function.Injective τ)
    (her : Erased (fun j => y (ι (.inl j)))) :
    Shadow τ t (F a) (F b) (y ∘ ι) (z ∘ ι) := by
  have off (i j : J ⊕ S) (he : index τ i≠index τ j ∨ i=j) :=
    cross x y z F a b h (ι i) (ι j) _ _ (hx i) (hx j)
      (he.imp hit.ne (congrArg ι))
  constructor
  · rintro (i|s) j
    · exact off (.inl i) (.inl j) ((ne_or_eq i j).imp id (congrArg Sum.inl))
    · by_cases he : j=τ s
      · subst j
        exact ⟨her.close (F a) (z (ι (.inr s))) (τ s) (fun j hj =>
          (off (.inr s) (.inl j) (Or.inl (Ne.symm hj))).1),
          her.close (F b) (z (ι (.inr s))) (τ s) (fun j hj =>
          (off (.inr s) (.inl j) (Or.inl (Ne.symm hj))).2)⟩
      · exact off (.inr s) (.inl j) (Or.inl (Ne.symm he))
  · rintro (i|j) s he
    · exact off (.inl i) (.inr s) (Or.inl (fun hij => he (congrArg Sum.inl hij)))
    · exact off (.inr j) (.inr s) ((ne_or_eq j s).imp hiτ.ne (congrArg Sum.inr))
  · intro s
    have hh := h.armB (ι (.inl (τ s))) (y (ι (.inr s)))
    rw [hx] at hh
    rw [show index τ (.inl (τ s))=τ s from rfl] at hh
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      Function.comp_apply] using hh

#print axioms cross
#print axioms Erased.close
#print axioms shadow
end
end RectangularH3.Four.Jet


/-! The two directional tests at colliding labels.  These conditions no
longer quantify over the original trilinear F or auxiliary G. -/
namespace RectangularH3.Four.Jet
noncomputable section
open OneSided Bins
variable {I J K S P C A : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup C] [Module ℂ C]

def Rad (s : I → ℂ) (y : I → P → ℂ) (U V : Sheet P C) : Prop :=
  ∀ i w, U (y i) w + s i * V (y i) w=0

def Hit (y : I → P → ℂ) (z : I → C) (U V : Sheet P C) : Prop :=
  ∀ i, U (y i) (z i)=0 ∧ V (y i) (z i)=0

def Missing (ι : J → I) (s : I → ℂ) (y : I → P → ℂ) (z : I → C)
    (p r : ℕ) (U V : Sheet P C) : Prop :=
  ∃ L : I → (P → ℂ) →ₗ[ℂ] ℂ, ∀ i j, s (ι j)≠s i ∨ ι j=i →
    diff p (s (ι j)) (s i) * U (y (ι j)) (z i) +
    diff r (s (ι j)) (s i) * V (y (ι j)) (z i) = L i (y (ι j))

variable (x q : I → A) (y : I → P → ℂ) (z : I → C)
    (F G : Form A P C) (a b u v : A) (s : I → ℂ) (p r : ℕ)

theorem radial (hf : Annihilates F x y z) (hx : ∀ i,x i=a+s i • b) :
    Rad s y (F a) (F b) := by
  intro i w
  have h := hf.armC i w
  rw [hx] at h
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using h

theorem hits (hf : Annihilates F x y z) : Hit y z (F a) (F b) :=
  fun i => ⟨hf.armA i a,hf.armA i b⟩

theorem portion (ι : J → I) (h : Compatible x q y z F G) (hf : Annihilates F x y z)
    (hx : ∀ i,x i=a+s i • b) (hq : ∀ i,q i=(s i)^p • u+(s i)^r • v) :
    Missing ι s y z p r (F u) (F v) :=
  ⟨fun i => (G b).flip (z i),fun i j hn =>
    honest x q y z F G a b u v s p r h hf i (ι j) hn (hx i) (hx _) (hq i) (hq _)⟩

variable (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → C) (W : K → P → ℂ) (R : K → C)

def Collided (U : Sheet P C) : Prop :=
  ∀ s, U (Y (.inr s)) (Z (.inl (τ s)))=0 ∧ U (Y (.inl (τ s))) (Z (.inr s))=0

def DetectH (p r : ℕ) : Prop :=
  ∀ U V : Sheet P C, Rad T W U V → Hit Y Z U V →
    (∀ i j, U (W j) (R i)=0 ∧ V (W j) (R i)=0) →
    Collided τ Y Z V → Missing Sum.inl (t ∘ index τ) Y Z p r U V →
    U=0 ∧ V=0

def DetectG (w : ℕ) : Prop :=
  ∀ U V : Sheet P C, Rad (t ∘ index τ) Y U V → Hit W R U V →
    Shadow τ t U V Y Z → Missing id T W R w 0 V 0 →
    U=0 ∧ V=0

theorem resolveH (xG qG : J ⊕ S → A) (xH : K → A)
    (hG : Annihilates F xG Y Z) (hH : Annihilates F xH W R)
    (hqG : Compatible xG qG Y Z F G)
    (hx : ∀ i,xG i=a+t (index τ i) • b)
    (hq : ∀ i,qG i=t (index τ i)^p • u+t (index τ i)^r • v)
    (hw : ∀ j,xH j=u+T j • v)
    (hi : Function.Injective T) (hC : Collided τ Y Z (F v))
    (hh : DetectH τ t T Y Z W R p r) : F u=0 ∧ F v=0 :=
  hh _ _ (radial _ _ _ F u v T hH hw) (hits _ _ _ F u v hG)
    (fun i j => cross xH W R F u v hH i j _ _ (hw i) (hw j)
      ((ne_or_eq i j).imp hi.ne id)) hC
    (portion xG qG Y Z F G a b u v (t ∘ index τ) p r Sum.inl hqG hG hx hq)

theorem resolveG (xG : J ⊕ S → A) (xH qH : K → A) (w : ℕ)
    (hG : Annihilates F xG Y Z) (hH : Annihilates F xH W R)
    (hqH : Compatible xH qH W R F G)
    (hx : ∀ i,xG i=a+t (index τ i) • b)
    (hw : ∀ j,xH j=u+T j • v) (hq : ∀ j,qH j=T j^w • b)
    (hit : Function.Injective t) (hiτ : Function.Injective τ)
    (her : Erased (fun j => Y (.inl j)))
    (hg : DetectG τ t T Y Z W R w) : F a=0 ∧ F b=0 := by
  have hs := shadow xG Y Z F a b τ t id hG hx hit hiτ her
  have hm := portion xH qH W R F G u v b 0 T w 0 id hqH hH hw (fun j => by simp [hq])
  rw [map_zero] at hm
  exact hg _ _ (radial xG Y Z F a b (t ∘ index τ) hG hx) (hits _ _ _ F a b hH) hs hm

#print axioms radial
#print axioms portion
#print axioms resolveH
#print axioms resolveG
end
end RectangularH3.Four.Jet

/-! Glue the two tests with exactly |J|+|S|+|K| actual tangent labels. -/
namespace RectangularH3.Four.Jet
noncomputable section
open OneSided
variable {I J K S P C A : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup C] [Module ℂ C]
theorem Compatible.pull {x q : I → A} {y : I → P → ℂ} {z : I → C}
    {F G : Form A P C} (h : Compatible x q y z F G) (ι : J → I) :
    Compatible (x ∘ ι) (q ∘ ι) (y ∘ ι) (z ∘ ι) F G :=
  ⟨fun i => h.armA (ι i),fun i => h.armB (ι i),fun i => h.armC (ι i)⟩

theorem restrict {x : I → A} {y : I → P → ℂ} {z : I → C}
    {F : Form A P C} (h : Annihilates F x y z) (ι : J → I) :
    Annihilates F (x ∘ ι) (y ∘ ι) (z ∘ ι) :=
  ⟨fun i => h.armA (ι i),fun i => h.armB (ι i),fun i => h.armC (ι i)⟩

variable {b c m : ℕ} [Fintype J] [Fintype S] [Fintype K] [Fintype P]
variable (τ : S → J) (t : J → ℂ) (T : K → ℂ) (p r w : ℕ)
    (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → Fin c → ℂ)
    (W : K → P → ℂ) (R : K → Fin c → ℂ)

theorem doubled (hit : Function.Injective t) (hiτ : Function.Injective τ)
    (hiT : Function.Injective T) (her : Erased (fun j => Y (.inl j)))
    (hg : DetectG τ t T Y Z W R w) (hh : DetectH τ t T Y Z W R p r)
    (hb : Fintype.card P=b) (hm : Fintype.card J+Fintype.card S=m)
    (hn : Fintype.card K=m+1) : GridSpan 4 b c (2*m+1) := by
  classical
  let e : Fin 4 → Fin 4 → ℂ := pAxis
  let xG := fun i => e 0+t (index τ i) • e 1
  let xH := fun j => e 2+T j • e 3
  let qG := fun i => t (index τ i)^p • e 2+t (index τ i)^r • e 3
  let qH := fun j => T j^w • e 1
  let d : ((J ⊕ S) ⊕ K) → Fin 4 → ℂ :=
    Sum.elim (Sum.elim (fun _ => 0) (fun _ => e 3)) (fun _ => 0)
  have hr : Fintype.card ((J ⊕ S) ⊕ K)=2*m+1 := by
    rw [Fintype.card_sum,Fintype.card_sum,hm,hn]
    omega
  refine paired_grid (Sum.elim Y W) hb (Fintype.card_fin c) hr
    (Sum.elim xG xH) (Sum.elim qG qH) d (Sum.elim Z R) ?_
  intro F G hF hG he
  have hc : Collided τ Y Z (F (e 3)) := by
    intro s
    have h₀ := he (.inl (.inl (τ s))) (.inl (.inr s)) rfl rfl
    have h₁ := he (.inl (.inr s)) (.inl (.inl (τ s))) rfl rfl
    change F (e 3-0) (Y (.inr s)) (Z (.inl (τ s)))=0 at h₀
    change F (0-e 3) (Y (.inl (τ s))) (Z (.inr s))=0 at h₁
    rw [sub_zero] at h₀
    rw [zero_sub,map_neg,LinearMap.neg_apply,LinearMap.neg_apply,neg_eq_zero] at h₁
    exact ⟨h₀,h₁⟩
  have hrG := restrict hF Sum.inl
  have hrH := restrict hF Sum.inr
  have h01 := resolveG F G (e 0) (e 1) (e 2) (e 3) τ t T Y Z W R xG xH qH w
    hrG hrH (hG.pull Sum.inr) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hit hiτ her hg
  have h23 := resolveH F G (e 0) (e 1) (e 2) (e 3) p r τ t T Y Z W R xG qG xH
    hrG hrH (hG.pull Sum.inl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hiT hc hh
  have hall (i : Fin 4) : F (e i)=0 := by
    fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h23.1
    · exact h23.2
  apply LinearMap.ext
  intro a
  change F a=0
  rw [p_expand a,map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,show F (pAxis i)=0 from hall i,smul_zero])

#print axioms doubled
end
end RectangularH3.Four.Jet
