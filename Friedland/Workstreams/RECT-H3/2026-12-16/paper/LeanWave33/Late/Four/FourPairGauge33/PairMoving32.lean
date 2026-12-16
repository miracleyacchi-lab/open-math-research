import PairShare32
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Middle-variable gauge. The regular middle points lie in the image
of a fixed projection π; the free divided-row evaluation is fixed by
π without loss. Requiring full rank on the whole middle space after a
single deletion would be wrong in this paired stratum. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite.Asym
open Module
variable {I J S P C : Type*} [AddCommGroup C] [Module ℂ C]

abbrev Middle (P : Type*) := P → ℂ
abbrev Trial (P : Type*) := Middle P →ₗ[ℂ] ℂ
abbrev Operator (P : Type*) := Middle P →ₗ[ℂ] Middle P

variable (π : Operator P) (ι : J → I) (s : I → ℂ) (Y : I → Middle P)

def OnPlane : Prop := ∀ j,π (Y (ι j))=Y (ι j)

def Essential : Prop :=
  ∀ (i : I) (L : Trial P), L.comp π=L →
    (∀ j, s (ι j)≠s i ∨ ι j=i → L (Y (ι j))=0) → L=0

def Deletable (y : J → Middle P) : Prop :=
  ∀ (i : J) (L : Trial P), L.comp π=L → (∀ j,j≠i → L (y j)=0) → L=0

theorem Deletable.essential (τ : S → J) (t : J → ℂ) (ht : Function.Injective t)
    (y : J ⊕ S → Middle P) (h : Deletable π (fun j => y (.inl j))) :
    Essential π Sum.inl (t ∘ index τ) y := by
  intro i L hL hz
  exact h (index τ i) L hL (fun j hj => hz j (Or.inl (ht.ne hj)))

theorem Deletable.actual (y : J → Middle P)
    (hp : ∀ x,π (π x)=π x) (hy : ∀ j,π (y j)=y j) (h : Deletable π y) :
    Erased y := by
  intro i
  let S := Submodule.span ℂ (y '' ({i}ᶜ : Set J))
  let Q := S.mkQ
  have hq : Q (y i)=0 := by
    apply (forall_dual_apply_eq_zero_iff ℂ (Q (y i))).mp
    intro f
    let L := (f.comp Q).comp π
    have hf : L.comp π=L := by ext x;simp only [L,LinearMap.comp_apply,hp]
    have hz (j) (hj : j≠i) : L (y j)=0 := by
      have he : S.mkQ (y j)=0 := by
        rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
        exact Submodule.subset_span ⟨j,hj,rfl⟩
      simp only [L,LinearMap.comp_apply,hy,Q,he,map_zero]
    have he := DFunLike.congr_fun (h i L hf hz) (y i)
    simpa only [L,LinearMap.comp_apply,hy,LinearMap.zero_apply] using he
  change S.mkQ (y i)=0 at hq
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ] at hq
  exact hq

def bend : (I → Trial P) →ₗ[ℂ] (I → Trial P) where
  toFun L i := (L i).comp π-L i
  map_add' := by
    intro f g
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,Pi.add_apply]
    ring
  map_smul' := by
    intro c f
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,mul_sub]

def dell (y : J → Middle P) :=
  (bend (I:=J) π).prod
    (LinearMap.pi (fun ij : {r : J × J // r.2≠r.1} =>
      (LinearMap.proj ij.val.1 : (J → Trial P) →ₗ[ℂ] Trial P).flip
        (y ij.val.2)))

theorem dell_iff (y : J → Middle P) : Deletable π y ↔
    ∀ L,dell π y L=0 → L=0 := by
  classical
  constructor
  · intro h L hL
    funext i
    exact h i (L i) (sub_eq_zero.mp (congrFun (congrArg Prod.fst hL) i))
      (fun j hj => congrFun (congrArg Prod.snd hL) ⟨(i,j),hj⟩)
  · intro h i f hf hz
    let L := fun j => if j=i then f else (0 : Trial P)
    have hL : dell π y L=0 := by
      apply Prod.ext
      · funext j
        change (L j).comp π-L j=0
        by_cases hji : j=i <;> simp [L,hji,hf]
      · funext a
        rcases a with ⟨⟨j,k⟩,hk⟩
        change L j (y k)=0
        by_cases hji : j=i
        · subst j
          rw [show L i=f by simp [L]]
          exact hz k hk
        · simp [L,hji]
    simpa [L] using congrFun (h L hL) i

theorem dell_line (y y' : J → Middle P) (e : ℂ) (L : J → Trial P) :
    dell π (line e y y') L=dell π y L+e • ((dell π y'-dell π y) L) := by
  apply Prod.ext
  · change bend π L = bend π L + e • (bend π L-bend π L)
    simp
  · funext a
    rcases a with ⟨⟨i,j⟩,_⟩
    change L i (line e (y j) (y' j)) = L i (y j)+e*(L i (y' j)-L i (y j))
    rw [line,map_add,map_smul,map_sub,smul_eq_mul]

#print axioms Deletable.essential
#print axioms Deletable.actual
#print axioms dell_iff
#print axioms dell_line
end
end RectangularH3.Four.Jet

/-! The auxiliary functional is retained on a *fixed* gauge, not
quotiented by a moving image, when the middle vectors vary. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite.Asym
variable {I J P C D : Type*} [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]

abbrev Extra (P C I : Type*) [AddCommGroup C] [Module ℂ C] :=
  Double P C × (I → Trial P)
variable (π : Operator P) (ι : J → I) (s : I → ℂ) (Y : I → Middle P) (Z : I → C)
    (p r : ℕ) (U V : Double P C →ₗ[ℂ] Sheet P C) (A : Double P C →ₗ[ℂ] D)

def certified : Prop := ∀ f, A f=0 → Missing ι s Y Z p r (U f) (V f) → f=0

def full :=
  let a := LinearMap.fst ℂ (Double P C) (I → Trial P)
  let b := LinearMap.snd ℂ (Double P C) (I → Trial P)
  (A.comp a).prod ((((slope ι s Y Z p r U V).comp a) - ((free ι s Y).comp b)).prod
    ((bend π).comp b))

theorem full_zero (v : Extra P C I) : full π ι s Y Z p r U V A v=0 ↔
    A v.1=0 ∧ slope ι s Y Z p r U V v.1=free ι s Y v.2 ∧ ∀ i,(v.2 i).comp π=v.2 i := by
  constructor
  · intro h
    have hp : slope ι s Y Z p r U V v.1-free ι s Y v.2=0 :=
      congrArg (fun z => z.2.1) h
    have hf : bend π v.2=0 := congrArg (fun z => z.2.2) h
    exact ⟨congrArg Prod.fst h,sub_eq_zero.mp hp,fun i => sub_eq_zero.mp (congrFun hf i)⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have hs : bend π v.2=0 := funext fun i => sub_eq_zero.mpr (h₃ i)
    exact Prod.ext h₁ (Prod.ext (sub_eq_zero.mpr h₂) hs)

theorem intro_full (h : certified ι s Y Z p r U V A)
    (he : Essential π ι s Y) :
    ∀ v, full π ι s Y Z p r U V A v=0 → v=0 := by
  intro v hv
  obtain ⟨h₀,h₁,h₂⟩ := (full_zero _ _ _ _ _ _ _ _ _ _ _).mp hv
  have hz := h v.1 h₀ ⟨v.2,fun i j hij => congrFun h₁ ⟨(i,j),hij⟩⟩
  rw [hz,map_zero] at h₁
  exact Prod.ext hz (funext fun i => he i _ (h₂ i)
    (fun j hij => congrFun h₁.symm ⟨(i,j),hij⟩))

theorem from_full (hp : ∀ x,π (π x)=π x) (hy : OnPlane π ι Y)
    (h : ∀ v, full π ι s Y Z p r U V A v=0 → v=0) :
    certified ι s Y Z p r U V A := by
  rintro f hf ⟨L,hL⟩
  have hh : full π ι s Y Z p r U V A (f,fun i => (L i).comp π)=0 := by
    apply (full_zero _ _ _ _ _ _ _ _ _ _ _).mpr
    refine ⟨hf,?_,?_⟩
    · funext e
      rcases e with ⟨⟨i,j⟩,hij⟩
      refine (hL i j hij).trans ?_
      exact congrArg (L i) (hy j).symm
    · intro i
      apply LinearMap.ext
      intro x
      exact congrArg (L i) (hp x)
  exact congrArg Prod.fst (h _ hh)

theorem full_line (e : ℂ) (Y' : I → Middle P)
    (B E : Double P C →ₗ[ℂ] D) (v : Extra P C I)
    (ha : E v.1=A v.1+e • ((B-A) v.1)) :
    full π ι s (line e Y Y') Z p r U V E v=full π ι s Y Z p r U V A v+
      e • ((full π ι s Y' Z p r U V B-full π ι s Y Z p r U V A) v) := by
  refine Prod.ext ha (Prod.ext ?_ ?_)
  · let Q := fun y => slope ι s y Z p r U V v.1 - free ι s y v.2
    change Q (line e Y Y')=Q Y+e • (Q Y'-Q Y)
    funext j
    simp only [Q,slope,free,LinearMap.coe_mk,AddHom.coe_mk,line,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_add,map_sub,map_smul,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  · change bend π v.2=bend π v.2+e • (bend π v.2-bend π v.2)
    simp

#print axioms intro_full
#print axioms from_full
#print axioms full_line
end
end RectangularH3.Four.Jet
