import OppRadial28
import Mathlib.Tactic.FinCases

/-! Uneliminated one-direction test. Unlike a choice of relation matrix,
the auxiliary-column variables do not require recomputing a null space
as the middle rows vary. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
variable {k l m J b D : ℕ} {P : Type*} [Fintype P]

def sample (z : Fin l → ℂ) (y : P → ℂ) (f : Fin l → P → ℂ) :=
  ∑ r, z r * read y (f r)

def Bilateral (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ)
    (y Y : Fin m → P → ℂ) : Prop :=
  ∀ (f g : Fin l → P → ℂ) (A : Fin m → P → ℂ),
    (∀ r i, read (Y i) (f r)+t i*read (Y i) (g r)=0) →
    (∀ i, sample (z i) (y i) f=0) →
    (∀ i, sample (z i) (y i) g=0) →
    (∀ i j, diff u (t j) (t i) * sample (z i) (y j) f = read (y j) (A i)) →
    f=0 ∧ g=0 ∧ A=0

theorem sample_combine (z : Fin l → ℂ) (y : P → ℂ) (q : Fin k → P → ℂ)
    (v : Cell k l → ℂ) :
    sample z y (fun r => combine q (fun j => v (j,r))) = test z (fun j => read y (q j)) v := by
  change _ = ∑ x : Fin k × Fin l, read y (q x.1) * z x.2 * v x
  simp only [sample,read_combine,Finset.mul_sum,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sample_merge (z : Fin l → ℂ) (y : Fin m → P → ℂ) (q : Fin k → P → ℂ)
    (v : Cell k l → ℂ) (w : Fin m → ℂ) :
    (∑ h, w h * sample z (y h) (fun r => combine q (fun j => v (j,r)))) =
      test z (fun j => ∑ h, w h * read (y h) (q j)) v := by
  simp only [sample_combine,test,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem relation_sample (w : Fin m → ℂ) (y : Fin m → P → ℂ)
    (hw : ∑ h, w h • y h=0) (A : P → ℂ) :
    ∑ h, w h * read (y h) A=0 := by
  have hs := congrArg (fun v => read v A) hw
  simp only [read,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero] at hs
  simp only [read,Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [mul_assoc] using hs

theorem read_span (y : Fin m → P → ℂ) (hy : Submodule.span ℂ (Set.range y)=⊤)
    (A : P → ℂ) (ha : ∀ i, read (y i) A=0) : A=0 := by
  let f : (P → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun v => read v A
    map_add' := by intros; simp [read,add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [read,mul_assoc,Finset.mul_sum] }
  have h : Submodule.span ℂ (Set.range y) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ha i
  funext p
  refine (eval_axis p A).symm.trans ?_
  exact h (show axis p ∈ Submodule.span ℂ (Set.range y) by rw [hy]; trivial)

theorem one_direction (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ)
    (y Y : Fin m → P → ℂ) (w : Fin J → Fin m → ℂ) (Q : Projection P k)
    (hy : Submodule.span ℂ (Set.range y)=⊤) (hw : ∀ j, ∑ i, w j i • y i = 0)
    (hs : Separate t z y w u Q) (hp : Presents t Q Y) : Bilateral t z u y Y := by
  intro f g A h hf hg ha
  choose V h₀ h₁ using fun r => (hp (f r) (g r)).mp (h r)
  have hF := funext h₀
  subst f
  have hG := funext h₁
  subst g
  let v : Cell k l → ℂ := fun x => V x.2 x.1
  have hz : v=0 := by
    apply hs
    · intro a i
      rw [←sample_combine]
      fin_cases a
      · exact hf i
      · exact hg i
    · intro j i
      rw [←sample_merge]
      refine Eq.trans ?_ (relation_sample (w j) y (hw j) (A i))
      exact Finset.sum_congr rfl fun h _ => by rw [mul_assoc,←ha i h]
  have hz' (r : Fin l) (j : Fin k) : V r j=0 := congrFun hz (j,r)
  have clear (a : Fin 2) : (fun r => combine (Q a) (V r))=0 := by
    funext r p
    simp [combine,hz']
  refine ⟨clear 0,clear 1,?_⟩
  funext i
  apply read_span y hy
  intro j
  rw [←ha,clear]
  simp [sample,read]

theorem realized_shape (H : Shape b k l m D J) (hd : 0<D) :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
      (y Y : Fin m → Seat b k l m J → ℂ),
      Function.Injective t ∧ Bilateral t z (length m l) y Y := by
  obtain ⟨t,z,y,w,Q,hi,_,hy,hw,hs⟩ := H.layout
  have hb := H.hb
  have hm := H.hM
  obtain ⟨Q',Y,hs',hp⟩ := exists_realization t (D-1) (by rw [H.seat_card];omega)
    (by omega) hi z y w _ Q hs
  exact ⟨t,z,y,Y,hi,one_direction t z _ y Y w Q' hy hw hs' hp⟩

#print axioms one_direction
#print axioms realized_shape
end
end RectangularH3.Four.Bins.Shape.Opposite
