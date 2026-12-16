import CascadeOpened40

/-! Uniform erasure control for an incomplete donor head. The initial
prefix test and every d-column interpolation requirement are simultaneous
open conditions in precisely the same head coordinates. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open MvPolynomial
open Shape (Projection test read)
open Shape.Opposite.Asym (push)
variable {K J m g d s l : ℕ} {P : Type*} [Fintype P]

abbrev Plane (m g : ℕ) := Fin m × Fin g
def tiles (z : Plane m g → ℂ) (i : Fin m) (j : Fin g) := z (i,j)
def tile (z : Fin m → Fin g → ℂ) (a : Plane m g) := z a.1 a.2

variable (t : Fin m → ℂ) (y : Fin m → P → ℂ) (w : Fin J → Fin m → ℂ)
    (u : ℕ) (Q : Projection P K)

def entry (a : Fin 2 ⊕ Fin J) (i : Fin m) (p : Fin K) : ℂ :=
  a.elim (fun h => read (y i) (Q h p))
    (fun j => ∑ h,w j h * diff u (t h) (t i) * read (y h) (Q 0 p))

def headSquare (g : ℕ) :
    Matrix (((Fin 2 ⊕ Fin J) × Fin m) ⊕ Cell K g) (Cell K g)
      (MvPolynomial (Plane m g) ℂ) :=
  Matrix.of (Sum.elim (fun a x => C (entry t y w u Q a.1 a.2 x.1) * X (a.2,x.2))
    (fun x x' => if x=x' ∧ (J+2)*m≤pos x then 1 else 0))

variable (z : Plane m g → ℂ)
theorem head_eval (v : Cell K g → ℂ) (x : Cell K g) :
    ((headSquare t y w u Q g).map (eval z)).mulVec v (.inr x) =
      if (J+2)*m≤pos x then v x else 0 := by
  change (∑ x',eval z (if x=x' ∧ (J+2)*m≤pos x then 1 else 0) * v x')=_
  rw [Finset.sum_eq_single x]
  · split_ifs <;> simp_all
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem head_test (v : Cell K g → ℂ) (a : Fin 2 ⊕ Fin J) (i : Fin m) :
    ((headSquare t y w u Q g).map (eval z)).mulVec v (.inl (a,i)) =
      test (tiles z i) (entry t y w u Q a i) v := by
  simp [headSquare,Matrix.mulVec,dotProduct,tiles,test]

theorem head_iff : Separates t (tiles z) y w u Q ↔
    Function.Injective ((headSquare t y w u Q g).map (eval z)).mulVec := by
  constructor
  · intro h f f' he
    apply sub_eq_zero.mp
    apply h
    · intro x hx
      have h₀ := congrFun he (.inr x)
      rw [head_eval,head_eval,if_pos hx,if_pos hx] at h₀
      exact sub_eq_zero.mpr h₀
    · intro a i
      refine (head_test t y w u Q z (f-f') (.inl a) i).symm.trans ?_
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (congrFun he _)
    · intro a i
      refine (head_test t y w u Q z (f-f') (.inr a) i).symm.trans ?_
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (congrFun he _)
  · intro h f hf h₀ h₁
    apply h
    rw [Matrix.mulVec_zero]
    funext x
    rcases x with ⟨a|j,i⟩|x
    · exact (head_test _ _ _ _ _ _ _ (.inl a) i).trans (h₀ a i)
    · exact (head_test _ _ _ _ _ _ _ (.inr j) i).trans (h₁ j i)
    · rw [head_eval]
      split
      · exact hf x ‹_›
      · rfl

def corner (hg : d≤g) (ρ : Fin d ↪ Fin m) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Plane m g) ℂ) :=
  Matrix.of fun i j => X (ρ i,Fin.castLE hg j)

theorem corner_open (hg : d≤g) (ρ : Fin d ↪ Fin m) :
    Contact.Generic (fun z => Function.Injective ((corner hg ρ).map (eval z)).mulVec) := by
  apply Contact.generic_injective
  let v : Plane m g → ℂ := fun x =>
    if h : x.2.val<d then if x.1=ρ ⟨x.2.val,h⟩ then 1 else 0 else 0
  have h₀ : (corner hg ρ).map (eval v)=1 := by
    ext i j
    simp [corner,v,Matrix.one_apply,j.isLt]
  refine ⟨v,?_⟩
  rw [h₀]
  intro a b h
  simpa only [Matrix.one_mulVec] using h

def Spark (e : Fin s ⊕ Fin g ≃ Fin l) (d : ℕ) (x : Fin m → Fin g → ℂ) : Prop :=
  ∀ ρ : Fin d ↪ Fin m,∀ a : Fin d → ℂ,∃ p : Module.Dual ℂ (Fin l → ℂ),
    ∀ i,p (push e (x (ρ i)))=a i

theorem spark_layout (e : Fin s ⊕ Fin g ≃ Fin l) (hg : d≤g)
    {x : Fin m → Fin g → ℂ} (H : Separates t x y w u Q) :
    ∃ x' : Fin m → Fin g → ℂ,Separates t x' y w u Q ∧ Spark e d x' := by
  classical
  have hm := Contact.generic_injective (headSquare t y w u Q g)
    ⟨tile x,(head_iff t y w u Q (tile x)).mp H⟩
  obtain ⟨v,hv,hρ⟩ := (hm.and (Contact.generic_forall (corner_open (m:=m) hg))).nonempty
  refine ⟨tiles v,(head_iff t y w u Q v).mpr hv,fun ρ a => ?_⟩
  let M := (corner hg ρ).map (eval v)
  have hi : Function.Injective M.mulVecLin := hρ ρ
  obtain ⟨f,hf⟩ := LinearMap.injective_iff_surjective.mp hi a
  refine ⟨∑ j,f j • LinearMap.proj (e (.inr (Fin.castLE hg j))),fun i => ?_⟩
  have he : (∑ j,v (ρ i, Fin.castLE hg j) * f j)=a i := by
    simpa [M,corner,Matrix.mulVec,dotProduct] using congrFun hf i
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    push,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,tiles]
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans he

#print axioms head_iff
#print axioms spark_layout
end
end RectangularH3.Four.Bins.Flex.Order

/-! Even when the donor has more labels than the head has room, use its
active readings to bound each pure-line intersection. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open Module Submodule
open Shape (Projection read test)
open Shape.Opposite.Asym (push)
open Shape.Opposite.Asym.Cascade (Protected)
variable {K l m J s g D n : ℕ} {P : Type*} [Fintype P]

theorem spark_drop {y : Fin m → P → ℂ} {Q : Projection P K}
    {e : Fin s ⊕ Fin g ≃ Fin l} {z : Fin m → Fin g → ℂ}
    (hs : Protected y D Q) (hz : Spark e (D+1) z) (hn : l≤n+(D+1))
    (X : Submodule ℂ ((Fin l → ℂ) →ₗ[ℂ] (Fin K → ℂ)))
    (hr : ∀ f∈X,∀ i,Shape.Opposite.Erasure.arm (Q 0) (f (push e (z i))) (y i)=0)
    (x : Fin K → ℂ) (hx : x≠0) :
    finrank ℂ (X⊓TwoProbe.fiber (Fin l → ℂ) (ℂ ∙ x) :
      Submodule ℂ ((Fin l → ℂ) →ₗ[ℂ] (Fin K → ℂ)))≤n := by
  classical
  let U := Shape.Opposite.Erasure.arm (Q 0)
  let S := Finset.univ.filter fun i => U x (y i)≠0
  have hm : D<S.card := by
    by_contra! h
    apply hx
    apply hs S h
    intro i hi
    by_contra hv
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  let r : Fin (D+1) ↪ ↥S := (Fin.castLEEmb (by rw [Fintype.card_coe];exact hm)).trans
    (Fintype.equivFin (↥S)).symm.toEmbedding
  let ρ := r.trans (Function.Embedding.subtype fun i => i∈S)
  have ht : ∀ i : Fin (D+1), U x (y (ρ i))≠0 :=
    fun i => (Finset.mem_filter.mp (r i).property).2
  have he := TwoProbe.counted_drop U X (fun i => y (ρ i)) (fun i => push e (z (ρ i)))
    (hz ρ) (fun f hf i => hr f hf _) x hx Finset.univ (fun i _ => ht i)
  rw [Finset.card_univ,Fintype.card_fin,Module.finrank_pi,Fintype.card_fin] at he
  omega

#print axioms spark_drop
end
end RectangularH3.Four.Bins.Flex.Order
