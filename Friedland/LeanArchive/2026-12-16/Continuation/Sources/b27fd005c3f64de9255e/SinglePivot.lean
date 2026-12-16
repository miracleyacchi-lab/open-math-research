import DoubleGale

/-! The kernel of one literal receiver-plus-pivot equation is exactly the
pivot intersection once ordinary receiver independence holds. -/
namespace RectangularH3.Gale
open Nodal MvPolynomial
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B] [Fintype S]
variable [DecidableEq A] [DecidableEq B] [DecidableEq S]

def oneTag (s : S → R) (p : R) : S ⊕ Unit → R := Sum.elim s (fun _ => p)

abbrev OneMatrix (A B R S : Type*) :=
  Matrix (GaleRow A B R (S ⊕ Unit) Unit) ((S ⊕ Unit) × B × A)
    (MvPolynomial (Vars A B R) ℂ)

def oneM (s : S → R) (p : R) : OneMatrix A B R S :=
  test (oneTag s p) (fun _ _ => 1)

abbrev OneForms (A B S : Type*) := (S ⊕ Unit) × B × A → ℂ

def oneKer (z : Vars A B R → ℂ) (s : S → R) (p : R) : Submodule ℂ (OneForms A B S) :=
  LinearMap.ker ((oneM s p).map (eval z)).mulVecLin

def oneRead (f : OneForms A B S) (t : S ⊕ Unit) : Forms A B :=
  fun (j,i) => f (t,j,i)

set_option maxHeartbeats 750000 in
theorem oneKer_iff (z : Vars A B R → ℂ) (s : S → R) (p : R) (f : OneForms A B S) :
    f ∈ oneKer z s p ↔
      (∀ t, oneRead f t ∈ normal z (oneTag s p t)) ∧
      ((∑ t, oneRead f (.inl t)) + oneRead f (.inr ()) = 0) := by
  change ((test (oneTag s p) (fun _ : Unit => fun _ => 1)).map (eval z)).mulVec f = 0 ↔ _
  rw [test_kernel]
  constructor
  · rintro ⟨hF,hs⟩
    refine ⟨fun t => (normal_iff z (oneTag s p t) (oneRead f t)).mpr (hF t),?_⟩
    funext ⟨j,a⟩
    simpa only [oneRead,Fintype.sum_sum_type,Fintype.sum_unique,one_mul,Pi.add_apply,
      Pi.zero_apply,Finset.sum_apply] using hs () j a
  · rintro ⟨hF,hs⟩
    constructor
    · intro t
      exact (normal_iff z (oneTag s p t) (oneRead f t)).mp (hF t)
    · rintro ⟨⟩ j a
      simpa only [oneRead,Fintype.sum_sum_type,Fintype.sum_unique,one_mul,Pi.add_apply,
        Pi.zero_apply,Finset.sum_apply] using congrFun hs (j,a)

variable (z : Vars A B R → ℂ) (s : S → R) (p : R)

def oneReceiver (f : oneKer z s p) : NormalList z s := fun t =>
  ⟨oneRead f.val (.inl t),(oneKer_iff z s p f.val).mp f.property |>.1 (.inl t)⟩

theorem one_balance (f : oneKer z s p) :
    sumNormals z s (oneReceiver z s p f) + oneRead f.val (.inr ()) = 0 :=
  ((oneKer_iff z s p f.val).mp f.property).2

def oneProj : oneKer z s p →ₗ[ℂ] pivotLine z p s where
  toFun f := ⟨oneRead f.val (.inr ()),⟨((oneKer_iff z s p f.val).mp f.property).1 (.inr ()),
    ⟨-oneReceiver z s p f, by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using one_balance z s p f)).symm⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oneProj_injective (h : Direct s (Xat z) (Yat z)) :
    Function.Injective (oneProj z s p) := by
  intro u v he
  let f := u-v
  have hz : oneProj z s p f = 0 := by rw [show f=u-v from rfl,map_sub,he,sub_self]
  have hv : oneRead f.val (.inr ()) = 0 := congrArg Subtype.val hz
  have hu := one_balance z s p f
  rw [hv,add_zero] at hu
  have hf : oneReceiver z s p f = 0 :=
    normalSum_injective z s h (hu.trans (map_zero (sumNormals z s)).symm)
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext ⟨q,j,a⟩
  rcases q with t|⟨⟩
  · exact congrFun (congrArg Subtype.val (congrFun hf t)) (j,a)
  · exact congrFun hv (j,a)

theorem oneProj_surjective : Function.Surjective (oneProj z s p) := by
  intro v
  obtain ⟨u,hu⟩ := v.property.2
  let f : OneForms A B S := fun (t,j,a) =>
    t.elim (fun t => -((u t).val (j,a))) (fun _ => v.val (j,a))
  have hf : f ∈ oneKer z s p := by
    apply (oneKer_iff z s p f).mpr
    constructor
    · rintro (t|⟨⟩)
      · exact (normal z _).neg_mem (u t).property
      · exact v.property.1
    · change (∑ t, -((u t).val : Forms A B)) + v.val = 0
      rw [Finset.sum_neg_distrib]
      change -sumNormals z s u + v.val = 0
      rw [hu,neg_add_cancel]
  exact ⟨⟨f,hf⟩,rfl⟩

theorem oneKer_dim (h : Direct s (Xat z) (Yat z)) :
    Module.finrank ℂ (oneKer z s p) = Module.finrank ℂ (pivotLine z p s) :=
  (LinearEquiv.ofBijective (oneProj z s p) ⟨oneProj_injective z s p h,oneProj_surjective z s p⟩).finrank_eq

theorem oneKer_reparam (e : R ≃ R) (s' : S → R) (p' : R)
    (he : ∀ t, e (oneTag s' p' t) = oneTag s p t) :
    oneKer (reparam e z) s' p' = oneKer z s p := by
  ext f
  simp only [oneKer_iff,normal_reparam,he]

variable [Fintype R]

theorem oneKer_open_le :
    Contact.Generic (fun w : Vars A B R → ℂ =>
      Module.finrank ℂ (oneKer w s p) ≤ Module.finrank ℂ (oneKer z s p)) := by
  apply (generic_rank_ge (oneM s p) z).mono
  intro q h
  have hz := ((oneM s p).map (eval z)).mulVecLin.finrank_range_add_finrank_ker
  have hq := ((oneM s p).map (eval q)).mulVecLin.finrank_range_add_finrank_ker
  change rankC ((oneM s p).map (eval z)) + Module.finrank ℂ (oneKer z s p) = _ at hz
  change rankC ((oneM s p).map (eval q)) + Module.finrank ℂ (oneKer q s p) = _ at hq
  omega

#print axioms oneKer_dim
#print axioms oneKer_open_le
end
end RectangularH3.Gale
