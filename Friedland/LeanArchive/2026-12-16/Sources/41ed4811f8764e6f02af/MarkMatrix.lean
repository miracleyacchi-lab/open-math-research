import RadialRank
import RankOpen
import GaleCells

/-! Literal full marked Ann matrix, its radial containment, universal
dimension lower bound and exact rank-open relabeling. -/
namespace RectangularH3.Gale
open Nodal MvPolynomial
noncomputable section

variable {A B R : Type*} [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

abbrev Forms (A B : Type*) := B × A → ℂ
abbrev Xat (z : Vars A B R → ℂ) (p : R) (i : A) := z (p,.inl i)
abbrev Yat (z : Vars A B R → ℂ) (p : R) (j : B) := z (p,.inr j)

def normalM (p : R) : Matrix (R ⊕ A ⊕ B) (B × A) (MvPolynomial (Vars A B R) ℂ) :=
  fun q (j,i) => match q with
  | .inl q => radM q (j,i)
  | .inr (.inl a) => if i=a then X (p,.inr j) else 0
  | .inr (.inr b) => if j=b then X (p,.inl i) else 0

def normal (z : Vars A B R → ℂ) (p : R) : Submodule ℂ (Forms A B) :=
  LinearMap.ker ((normalM p).map (eval z)).mulVecLin

theorem normal_iff (z : Vars A B R → ℂ) (p : R) (F : Forms A B) :
    F ∈ normal z p ↔ Ann (Xat z) (Yat z) p (fun j i => F (j,i)) := by
  change ((normalM p).map (eval z)).mulVec F = 0 ↔ _
  have hrad (q : R) : ((normalM p).map (eval z)).mulVec F (.inl q) =
      radial (Xat z) (Yat z) (fun j i => F (j,i)) q := rad_action z F q
  have ha (i : A) : ((normalM p).map (eval z)).mulVec F (.inr (.inl i)) =
      ∑ j, Yat z p j * F (j,i) := by
    simp [Matrix.mulVec,dotProduct,normalM,Fintype.sum_prod_type,apply_ite,ite_mul]
  have hb (j : B) : ((normalM p).map (eval z)).mulVec F (.inr (.inr j)) =
      ∑ i, Xat z p i * F (j,i) := by
    simp [Matrix.mulVec,dotProduct,normalM,Fintype.sum_prod_type,apply_ite,ite_mul]
  constructor
  · intro h
    exact ⟨fun q => (hrad q).symm.trans (congrFun h _),
      fun i => (ha i).symm.trans (congrFun h _),fun j => (hb j).symm.trans (congrFun h _)⟩
  · rintro ⟨hr,h1,h2⟩
    funext q
    rcases q with q|i|j
    · exact (hrad q).trans (hr q)
    · exact (ha i).trans (h1 i)
    · exact (hb j).trans (h2 j)

theorem normal_le_rad (z : Vars A B R → ℂ) (p : R) : normal z p ≤ radSpace z := by
  intro F hF
  change (radM.map (eval z)).mulVec F = 0
  funext q
  rw [rad_action]
  exact ((normal_iff z p F).mp hF).1 q

variable [Fintype R]

theorem normal_dim_ge (z : Vars A B R → ℂ) (p : R) (a : A) (b : B)
    (hx : Xat z p a ≠ 0) (hy : Yat z p b ≠ 0) {k : ℕ}
    (hk : Fintype.card R+(Fintype.card A-1)+(Fintype.card B-1)+k ≤
      Fintype.card A * Fintype.card B) :
    k ≤ Module.finrank ℂ (normal z p) := by
  let D := LinearMap.ker (compressed (Xat z) (Yat z) p a b)
  let i : D →ₗ[ℂ] normal z p :=
    { toFun := fun F => ⟨fun q => F.val q.1 q.2,
        (normal_iff z p _).mpr ((compressed_ker (Xat z) (Yat z) p a b hx hy F.val).mp F.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective i := by
    intro F G h
    apply Subtype.ext
    funext j a
    exact congrFun (congrArg Subtype.val h) (j,a)
  exact (compressed_dim_ge (Xat z) (Yat z) p a b hk).trans
    (LinearMap.finrank_le_finrank_of_injective hi)

def reparam (e : R ≃ R) (z : Vars A B R → ℂ) : Vars A B R → ℂ := fun (p,t) => z (e p,t)

omit [DecidableEq A] [DecidableEq B] [Fintype R] in
theorem ann_reparam (e : R ≃ R) (z : Vars A B R → ℂ) (p : R) (F : B → A → ℂ) :
    Ann (Xat (reparam e z)) (Yat (reparam e z)) p F ↔ Ann (Xat z) (Yat z) (e p) F := by
  constructor
  · rintro ⟨hr,ha,hb⟩
    refine ⟨fun q => ?_,ha,hb⟩
    obtain ⟨q,rfl⟩ := e.surjective q
    exact hr q
  · rintro ⟨hr,ha,hb⟩
    exact ⟨fun q => hr (e q),ha,hb⟩

omit [Fintype R] in
theorem normal_reparam (e : R ≃ R) (z : Vars A B R → ℂ) (p : R) :
    normal (reparam e z) p = normal z (e p) := by
  ext F
  rw [normal_iff,normal_iff,ann_reparam]

theorem generic_normal_dim_le (z : Vars A B R → ℂ) (p : R) :
    Contact.Generic (fun q : Vars A B R → ℂ =>
      Module.finrank ℂ (normal q p) ≤ Module.finrank ℂ (normal z p)) := by
  apply (generic_rank_ge (normalM p) z).mono
  intro q h
  have hz := ((normalM p).map (eval z)).mulVecLin.finrank_range_add_finrank_ker
  have hq := ((normalM p).map (eval q)).mulVecLin.finrank_range_add_finrank_ker
  change rankC ((normalM p).map (eval z)) + Module.finrank ℂ (normal z p) = _ at hz
  change rankC ((normalM p).map (eval q)) + Module.finrank ℂ (normal q p) = _ at hq
  omega

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem generic_anchor (a : A) (b : B) :
    Contact.Generic (fun z : Vars A B R → ℂ => ∀ p : R, Xat z p a ≠ 0 ∧ Yat z p b ≠ 0) := by
  apply Contact.generic_forall
  intro p
  exact (show Contact.Generic (fun z : Vars A B R → ℂ => Xat z p a ≠ 0) from
    ⟨X (p,.inl a),X_ne_zero _,fun z h => by simpa only [eval_X] using h⟩).and
    ⟨X (p,.inr b),X_ne_zero _,fun z h => by simpa only [eval_X] using h⟩

#print axioms normal_dim_ge
#print axioms generic_normal_dim_le
end
end RectangularH3.Gale
