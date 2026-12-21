import D8GaleFiniteLift1353

namespace RectangularH3.Gale
open Matrix
open scoped BigOperators
noncomputable section

variable {A B R S J E G : Type*}
  [Fintype A] [Fintype B] [Fintype S] [Fintype E] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq E]

abbrev GaleF1422 := ZMod 1009

def pairZero1422 (x : R → A → ℤ) (y : R → B → ℤ)
    (V : B → A → GaleF1422) : Prop :=
  ∀ r, (∑ j, (y r j : GaleF1422) * ∑ i, (x r i : GaleF1422) * V j i) = 0

def armsZero1422 (x : R → A → ℤ) (y : R → B → ℤ) (r : R)
    (V : B → A → GaleF1422) : Prop :=
  (∀ i, (∑ j, (y r j : GaleF1422) * V j i) = 0) ∧
  (∀ j, (∑ i, (x r i : GaleF1422) * V j i) = 0)

omit [Fintype E] [Fintype G] [DecidableEq E] in
theorem actual_gale_zero_rows1422 (s : S → R) (L : J → S → ℤ)
    (x : R → A → ℤ) (y : R → B → ℤ)
    (v : S × B × A → GaleF1422)
    (h : ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec v = 0) :
    (∀ t, pairZero1422 x y (fun j i => v (t,j,i))) ∧
    (∀ t, armsZero1422 x y (s t) (fun j i => v (t,j,i))) ∧
    (∀ r j i, (∑ t, (L r t : GaleF1422) * v (t,j,i)) = 0) := by
  have hm (r : J) (j : B) (i : A) :
      ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec v (.inl (r,j,i)) =
        ∑ t, (L r t : GaleF1422) * v (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,integralGaleTest,apply_ite,ite_mul,
      ite_and]
  have hp (t : S) (r : R) :
      ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec v (.inr (t,.inl r)) =
        ∑ j, (y r j : GaleF1422) * ∑ i, (x r i : GaleF1422) * v (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,integralGaleTest,apply_ite,ite_mul,
      Finset.mul_sum,mul_assoc]
  have h1 (t : S) (i : A) :
      ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec v (.inr (t,.inr (.inl i))) =
        ∑ j, (y (s t) j : GaleF1422) * v (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,integralGaleTest,apply_ite,ite_mul]
  have h2 (t : S) (j : B) :
      ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec v (.inr (t,.inr (.inr j))) =
        ∑ i, (x (s t) i : GaleF1422) * v (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,integralGaleTest,apply_ite,ite_mul]
  exact ⟨fun t r => (hp t r).symm.trans (congrFun h _),
    fun t => ⟨fun i => (h1 t i).symm.trans (congrFun h _),fun j => (h2 t j).symm.trans (congrFun h _)⟩,
    fun r j i => (hm r j i).symm.trans (congrFun h _)⟩

omit [Fintype A] [Fintype B] [Fintype S] [Fintype E] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq E] in
def galeReduced1422 (L : J → S → ℤ) (H : S → Matrix E G GaleF1422) :
    Matrix (J × E) (S × G) GaleF1422 :=
  fun (r,e) (t,w) => (L r t : GaleF1422) * H t e w

/-- One-sided physical kernel factorizations suffice. No right-to-left
nullspace claim is needed for either the pair or the selected arm rows. -/
theorem actual_gale_inj_of_factored1422
    (s : S → R) (L : J → S → ℤ) (x : R → A → ℤ) (y : R → B → ℤ)
    (N : Matrix (B × A) E GaleF1422) (H : S → Matrix E G GaleF1422)
    (pick : E → B × A)
    (hFree : ∀ a b, N (pick a) b = if a = b then 1 else 0)
    (hPair : ∀ V, pairZero1422 x y V → ∃ z, ∀ j i, V j i = N.mulVec z (j,i))
    (hArm : ∀ t z, armsZero1422 x y (s t) (fun j i => N.mulVec z (j,i)) →
      ∃ w, z = (H t).mulVec w)
    (hRed : Function.Injective (galeReduced1422 L H).mulVec) :
    Function.Injective ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec := by
  intro u v huv
  let f := u-v
  have he : ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec f = 0 := by
    change ((integralGaleTest s L x y).map (Int.castRingHom GaleF1422)).mulVec (u-v) = 0
    rw [Matrix.mulVec_sub, huv, sub_self]
  obtain ⟨hp,ha,hm⟩ := actual_gale_zero_rows1422 s L x y f he
  choose z hz using fun t => hPair _ (hp t)
  have har (t : S) : armsZero1422 x y (s t) (fun j i => N.mulVec (z t) (j,i)) := by
    have ht : (fun j i => N.mulVec (z t) (j,i)) = fun j i => f (t,j,i) := by
      funext j i
      exact (hz t j i).symm
    rw [ht]
    exact ha t
  choose w hw using fun t => hArm t (z t) (har t)
  have hf (t : S) (e : E) : f (t,(pick e).1,(pick e).2) = z t e := by
    rw [hz]
    change N.mulVec (z t) (pick e) = z t e
    simp [Matrix.mulVec,dotProduct,hFree,ite_mul]
  let ww : S × G → GaleF1422 := fun (t,g) => w t g
  have h0 : (galeReduced1422 L H).mulVec ww = 0 := by
    funext ⟨r,e⟩
    have hh := hm r (pick e).1 (pick e).2
    simp only [hf,hw] at hh
    simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,galeReduced1422,ww,
      Finset.mul_sum,mul_assoc] using hh
  have hw0 : ww = 0 := hRed (h0.trans (Matrix.mulVec_zero _).symm)
  apply sub_eq_zero.mp
  funext ⟨t,j,i⟩
  change f (t,j,i) = 0
  have ht : w t = 0 := by
    funext g
    exact congrFun hw0 (t,g)
  rw [hz, hw, ht, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rfl

#print axioms actual_gale_zero_rows1422
#print axioms actual_gale_inj_of_factored1422
end
end RectangularH3.Gale
