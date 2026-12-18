import SixOneCommonSurj140
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import RadoQuotient139
import Mathlib.Tactic.Ring


namespace RectangularH3.SmallWide.NearRep150
open Matrix MvPolynomial Submodule Module
open scoped BigOperators Matrix
noncomputable section
variable {F : Type*} [Field F]

/-- Compress a genuine matrix onto the coordinates of its range.
The same left test is held fixed under every specialization. -/
theorem rank_compress {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J F) :
    ∃ B : Matrix (Fin A.rank) I F,Function.Surjective (B*A).mulVec := by
  classical
  let U := LinearMap.range A.mulVecLin
  change ∃ B : Matrix (Fin (finrank F U)) I F,Function.Surjective (B*A).mulVec
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let e := (Module.finBasis F U).equivFun
  let L := e.toLinearMap.comp (U.projectionOnto V hV)
  let B := LinearMap.toMatrix' L
  refine ⟨B,fun y => ?_⟩
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp (e.symm y).property
  refine ⟨z,?_⟩
  rw [← Matrix.mulVec_mulVec]
  change (LinearMap.toMatrix' L).mulVec (A.mulVec z)=y
  rw [LinearMap.toMatrix'_mulVec]
  change e (U.projectionOnto V hV (A.mulVec z))=y
  change A.mulVec z=(e.symm y).val at hz
  rw [hz,Submodule.projectionOnto_apply_left,e.apply_symm_apply]

theorem surj_rank_eq {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J F)
    (hA : Function.Surjective A.mulVec) : A.rank=Fintype.card I := by
  unfold Matrix.rank
  rw [LinearMap.range_eq_top.mpr hA,finrank_top,finrank_pi]

variable {P : Type*} [Infinite F]

/-- One nonempty legitimate common chart has every augmented rank
maximal on that chart. Witnesses for different cuts are only used
to certify nonzero determinant polynomials. -/
theorem common_admissible_maximal_rank {G : Type*} [Fintype G]
    {I J : G→Type*} [∀ g,Fintype (I g)] [∀ g,Fintype (J g)]
    (A : ∀ g,Matrix (I g) (J g) (MvPolynomial P F)) (valid : (P→F)→Prop)
    {D : MvPolynomial P F} (hD : D≠0) (hv : ∀ x,eval x D≠0 → valid x) :
    ∃ x,eval x D≠0 ∧ ∀ g q,valid q → ((A g).map (eval q)).rank≤((A g).map (eval x)).rank := by
  classical
  have hex : ∃ x : P→F,eval x D≠0 := by
    by_contra! hn
    exact hD (MvPolynomial.funext (fun p => by rw [hn,map_zero]))
  obtain ⟨x₀,hx₀⟩ := hex
  have hmax (g : G) : ∃ x,valid x ∧ ∀ y,valid y →
      ((A g).map (eval y)).rank≤((A g).map (eval x)).rank := by
    let S := (Finset.range (Fintype.card (I g)+1)).filter (fun k =>
      ∃ x : P→F,valid x ∧ ((A g).map (eval x)).rank=k)
    have memS (x : P→F) (hx : valid x) : ((A g).map (eval x)).rank∈S := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Matrix.rank_le_card_height _)),x,hx,rfl⟩
    have hn : S.Nonempty := ⟨_,memS x₀ (hv x₀ hx₀)⟩
    obtain ⟨x,hx,hr⟩ := (Finset.mem_filter.mp (S.max'_mem hn)).2
    refine ⟨x,hx,fun y hy => ?_⟩
    rw [hr]
    exact Finset.le_max' S _ (memS y hy)
  choose p hp hup using hmax
  let r (g : G) := ((A g).map (eval (p g))).rank
  choose B hB using fun g => rank_compress ((A g).map (eval (p g)))
  let Q (g : G) : Matrix (Fin (r g)) (J g) (MvPolynomial P F) :=
    ((B g).map (C : F→+* MvPolynomial P F))*(A g)
  have hQ (g : G) (x : P→F) : (Q g).map (eval x)=B g*((A g).map (eval x)) := by
    have hb : ((B g).map (C : F→+* MvPolynomial P F)).map (eval x)=B g := by ext; simp
    unfold Q
    rw [Matrix.map_mul,hb]
  have hsurj (g : G) : ∃ x : P→F,Function.Surjective ((Q g).map (eval x)).mulVec := by
    refine ⟨p g,?_⟩
    rw [hQ]
    exact hB g
  obtain ⟨x,hx,hQx⟩ :=
    RectangularH3.FirstAxes.SixOne.normalized_common_receiver_open Q hsurj hD
  refine ⟨x,hx,fun g q hq => (hup g q hq).trans ?_⟩
  have hdet := hQx g
  rw [hQ] at hdet
  have hh := surj_rank_eq _ hdet
  rw [Fintype.card_fin] at hh
  change r g≤((A g).map (eval x)).rank
  rw [← hh]
  exact Matrix.rank_mul_le_right _ _

/-- Pointwise relabeling is verified before choosing the common receiver
point. At that point, all maxima are symmetric at once. -/
theorem common_symmetric_maximal_rank {G : Type*} [Fintype G]
    {I J : G→Type*} [∀ g,Fintype (I g)] [∀ g,Fintype (J g)]
    (A : ∀ g,Matrix (I g) (J g) (MvPolynomial P F)) (valid : (P→F)→Prop)
    {D : MvPolynomial P F} (hD : D≠0) (hv : ∀ x,eval x D≠0 → valid x)
    (rel : G→G→Prop) (hsym : ∀ {g h},rel g h → rel h g)
    (relabel : ∀ g h,rel g h → ∀ p,valid p → ∃ q,valid q ∧
      ((A g).map (eval p)).rank=((A h).map (eval q)).rank) :
    ∃ x,eval x D≠0 ∧
      (∀ g q,valid q → ((A g).map (eval q)).rank≤((A g).map (eval x)).rank) ∧
      ∀ g h,rel g h → ((A g).map (eval x)).rank=((A h).map (eval x)).rank := by
  obtain ⟨x,hx,hmax⟩ := common_admissible_maximal_rank A valid hD hv
  refine ⟨x,hx,hmax,fun g h hrel => le_antisymm ?_ ?_⟩
  · obtain ⟨q,hq,he⟩ := relabel g h hrel x (hv x hx)
    exact he.le.trans (hmax h q hq)
  · obtain ⟨q,hq,he⟩ := relabel h g (hsym hrel) x (hv x hx)
    exact he.le.trans (hmax g q hq)

#print axioms rank_compress
#print axioms common_admissible_maximal_rank
#print axioms common_symmetric_maximal_rank
end
end RectangularH3.SmallWide.NearRep150


namespace RectangularH3.SmallWide.NearRep150
open Matrix Submodule Module RectangularH3.OddBoundary139
open scoped BigOperators Matrix
noncomputable section
variable {R F I O L S : Type*} [Field F]

def augmented (H : Matrix I O R) (A : S→Matrix I L R) (T : Finset S) :
    Matrix I (O ⊕ ((↑T : Set S) × L)) R :=
  Matrix.of fun i j => j.elim (H i) (fun ul => A ul.1.val i ul.2)

theorem augmented_range [Fintype O] [Fintype L]
    (H : Matrix I O F) (A : S→Matrix I L F) (T : Finset S) :
    LinearMap.range (augmented H A T).mulVecLin =
      LinearMap.range H.mulVecLin ⊔ joint (fun i => LinearMap.range (A i).mulVecLin) T := by
  classical
  rw [Matrix.range_mulVecLin]
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ ?_)
  · rintro x ⟨o,rfl⟩
    rcases o with o|⟨u,l⟩
    · change H.col o∈_
      have hm : H.col o∈LinearMap.range H.mulVecLin := by
        rw [Matrix.range_mulVecLin]
        exact Submodule.subset_span (Set.mem_range_self o)
      exact (le_sup_left : LinearMap.range H.mulVecLin≤_) hm
    · change (A u.val).col l∈_
      have hm : (A u.val).col l∈LinearMap.range (A u.val).mulVecLin := by
        rw [Matrix.range_mulVecLin]
        exact Submodule.subset_span (Set.mem_range_self l)
      have hj : LinearMap.range (A u.val).mulVecLin ≤
          joint (fun i => LinearMap.range (A i).mulVecLin) T := Finset.le_sup (f:=fun i => LinearMap.range (A i).mulVecLin) u.property
      exact (le_sup_right : joint (fun i => LinearMap.range (A i).mulVecLin) T≤_) (hj hm)
  · rw [Matrix.range_mulVecLin]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨o,rfl⟩
    exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl o,rfl⟩)
  · apply Finset.sup_le
    intro u hu
    rw [Matrix.range_mulVecLin]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨l,rfl⟩
    exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr (⟨u,hu⟩,l),rfl⟩)

theorem augmented_rank [Fintype I] [Fintype O] [Fintype L]
    (H : Matrix I O F) (A : S→Matrix I L F) (T : Finset S) :
    let Q := LinearMap.range H.mulVecLin
    (augmented H A T).rank =
      finrank F Q+finrank F (joint (fun i => LinearMap.range (Q.mkQ.comp (A i).mulVecLin)) T) := by
  dsimp only
  rw [Matrix.rank,augmented_range]
  let Q := LinearMap.range H.mulVecLin
  have hm : (fun i : S => LinearMap.range (Q.mkQ.comp (A i).mulVecLin)) =
      (fun i : S => (LinearMap.range (A i).mulVecLin).map Q.mkQ) := by
    funext i
    exact LinearMap.range_comp _ _
  change _ = finrank F Q + finrank F (joint (fun i => LinearMap.range (Q.mkQ.comp (A i).mulVecLin)) T)
  rw [hm,joint_map]
  exact (quotient_joint_dim _ _).symm.trans (Nat.add_comm _ _)

def thirdAxisMatrix {K J : Type*} [DecidableEq J] [Zero R] (Y : K→R) : Matrix (K×J) J R :=
  Matrix.of fun kl j => if kl.2=j then Y kl.1 else 0

def actualThirdProduct {K J : Type*} (Y : K→F) : (J→F)→ₗ[F] (K×J→F) where
  toFun z kl := Y kl.1*z kl.2
  map_add' z w := by
    funext kl
    exact mul_add _ _ _
  map_smul' c z := by
    funext kl
    change Y kl.1*(c*z kl.2)=c*(Y kl.1*z kl.2)
    ring

theorem thirdAxisMatrix_actual {K J : Type*} [Fintype J] [DecidableEq J] (Y : K→F) :
    (thirdAxisMatrix Y : Matrix (K×J) J F).mulVecLin=actualThirdProduct Y := by
  apply LinearMap.ext
  intro z
  funext kl
  change (∑ j, (if kl.2=j then Y kl.1 else 0)*z j)=Y kl.1*z kl.2
  rw [Fintype.sum_eq_single kl.2]
  · simp
  · intro j hj
    rw [if_neg (Ne.symm hj),zero_mul]

theorem literal_augmented_rank {K J : Type*} [Fintype K] [Fintype J] [Fintype O]
    [DecidableEq J] (H : Matrix (K×J) O F) (Y : S→K→F) (T : Finset S) :
    let Q := LinearMap.range H.mulVecLin
    (augmented H (fun i => thirdAxisMatrix (Y i)) T).rank =
      finrank F Q+finrank F (joint (fun i => LinearMap.range (Q.mkQ.comp (actualThirdProduct (Y i)))) T) := by
  have h := augmented_rank H (fun i => thirdAxisMatrix (Y i)) T
  dsimp only at h ⊢
  let Q := LinearMap.range H.mulVecLin
  have he : (fun i : S => LinearMap.range (Q.mkQ.comp (thirdAxisMatrix (Y i)).mulVecLin)) =
      (fun i : S => LinearMap.range (Q.mkQ.comp (actualThirdProduct (Y i)))) := by
    funext i
    rw [thirdAxisMatrix_actual]
  change _ = finrank F Q + finrank F (joint (fun i => LinearMap.range (Q.mkQ.comp (thirdAxisMatrix (Y i)).mulVecLin)) T) at h
  rw [he] at h
  exact h

/-- Relabeling a marked source does not change the Cauchy derivative
plane. Both its slopes and its coefficient coordinates are relabeled. -/
theorem cauchy_relabel {C C' K : Type*} [Fintype C] [Fintype C']
    (e : C'≃C) (Y : C→K→F) (s v w : C→F) (t u : F) (k : K) :
    (∑ l : C',w (e l)*((v (e l)-u)/(s (e l)-t))*Y (e l) k) =
      ∑ l : C,w l*((v l-u)/(s l-t))*Y l k :=
  e.sum_comp (fun l => w l*((v l-u)/(s l-t))*Y l k)

#print axioms augmented_range
#print axioms literal_augmented_rank
#print axioms cauchy_relabel
end
end RectangularH3.SmallWide.NearRep150

namespace RectangularH3.SmallWide.NearRep150
open Matrix MvPolynomial Submodule Module RectangularH3.OddBoundary139
open scoped BigOperators Matrix
noncomputable section
variable {F : Type*} [Field F]

theorem augmented_relabel_rank {I O L S S' : Type*} [Fintype I] [Fintype O] [Fintype L]
    (H H' : Matrix I O F) (A : S→Matrix I L F) (A' : S'→Matrix I L F)
    (T : Finset S) (T' : Finset S') (e : (↑T : Set S) ≃ (↑T' : Set S'))
    (hH : LinearMap.range H.mulVecLin=LinearMap.range H'.mulVecLin)
    (hA : ∀ i, A i.val=A' (e i).val) :
    (augmented H A T).rank=(augmented H' A' T').rank := by
  classical
  have hj : joint (fun i => LinearMap.range (A i).mulVecLin) T =
      joint (fun i => LinearMap.range (A' i).mulVecLin) T' := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      have hh := hA ⟨i,hi⟩
      change A i=A' (e ⟨i,hi⟩).val at hh
      rw [hh]
      exact Finset.le_sup (f:=fun j => LinearMap.range (A' j).mulVecLin) (e ⟨i,hi⟩).property
    · apply Finset.sup_le
      intro i hi
      have hh := hA (e.symm ⟨i,hi⟩)
      rw [e.apply_symm_apply] at hh
      change A (e.symm ⟨i,hi⟩).val=A' i at hh
      rw [← hh]
      exact Finset.le_sup (f:=fun j => LinearMap.range (A j).mulVecLin) (e.symm ⟨i,hi⟩).property
  rw [Matrix.rank,Matrix.rank,augmented_range,augmented_range,hH,hj]

variable {P : Type*} [Infinite F]

omit [Infinite F] in
theorem eval_actual_augmented {K J O S : Type*} [DecidableEq J]
    (H : Matrix (K×J) O (MvPolynomial P F)) (Y : S→K→MvPolynomial P F)
    (T : Finset S) (p : P→F) :
    (augmented H (fun i => (thirdAxisMatrix (Y i) : Matrix (K×J) J _)) T).map (eval p) =
      augmented (H.map (eval p)) (fun i => thirdAxisMatrix (fun k => eval p (Y i k))) T := by
  ext kl u
  rcases u with u|⟨i,l⟩
  · rfl
  · by_cases he : kl.2=l
    · simp [augmented,thirdAxisMatrix,he]
    · simp [augmented,thirdAxisMatrix,he]

/-- Actual product-axis choices and actual foreground ranges at one
common, admissible receiver point. The only symmetry input is a
relabeling of the underlying middle vectors and preservation of the
foreground span, not an assumption about the ranks at the chosen point. -/
theorem common_literal_receiver_symmetry {K J O G : Type*}
    [Fintype K] [Fintype J] [Fintype O] [Fintype G] [DecidableEq J]
    {ns : G→ℕ}
    (H : Matrix (K×J) O (MvPolynomial P F))
    (Y : ∀ g,Fin (ns g)→K→MvPolynomial P F)
    (valid : (P→F)→Prop) {D : MvPolynomial P F} (hD : D≠0)
    (hv : ∀ p,eval p D≠0 → valid p)
    (transport : ∀ g (T Q : Finset (Fin (ns g))), T.card=Q.card →
      ∀ p,valid p → ∃ q,valid q ∧
        LinearMap.range (H.map (eval p)).mulVecLin=LinearMap.range (H.map (eval q)).mulVecLin ∧
        ∃ e : (↑T : Set (Fin (ns g))) ≃ (↑Q : Set (Fin (ns g))),
          ∀ i k,eval p (Y g i.val k)=eval q (Y g (e i).val k)) :
    ∃ p,eval p D≠0 ∧
      let B := LinearMap.range (H.map (eval p)).mulVecLin
      ∀ g (T Q : Finset (Fin (ns g))), T.card=Q.card →
        finrank F (joint (fun i => LinearMap.range
          (B.mkQ.comp (actualThirdProduct (fun k => eval p (Y g i k))))) T) =
        finrank F (joint (fun i => LinearMap.range
          (B.mkQ.comp (actualThirdProduct (fun k => eval p (Y g i k))))) Q) := by
  classical
  let C := Σ g,Finset (Fin (ns g))
  let M (u : C) := augmented H
    (fun i => (thirdAxisMatrix (Y u.1 i) : Matrix (K×J) J _)) u.2
  let same (u v : C) : Prop := u.1=v.1 ∧ u.2.card=v.2.card
  have hrel (u v : C) (he : same u v) (x : P→F) (hx : valid x) :
      ∃ y,valid y ∧ ((M u).map (eval x)).rank=((M v).map (eval y)).rank := by
    obtain ⟨g,T⟩ := u
    obtain ⟨h,Q⟩ := v
    obtain ⟨he,hc⟩ := he
    change g=h at he
    subst h
    obtain ⟨y,hy,hH,e,he⟩ := transport g T Q hc x hx
    refine ⟨y,hy,?_⟩
    change ((augmented H (fun i => thirdAxisMatrix (Y g i)) T).map (eval x)).rank=
      ((augmented H (fun i => thirdAxisMatrix (Y g i)) Q).map (eval y)).rank
    rw [eval_actual_augmented,eval_actual_augmented]
    refine augmented_relabel_rank _ _ _ _ T Q e hH (fun i => ?_)
    have h := funext (he i)
    rw [h]
  obtain ⟨p,hp,_,hh⟩ := common_symmetric_maximal_rank M valid hD hv same
    (fun h => ⟨h.1.symm,h.2.symm⟩) hrel
  refine ⟨p,hp,?_⟩
  dsimp only
  intro g T Q he
  have hr := hh (⟨g,T⟩ : C) (⟨g,Q⟩ : C) ⟨rfl,he⟩
  change ((augmented H (fun i => thirdAxisMatrix (Y g i)) T).map (eval p)).rank =
    ((augmented H (fun i => thirdAxisMatrix (Y g i)) Q).map (eval p)).rank at hr
  rw [eval_actual_augmented,eval_actual_augmented,literal_augmented_rank,literal_augmented_rank] at hr
  exact Nat.add_left_cancel hr

#print axioms augmented_relabel_rank
#print axioms eval_actual_augmented
#print axioms common_literal_receiver_symmetry
end
end RectangularH3.SmallWide.NearRep150
