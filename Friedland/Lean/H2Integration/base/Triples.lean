import Ranks
-- ResearchVerification.Friedland.SquareH2.RowSpanIncrement
section


/-! Actual deficient-row witnesses for the sequential three-plane
group proof. Extend a basis of the old row span inside the
old-plus-new family, using exactly the rank increment many new
rows. If the increment is smaller than the number of new rows,
an omitted new row is expressed using ALL old rows and only the
selected new rows. This count, not the full new row count, is
needed for the sharp triple incidence budget. -/

namespace ResearchVerification.Friedland.SquareH2.RowSpanIncrement

open GroupBasisSelection
open scoped BigOperators

variable {O N I : Type}

def oldSpan (v : O → I → ℂ) : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range v)

def totalSpan (v : O → I → ℂ) (w : N → I → ℂ) :
    Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range (Sum.elim v w))

noncomputable def increment [Fintype I] (v : O → I → ℂ)
    (w : N → I → ℂ) : ℕ :=
  Module.finrank ℂ (totalSpan v w)-Module.finrank ℂ (oldSpan v)

theorem old_le_total (v : O → I → ℂ) (w : N → I → ℂ) :
    oldSpan v ≤ totalSpan v w := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem span_finset_card [Fintype I] {T : Type}
    (v : T → I → ℂ) (S : Finset T)
    (h : LinearIndepOn ℂ v (S : Set T)) :
    Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set T)))=S.card := by
  classical
  have he : Set.range (fun t : S => v t.val)=v '' (S : Set T) := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  have hi : LinearIndependent ℂ (fun t : S => v t.val) := h
  rw [← he,finrank_span_eq_card hi,Fintype.card_coe]

/-- There is a selected subset of new rows of exactly the rank
increment, and the old rows together with it span every new row. -/
theorem exists_new_basis [Fintype O] [Fintype N] [Fintype I]
    (v : O → I → ℂ) (w : N → I → ℂ) :
    ∃ S : Finset N,S.card=increment v w ∧
      ∀ n : N,w n ∈ Submodule.span ℂ
        (Set.range (Sum.elim v (fun j : S => w j.val))) := by
  classical
  let f : O ⊕ N → I → ℂ := Sum.elim v w
  let A : Finset (O ⊕ N) := Finset.univ.map
    ⟨Sum.inl,Sum.inl_injective⟩
  have hA (t : O ⊕ N) : t ∈ A ↔ ∃ o : O,t=Sum.inl o := by
    cases t with
    | inl o => simp [A]
    | inr n => simp [A]
  obtain ⟨b⟩ := exists_selected f A
  have hAv : f '' (A : Set (O ⊕ N))=Set.range v := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨o,rfl⟩ := (hA t).mp ht
      exact ⟨o,rfl⟩
    · rintro ⟨o,rfl⟩
      exact ⟨.inl o,(hA (.inl o)).mpr ⟨o,rfl⟩,rfl⟩
  have hs : Submodule.span ℂ (f '' (b.small : Set (O ⊕ N)))=oldSpan v := by
    unfold oldSpan
    rw [← hAv]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono b.small_subset)
    · exact Submodule.span_le.mpr b.small_span
  have hl : Submodule.span ℂ (f '' (b.large : Set (O ⊕ N)))=totalSpan v w := by
    unfold totalSpan
    change _=Submodule.span ℂ (Set.range f)
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨t,_,rfl⟩
      exact Set.mem_range_self t
    · exact Submodule.span_le.mpr b.large_span
  have hsmall := span_finset_card f b.small (small_indep f A b)
  have hlarge := span_finset_card f b.large b.large_indep
  rw [hs] at hsmall
  rw [hl] at hlarge
  let S : Finset N := Finset.univ.filter (fun n => Sum.inr n ∈ b.large)
  have hS (n : N) : n ∈ S ↔ Sum.inr n ∈ b.large := by simp [S]
  have hno (n : N) : Sum.inr n ∉ b.small := by
    intro H
    have HH := (hA (.inr n)).mp (b.small_subset H)
    rcases HH with ⟨o,ho⟩
    cases ho
  let T := b.large \ b.small
  let e : S ≃ T := Equiv.ofBijective
    (fun n : S => (⟨Sum.inr n.val,Finset.mem_sdiff.mpr
      ⟨(hS n.val).mp n.property,hno n.val⟩⟩ : T)) (by
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact Sum.inr.inj (congrArg Subtype.val hxy)
      · intro t
        rcases ht : t.val with o|n
        · have H := Finset.mem_sdiff.mp t.property
          exact False.elim (H.2 ((b.exact_failed t.val H.1).mp
            ((hA t.val).mpr ⟨o,ht⟩)))
        · refine ⟨⟨n,(hS n).mpr (ht ▸ (Finset.mem_sdiff.mp t.property).1)⟩,?_⟩
          apply Subtype.ext
          exact ht.symm)
  have hc : S.card=T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hT : T.card=b.large.card-b.small.card :=
    Finset.card_sdiff_of_subset b.nested
  refine ⟨S,?_,?_⟩
  · rw [hc,hT,← hsmall,← hlarge]
    rfl
  · intro n
    let F : O ⊕ S → I → ℂ := Sum.elim v (fun j => w j.val)
    have hsub : f '' (b.large : Set (O ⊕ N)) ⊆ Set.range F := by
      rintro _ ⟨t,ht,rfl⟩
      cases t with
      | inl o => exact ⟨.inl o,rfl⟩
      | inr j => exact ⟨.inr ⟨j,(hS j).mpr ht⟩,rfl⟩
    apply Submodule.span_mono hsub
    rw [hl]
    exact Submodule.subset_span ⟨.inr n,rfl⟩

/-- The literal omitted row relation uses at most the old row count
plus the actual increment many coefficients. -/
theorem deficient_relation [Fintype O] [Fintype N] [Fintype I]
    (v : O → I → ℂ) (w : N → I → ℂ)
    (hd : increment v w < Fintype.card N) :
    ∃ (S : Finset N) (k : N),S.card=increment v w ∧ k ∉ S ∧
      ∃ (a : O → ℂ) (b : S → ℂ),
        w k=fun i => (∑ o,a o*v o i)+∑ j : S,b j*w j.val i := by
  classical
  obtain ⟨S,hS,hspan⟩ := exists_new_basis v w
  have hmissing : ∃ k : N,k ∉ S := by
    by_contra! h
    have he : S=Finset.univ := Finset.eq_univ_of_forall h
    rw [← hS,he,Finset.card_univ] at hd
    omega
  obtain ⟨k,hk⟩ := hmissing
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp (hspan k)
  refine ⟨S,k,hS,hk,fun o => f (.inl o),fun j => f (.inr j),?_⟩
  funext i
  have H := congrFun hf i
  simpa [Fintype.sum_sum_type] using H.symm

theorem increment_le [Fintype O] [Fintype N] [Fintype I]
    (v : O → I → ℂ) (w : N → I → ℂ) :
    increment v w ≤ Fintype.card N := by
  obtain ⟨S,hS,_⟩ := exists_new_basis v w
  rw [← hS]
  exact Finset.card_le_univ _


end ResearchVerification.Friedland.SquareH2.RowSpanIncrement

end

-- ResearchVerification.Friedland.SquareH2.OrderedBlockPivot
section


/-! Rank bound for sequentially selected relations on actual y
labels. A relation at time t uses only y_s with s<=t. If its
diagonal contraction has rank at least p, all bad stages together
have rank at least p times their number. Prove this on the
actual selected square minor, not by assuming independent rows.

This permits replacing sequential rational composition by one
homogeneous pivot recovery on the whole y tuple. -/

namespace ResearchVerification.Friedland.SquareH2.OrderedBlockPivot

open Matrix MvPolynomial
open scoped BigOperators

variable {g p : ℕ} {I J T P : Type}

noncomputable def diagonal (M : Matrix (T × I) (Fin g × J) ℂ)
    (label : T ↪ Fin g) (t : T) : Matrix I J ℂ :=
  fun i j => M (t,i) (label t,j)

/-- Name the diagonal square block as a matrix before inferring its
multiplicative structure. A bare lambda can elaborate to the Pi monoid. -/
def squareBlock (M : Matrix (T × Fin p) (T × Fin p) ℂ) (t : T) :
    Matrix (Fin p) (Fin p) ℂ :=
  fun i j => M (t,i) (t,j)

/-- A block lower triangular square matrix whose actual diagonal
blocks are units has trivial kernel. The order is given by the
injective original time labels. -/
theorem kernel_zero [Fintype T]
    (M : Matrix (T × Fin p) (T × Fin p) ℂ) (label : T ↪ Fin g)
    (hzero : ∀ t s i j,label t < label s → M (t,i) (s,j)=0)
    (hunit : ∀ t,IsUnit (squareBlock M t))
    (v : T × Fin p → ℂ) (hv : M.mulVec v=0) : v=0 := by
  classical
  have H (n : ℕ) : ∀ t : T,(label t).val=n → ∀ i,v (t,i)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht
      let D := squareBlock M t
      have hD : D.mulVec (fun i => v (t,i))=0 := by
        funext i
        have H₀ := congrFun hv (t,i)
        change (∑ a : T × Fin p,M (t,i) a*v a)=0 at H₀
        rw [Fintype.sum_prod_type,Finset.sum_eq_single t] at H₀
        · exact H₀
        · intro s _ hst
          apply Finset.sum_eq_zero
          intro j _
          rcases lt_or_gt_of_ne (show label s ≠ label t from fun he => hst (label.injective he)) with hlt|hgt
          · have hs : (label s).val < n := by
              change (label s).val < (label t).val at hlt
              omega
            rw [ih (label s).val hs s rfl j,mul_zero]
          · rw [hzero t s i j hgt,zero_mul]
        · simp
      have hinj : Function.Injective D.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr (hunit t)
      have h' : (fun i : Fin p => v (t,i))=0 := hinj (by rw [hD,Matrix.mulVec_zero])
      intro i
      exact congrFun h' i
  funext a
  exact H (label a.1).val a.1 rfl a.2

/-- Independent selection of square minors in the actual diagonal
blocks gives a full rank submatrix of the entire relation matrix.
The other y labels may be arbitrary, including rank-zero stages. -/
theorem rank_bound [Fintype T] [Fintype I] [Fintype J]
    (M : Matrix (T × I) (Fin g × J) ℂ) (label : T ↪ Fin g)
    (hzero : ∀ t s i j,label t < s → M (t,i) (s,j)=0)
    (hdiag : ∀ t,p ≤ (diagonal M label t).rank) :
    Fintype.card T*p ≤ M.rank := by
  classical
  choose r c hd using fun t => RankPivotSelection.exists_minor (diagonal M label t) p (hdiag t)
  let B := M.submatrix (fun a : T × Fin p => (a.1,r a.1 a.2))
    (fun a : T × Fin p => (label a.1,c a.1 a.2))
  have hz : ∀ t s i j,label t < label s → B (t,i) (s,j)=0 := by
    intro t s i j h
    exact hzero t (label s) (r t i) (c s j) h
  have hu (t : T) : IsUnit (squareBlock B t) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (hd t)
  have hker (v : T × Fin p → ℂ) (hv : B.mulVec v=0) : v=0 :=
    kernel_zero B label hz hu v hv
  have hinj : Function.Injective B.mulVec := by
    change Function.Injective B.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr hker
  have hdet : B.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  have hB : B.rank=Fintype.card T*p := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [← hB]
  exact Matrix.rank_submatrix_le _ _ _

/-- The common y pivot eliminates p variables for each selected
bad time; the old relation coefficients remain in P exactly once. -/
theorem recovers [Fintype T] [Fintype I] [Fintype J]
    (A : T × I → Fin g × J → MvPolynomial P ℂ)
    (x : P → ℂ) (label : T ↪ Fin g) (y : Fin g × J → ℂ)
    (hz : ∀ t s i j,label t < s → eval x (A (t,i) (s,j))=0)
    (hd : ∀ t,p ≤ (diagonal (fun a b => eval x (A a b)) label t).rank)
    (hy : Matrix.mulVec (fun a b => eval x (A a b)) y=0) :
    ∃ (r : Fin (Fintype.card T*p) ↪ T × I)
      (c : Fin (Fintype.card T*p) ↪ Fin g × J),
      let u := KernelPivotChart.pack c x y
      eval u (KernelPivotChart.den A r c) ≠ 0 ∧
        ∀ a,eval u (KernelPivotChart.numerator A r c a)=
          eval u (KernelPivotChart.den A r c)*y a := by
  classical
  let M : Matrix (T × I) (Fin g × J) ℂ := fun a b => eval x (A a b)
  obtain ⟨r,c,h⟩ := RankPivotSelection.exists_minor M (Fintype.card T*p)
    (rank_bound M label hz hd)
  obtain ⟨hD,hN⟩ := KernelPivotChart.numerator_recovers A r c x y hy h
  exact ⟨r,c,hD,hN⟩


end ResearchVerification.Friedland.SquareH2.OrderedBlockPivot

end

-- ResearchVerification.Friedland.SquareH2.TripleGroupRelations
section



/-! Select one actual failed-row relation at each bad stage in a
three-plane outgoing group. All previous rows are A y_s, plus
the two additional own rows when the receiver label is earlier.
At the current own label there are three new rows; at any other
label just the one A row.

If the own increment is deficient, use that relation, retaining
only its actual new-basis coefficients. Otherwise use one
failed other block. The number of missing rows over ALL blocks
at this step plus the number of relation coefficients is at
most 2g+1. This is the sharp cost in the original sequential
proof, with no independence assumption on the actual y tuple. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupRelations

open Matrix RowSpanIncrement
open scoped BigOperators

variable {g : ℕ} {I J : Type}

abbrev Ref (g : ℕ) := Fin g × Fin 3

abbrev Old (t i : Fin g) := Fin t.val ⊕ Fin (if i < t then 2 else 0)
abbrev New (t i : Fin g) := Fin (if i=t then 3 else 1)

def oldRef (t i : Fin g) (a : Old t i) : Ref g := by
  rcases a with a|a
  · exact (⟨a.val,a.isLt.trans t.isLt⟩,0)
  · refine (i,⟨a.val+1,?_⟩)
    have h := a.isLt
    change a.val < (if i < t then 2 else 0) at h
    have hn : (if i < t then 2 else 0 : ℕ) ≤ 2 := by
      split_ifs <;> decide
    omega

def newRef (t i : Fin g) (a : New t i) : Ref g :=
  (t,⟨a.val,by
    have h := a.isLt
    change a.val < (if i=t then 3 else 1) at h
    have hn : (if i=t then 3 else 1 : ℕ) ≤ 3 := by
      split_ifs <;> decide
    omega⟩)

theorem oldRef_lt (t i : Fin g) (a : Old t i) : (oldRef t i a).1 < t := by
  rcases a with a|a
  · exact a.isLt
  · change i < t
    by_contra h
    have H := a.isLt
    change a.val < (if i < t then 2 else 0) at H
    have hz : (if i < t then 2 else 0 : ℕ)=0 := if_neg h
    omega

theorem newRef_time (t i : Fin g) (a : New t i) : (newRef t i a).1=t := rfl

theorem newRef_dir_injective (t i : Fin g) :
    Function.Injective (fun a : New t i => (newRef t i a).2) := by
  intro a b H
  apply Fin.ext
  exact congrArg (fun a : Fin 3 => a.val) H

noncomputable def row [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (a : Ref g) : I → ℂ :=
  (F a.2).mulVec (y a.1)

noncomputable def loss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t i : Fin g) : ℕ :=
  Fintype.card (New t i)-increment (fun a => row F y (oldRef t i a))
    (fun a => row F y (newRef t i a))

theorem loss_le [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t i : Fin g) :
    loss F y t i ≤ if i=t then 3 else 1 := by
  unfold loss
  rw [Fintype.card_fin]
  exact Nat.sub_le _ _

noncomputable def stepLoss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g) : ℕ :=
  ∑ i : Fin g,loss F y t i

theorem step_loss_bound [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g) :
    stepLoss F y t ≤ g-1+loss F y t t := by
  classical
  unfold stepLoss
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
  have H : (∑ i ∈ Finset.univ.erase t,loss F y t i) ≤
      ∑ _i ∈ Finset.univ.erase t,(1:ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hn := Finset.ne_of_mem_erase hi
    simpa [hn] using loss_le F y t i
  have hsum : (∑ _i ∈ Finset.univ.erase t,(1 : ℕ))=g-1 := by simp
  rw [hsum] at H
  exact Nat.add_le_add_right H _

/-- Finite data plus genuine coefficient parameters of one actual
failed-row relation. No coefficient for the omitted row is added. -/
structure Relation [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g) where
  k : ℕ
  ref : Fin k → Ref g
  omitted : Fin 3
  a : Fin k → ℂ
  past : ∀ j,(ref j).1 ≤ t
  not_omitted : ∀ j,ref j ≠ (t,omitted)
  eq_row : row F y (t,omitted)=fun i => ∑ j,a j*row F y (ref j) i
  cost : k+stepLoss F y t ≤ 2*g+1

set_option maxHeartbeats 1000000 in
/-- A bad step always has a genuine relation whose coefficient cost
plus ALL missing z rows is covered by the intrinsic 2g+1 rank
budget. This includes zero previous span and multiple failed blocks. -/
theorem exists_relation [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (t : Fin g)
    (hbad : 0 < stepLoss F y t) : Nonempty (Relation F y t) := by
  classical
  have hex : ∃ i : Fin g,0 < loss F y t i := by
    by_contra! H
    have H0 (i : Fin g) : loss F y t i=0 := by
      have hi := H i
      omega
    unfold stepLoss at hbad
    simp [H0] at hbad
  have hchoose : ∃ i : Fin g,0 < loss F y t i ∧
      (i=t ∨ loss F y t t=0) := by
    by_cases H : 0 < loss F y t t
    · exact ⟨t,H,Or.inl rfl⟩
    · obtain ⟨i,hi⟩ := hex
      exact ⟨i,hi,Or.inr (by omega)⟩
  obtain ⟨i,hi,hown⟩ := hchoose
  let V := fun a : Old t i => row F y (oldRef t i a)
  let W := fun a : New t i => row F y (newRef t i a)
  have hd : increment V W < Fintype.card (New t i) := by
    change 0 < Fintype.card (New t i)-increment V W at hi
    omega
  obtain ⟨S,l,hS,hl,a,b,he⟩ := deficient_relation V W hd
  let k := Fintype.card (Old t i ⊕ S)
  let e : Fin k ≃ Old t i ⊕ S := (Fintype.equivFin _).symm
  let ref0 : Old t i ⊕ S → Ref g :=
    Sum.elim (oldRef t i) (fun j => newRef t i j.val)
  let coeff0 : Old t i ⊕ S → ℂ := Sum.elim a b
  let ref : Fin k → Ref g := ref0 ∘ e
  let coeff : Fin k → ℂ := coeff0 ∘ e
  let omitted := (newRef t i l).2
  have hp (j : Fin k) : (ref j).1 ≤ t := by
    change (ref0 (e j)).1 ≤ t
    rcases e j with u|u
    · exact (oldRef_lt t i u).le
    · exact le_rfl
  have hne (j : Fin k) : ref j ≠ (t,omitted) := by
    change ref0 (e j) ≠ _
    rcases e j with u|u
    · intro H
      have hh := congrArg Prod.fst H
      exact (ne_of_lt (oldRef_lt t i u)) hh
    · intro H
      have hh : (newRef t i u.val).2=(newRef t i l).2 := congrArg Prod.snd H
      have H' := newRef_dir_injective t i hh
      exact hl (H' ▸ u.property)
  have hrel : row F y (t,omitted)=fun i => ∑ j,coeff j*row F y (ref j) i := by
    funext r
    have H := congrFun he r
    change row F y (t,omitted) r =
      ∑ j : Fin k,coeff0 (e j)*row F y (ref0 (e j)) r
    rw [e.sum_comp (fun j => coeff0 j*row F y (ref0 j) r),Fintype.sum_sum_type]
    exact H
  have hk : k=t.val+(if i < t then 2 else 0)+S.card := by
    simp [k,Old,Fintype.card_sum]
  have hcount : S.card+loss F y t i=if i=t then 3 else 1 := by
    have H := increment_le V W
    change S.card=increment V W at hS
    change S.card+(Fintype.card (New t i)-increment V W)=_
    rw [Fintype.card_fin]
    rw [Fintype.card_fin] at H
    omega
  have hstep := step_loss_bound F y t
  have hcost : k+stepLoss F y t ≤ 2*g+1 := by
    rcases hown with heq|hown
    · subst i
      simp at hk hcount
      have ht := t.isLt
      omega
    · by_cases heq : i=t
      · subst i
        omega
      · have hzero : S.card=0 := by
          rw [if_neg heq] at hcount
          omega
        have ht := t.isLt
        by_cases hlt : i < t <;> simp [hlt,hzero] at hk <;> omega
  exact ⟨⟨k,ref,omitted,coeff,hp,hne,hrel,hcost⟩⟩

/-- Diagonal coefficients of the actual relation. The omitted
coordinate is 1 and cannot appear on its own right hand side. -/
noncomputable def diagonalCoeff {k : ℕ} (t : Fin g)
    (ref : Fin k → Ref g) (omitted : Fin 3) (a : Fin k → ℂ) (l : Fin 3) : ℂ := by
  classical
  exact (if l=omitted then 1 else 0)-
    ∑ j,if ref j=(t,l) then a j else 0

theorem diagonal_nonzero {k : ℕ} (t : Fin g)
    (ref : Fin k → Ref g) (omitted : Fin 3) (a : Fin k → ℂ)
    (h : ∀ j,ref j ≠ (t,omitted)) :
    diagonalCoeff t ref omitted a ≠ 0 := by
  have H : diagonalCoeff t ref omitted a omitted=1 := by
    simp [diagonalCoeff,h]
  intro hz
  rw [hz] at H
  exact zero_ne_one H


end ResearchVerification.Friedland.SquareH2.TripleGroupRelations

end

-- ResearchVerification.Friedland.SquareH2.TripleGroupYPivot
section


/-! Simultaneous actual y recovery for the triple outgoing group.
Select one actual relation at each deficient time. The same-y
diagonal is a nonzero contraction and the past-only off-diagonal
blocks are lower triangular. All coefficient parameters are
counted; the saved coordinates pay for every missing z row.

This ports the y part of the original sequential incidence proof.
The final z chart and telescoping rank count are separate modules. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupYPivot

open MvPolynomial Matrix TripleGroupRelations
open scoped BigOperators

variable {P I J : Type} {g p : ℕ}

structure Pattern (g p : ℕ) where
  bad : Finset (Fin g)
  k : bad → Fin (p+1)
  ref : ∀ t : bad,Fin (k t).val → Ref g
  omitted : bad → Fin 3

abbrev Coeff (w : Pattern g p) := Σ t : w.bad,Fin (w.k t).val
abbrev OldParam (P : Type) (w : Pattern g p) := P ⊕ Coeff w

def label (w : Pattern g p) : w.bad ↪ Fin g :=
  ⟨Subtype.val,Subtype.val_injective⟩

abbrev Family (P I J : Type) := Fin 3 → I → J → MvPolynomial P ℂ

noncomputable def evalFamily (F : Family P I J) (x : P → ℂ) :
    Fin 3 → Matrix I J ℂ :=
  fun l i j => eval x (F l i j)

noncomputable def block (F : Fin 3 → Matrix I J ℂ) (w : Pattern g p)
    (a : Coeff w → ℂ) : Matrix (w.bad × I) (Fin g × J) ℂ :=
  fun r c => (if c.1=r.1.val then F (w.omitted r.1) r.2 c.2 else 0)-
    ∑ k,if (w.ref r.1 k).1=c.1 then
      a ⟨r.1,k⟩*F (w.ref r.1 k).2 r.2 c.2 else 0

noncomputable def blockPoly (F : Family P I J) (w : Pattern g p)
    (r : w.bad × I) (c : Fin g × J) : MvPolynomial (OldParam P w) ℂ :=
  (if c.1=r.1.val then rename Sum.inl (F (w.omitted r.1) r.2 c.2) else 0)-
    ∑ k,if (w.ref r.1 k).1=c.1 then
      X (.inr ⟨r.1,k⟩)*rename Sum.inl (F (w.ref r.1 k).2 r.2 c.2) else 0

theorem eval_block (F : Family P I J) (w : Pattern g p)
    (x : P → ℂ) (a : Coeff w → ℂ) :
    (fun r c => eval (Sum.elim x a) (blockPoly F w r c))=
      block (evalFamily F x) w a := by
  funext r c
  have H : Sum.elim x a ∘ Sum.inl=x := rfl
  simp only [blockPoly,block,map_sub,map_sum]
  congr 1
  · split_ifs <;> simp [eval_rename,H,evalFamily]
  · apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [eval_rename,H,evalFamily]

theorem above_zero (F : Fin 3 → Matrix I J ℂ) (w : Pattern g p)
    (a : Coeff w → ℂ)
    (hpast : ∀ t k,(w.ref t k).1 ≤ t.val)
    (t : w.bad) (s : Fin g) (i : I) (j : J) (ht : t.val < s) :
    block F w a (t,i) (s,j)=0 := by
  classical
  have hs : s ≠ t.val := ne_of_gt ht
  have h (k : Fin (w.k t).val) : (w.ref t k).1 ≠ s :=
    fun H => (not_lt_of_ge (H ▸ hpast t k)) ht
  simp [block,hs,h]

theorem diagonal_eq (F : Fin 3 → Matrix I J ℂ) (w : Pattern g p)
    (a : Coeff w → ℂ) (t : w.bad) :
    OrderedBlockPivot.diagonal (block F w a) (label w) t=
      (fun i j => ∑ l,diagonalCoeff t.val (w.ref t) (w.omitted t)
        (fun k => a ⟨t,k⟩) l*F l i j) := by
  classical
  ext i j
  change (if t.val=t.val then F (w.omitted t) i j else 0)-
    (∑ k,if (w.ref t k).1=t.val then
      a ⟨t,k⟩*F (w.ref t k).2 i j else 0)=_
  rw [if_pos rfl]
  simp only [diagonalCoeff,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have h₁ : (∑ l : Fin 3,(if l=w.omitted t then 1 else 0)*F l i j)=
      F (w.omitted t) i j := by simp [ite_mul]
  rw [h₁]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rcases hk : w.ref t k with ⟨s,l⟩
  by_cases hs : s=t.val
  · subst s
    simp [ite_mul]
  · simp [hs]

/-- The actual row relations give the kernel equation of the
whole block system on the actual original y tuple. -/
theorem kernel [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (w : Pattern g p) (a : Coeff w → ℂ) (y : Fin g → J → ℂ)
    (hr : ∀ t : w.bad,TripleGroupRelations.row F y (t.val,w.omitted t)=
      fun i => ∑ k,a ⟨t,k⟩*TripleGroupRelations.row F y (w.ref t k) i) :
    (block F w a).mulVec (fun c => y c.1 c.2)=0 := by
  classical
  funext r
  obtain ⟨t,i⟩ := r
  change (∑ c : Fin g × J,
    ((if c.1=t.val then F (w.omitted t) i c.2 else 0)-
      ∑ k,if (w.ref t k).1=c.1 then a ⟨t,k⟩*F (w.ref t k).2 i c.2 else 0)*
        y c.1 c.2)=0
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have h₁ : (∑ c : Fin g × J,(if c.1=t.val then F (w.omitted t) i c.2 else 0)*
      y c.1 c.2)=TripleGroupRelations.row F y (t.val,w.omitted t) i := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single t.val]
    · simp [TripleGroupRelations.row,Matrix.mulVec,dotProduct]
    · intro s _ hs
      simp [hs]
    · simp
  rw [h₁,Finset.sum_comm]
  have h₂ (k : Fin (w.k t).val) :
      (∑ c : Fin g × J,(if (w.ref t k).1=c.1 then
        a ⟨t,k⟩*F (w.ref t k).2 i c.2 else 0)*y c.1 c.2)=
        a ⟨t,k⟩*TripleGroupRelations.row F y (w.ref t k) i := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (w.ref t k).1]
    · simp [TripleGroupRelations.row,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  simp_rw [h₂]
  rw [congrFun (hr t) i,sub_self]

abbrev Rows (I : Type) (w : Pattern g p) :=
  Fin (w.bad.card*p) ↪ w.bad × I
abbrev Cols (J : Type) (w : Pattern g p) :=
  Fin (w.bad.card*p) ↪ Fin g × J
abbrev Params (P : Type) (w : Pattern g p) (c : Cols J w) :=
  KernelPivotChart.Param (OldParam P w) c

def oldLift (w : Pattern g p) (c : Cols J w) (a : P) : Params P w c :=
  .inl (.inl a)

set_option maxHeartbeats 3000000 in
/-- Count chart parameters before introducing a concrete choice-built pattern. -/
private theorem params_card [Fintype P] [Fintype J]
    (w : Pattern g p) (c : Cols J w) :
    Nat.card (Params P w c)=Fintype.card P+
      (∑ t : w.bad,(w.k t).val)+(g*Fintype.card J-w.bad.card*p) := by
  classical
  change Nat.card (OldParam P w ⊕ KernelPivotChart.Outside c)=_
  rw [Nat.card_sum]
  have hOld : Nat.card (OldParam P w)=Fintype.card P+∑ t : w.bad,(w.k t).val := by
    change Nat.card (P ⊕ Coeff w)=_
    rw [Nat.card_sum]
    simp only [Nat.card_eq_fintype_card,Coeff,Fintype.card_sigma,Fintype.card_fin]
  have hOut : Nat.card (KernelPivotChart.Outside c)=g*Fintype.card J-w.bad.card*p := by
    rw [Nat.card_eq_fintype_card]
    have H : Fintype.card (KernelPivotChart.Outside c)=Fintype.card (Fin g × J)-w.bad.card*p := by
      rw [Fintype.card_subtype_compl (fun j : Fin g × J => j ∈ Set.range c)]
      have H' := Fintype.card_congr (Equiv.ofInjective c c.injective)
      rw [Fintype.card_fin] at H'
      rw [← H']
    rw [H,Fintype.card_prod,Fintype.card_fin]
  rw [hOld,hOut]

set_option maxHeartbeats 1500000 in
/-- Recover all y coordinates with their original parameter
specialization fixed. The remaining private parameter count plus
the total missing z rows is at most g*m. -/
theorem covers [Fintype P] [Fintype I] [Fintype J]
    (F : Family P I J) (x : P → ℂ) (y : Fin g → J → ℂ)
    (hP : 2*g+1 ≤ p)
    (hmin : ∀ v : Fin 3 → ℂ,v ≠ 0 → p ≤ Matrix.rank
      (fun i j => ∑ l,v l*eval x (F l i j))) :
    ∃ (w : Pattern g p) (r : Rows I w) (c : Cols J w) (u : Params P w c → ℂ),
      (∀ a : P,u (oldLift w c a)=x a) ∧
      Nat.card (Params P w c)+(∑ t : Fin g,stepLoss (evalFamily F x) y t) ≤
        Fintype.card P+g*Fintype.card J ∧
      eval u (KernelPivotChart.den (blockPoly F w) r c) ≠ 0 ∧
      ∀ j k,eval u (KernelPivotChart.numerator (blockPoly F w) r c (j,k))=
        eval u (KernelPivotChart.den (blockPoly F w) r c)*y j k := by
  classical
  let T := Finset.univ.filter (fun t : Fin g => 0 < stepLoss (evalFamily F x) y t)
  have ht (t : T) : 0 < stepLoss (evalFamily F x) y t.val :=
    (Finset.mem_filter.mp t.property).2
  let D (t : T) := Classical.choice (exists_relation (evalFamily F x) y t.val (ht t))
  have hk (t : T) : (D t).k ≤ p := by
    have H := (D t).cost
    omega
  let w : Pattern g p := {
    bad := T
    k := fun t => ⟨(D t).k,Nat.lt_succ_of_le (hk t)⟩
    ref := fun t => (D t).ref
    omitted := fun t => (D t).omitted }
  let a : Coeff w → ℂ := fun t => (D t.1).a t.2
  let x₁ := Sum.elim x a
  let M := block (evalFamily F x) w a
  have hM : (fun r c => eval x₁ (blockPoly F w r c))=M :=
    eval_block F w x a
  have hker : M.mulVec (fun c => y c.1 c.2)=0 :=
    kernel _ w a y (fun t => (D t).eq_row)
  have hz : ∀ t s i j,label w t < s → M (t,i) (s,j)=0 :=
    above_zero _ w a (fun t => (D t).past)
  have hd (t : w.bad) : p ≤ (OrderedBlockPivot.diagonal M (label w) t).rank := by
    change p ≤ (OrderedBlockPivot.diagonal (block (evalFamily F x) w a) (label w) t).rank
    rw [diagonal_eq]
    exact hmin _ (diagonal_nonzero t.val (w.ref t) (w.omitted t)
      (fun k => a ⟨t,k⟩) (D t).not_omitted)
  have hRank : w.bad.card*p ≤ M.rank := by
    simpa only [Fintype.card_coe] using OrderedBlockPivot.rank_bound M (label w) hz hd
  obtain ⟨r,c,hdet⟩ := RankPivotSelection.exists_minor M (w.bad.card*p) hRank
  have hK : Matrix.mulVec (fun i j => eval x₁ (blockPoly F w i j))
      (fun c => y c.1 c.2)=0 := by
    rw [hM]
    exact hker
  have hdet' : Matrix.det (fun i j : Fin (w.bad.card*p) =>
      eval x₁ (blockPoly F w (r i) (c j))) ≠ 0 := by
    let A : Matrix (w.bad × I) (Fin g × J) ℂ :=
      fun i j => eval x₁ (blockPoly F w i j)
    have hA : A=M := hM
    change (A.submatrix r c).det ≠ 0
    rw [hA]
    exact hdet
  obtain ⟨hD,hNum⟩ := KernelPivotChart.numerator_recovers
    (blockPoly F w) r c x₁ (fun c => y c.1 c.2) hK hdet'
  let u := KernelPivotChart.pack c x₁ (fun c => y c.1 c.2)
  refine ⟨w,r,c,u,fun _ => rfl,?_,hD,fun j k => hNum (j,k)⟩
  have hcard := params_card (P:=P) w c
  have hsum : (∑ t : w.bad,((w.k t).val+stepLoss (evalFamily F x) y t.val)) ≤
      w.bad.card*p := by
    have H : (∑ t : w.bad,((w.k t).val+stepLoss (evalFamily F x) y t.val)) ≤
        ∑ _t : w.bad,p := by
      apply Finset.sum_le_sum
      intro t _
      have H := (D t).cost
      exact H.trans hP
    simpa using H
  have hLoss : (∑ t : w.bad,stepLoss (evalFamily F x) y t.val)=
      ∑ t : Fin g,stepLoss (evalFamily F x) y t := by
    change (∑ t : T,stepLoss (evalFamily F x) y t.val)=_
    rw [Finset.sum_coe_sort T (fun t => stepLoss (evalFamily F x) y t)]
    apply Finset.sum_subset (Finset.subset_univ _) 
    intro t _ ht
    have H : ¬0 < stepLoss (evalFamily F x) y t := by
      intro H
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    omega
  have hWidth : w.bad.card*p ≤ g*Fintype.card J := by
    have H := hRank.trans M.rank_le_card_width
    simpa only [Fintype.card_prod,Fintype.card_fin] using H
  rw [hcard,← hLoss]
  rw [Finset.sum_add_distrib] at hsum
  omega


end ResearchVerification.Friedland.SquareH2.TripleGroupYPivot

end

-- ResearchVerification.Friedland.SquareH2.TripleGroupZRank
section


/-! Telescope the actual sequential row-span increments. Each
receiver z_i has g sender rows and its two extra own rows.
At stage t only rows belonging to labels <=t are introduced.
The total deficit counted by the triple y-chart equals exactly
g(g+2) minus the sum of the final actual z ranks. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupZRank

open Matrix TripleGroupRelations RowSpanIncrement
open scoped BigOperators

variable {g : ℕ} {I J : Type}

def active (i : Fin g) (s : ℕ) (a : Ref g) : Prop :=
  a.1.val < s ∧ (a.2=0 ∨ a.1=i)

noncomputable def prefixSpace [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) (s : ℕ) :
    Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range (fun a : {a : Ref g // active i s a} =>
    TripleGroupRelations.row F y a.val))

noncomputable def prefixRank [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (i : Fin g) (s : ℕ) :
    ℕ := Module.finrank ℂ (prefixSpace F y i s)

theorem prefix_mono [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : Monotone (prefixSpace F y i) := by
  intro a b hab
  apply Submodule.span_mono
  rintro _ ⟨t,rfl⟩
  exact ⟨⟨t.val,lt_of_lt_of_le t.property.1 hab,t.property.2⟩,rfl⟩

theorem prefix_zero [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : prefixSpace F y i 0=⊥ := by
  have H : Set.range (fun a : {a : Ref g // active i 0 a} =>
      TripleGroupRelations.row F y a.val)=∅ := by
    ext v
    constructor
    · rintro ⟨a,_⟩
      exact False.elim (Nat.not_lt_zero _ a.property.1)
    · simp
  unfold prefixSpace
  rw [H,Submodule.span_empty]

theorem rank_mono [Fintype I] [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : Monotone (prefixRank F y i) :=
  fun _ _ h => Submodule.finrank_mono (prefix_mono F y i h)

theorem old_active (i t : Fin g) (a : Ref g) :
    (∃ b : Old t i,oldRef t i b=a) ↔ active i t.val a := by
  classical
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨oldRef_lt t i b,?_⟩
    rcases b with b|b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨ha,hd⟩
    rcases a with ⟨j,l⟩
    change j.val < t.val at ha
    change l=0 ∨ j=i at hd
    rcases hd with hl|hi
    · subst l
      refine ⟨.inl ⟨j.val,ha⟩,?_⟩
      apply Prod.ext
      · exact Fin.ext rfl
      · rfl
    · subst j
      by_cases hz : l=0
      · refine ⟨.inl ⟨i.val,ha⟩,?_⟩
        simp [oldRef,hz]
      · have hit : i < t := ha
        have hl : 0 < l.val := by
          by_contra! H
          exact hz (Fin.ext (by omega))
        let b : Fin (if i < t then 2 else 0) :=
          ⟨l.val-1,by simp [hit]; omega⟩
        refine ⟨.inr b,?_⟩
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change l.val-1+1=l.val
          omega

theorem new_active (i t : Fin g) (a : Ref g) :
    (∃ b : New t i,newRef t i b=a) ↔
      a.1=t ∧ (a.2=0 ∨ t=i) := by
  classical
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨rfl,?_⟩
    by_cases h : i=t
    · exact Or.inr h.symm
    · left
      apply Fin.ext
      have hb := b.isLt
      change b.val < (if i=t then 3 else 1) at hb
      have h1 : (if i=t then 3 else 1 : ℕ)=1 := if_neg h
      change b.val=0
      omega
  · rintro ⟨ht,hl⟩
    rcases a with ⟨j,l⟩
    change j=t at ht
    subst j
    have hb : l.val < (if i=t then 3 else 1) := by
      change l=0 ∨ t=i at hl
      rcases hl with hl|ht
      · subst l
        by_cases hi : i=t <;> simp [hi]
      · rw [if_pos ht.symm]
        exact l.isLt
    refine ⟨⟨l.val,hb⟩,?_⟩
    apply Prod.ext
    · rfl
    · exact Fin.ext rfl

theorem old_span_eq [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (t i : Fin g) :
    oldSpan (fun a : Old t i => TripleGroupRelations.row F y (oldRef t i a))=
      prefixSpace F y i t.val := by
  unfold oldSpan prefixSpace
  congr 1
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨oldRef t i b,(old_active i t _).mp ⟨b,rfl⟩⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := (old_active i t a.val).mpr a.property
    exact ⟨b,congrArg (TripleGroupRelations.row F y) hb⟩

theorem total_span_eq [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (t i : Fin g) :
    totalSpan (fun a : Old t i => TripleGroupRelations.row F y (oldRef t i a))
      (fun a : New t i => TripleGroupRelations.row F y (newRef t i a))=
      prefixSpace F y i (t.val+1) := by
  unfold totalSpan prefixSpace
  congr 1
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    rcases b with b|b
    · have h := (old_active i t _).mp ⟨b,rfl⟩
      exact ⟨⟨oldRef t i b,lt_trans h.1 (Nat.lt_succ_self _),h.2⟩,rfl⟩
    · have h := (new_active i t _).mp ⟨b,rfl⟩
      refine ⟨⟨newRef t i b,?_,?_⟩,rfl⟩
      · rw [h.1]
        omega
      · rcases h.2 with h0|he
        · exact Or.inl h0
        · exact Or.inr (h.1.trans he)
  · rintro ⟨a,rfl⟩
    by_cases h : a.val.1.val < t.val
    · obtain ⟨b,hb⟩ := (old_active i t a.val).mpr ⟨h,a.property.2⟩
      exact ⟨.inl b,congrArg (TripleGroupRelations.row F y) hb⟩
    · have he : a.val.1=t := by
        apply Fin.ext
        have hh := a.property.1
        omega
      obtain ⟨b,hb⟩ := (new_active i t a.val).mpr
        ⟨he,a.property.2.imp id (fun ht => he.symm.trans ht)⟩
      exact ⟨.inr b,congrArg (TripleGroupRelations.row F y) hb⟩

abbrev Row (g : ℕ) := Fin g ⊕ Fin 2

def finalRef (i : Fin g) (a : Row g) : Ref g :=
  a.elim (fun t => (t,0)) (fun t => (i,⟨t.val+1,by omega⟩))

noncomputable def finalRows [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : Matrix (Row g) I ℂ :=
  fun a => TripleGroupRelations.row F y (finalRef i a)

theorem final_span_eq [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) :
    Submodule.span ℂ (Set.range (finalRows F y i).row)=prefixSpace F y i g := by
  unfold prefixSpace
  congr 1
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨⟨finalRef i a,?_,?_⟩,rfl⟩
    · exact (finalRef i a).1.isLt
    · cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro ⟨a,rfl⟩
    rcases ha : a.val with ⟨t,l⟩
    have hd : l=0 ∨ t=i := by
      have H := a.property.2
      rwa [ha] at H
    rcases hd with hz|hi
    · refine ⟨.inl t,?_⟩
      change TripleGroupRelations.row F y (t,0)=TripleGroupRelations.row F y a.val
      rw [ha,hz]
    · subst t
      by_cases hz : l=0
      · refine ⟨.inl i,?_⟩
        change TripleGroupRelations.row F y (i,0)=TripleGroupRelations.row F y a.val
        rw [ha,hz]
      · let b : Fin 2 := ⟨l.val-1,by have H := l.isLt; omega⟩
        have hpos : 0 < l.val := by
          by_contra! H
          exact hz (Fin.ext (by omega))
        refine ⟨.inr b,?_⟩
        change TripleGroupRelations.row F y (finalRef i (.inr b))=TripleGroupRelations.row F y a.val
        rw [ha]
        congr 1
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change l.val-1+1=l.val
          omega

theorem telescope (r : ℕ → ℕ) (h : Monotone r) (n : ℕ) :
    r 0+(∑ j ∈ Finset.range n,(r (j+1)-r j))=r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc,ih]
    have H : r n ≤ r (n+1) := h (Nat.le_succ n)
    change r n+(r (n+1)-r n)=r (n+1)
    omega

/-- Exact total deficit for one receiver z_i. -/
theorem receiver_loss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (i : Fin g) :
    (∑ t : Fin g,loss F y t i)+(finalRows F y i).rank=g+2 := by
  classical
  let r := prefixRank F y i
  have hzero : r 0=0 := by
    simp [r,prefixRank,prefix_zero]
  have hsum : (∑ t : Fin g,(r (t.val+1)-r t.val))=r g := by
    have H := telescope r (rank_mono F y i) g
    rw [hzero,zero_add] at H
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ j ∈ Finset.range g,(r (j+1)-r j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [dif_pos (Finset.mem_range.mp hj)]
      _ = r g := H
  have hfinal : (finalRows F y i).rank=r g := by
    rw [Matrix.rank_eq_finrank_span_row,final_span_eq]
    rfl
  have hstep (t : Fin g) : loss F y t i+(r (t.val+1)-r t.val)=
      if i=t then 3 else 1 := by
    have H := increment_le (fun a : Old t i => TripleGroupRelations.row F y (oldRef t i a))
      (fun a : New t i => TripleGroupRelations.row F y (newRef t i a))
    unfold loss
    rw [Fintype.card_fin] at H ⊢
    unfold increment at H ⊢
    rw [old_span_eq,total_span_eq] at H ⊢
    change ((if i=t then 3 else 1)-(r (t.val+1)-r t.val))+
      (r (t.val+1)-r t.val)=_
    exact Nat.sub_add_cancel H
  have hsum' :
      (∑ t : Fin g,(loss F y t i+(r (t.val+1)-r t.val)))=
        ∑ t : Fin g,if i=t then 3 else 1 :=
    Finset.sum_congr rfl (fun t _ => hstep t)
  rw [Finset.sum_add_distrib,hsum,← hfinal] at hsum'
  rw [hsum']
  have H (t : Fin g) : (if i=t then 3 else 1)=1+if i=t then 2 else 0 := by
    split_ifs <;> omega
  simp_rw [H]
  rw [Finset.sum_add_distrib]
  simp

/-- The exact aggregate identity used by the final group chart.
Every missing row has already been paid for in the y budget. -/
theorem total_loss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) :
    (∑ t : Fin g,stepLoss F y t)+(∑ i : Fin g,(finalRows F y i).rank)=
      g*(g+2) := by
  unfold stepLoss
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  simp only [receiver_loss,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl


end ResearchVerification.Friedland.SquareH2.TripleGroupZRank

end

-- ResearchVerification.Friedland.SquareH2.TripleGroupZPivot
section




/-! Actual final z recovery in a three-plane outgoing group.
The y chart has one common denominator; the actual final z row
ranks are selected before choosing their minors. The previously
paid y defect is exactly the shortfall in these ranks.
-/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupZPivot

open MvPolynomial Matrix TripleGroupRelations TripleGroupZRank
open scoped BigOperators

variable {P I J : Type} {g : ℕ}

abbrev Family (P I J : Type) := TripleGroupYPivot.Family P I J

def Incident [Fintype I] [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (z : Fin g → I → ℂ) : Prop :=
  (∀ t i,dotProduct (row F y (t,0)) (z i)=0) ∧
    (∀ i (l : Fin 3),dotProduct (row F y (i,l)) (z i)=0)

theorem kernel [Fintype I] [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (h : Incident F y z) (i : Fin g) :
    (finalRows F y i).mulVec (z i)=0 := by
  funext a
  rcases a with t|l
  · exact h.1 t i
  · exact h.2 i ⟨l.val+1,by omega⟩

noncomputable def rowsPoly [Fintype J]
    (F : Family P I J) (Y : Fin g → J → MvPolynomial P ℂ)
    (i : Fin g) (a : Row g) (j : I) : MvPolynomial P ℂ :=
  ∑ k,F (finalRef i a).2 j k*Y (finalRef i a).1 k

theorem eval_rows [Fintype J]
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ)
    (x : P → ℂ) (y : Fin g → J → ℂ)
    (hY : ∀ l j,eval x (Y l j)=eval x D*y l j) (i : Fin g) :
    (fun a j => eval x (rowsPoly F Y i a j))=
      eval x D • finalRows (TripleGroupYPivot.evalFamily F x) y i := by
  funext a j
  change eval x (∑ k,F (finalRef i a).2 j k*Y (finalRef i a).1 k)=
    eval x D*(∑ k,eval x (F (finalRef i a).2 j k)*y (finalRef i a).1 k)
  simp only [map_sum,map_mul,hY,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

abbrev RowPivot (k : Fin g → ℕ) := ∀ i,Fin (k i) ↪ Row g
abbrev ColPivot (I : Type) (k : Fin g → ℕ) := ∀ i,Fin (k i) ↪ I
abbrev Params (P : Type) {k : Fin g → ℕ} (c : ColPivot I k) :=
  ParallelAffinePivot.Params P c

noncomputable def den [Fintype J] {k : Fin g → ℕ}
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ) (r : RowPivot k) (c : ColPivot I k) :
    MvPolynomial (Params P c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.den (rowsPoly F Y) r c

noncomputable def yNum [Fintype J] {k : Fin g → ℕ}
    (F : Family P I J) (Y : Fin g → J → MvPolynomial P ℂ)
    (r : RowPivot k) (c : ColPivot I k) (i : Fin g) (j : J) :
    MvPolynomial (Params P c) ℂ :=
  rename Sum.inl (Y i j)*ParallelAffinePivot.den (rowsPoly F Y) r c

noncomputable def zNum [Fintype I] [Fintype J] {k : Fin g → ℕ}
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ) (r : RowPivot k) (c : ColPivot I k)
    (i : Fin g) (j : I) : MvPolynomial (Params P c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.numerator (rowsPoly F Y)
    (fun _ _ => 0) r c i j

/-- Recover all original y and z coordinates and preserve the
specialization on P. No more than n-k_i z variables are introduced. -/
theorem covers [Fintype I] [Fintype J]
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ)
    (x : P → ℂ) (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (hD : eval x D ≠ 0) (hY : ∀ l j,eval x (Y l j)=eval x D*y l j)
    (k : Fin g → ℕ)
    (hk : ∀ i,k i ≤ (finalRows (TripleGroupYPivot.evalFamily F x) y i).rank)
    (hi : Incident (TripleGroupYPivot.evalFamily F x) y z) :
    ∃ (r : RowPivot k) (c : ColPivot I k),
      let u := ParallelAffinePivot.pack c x z
      eval u (den F D Y r c) ≠ 0 ∧
      (∀ l j,eval u (yNum F Y r c l j)=eval u (den F D Y r c)*y l j) ∧
      (∀ l j,eval u (zNum F D Y r c l j)=eval u (den F D Y r c)*z l j) := by
  classical
  have hm (i : Fin g) : (fun a j => eval x (rowsPoly F Y i a j))=
      eval x D • finalRows (TripleGroupYPivot.evalFamily F x) y i :=
    eval_rows F D Y x y hY i
  have hker (i : Fin g) : Matrix.mulVec
      (fun a j => eval x (rowsPoly F Y i a j)) (z i)=
      fun _ : Row g => eval x (0 : MvPolynomial P ℂ) := by
    rw [hm i,Matrix.smul_mulVec,kernel _ y z hi i,smul_zero]
    funext a
    exact (map_zero (eval x)).symm
  have hrank (i : Fin g) : k i ≤ Matrix.rank
      (fun a j => eval x (rowsPoly F Y i a j)) := by
    rw [hm i,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hD)]
    exact hk i
  obtain ⟨r,c,hT,hN⟩ := ParallelAffinePivot.covers (k:=k)
    (rowsPoly F Y) (fun _ _ => 0) x z hker hrank
  let u := ParallelAffinePivot.pack c x z
  have hL : u ∘ Sum.inl=x := rfl
  have hD' : eval u (den F D Y r c) ≠ 0 := by
    simp only [den,map_mul,eval_rename,hL]
    exact mul_ne_zero hD hT
  refine ⟨r,c,hD',?_,?_⟩
  · intro l j
    change eval u (yNum F Y r c l j)=eval u (den F D Y r c)*y l j
    simp only [yNum,den,map_mul,eval_rename,hL,hY]
    ring
  · intro l j
    change eval u (zNum F D Y r c l j)=eval u (den F D Y r c)*z l j
    simp only [zNum,den,map_mul,eval_rename,hL]
    rw [hN l j]
    ring

open scoped Classical in
theorem param_card [Fintype P] [Fintype I] {k : Fin g → ℕ}
    (c : ColPivot I k) :
    Nat.card (Params P c)=Fintype.card P+
      ∑ i : Fin g,(Fintype.card I-k i) := by
  have H := ParallelAffinePivot.param_card (P:=P) c
  simpa only [← Nat.card_eq_fintype_card] using H


end ResearchVerification.Friedland.SquareH2.TripleGroupZPivot

end

-- ResearchVerification.Friedland.SquareH2.TripleGroupChartCover
section



/-! Full finite local chart candidate for the actual three-plane
outgoing group, with the original tensor specialization fixed.
The y-pivot budget pays for every missing z row. The exact final
rank sum then gives private codimension g(g+2).

No statement that arbitrary row entries are independently chosen
is used. Only actual relations and selected nonsingular minors
are included in the finite pattern. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupChartCover

open MvPolynomial Matrix
open TripleGroupYPivot TripleGroupZRank
open scoped BigOperators

variable {P I J : Type} {g p : ℕ}

abbrev RankProfile (g : ℕ) := Fin g → Fin (g+3)
abbrev ZRank (k : RankProfile g) := fun i => (k i).val

abbrev Pattern (I J : Type) (g p : ℕ) :=
  Σ w : TripleGroupYPivot.Pattern g p,
    Rows I w × Cols J w ×
      (Σ k : RankProfile g,
        TripleGroupZPivot.RowPivot (ZRank k) × TripleGroupZPivot.ColPivot I (ZRank k))

noncomputable instance yPatternFintype : Fintype (TripleGroupYPivot.Pattern g p) := by
  classical
  let f (w : TripleGroupYPivot.Pattern g p) :
      Σ T : Finset (Fin g),Σ k : T → Fin (p+1),
        (∀ t : T,Fin (k t).val → TripleGroupRelations.Ref g) × (T → Fin 3) :=
    ⟨w.bad,w.k,w.ref,w.omitted⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a
    cases b
    simp only [f,Sigma.mk.injEq] at h
    aesop
  let : Finite (TripleGroupYPivot.Pattern g p) := Finite.of_injective f hf
  exact Fintype.ofFinite _

abbrev YParam (P : Type) (w : Pattern I J g p) :=
  TripleGroupYPivot.Params P w.1 w.2.2.1

abbrev Param (P : Type) (w : Pattern I J g p) :=
  TripleGroupZPivot.Params (YParam P w) w.2.2.2.2.2

abbrev Free (w : Pattern I J g p) :=
  Coeff w.1 ⊕ (KernelPivotChart.Outside w.2.2.1 ⊕
    (Σ t : Fin g,KernelPivotChart.Outside (w.2.2.2.2.2 t)))

noncomputable instance freeFintype [Fintype I] [Fintype J] (w : Pattern I J g p) :
    Fintype (Free w) := by
  classical
  exact Fintype.ofFinite _

def rearrange (P : Type) (w : Pattern I J g p) :
    Param P w ≃ P ⊕ Free w :=
  let U := Coeff w.1
  let V := KernelPivotChart.Outside w.2.2.1
  let W := Σ t : Fin g,KernelPivotChart.Outside (w.2.2.2.2.2 t)
  (Equiv.sumAssoc (P ⊕ U) V W).trans (Equiv.sumAssoc P U (V ⊕ W))

def old (w : Pattern I J g p) (a : P) : Param P w :=
  .inl (TripleGroupYPivot.oldLift w.1 w.2.2.1 a)

theorem old_symm (w : Pattern I J g p) (a : P) :
    (rearrange P w).symm (.inl a)=old w a := rfl

noncomputable def lifted (F : Family P I J) (w : Pattern I J g p) :
    Family (YParam P w) I J :=
  fun l i j => rename (TripleGroupYPivot.oldLift w.1 w.2.2.1) (F l i j)

noncomputable def yDen (F : Family P I J) (w : Pattern I J g p) :
    MvPolynomial (YParam P w) ℂ :=
  KernelPivotChart.den (blockPoly F w.1) w.2.1 w.2.2.1

noncomputable def yNum [Fintype J] (F : Family P I J) (w : Pattern I J g p)
    (i : Fin g) (j : J) : MvPolynomial (YParam P w) ℂ :=
  KernelPivotChart.numerator (blockPoly F w.1) w.2.1 w.2.2.1 (i,j)

noncomputable def den [Fintype J] (F : Family P I J) (w : Pattern I J g p) :
    MvPolynomial (Param P w) ℂ :=
  TripleGroupZPivot.den (lifted F w) (yDen F w) (yNum F w)
    w.2.2.2.2.1 w.2.2.2.2.2

noncomputable def num [Fintype I] [Fintype J] (F : Family P I J)
    (w : Pattern I J g p) (a : Fin g × (J ⊕ I)) :
    MvPolynomial (Param P w) ℂ :=
  a.2.elim
    (fun j => TripleGroupZPivot.yNum (lifted F w) (yNum F w)
      w.2.2.2.2.1 w.2.2.2.2.2 a.1 j)
    (fun i => TripleGroupZPivot.zNum (lifted F w) (yDen F w) (yNum F w)
      w.2.2.2.2.1 w.2.2.2.2.2 a.1 i)

noncomputable def chart [Fintype I] [Fintype J] (F : Family P I J)
    (w : Pattern I J g p) :
    SharedChartExclusion.Chart (P ⊕ Free w) (Fin g × (J ⊕ I)) :=
  { den := rename (rearrange P w) (den F w)
    num := fun a => rename (rearrange P w) (num F w a) }

def actual (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (a : Fin g × (J ⊕ I)) : ℂ := a.2.elim (y a.1) (z a.1)

theorem card_rearrange [Fintype P] [Fintype I] [Fintype J]
    (w : Pattern I J g p) :
    Nat.card (Param P w)=Fintype.card P+Fintype.card (Free w) := by
  calc
    _ = Nat.card (P ⊕ Free w) := Nat.card_congr (rearrange P w)
    _ = _ := by rw [Nat.card_sum]; simp only [Nat.card_eq_fintype_card]

set_option maxHeartbeats 2000000 in
/-- Recover the whole original triple group with its common
parameter value fixed and the sharp private codimension. -/
theorem covers [Fintype P] [Fintype I] [Fintype J]
    (F : Family P I J) (x : P → ℂ)
    (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (hp : 2*g+1 ≤ p)
    (hmin : ∀ v : Fin 3 → ℂ,v ≠ 0 → p ≤ Matrix.rank
      (fun i j => ∑ l,v l*eval x (F l i j)))
    (hi : TripleGroupZPivot.Incident (evalFamily F x) y z) :
    ∃ (w : Pattern I J g p) (v : Free w → ℂ),
      Fintype.card (Free w)+g*(g+2) ≤ Fintype.card (Fin g × (J ⊕ I)) ∧
      SharedChartExclusion.Recovers (chart F w) (Sum.elim x v) (actual y z) := by
  classical
  obtain ⟨w,r,c,u,hx,hcost,hD,hY⟩ := TripleGroupYPivot.covers F x y hp hmin
  let F₁ : Family (TripleGroupYPivot.Params P w c) I J :=
    fun l i j => rename (TripleGroupYPivot.oldLift w c) (F l i j)
  let D := KernelPivotChart.den (blockPoly F w) r c
  let Y (i : Fin g) (j : J) :=
    KernelPivotChart.numerator (blockPoly F w) r c (i,j)
  have hF₁ : evalFamily F₁ u=evalFamily F x := by
    funext l i j
    have H : u ∘ TripleGroupYPivot.oldLift w c=x := funext hx
    simp only [evalFamily,F₁,eval_rename,H]
  let k : RankProfile g := fun i =>
    ⟨(finalRows (evalFamily F x) y i).rank,by
      have H := (finalRows (evalFamily F x) y i).rank_le_card_height
      simp only [Row,Fintype.card_sum,Fintype.card_fin] at H
      omega⟩
  have hk (i : Fin g) : (ZRank k) i ≤ (finalRows (evalFamily F₁ u) y i).rank := by
    rw [hF₁]
  have hi₁ : TripleGroupZPivot.Incident (evalFamily F₁ u) y z := by
    rwa [hF₁]
  obtain ⟨rZ,cZ,hD₂,hY₂,hZ₂⟩ :=
    TripleGroupZPivot.covers F₁ D Y u y z hD hY (ZRank k) hk hi₁
  let W : Pattern I J g p := ⟨w,r,c,⟨k,rZ,cZ⟩⟩
  let t : Param P W → ℂ := ParallelAffinePivot.pack cZ u z
  have ht (a : P) : t (old W a)=x a := hx a
  have hD' : eval t (den F W) ≠ 0 := hD₂
  have hN' (a : Fin g × (J ⊕ I)) :
      eval t (num F W a)=eval t (den F W)*actual y z a := by
    rcases a with ⟨i,j|j⟩
    · exact hY₂ i j
    · exact hZ₂ i j
  let E := rearrange P W
  let v : Free W → ℂ := fun a => t (E.symm (.inr a))
  have he : Sum.elim x v ∘ E=t := by
    funext a
    obtain ⟨b,rfl⟩ := E.symm.surjective a
    cases b with
    | inl b =>
      change Sum.elim x v (E (E.symm (.inl b)))=t (E.symm (.inl b))
      rw [E.apply_symm_apply]
      change x b=t (E.symm (.inl b))
      rw [show E.symm (.inl b)=old W b from old_symm W b]
      exact (ht b).symm
    | inr b =>
      change Sum.elim x v (E (E.symm (.inr b)))=t (E.symm (.inr b))
      rw [E.apply_symm_apply]
      rfl
  refine ⟨W,v,?_,?_⟩
  · have hZ : Nat.card (Param P W)=
        Nat.card (TripleGroupYPivot.Params P w c)+
          ∑ i : Fin g,(Fintype.card I-(k i).val) := by
      have H := TripleGroupZPivot.param_card (P:=YParam P W) cZ
      simpa only [← Nat.card_eq_fintype_card] using H
    have hsum : (∑ i : Fin g,(Fintype.card I-(k i).val))+
        (∑ i : Fin g,(k i).val)=g*Fintype.card I := by
      rw [← Finset.sum_add_distrib]
      have H (i : Fin g) : Fintype.card I-(k i).val+(k i).val=Fintype.card I :=
        Nat.sub_add_cancel (finalRows (evalFamily F x) y i).rank_le_card_width
      simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl
    have hl := total_loss (evalFamily F x) y
    change (∑ t : Fin g,TripleGroupRelations.stepLoss (evalFamily F x) y t)+
      (∑ i : Fin g,(k i).val)=g*(g+2) at hl
    have hc := card_rearrange (P:=P) W
    have hcard : Fintype.card (Fin g × (J ⊕ I)) =
        g*(Fintype.card J+Fintype.card I) := by
      simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    rw [hcard,Nat.mul_add g (Fintype.card J) (Fintype.card I)]
    omega
  · constructor
    · simpa only [chart,eval_rename,he,E] using hD'
    · intro a
      simpa only [chart,eval_rename,he,E] using hN' a

/-- All actual disjoint triple groups use the same original tensor
parameters. Their sharp private codimensions add, as required
by the original grouped schedule. -/
theorem shared_exclusion {R : Type} [Fintype R] [Fintype P] [Fintype I] [Fintype J]
    (g p : R → ℕ) (F : R → Family P I J)
    (hp : ∀ r,2*g r+1 ≤ p r)
    (hb : Fintype.card P < ∑ r,g r*(g r+2)) :
    ∃ H : MvPolynomial (Σ r,Fin (g r) × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (x : P → ℂ) (y : ∀ r,Fin (g r) → J → ℂ) (z : ∀ r,Fin (g r) → I → ℂ),
        (∀ r (a : Fin 3 → ℂ),a ≠ 0 → p r ≤ Matrix.rank
          (fun i j => ∑ l,a l*eval x (F r l i j))) →
        (∀ r,TripleGroupZPivot.Incident (evalFamily (F r) x) (y r) (z r)) →
        eval (fun a : Σ r,Fin (g r) × (J ⊕ I) => actual (y a.1) (z a.1) a.2) H=0 := by
  classical
  let W (r : R) := Pattern I J (g r) (p r)
  let Q (r : R) := Fin (g r) × (J ⊕ I)
  let V (r : R) (w : W r) := Free w
  let : ∀ r,Finite (W r) := fun r => by
    dsimp only [W,Pattern]
    infer_instance
  let : ∀ r (w : W r),Fintype (V r w) := fun _ w => freeFintype w
  obtain ⟨H,hH,hzero⟩ := SharedChartExclusion.exclusion
    (W:=W) (Q:=Q) (Free:=V) (fun r w => chart (F r) w)
    (fun r => g r*(g r+2)) hb
  refine ⟨H,hH,?_⟩
  intro x y z hm hi
  apply hzero x (fun r => actual (y r) (z r))
  intro r
  exact covers (F r) x (y r) (z r) (hp r) (hm r) (hi r)


end ResearchVerification.Friedland.SquareH2.TripleGroupChartCover

end

-- ResearchVerification.Friedland.SquareH2.TripleGroupedDetector
section




/-! Three-plane grouped detector on a fixed actual linear family.
For each outgoing group fix a first-axis basis with its sender
direction first. The actual tensor coefficient vector is
projectivized once, then shared by every group.

The detector capacity is sum g(g+2)=3B+S. This completes the
source interface for the original triple outgoing incidence
argument, not the separate local overmark or global H2 theorem. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupedDetector

open Matrix MvPolynomial ProjectiveLinearRadial
open scoped BigOperators

variable {P K I J R : Type}

abbrev Directions := Fin 3 → Fin 3 → ℂ

noncomputable def transform (T : Fin 3 → J → I → ℂ) (D : Directions) :
    Fin 3 → Matrix I J ℂ :=
  fun k i j => ∑ l,D k l*T l j i

noncomputable def poly (T : MultiRadialPairCharts.Family P J I 3) (D : Directions) :
    TripleGroupYPivot.Family P I J :=
  fun k i j => ∑ l,MvPolynomial.C (D k l)*T l j i

theorem eval_poly (T : MultiRadialPairCharts.Family P J I 3)
    (D : Directions) (x : P → ℂ) :
    TripleGroupYPivot.evalFamily (poly T D) x=
      transform (MultiRadialPairCharts.evalFamily T x) D := by
  funext k i j
  simp only [TripleGroupYPivot.evalFamily,poly,map_sum,map_mul,eval_C,
    transform,MultiRadialPairCharts.evalFamily]

theorem transform_scale (T : Fin 3 → J → I → ℂ) (D : Directions) (c : ℂ) :
    transform (fun l j i => c*T l j i) D=fun k => c • transform T D k := by
  funext k i j
  change (∑ l,D k l*(c*T l j i))=c*(∑ l,D k l*T l j i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem projective_eval [Fintype K] (T : Coeff K J I 3)
    (f : K → ℂ) (q : K) (hq : f q ≠ 0) (D : Directions) :
    TripleGroupYPivot.evalFamily (poly (chart T q) D)
      (fun a : Param q => f a.val/f q)=
      fun k => (f q)⁻¹ • transform (value T f) D k := by
  rw [eval_poly,chart_eval T f q hq,transform_scale]

theorem combination_eq (T : Fin 3 → J → I → ℂ) (D : Directions)
    (a : Fin 3 → ℂ) :
    (fun i j => ∑ k,a k*transform T D k i j)=
      MultiRadialSelection.combination T (fun l => ∑ k,a k*D k l) := by
  funext i j
  change (∑ k,a k*∑ l,D k l*T l j i)=
    ∑ l,(∑ k,a k*D k l)*T l j i
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem incident_scale [Fintype I] [Fintype J] {g : ℕ}
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (c : ℂ) (h : TripleGroupZPivot.Incident F y z) :
    TripleGroupZPivot.Incident (fun k => c • F k) y z := by
  have H (a : TripleGroupRelations.Ref g) :
      TripleGroupRelations.row (fun k => c • F k) y a =
        c • TripleGroupRelations.row F y a := by
    change (c • F a.2).mulVec (y a.1)=c • (F a.2).mulVec (y a.1)
    rw [Matrix.smul_mulVec]
  constructor
  · intro t i
    rw [H,smul_dotProduct,h.1 t i,smul_zero]
  · intro i l
    rw [H,smul_dotProduct,h.2 i l,smul_zero]

set_option maxHeartbeats 1000000 in
/-- Common open for all nonzero actual coefficient vectors under
the original minrank and grouped schedule budget. -/
theorem grouped_open [Fintype K] [Fintype R] [Fintype I] [Fintype J]
    (T : Coeff K J I 3) (g : R → ℕ) (D : R → Directions)
    (hD : ∀ r (a : Fin 3 → ℂ),a ≠ 0 →
      (fun l => ∑ k,a k*D r k l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,g r ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount g=B)
    (hS : GroupedScheduleCapacity.carry g=S)
    (hdim : Fintype.card K ≤ 3*B+S) :
    ∃ H : MvPolynomial (Σ r,Fin (g r) × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (y : ∀ r,Fin (g r) → J → ℂ) (z : ∀ r,Fin (g r) → I → ℂ),
        eval (fun a : Σ r,Fin (g r) × (J ⊕ I) =>
          TripleGroupChartCover.actual (y a.1) (z a.1) a.2) H ≠ 0 →
        ∀ f : K → ℂ,
          (∀ a : Fin 3 → ℂ,a ≠ 0 →
            2*G+1 ≤ (MultiRadialSelection.combination (value T f) a).rank) →
          (∀ r,TripleGroupZPivot.Incident (transform (value T f) (D r))
            (y r) (z r)) →
          f=0 := by
  classical
  have hb (q : K) : Fintype.card (Param q) < ∑ r,g r*(g r+2) := by
    rw [param_card,GroupedScheduleCapacity.triple_capacity g,hB,hS]
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  choose Q hQ hbad using fun q : K =>
    TripleGroupChartCover.shared_exclusion g (fun _ => 2*G+1)
      (fun r => poly (chart T q) (D r)) (fun r => by have H := hg r; omega) (hb q)
  refine ⟨∏ q,Q q,Finset.prod_ne_zero_iff.mpr (fun q _ => hQ q),?_⟩
  intro y z hv f hmin hinc
  rw [map_prod] at hv
  by_contra hf
  have hex : ∃ q,f q ≠ 0 := by
    by_contra! H
    exact hf (funext H)
  obtain ⟨q,hq⟩ := hex
  let x : Param q → ℂ := fun a => f a.val/f q
  let c := (f q)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hq
  have he (r : R) : TripleGroupYPivot.evalFamily (poly (chart T q) (D r)) x=
      fun k => c • transform (value T f) (D r) k :=
    projective_eval T f q hq (D r)
  have hr (r : R) (a : Fin 3 → ℂ) (ha : a ≠ 0) :
      2*G+1 ≤ Matrix.rank (fun i j => ∑ l,a l*
        eval x (poly (chart T q) (D r) l i j)) := by
    have H : (fun i j => ∑ l,a l*eval x (poly (chart T q) (D r) l i j))=
        c • MultiRadialSelection.combination (value T f)
          (fun l => ∑ k,a k*D r k l) := by
      calc
        _ = fun i j => ∑ l,a l*(TripleGroupYPivot.evalFamily
            (poly (chart T q) (D r)) x l) i j := rfl
        _ = fun i j => ∑ l,a l*(c • transform (value T f) (D r) l) i j := by
          rw [he r]
        _ = _ := by
          rw [← combination_eq]
          funext i j
          change (∑ l,a l*(c*transform (value T f) (D r) l i j))=
            c*(∑ l,a l*transform (value T f) (D r) l i j)
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
    rw [H,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hc)]
    exact hmin _ (hD r a ha)
  have hi (r : R) : TripleGroupZPivot.Incident
      (TripleGroupYPivot.evalFamily (poly (chart T q) (D r)) x) (y r) (z r) := by
    rw [he r]
    exact incident_scale _ _ _ c (hinc r)
  exact (Finset.prod_ne_zero_iff.mp hv q (Finset.mem_univ q))
    (hbad q x y z hr hi)


end ResearchVerification.Friedland.SquareH2.TripleGroupedDetector

end

-- ResearchVerification.Friedland.TripleOwnConormal
section


/-! Literal normalized three-plane own conormal, as in
odd-axis-complete-rank-strata/PROOF.md §5. Each off-diagonal
cell lies on the annihilator of its two actual first factors.
A contraction determines every cell outside its lost secants.
No incidence dimension or genericity assertion is implicit. -/

namespace ResearchVerification.Friedland.TripleOwnConormal

open scoped BigOperators
open GroupedCollisionGlue EvenBorderWitness

abbrev Tensor (I : Type) := Fin 3 × I × I → ℂ

def head {I : Type} (s t : I → ℂ) (i : I) : Fin 3 → ℂ :=
  ![1,s i,t i]

def Conditions {I : Type} (s t : I → ℂ) (F : Tensor I) : Prop :=
  (∀ i l, F (l,i,i)=0) ∧
  (∀ i k, F (0,i,k)+s i*F (1,i,k)+t i*F (2,i,k)=0) ∧
  (∀ j i, F (0,j,i)+s i*F (1,j,i)+t i*F (2,j,i)=0)

section Actual

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def ownY (i : I) : I → ℂ := unit i

theorem eval_units (F : Tensor I) (x : Fin 3 → ℂ) (i j : I) :
    eval3 F x (ownY i) (ownY j)=∑ l,x l*F (l,i,j) := by
  rw [ownY,ownY,OddBorderWitness.eval_second]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  simp [unit,mul_ite]

theorem eval_left (s t : I → ℂ) (F : Tensor I) (i : I) (v : I → ℂ) :
    eval3 F (head s t i) v (ownY i)=
      ∑ j,v j*(F (0,j,i)+s i*F (1,j,i)+t i*F (2,j,i)) := by
  rw [ownY,OddBorderWitness.eval_third,Fin.sum_univ_three]
  have h0 : head s t i 0=1 := rfl
  have h1 : head s t i 1=s i := rfl
  have h2 : head s t i 2=t i := rfl
  rw [h0,h1,h2,one_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_right (s t : I → ℂ) (F : Tensor I) (i : I) (w : I → ℂ) :
    eval3 F (head s t i) (ownY i) w=
      ∑ k,w k*(F (0,i,k)+s i*F (1,i,k)+t i*F (2,i,k)) := by
  rw [ownY,OddBorderWitness.eval_second,Fin.sum_univ_three]
  have h0 : head s t i 0=1 := rfl
  have h1 : head s t i 1=s i := rfl
  have h2 : head s t i 2=t i := rfl
  rw [h0,h1,h2,one_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- All three original tangent-arm equations, not only a selection
of long-arm tests, are equivalent to the displayed conditions. -/
theorem conditions_iff (s t : I → ℂ) (F : Tensor I) :
    Conditions s t F ↔ Conormal (head s t) ownY ownY F := by
  constructor
  · rintro ⟨hd,hr,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro i x
      rw [eval_units]
      simp [hd]
    · intro i v
      rw [eval_left]
      simp [hc]
    · intro i w
      rw [eval_right]
      simp [hr]
  · rintro ⟨hd,hl,hr⟩
    refine ⟨?_,?_,?_⟩
    · intro i l
      have H := hd i (unit l)
      rw [eval_units] at H
      simpa [unit,ite_mul] using H
    · intro i k
      have H := hr i (unit k)
      rw [eval_right] at H
      simpa [unit,ite_mul] using H
    · intro j i
      have H := hl i (unit j)
      rw [eval_left] at H
      simpa [unit,ite_mul] using H

end Actual

/-- The actual cross product of the two first factors (1,s,t). -/
def line {I : Type} (s t : I → ℂ) (i j : I) : Fin 3 → ℂ :=
  ![s i*t j-s j*t i,t i-t j,s j-s i]

def secantEval {I : Type} (s t : I → ℂ) (x : Fin 3 → ℂ)
    (i j : I) : ℂ :=
  ∑ l,x l*line s t i j l

def contraction {I : Type} (F : Tensor I) (x : Fin 3 → ℂ) : Matrix I I ℂ :=
  fun i j => ∑ l,x l*F (l,i,j)

theorem line_at_left {I : Type} (s t : I → ℂ) (i j : I) :
    secantEval s t (head s t i) i j=0 := by
  simp [secantEval,head,line,Fin.sum_univ_three]
  ring

theorem line_at_right {I : Type} (s t : I → ℂ) (i j : I) :
    secantEval s t (head s t j) i j=0 := by
  simp [secantEval,head,line,Fin.sum_univ_three]
  ring

/-- Denominator-cleared normal form, valid even on degenerate cells.
When s is injective, every distinct off-diagonal cell is uniquely
determined by its last first-axis coordinate. -/
theorem scaled_cell {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (i j : I) (l : Fin 3) :
    (s j-s i)*F (l,i,j)=F (2,i,j)*line s t i j l := by
  have hr := hF.2.1 i j
  have hc := hF.2.2 i j
  fin_cases l
  · change (s j-s i)*F (0,i,j)=F (2,i,j)*(s i*t j-s j*t i)
    linear_combination s j*hr-s i*hc
  · change (s j-s i)*F (1,i,j)=F (2,i,j)*(t i-t j)
    linear_combination hc-hr
  · change (s j-s i)*F (2,i,j)=F (2,i,j)*(s j-s i)
    ring

theorem scaled_contraction {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (x : Fin 3 → ℂ) (i j : I) :
    (s j-s i)*contraction F x i j=F (2,i,j)*secantEval s t x i j := by
  unfold contraction secantEval
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = x l*((s j-s i)*F (l,i,j)) := by ring
    _ = x l*(F (2,i,j)*line s t i j l) := by rw [scaled_cell s t F hF i j l]
    _ = _ := by ring

/-- Recover the last coordinate from the contraction whenever the
actual line does not contain x. The zero-denominator cells are kept
as genuine missing coordinates, rather than solved by division by 0. -/
theorem recover_last {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (x : Fin 3 → ℂ) (i j : I)
    (h : secantEval s t x i j ≠ 0) :
    F (2,i,j)=((s j-s i)*contraction F x i j)/secantEval s t x i j := by
  apply (eq_div_iff h).mpr
  exact (scaled_contraction s t F hF x i j).symm

theorem determined {I : Type} (s t : I → ℂ)
    (hs : Function.Injective s) (F G : Tensor I)
    (hF : Conditions s t F) (hG : Conditions s t G) (x : Fin 3 → ℂ)
    (hQ : contraction F x=contraction G x)
    (hlost : ∀ i j, i ≠ j → secantEval s t x i j=0 → F (2,i,j)=G (2,i,j)) :
    F=G := by
  funext q
  obtain ⟨l,i,j⟩ := q
  by_cases hij : i=j
  · subst j
    rw [hF.1 i l,hG.1 i l]
  · have hd : s j-s i ≠ 0 := sub_ne_zero.mpr (fun he => hij (hs he).symm)
    have hlast : F (2,i,j)=G (2,i,j) := by
      by_cases hz : secantEval s t x i j=0
      · exact hlost i j hij hz
      · rw [recover_last s t F hF x i j hz,recover_last s t G hG x i j hz,hQ]
    apply mul_left_cancel₀ hd
    rw [scaled_cell s t F hF i j l,scaled_cell s t G hG i j l,hlast]

/-- At a marked direction, the entire marked row and column of the
contraction vanish, as a consequence of the actual long arms. -/
theorem marked_zero {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (i : I) :
    (∀ k,contraction F (head s t i) i k=0) ∧
      (∀ j,contraction F (head s t i) j i=0) := by
  constructor
  · intro k
    simpa [contraction,head,Fin.sum_univ_three] using hF.2.1 i k
  · intro j
    simpa [contraction,head,Fin.sum_univ_three] using hF.2.2 j i

/-- The exact lost-cell description for a marked direction, under
the explicit no-three-collinear condition. This isolates the
2(m-1) cells counted in the paper; it does not presume genericity. -/
theorem marked_lost {I : Type} (s t : I → ℂ)
    (hGeneral : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (i j k : I) (hij : i ≠ j) :
    secantEval s t (head s t k) i j=0 ↔ k=i ∨ k=j := by
  constructor
  · intro hz
    by_contra! hh
    exact hGeneral i j k hij (Ne.symm hh.1) (Ne.symm hh.2) hz
  · rintro (h|h)
    · rw [h]
      exact line_at_left s t i j
    · rw [h]
      exact line_at_right s t i j

/-- A parabola gives the no-three-collinear condition with no
exception beyond equality of the three parameters. -/
theorem parabola_secant {I : Type} (s : I → ℂ) (i j k : I) :
    secantEval s (fun i => (s i)^2) (head s (fun i => (s i)^2) k) i j =
      (s j-s i)*(s k-s i)*(s k-s j) := by
  simp [secantEval,head,line,Fin.sum_univ_three]
  ring

theorem parabola_general {I : Type} (s : I → ℂ) (hs : Function.Injective s) :
    ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s (fun i => (s i)^2) (head s (fun i => (s i)^2) k) i j ≠ 0 := by
  intro i j k hij hik hjk
  rw [parabola_secant]
  exact mul_ne_zero
    (mul_ne_zero
      (sub_ne_zero.mpr (fun h => hij (hs h).symm))
      (sub_ne_zero.mpr (fun h => hik (hs h).symm)))
    (sub_ne_zero.mpr (fun h => hjk (hs h).symm))

abbrev Lost {I : Type} (s t : I → ℂ) (x : Fin 3 → ℂ) :=
  {q : I × I // q.1 ≠ q.2 ∧ secantEval s t x q.1 q.2=0}

abbrev Other {I : Type} (k : I) := {i : I // i ≠ k}

/-- At a marked direction exactly the marked row and column off
the diagonal are missing. This is a genuine equivalence of finite
coordinate types, not merely a numerical upper bound. -/
noncomputable def markedLostEquiv {I : Type} (s t : I → ℂ)
    (hGeneral : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0) (k : I) :
    Lost s t (head s t k) ≃ Other k ⊕ Other k := by
  classical
  refine {
    toFun := fun q => if h : q.val.1=k then
      .inl ⟨q.val.2,fun he => q.property.1 (h.trans he.symm)⟩
      else .inr ⟨q.val.1,h⟩
    invFun := fun u => match u with
      | .inl j => ⟨(k,j.val),Ne.symm j.property,line_at_left s t k j.val⟩
      | .inr i => ⟨(i.val,k),i.property,line_at_right s t i.val k⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨i,j⟩,hne,hzero⟩
    have H := (marked_lost s t hGeneral i j k hne).mp hzero
    rcases H with hi|hj
    · subst i
      apply Subtype.ext
      simp
    · subst j
      change i ≠ k at hne
      apply Subtype.ext
      simp [hne]
  · intro u
    rcases u with j|i
    · simp
    · simp [i.property]

/-- Exact 2(m-1) missing-coordinate count in the marked stratum. -/
theorem marked_lost_card {I : Type} [Fintype I] (s t : I → ℂ)
    (hGeneral : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0) (k : I) :
    Nat.card (Lost s t (head s t k))=2*(Fintype.card I-1) := by
  classical
  rw [Nat.card_congr (markedLostEquiv s t hGeneral k),
    Nat.card_eq_fintype_card,Fintype.card_sum]
  have h : Fintype.card (Other k)=Fintype.card I-1 := by
    rw [Fintype.card_subtype_compl (fun i : I => i=k),Fintype.card_subtype_eq]
  rw [h]
  omega




end ResearchVerification.Friedland.TripleOwnConormal

end

-- ResearchVerification.Friedland.TripleMarkedRankCharts
section



/-! Marked contraction charts for the square H2 three-plane proof
(odd-axis-complete-rank-strata/PROOF.md, section 5).
At a marked direction k, the complementary matrix has size (m-1)^2;
its nonzero rank-h projective chart plus the actual lost row/column
coordinates parametrizes the original tensor, up to one nonzero scale.
No assumption about independence of the original tangent equations.
The rank-zero and unmarked-direction strata, multi-equation radial
incidence, and final H2 are not asserted by this module. -/

namespace ResearchVerification.Friedland.TripleMarkedRankCharts

open TripleOwnConormal MvPolynomial

variable {I : Type}

def markedMatrix (s t : I → ℂ) (F : Tensor I) (k : I) :
    Matrix (Other k) (Other k) ℂ :=
  fun i j => contraction F (head s t k) i.val j.val

abbrev Param {k : I} {h : ℕ} (e : Fin h ↪ Other k)
    (q : Fin h × Other k) :=
  RowRankCharts.Param e q ⊕ (Other k ⊕ Other k)

noncomputable def lastChart {k : I} {h : ℕ} (s t : I → ℂ)
    (e : Fin h ↪ Other k) (q : Fin h × Other k) (i j : I) :
    MvPolynomial (Param e q) ℂ := by
  classical
  exact if hij : i=j then 0
  else if hi : i=k then
    X (.inr (.inl ⟨j,fun hj => hij (hi.trans hj.symm)⟩))
  else if hj : j=k then
    X (.inr (.inr ⟨i,hi⟩))
  else
    C ((s j-s i)/secantEval s t (head s t k) i j) *
      rename Sum.inl (RowRankCharts.chart e q ⟨i,hi⟩ ⟨j,hj⟩)

noncomputable def tensorChart {k : I} {h : ℕ} (s t : I → ℂ)
    (e : Fin h ↪ Other k) (q : Fin h × Other k)
    (l : Fin 3) (i j : I) : MvPolynomial (Param e q) ℂ := by
  classical
  exact if i=j then 0 else
    C (line s t i j l/(s j-s i))*lastChart s t e q i j

noncomputable def pack {k : I} {h : ℕ} {e : Fin h ↪ Other k} {q : Fin h × Other k}
    (F : Tensor I) (scale : ℂ) (x : RowRankCharts.Param e q → ℂ) :
    Param e q → ℂ
  | .inl a => x a
  | .inr (.inl j) => F (2,k,j.val)/scale
  | .inr (.inr i) => F (2,i.val,k)/scale

/-- A normalized low-rank chart of the actual complementary matrix
recovers every tensor coordinate, with exactly the genuine lost
coordinates as extra variables. -/
theorem chart_recovers {k : I} {h : ℕ} (s t : I → ℂ)
    (hs : Function.Injective s)
    (hg : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (F : Tensor I) (hF : Conditions s t F)
    (e : Fin h ↪ Other k) (q : Fin h × Other k)
    (scale : ℂ) (x : RowRankCharts.Param e q → ℂ)
    (hQ : ∀ i j,eval x (RowRankCharts.chart e q i j)=
      markedMatrix s t F k i j/scale) :
    ∀ l i j,eval (pack F scale x) (tensorChart s t e q l i j)=
      F (l,i,j)/scale := by
  classical
  have hrename (P : MvPolynomial (RowRankCharts.Param e q) ℂ) :
      eval (pack F scale x) (rename Sum.inl P)=eval x P := by
    rw [eval_rename]
    rfl
  have hlast (i j : I) :
      eval (pack F scale x) (lastChart s t e q i j)=F (2,i,j)/scale := by
    by_cases hij : i=j
    · subst j
      simp [lastChart,hF.1]
    · by_cases hi : i=k
      · subst i
        simp [lastChart,hij,pack]
      · by_cases hj : j=k
        · subst j
          simp [lastChart,hij,pack]
        · have hn := hg i j k hij hi hj
          have hr := recover_last s t F hF (head s t k) i j hn
          calc
            _ = ((s j-s i)/secantEval s t (head s t k) i j)*
                (contraction F (head s t k) i j/scale) := by
              simp [lastChart,hij,hi,hj,hrename,hQ,markedMatrix]
            _ = _ := by rw [hr]; ring
  intro l i j
  by_cases hij : i=j
  · subst j
    simp [tensorChart,hF.1]
  · have hd : s j-s i ≠ 0 :=
      sub_ne_zero.mpr (fun H => hij (hs H).symm)
    have hf : F (l,i,j)=F (2,i,j)*line s t i j l/(s j-s i) := by
      apply (eq_div_iff hd).mpr
      rw [mul_comm (F (l,i,j)) (s j-s i)]
      exact scaled_cell s t F hF i j l
    simp only [tensorChart,if_neg hij,map_mul,eval_C,hlast]
    rw [hf]
    ring

open scoped Classical in
/-- The finite family of marked charts covers every tensor with
a nonzero complementary contraction, in the exact original
normal form. The scale is a nonzero selected matrix entry. -/
theorem covers_nonzero [Fintype I] (s t : I → ℂ)
    (hs : Function.Injective s)
    (hg : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (F : Tensor I) (hF : Conditions s t F) (k : I)
    (hQ : markedMatrix s t F k ≠ 0) :
    ∃ (e : Fin (markedMatrix s t F k).rank ↪ Other k)
      (q : Fin (markedMatrix s t F k).rank × Other k) (scale : ℂ),
      scale ≠ 0 ∧ ∃ x : Param e q → ℂ,
        ∀ l i j,eval x (tensorChart s t e q l i j)=F (l,i,j)/scale := by
  classical
  obtain ⟨e,q,c,hc,x,hx⟩ :=
    RowRankCharts.covers_nonzero (markedMatrix s t F k) hQ
  exact ⟨e,q,c,hc,pack F c x,chart_recovers s t hs hg F hF e q c x hx⟩

open scoped Classical in
/-- Package the rank index as a natural number rather than exposing
the Fintype instance used to compute the complementary matrix rank.
The span dimension is independent of that instance. -/
theorem covers_rank_bound [Fintype I] (s t : I → ℂ)
    (hs : Function.Injective s)
    (hg : ∀ i j k : I,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (F : Tensor I) (hF : Conditions s t F) (k : I)
    (hQ : markedMatrix s t F k ≠ 0) (H : ℕ)
    (hR : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (markedMatrix s t F k).col)) ≤ H) :
    ∃ (h : ℕ) (e : Fin h ↪ Other k) (q : Fin h × Other k) (c : ℂ),
      h ≤ H ∧ c ≠ 0 ∧ ∃ x : Param e q → ℂ,
        ∀ l i j,eval x (tensorChart s t e q l i j)=F (l,i,j)/c := by
  obtain ⟨e,q,c,hc,u,hu⟩ := covers_nonzero s t hs hg F hF k hQ
  refine ⟨_,e,q,c,?_,hc,u,hu⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact hR

open scoped Classical in
/-- Exact projective count h(2(m-1)-h)-1+2(m-1), written
in non-truncated summands. -/
theorem card_param [Fintype I] {k : I} {h : ℕ}
    (e : Fin h ↪ Other k) (q : Fin h × Other k) :
    Fintype.card (Param e q)=
      (Fintype.card I-1-h)*h+(h*(Fintype.card I-1)-1)+2*(Fintype.card I-1) := by
  have ho : Fintype.card (Other k)=Fintype.card I-1 := by
    rw [Fintype.card_subtype_compl (fun i : I => i=k),Fintype.card_subtype_eq]
  have hrow := RowRankCharts.card_param e q
  have hsum : Fintype.card (Other k ⊕ Other k) =
      Fintype.card (Other k)+Fintype.card (Other k) := by
    rw [Fintype.card_sum]
  rw [Fintype.card_sum]
  simp only [← Nat.card_eq_fintype_card] at hrow hsum ho ⊢
  rw [ho] at hrow hsum
  omega

open scoped Classical in
theorem card_lt_bound [Fintype I] {k : I} {h : ℕ}
    (e : Fin h ↪ Other k) (q : Fin h × Other k) (H : ℕ)
    (hh : h ≤ H) (hH : H ≤ Fintype.card I-1) :
    Fintype.card (Param e q) <
      H*((Fintype.card I-1)+(Fintype.card I-1)-H)+2*(Fintype.card I-1) := by
  have hp : 0<h := Nat.zero_lt_of_lt q.1.isLt
  have hn : 0<Fintype.card I-1 := hp.trans_le (hh.trans hH)
  have hb := AmbientMinrank.chart_budget (Fintype.card I-1)
    (Fintype.card I-1) h H hh hH hH hp hn
  rw [card_param]
  omega


end ResearchVerification.Friedland.TripleMarkedRankCharts

end

-- ResearchVerification.Friedland.TripleSecantPolynomialChart
section



/-! Polynomialize the actual variable-direction secant recovery.
A direction chart and the exact set of ordered lost cells are inputs.
Multiply the recovered tensor by the product of nonzero secant
evaluations, rather than introducing free inverse variables.
The finite direction charts and their cardinality bounds, and
multi-equation incidence, remain separate proof obligations. -/

namespace ResearchVerification.Friedland.TripleSecantPolynomialChart

open TripleOwnConormal MvPolynomial
open scoped BigOperators

variable {I P : Type}

abbrev Cell (I : Type) := I × I

abbrev Param (P : Type) {h : ℕ} (e : Fin h ↪ I)
    (q : Fin h × I) (L : Finset (Cell I)) :=
  P ⊕ (RowRankCharts.Param e q ⊕ {p : Cell I // p ∈ L})

def active [Fintype I] [DecidableEq I] (L : Finset (Cell I)) :
    Finset (Cell I) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ p ∉ L)

noncomputable def secantPoly {h : ℕ} (s t : I → ℂ)
    (e : Fin h ↪ I) (q : Fin h × I) (L : Finset (Cell I))
    (chi : Fin 3 → MvPolynomial P ℂ) (p : Cell I) :
    MvPolynomial (Param P e q L) ℂ :=
  ∑ l,rename Sum.inl (chi l)*C (line s t p.1 p.2 l)

noncomputable def denominator [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ) :
    MvPolynomial (Param P e q L) ℂ :=
  ∏ p ∈ active L,secantPoly s t e q L chi p

noncomputable def otherDen [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ) (p : Cell I) :
    MvPolynomial (Param P e q L) ℂ :=
  ∏ a ∈ (active L).erase p,secantPoly s t e q L chi a

noncomputable def lastChart [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ) (i j : I) :
    MvPolynomial (Param P e q L) ℂ :=
  if i=j then 0
  else if hl : (i,j) ∈ L then
    denominator s t e q L chi * X (.inr (.inr ⟨(i,j),hl⟩))
  else
    C (s j-s i) * otherDen s t e q L chi (i,j) *
      rename (fun v => Sum.inr (Sum.inl v)) (RowRankCharts.chart e q i j)

noncomputable def tensorChart [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ)
    (l : Fin 3) (i j : I) : MvPolynomial (Param P e q L) ℂ :=
  if i=j then 0 else
    C (line s t i j l/(s j-s i))*lastChart s t e q L chi i j

noncomputable def pack {h : ℕ} {e : Fin h ↪ I} {q : Fin h × I} {L : Finset (Cell I)}
    (u : P → ℂ) (w : RowRankCharts.Param e q → ℂ)
    (F : Tensor I) (c : ℂ) : Param P e q L → ℂ
  | .inl p => u p
  | .inr (.inl p) => w p
  | .inr (.inr p) => F (2,p.val.1,p.val.2)/c

/-- Exact simultaneous recovery of all tensor entries, after one
nonzero common scaling. Every inactive secant is represented by
its genuine free coordinate; no denominator is inverted at zero. -/
theorem chart_recovers [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (hs : Function.Injective s)
    (F : Tensor I) (hF : Conditions s t F) (x : Fin 3 → ℂ)
    (L : Finset (Cell I))
    (hL : ∀ i j, i ≠ j → ((i,j) ∈ L ↔ secantEval s t x i j=0))
    (e : Fin h ↪ I) (q : Fin h × I)
    (chi : Fin 3 → MvPolynomial P ℂ) (u : P → ℂ)
    (hu : ∀ l,eval u (chi l)=x l)
    (c : ℂ) (w : RowRankCharts.Param e q → ℂ)
    (hw : ∀ i j,eval w (RowRankCharts.chart e q i j)=contraction F x i j/c) :
    let v : Param P e q L → ℂ := pack u w F c
    eval v (denominator s t e q L chi) ≠ 0 ∧
      ∀ l i j,eval v (tensorChart s t e q L chi l i j)=
        F (l,i,j)/c*eval v (denominator s t e q L chi) := by
  let v : Param P e q L → ℂ := pack u w F c
  let D := denominator s t e q L chi
  change eval v D ≠ 0 ∧ ∀ l i j,eval v (tensorChart s t e q L chi l i j)=
    F (l,i,j)/c*eval v D
  have hdir : v ∘ Sum.inl=u := rfl
  have hmat : v ∘ (fun z => Sum.inr (Sum.inl z))=w := rfl
  have hsec (p : Cell I) :
      eval v (secantPoly s t e q L chi p)=secantEval s t x p.1 p.2 := by
    simp only [secantPoly,map_sum,map_mul,eval_C,eval_rename,hdir,hu,secantEval]
  have hD : eval v D ≠ 0 := by
    change eval v (denominator s t e q L chi) ≠ 0
    rw [denominator,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have H := (Finset.mem_filter.mp hp).2
    rw [hsec]
    exact fun hz => H.2 ((hL p.1 p.2 H.1).mpr hz)
  refine ⟨hD,?_⟩
  have hlast (i j : I) :
      eval v (lastChart s t e q L chi i j)=F (2,i,j)/c*eval v D := by
    by_cases hij : i=j
    · subst j
      simp [lastChart,hF.1]
    · by_cases hl : (i,j) ∈ L
      · simp only [lastChart,if_neg hij,dif_pos hl,map_mul,eval_X]
        change eval v D*(F (2,i,j)/c)=_
        ring
      · have ha : (i,j) ∈ active L := by simp [active,hij,hl]
        have hprod : otherDen s t e q L chi (i,j) *
            secantPoly s t e q L chi (i,j)=D := by
          change (∏ p ∈ (active L).erase (i,j),secantPoly s t e q L chi p)*
            secantPoly s t e q L chi (i,j)=
            ∏ p ∈ active L,secantPoly s t e q L chi p
          exact Finset.prod_erase_mul _ _ ha
        have hp := congrArg (eval v) hprod
        rw [map_mul,hsec] at hp
        calc
          _ = (s j-s i)*eval v (otherDen s t e q L chi (i,j))*
              (contraction F x i j/c) := by
            simp only [lastChart,if_neg hij,dif_neg hl,map_mul,eval_C,
              eval_rename,hmat,hw]
          _ = (eval v (otherDen s t e q L chi (i,j))/c)*
              ((s j-s i)*contraction F x i j) := by ring
          _ = F (2,i,j)/c*(eval v (otherDen s t e q L chi (i,j))*
              secantEval s t x i j) := by rw [scaled_contraction s t F hF x i j]; ring
          _ = _ := by rw [hp]
  intro l i j
  by_cases hij : i=j
  · subst j
    simp [tensorChart,hF.1]
  · have hn : s j-s i ≠ 0 := sub_ne_zero.mpr (fun H => hij (hs H).symm)
    have hf : F (l,i,j)=F (2,i,j)*line s t i j l/(s j-s i) := by
      apply (eq_div_iff hn).mpr
      rw [mul_comm (F (l,i,j)) (s j-s i)]
      exact scaled_cell s t F hF i j l
    simp only [tensorChart,if_neg hij,map_mul,eval_C,hlast]
    rw [hf]
    ring

/-- Cover the full nonzero-contraction stratum by the actual
rank-size row charts. The extra multiplier is nonzero. -/
theorem covers_nonzero [Fintype I] [DecidableEq I]
    (s t : I → ℂ) (hs : Function.Injective s)
    (F : Tensor I) (hF : Conditions s t F) (x : Fin 3 → ℂ)
    (hx : contraction F x ≠ 0) (L : Finset (Cell I))
    (hL : ∀ i j, i ≠ j → ((i,j) ∈ L ↔ secantEval s t x i j=0))
    (chi : Fin 3 → MvPolynomial P ℂ) (u : P → ℂ)
    (hu : ∀ l,eval u (chi l)=x l) :
    ∃ (e : Fin (contraction F x).rank ↪ I)
      (q : Fin (contraction F x).rank × I) (c : ℂ),
      c ≠ 0 ∧ ∃ v : Param P e q L → ℂ,
        ∀ l i j,eval v (tensorChart s t e q L chi l i j)=c*F (l,i,j) := by
  obtain ⟨e,q,c,hc,w,hw⟩ := RowRankCharts.covers_nonzero (contraction F x) hx
  let v : Param P e q L → ℂ := pack u w F c
  obtain ⟨hd,H⟩ := chart_recovers s t hs F hF x L hL e q chi u hu c w hw
  refine ⟨e,q,eval v (denominator s t e q L chi)/c,div_ne_zero hd hc,v,?_⟩
  intro l i j
  rw [H l i j]
  ring

open scoped Classical in
theorem card_param [Fintype P] [Fintype I] {h : ℕ}
    (e : Fin h ↪ I) (q : Fin h × I) (L : Finset (Cell I)) :
    Fintype.card (Param P e q L)=Fintype.card P+
      ((Fintype.card I-h)*h+(h*Fintype.card I-1))+L.card := by
  rw [Fintype.card_sum,Fintype.card_sum,RowRankCharts.card_param,Fintype.card_coe]
  omega

open scoped Classical in
/-- Given the direction-stratum bound, this is the first term of
the exact projective triple low-rank incidence count. The bound
on direction and lost coordinates is an explicit input here. -/
theorem unmarked_budget [Fintype P] [Fintype I] {h : ℕ}
    (e : Fin h ↪ I) (q : Fin h × I) (L : Finset (Cell I))
    (H : ℕ) (hh : h ≤ H) (hm : H ≤ Fintype.card I)
    (hdir : Fintype.card P+L.card ≤ 4) :
    Fintype.card (Param P e q L) <
      H*(Fintype.card I+Fintype.card I-H)+4 := by
  have hp : 0<h := Nat.zero_lt_of_lt q.1.isLt
  have hn : 0<Fintype.card I := hp.trans_le (hh.trans hm)
  have hb := AmbientMinrank.chart_budget (Fintype.card I)
    (Fintype.card I) h H hh hm hm hp hn
  rw [card_param]
  omega


end ResearchVerification.Friedland.TripleSecantPolynomialChart

end

-- ResearchVerification.Friedland.TripleDirectionCharts
section



/-! Actual projective direction charts with zero, one, or two
independent secant equations. The free parameter types have
cardinalities 2, 1 and 0. The equations are the literal scalar
contractions with the actual secant vectors. -/

namespace ResearchVerification.Friedland.TripleDirectionCharts

open MvPolynomial
open scoped BigOperators

abbrev Vec := Fin 3 → ℂ

def dot (L x : Vec) : ℂ := ∑ k,L k*x k

def cross (L M : Vec) : Vec :=
  ![L 1*M 2-L 2*M 1,L 2*M 0-L 0*M 2,L 0*M 1-L 1*M 0]

abbrev FreeZero (i : Fin 3) := {k : Fin 3 // k ≠ i}
abbrev FreeOne (i j : Fin 3) := {k : Fin 3 // k ≠ i ∧ k ≠ j}

noncomputable def zeroChart (i : Fin 3) (k : Fin 3) :
    MvPolynomial (FreeZero i) ℂ :=
  if h : k ≠ i then X ⟨k,h⟩ else 1

noncomputable def oneBase (i j : Fin 3) (k : Fin 3) :
    MvPolynomial (FreeOne i j) ℂ :=
  if h : k ≠ i ∧ k ≠ j then X ⟨k,h⟩ else if k=i then 1 else 0

noncomputable def oneChart (L : Vec) (i j : Fin 3) (k : Fin 3) :
    MvPolynomial (FreeOne i j) ℂ :=
  if k=j then C (-(L j)⁻¹)*(∑ l,C (L l)*oneBase i j l)
  else oneBase i j k

noncomputable def twoChart (L M : Vec) (k l : Fin 3) :
    MvPolynomial (Fin 0) ℂ :=
  C (cross L M l/cross L M k)

theorem zero_card (i : Fin 3) : Fintype.card (FreeZero i)=2 := by
  change Fintype.card {k : Fin 3 // k ≠ i}=2
  rw [Fintype.card_subtype_compl (fun k : Fin 3 => k=i),
    Fintype.card_subtype_eq,Fintype.card_fin]

theorem one_card (i j : Fin 3) (h : i ≠ j) :
    Fintype.card (FreeOne i j)=1 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

theorem zero_covers (x : Vec) (hx : x ≠ 0) :
    ∃ i : Fin 3, ∃ u : FreeZero i → ℂ, x i ≠ 0 ∧
      ∀ k,eval u (zeroChart i k)=x k/x i := by
  have H : ∃ i,x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := H
  refine ⟨i,fun k => x k.val/x i,hi,?_⟩
  intro k
  by_cases hk : k=i
  · subst k
    simp [zeroChart,hi]
  · simp [zeroChart,hk]

theorem normalized_dot (L x : Vec) (i : Fin 3) (h : dot L x=0) :
    dot L (fun k => x k/x i)=0 := by
  unfold dot at *
  have H : (∑ k,L k*(x k/x i))=(∑ k,L k*x k)/x i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [H,h,zero_div]

theorem one_pivot (L x : Vec) (hL : L ≠ 0) (h : dot L x=0)
    (i : Fin 3) (hi : x i ≠ 0) :
    ∃ j : Fin 3,j ≠ i ∧ L j ≠ 0 := by
  classical
  by_contra! H
  have hprod : L i*x i=0 := by
    have hs : (∑ k,L k*x k)=L i*x i := by
      apply Finset.sum_eq_single i
      · intro k _ hk
        rw [H k hk,zero_mul]
      · simp
    exact hs.symm.trans h
  have hz : L i=0 := (mul_eq_zero.mp hprod).resolve_right hi
  apply hL
  funext k
  change L k=0
  by_cases hk : k=i
  · rwa [hk]
  · exact H k hk

theorem one_covers (L x : Vec) (hL : L ≠ 0) (hx : x ≠ 0)
    (h : dot L x=0) :
    ∃ (i j : Fin 3), ∃ u : FreeOne i j → ℂ,
      x i ≠ 0 ∧ i ≠ j ∧ L j ≠ 0 ∧
      ∀ k,eval u (oneChart L i j k)=x k/x i := by
  obtain ⟨i,_,hi,_⟩ := zero_covers x hx
  obtain ⟨j,hji,hLj⟩ := one_pivot L x hL h i hi
  let u : FreeOne i j → ℂ := fun k => x k.val/x i
  have hbase (k : Fin 3) :
      eval u (oneBase i j k)=if k=j then 0 else x k/x i := by
    by_cases hk : k=i
    · subst k
      simp [oneBase,Ne.symm hji,hi]
    · by_cases hj : k=j
      · subst k
        simp [oneBase,hji]
      · simp [oneBase,hk,hj,u]
  have hd := normalized_dot L x i h
  have hsplit : (∑ l,L l*(x l/x i))=
      (x j/x i)*L j+∑ l,L l*(if l=j then 0 else x l/x i) := by
    have hs : (∑ l : Fin 3,if l=j then (x l/x i)*L l else 0)=(x j/x i)*L j := by
      simp
    rw [← hs,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l=j <;> simp [hl,mul_comm]
  change (∑ l,L l*(x l/x i))=0 at hd
  have he : -(∑ l,L l*(if l=j then 0 else x l/x i))=(x j/x i)*L j := by
    rw [hd] at hsplit
    linear_combination hsplit
  refine ⟨i,j,u,hi,Ne.symm hji,hLj,?_⟩
  intro k
  by_cases hk : k=j
  · subst k
    simp only [oneChart,if_true,map_mul,eval_C,map_sum,hbase]
    have H : -(L j)⁻¹*(∑ l,L l*(if l=j then 0 else x l/x i)) =
        ((-∑ l,L l*(if l=j then 0 else x l/x i)))/(L j) := by ring
    rw [H]
    exact (div_eq_iff hLj).mpr he
  · simp [oneChart,hk,hbase]

/-- The two-kernel vector identity is Cramer's rule without division. -/
theorem cross_proportional (L M x : Vec) (hL : dot L x=0)
    (hM : dot M x=0) (k l : Fin 3) :
    cross L M k*x l=cross L M l*x k := by
  simp only [dot,Fin.sum_univ_three] at hL hM
  fin_cases k <;> fin_cases l
  · rfl
  · change (L 1*M 2-L 2*M 1)*x 1=(L 2*M 0-L 0*M 2)*x 0
    linear_combination M 2*hL-L 2*hM
  · change (L 1*M 2-L 2*M 1)*x 2=(L 0*M 1-L 1*M 0)*x 0
    linear_combination L 1*hM-M 1*hL
  · change (L 2*M 0-L 0*M 2)*x 0=(L 1*M 2-L 2*M 1)*x 1
    linear_combination L 2*hM-M 2*hL
  · rfl
  · change (L 2*M 0-L 0*M 2)*x 2=(L 0*M 1-L 1*M 0)*x 1
    linear_combination M 0*hL-L 0*hM
  · change (L 0*M 1-L 1*M 0)*x 0=(L 1*M 2-L 2*M 1)*x 2
    linear_combination M 1*hL-L 1*hM
  · change (L 0*M 1-L 1*M 0)*x 1=(L 2*M 0-L 0*M 2)*x 2
    linear_combination L 0*hM-M 0*hL
  · rfl

theorem two_covers (L M x : Vec) (hcross : cross L M ≠ 0)
    (hx : x ≠ 0) (hL : dot L x=0) (hM : dot M x=0) :
    ∃ k : Fin 3, x k ≠ 0 ∧ cross L M k ≠ 0 ∧
      ∀ l,eval (fun i : Fin 0 => Fin.elim0 i) (twoChart L M k l)=x l/x k := by
  obtain ⟨k,_,hk,_⟩ := zero_covers (cross L M) hcross
  have hxk : x k ≠ 0 := by
    intro H
    apply hx
    funext l
    have he := cross_proportional L M x hL hM k l
    rw [H,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hk
  refine ⟨k,hxk,hk,?_⟩
  intro l
  simp only [twoChart,eval_C]
  apply (div_eq_div_iff hk hxk).mpr
  simpa only [mul_comm (x l) (cross L M k)] using
    (cross_proportional L M x hL hM k l).symm

/-- Two distinct projective vectors in a simultaneous kernel of
two independent line equations cannot occur. -/
theorem same_direction (L M x y : Vec) (hcross : cross L M ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hxL : dot L x=0) (hxM : dot M x=0)
    (hyL : dot L y=0) (hyM : dot M y=0) :
    ∃ c : ℂ,c ≠ 0 ∧ x=fun l => c*y l := by
  obtain ⟨k,_,hk,_⟩ := zero_covers (cross L M) hcross
  have nz (z : Vec) (hz : z ≠ 0) (h₁ : dot L z=0) (h₂ : dot M z=0) :
      z k ≠ 0 := by
    intro H
    apply hz
    funext l
    have he := cross_proportional L M z h₁ h₂ k l
    rw [H,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hk
  have hxk := nz x hx hxL hxM
  have hyk := nz y hy hyL hyM
  refine ⟨x k/y k,div_ne_zero hxk hyk,?_⟩
  funext l
  have hx' := cross_proportional L M x hxL hxM k l
  have hy' := cross_proportional L M y hyL hyM k l
  apply mul_left_cancel₀ hk
  rw [hx']
  calc
    _ = (x k/y k)*(cross L M l*y k) := by field_simp [hyk]
    _ = _ := by rw [← hy']; ring


end ResearchVerification.Friedland.TripleDirectionCharts

end

-- ResearchVerification.Friedland.TripleSecantGeometry
section


/-! Secant geometry for the actual three-plane normalized own
directions. The generic position condition is supplied by a single
finite product of explicitly nonzero polynomials. In particular
no-three-collinear and no concurrence of three disjoint secants
need not be assumed without proof. -/

namespace ResearchVerification.Friedland.TripleSecantGeometry

open TripleOwnConormal TripleDirectionCharts MvPolynomial
open scoped BigOperators

variable {m : ℕ}

def parabola (s : Fin m → ℂ) : Fin m → ℂ := fun i => (s i)^2

/-- Normalized secant determinant for three disjoint pairs on
the parabola. At 0,1,2,3,4,5 its value is 32. -/
noncomputable def detPoly (e : Fin 6 ↪ Fin m) : MvPolynomial (Fin m) ℂ :=
  let a := X (e 0)
  let b := X (e 1)
  let c := X (e 2)
  let d := X (e 3)
  let u := X (e 4)
  let v := X (e 5)
  u*v*(c+d-a-b)-(u+v)*(c*d-a*b)+(a+b)*c*d-(c+d)*a*b

theorem detPoly_ne_zero (e : Fin 6 ↪ Fin m) : detPoly e ≠ 0 := by
  classical
  let f : Fin m → ℂ := fun j =>
    if h : j ∈ Set.range e then ((Classical.choose h : Fin 6).val : ℂ) else 0
  have hf (i : Fin 6) : f (e i)=(i.val : ℂ) := by
    have hi : e i ∈ Set.range e := ⟨i,rfl⟩
    have h : Classical.choose hi=i := e.injective (Classical.choose_spec hi)
    change (if H : e i ∈ Set.range e then ((Classical.choose H : Fin 6).val : ℂ) else 0)=(i.val : ℂ)
    rw [dif_pos hi,h]
  intro hz
  have H := congrArg (eval f) hz
  simp only [detPoly,map_mul,map_add,map_sub,eval_X,hf,map_zero] at H
  norm_num at H

theorem det_identity (s : Fin m → ℂ) (e : Fin 6 ↪ Fin m) :
    dot (line s (parabola s) (e 4) (e 5))
      (cross (line s (parabola s) (e 0) (e 1))
        (line s (parabola s) (e 2) (e 3))) =
      (s (e 1)-s (e 0))*(s (e 3)-s (e 2))*(s (e 5)-s (e 4))*
        eval s (detPoly e) := by
  simp [dot,cross,line,parabola,detPoly,Fin.sum_univ_three]
  ring

abbrev DistinctPair (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

noncomputable def diffPoly (p : DistinctPair m) : MvPolynomial (Fin m) ℂ :=
  X p.val.2-X p.val.1

theorem diffPoly_ne_zero (p : DistinctPair m) : diffPoly p ≠ 0 := by
  classical
  intro H
  let f : Fin m → ℂ := fun j => if j=p.val.2 then 1 else 0
  have hz := congrArg (eval f) H
  simp [diffPoly,f,p.property] at hz

/-- There is one actual collection of heads satisfying ALL the
finitely many secant conditions. The product is itself nonzero. -/
theorem exists_generic_parabola (m : ℕ) :
    ∃ s : Fin m → ℂ,Function.Injective s ∧
      (∀ e : Fin 6 ↪ Fin m,
        dot (line s (parabola s) (e 4) (e 5))
          (cross (line s (parabola s) (e 0) (e 1))
            (line s (parabola s) (e 2) (e 3))) ≠ 0) := by
  classical
  let : Fintype (DistinctPair m) := Fintype.ofFinite _
  let : Fintype (Fin 6 ↪ Fin m) := Fintype.ofFinite _
  let P : MvPolynomial (Fin m) ℂ :=
    (∏ p : DistinctPair m,diffPoly p)*(∏ e : Fin 6 ↪ Fin m,detPoly e)
  have hp : P ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun p _ => diffPoly_ne_zero p))
    (Finset.prod_ne_zero_iff.mpr (fun e _ => detPoly_ne_zero e))
  have H : ∃ s : Fin m → ℂ,eval s P ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro s
    rw [h s,map_zero]
  obtain ⟨s,hs⟩ := H
  have hprod : (∏ p : DistinctPair m,eval s (diffPoly p))*
      (∏ e : Fin 6 ↪ Fin m,eval s (detPoly e)) ≠ 0 := by
    simpa only [P,map_mul,map_prod] using hs
  have hdiff : ∀ p : DistinctPair m,eval s (diffPoly p) ≠ 0 :=
    fun p => Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hprod) p (Finset.mem_univ p)
  have hdet : ∀ e : Fin 6 ↪ Fin m,eval s (detPoly e) ≠ 0 :=
    fun e => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod) e (Finset.mem_univ e)
  have hinj : Function.Injective s := by
    intro i j h
    by_contra hij
    have hn := hdiff ⟨(i,j),hij⟩
    apply hn
    simp [diffPoly,h]
  refine ⟨s,hinj,?_⟩
  intro e
  rw [det_identity]
  have hne (i j : Fin 6) (h : i ≠ j) : s (e j)-s (e i) ≠ 0 :=
    sub_ne_zero.mpr (fun H => h (e.injective (hinj H)).symm)
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (hne 0 1 (by decide)) (hne 2 3 (by decide)))
    (hne 4 5 (by decide))) (hdet e)

abbrev Edge (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

def Endpoint (e : Edge m) (k : Fin m) : Prop :=
  k=e.val.1 ∨ k=e.val.2

def edgeLine (s t : Fin m → ℂ) (e : Edge m) : Vec :=
  line s t e.val.1 e.val.2

theorem dot_line_eq (s t : Fin m → ℂ) (x : Vec) (i j : Fin m) :
    dot (line s t i j) x=secantEval s t x i j := by
  unfold dot secantEval
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

theorem secant_swap (s t : Fin m → ℂ) (x : Vec) (i j : Fin m) :
    secantEval s t x j i= -secantEval s t x i j := by
  simp [secantEval,line,Fin.sum_univ_three]
  ring

theorem line_two_ne_zero (s t : Fin m → ℂ) (hs : Function.Injective s)
    (e : Edge m) : edgeLine s t e 2 ≠ 0 := by
  change s e.val.2-s e.val.1 ≠ 0
  exact sub_ne_zero.mpr (fun H => (ne_of_lt e.property) (hs H).symm)

theorem endpoint_dot (s t : Fin m → ℂ) (e : Edge m) (k : Fin m)
    (hk : Endpoint e k) : dot (edgeLine s t e) (head s t k)=0 := by
  change dot (line s t e.val.1 e.val.2) (head s t k)=0
  rw [dot_line_eq]
  rcases hk with h|h
  · rw [h]
    exact line_at_left s t _ _
  · rw [h]
    exact line_at_right s t _ _

theorem fresh_endpoint (e f : Edge m) (hef : e ≠ f) :
    ∃ k,Endpoint f k ∧ ¬ Endpoint e k := by
  by_contra! H
  have h₁ := H f.val.1 (Or.inl rfl)
  have h₂ := H f.val.2 (Or.inr rfl)
  have he := e.property
  have hf := f.property
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · omega
  · exact hef (Subtype.ext (Prod.ext h₁.symm h₂.symm))
  · omega
  · omega

/-- Distinct unoriented secants are genuinely independent when
no three marked directions are collinear. -/
theorem independent_edges (s t : Fin m → ℂ) (hs : Function.Injective s)
    (hg : ∀ i j k : Fin m,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (e f : Edge m) (hef : e ≠ f) :
    cross (edgeLine s t e) (edgeLine s t f) ≠ 0 := by
  let L := edgeLine s t e
  let M := edgeLine s t f
  intro hz
  obtain ⟨k,hkf,hke⟩ := fresh_endpoint e f hef
  have h₀ := congrFun hz (0 : Fin 3)
  have h₁ := congrFun hz (1 : Fin 3)
  change L 1*M 2-L 2*M 1=0 at h₀
  change L 2*M 0-L 0*M 2=0 at h₁
  have hprop (l : Fin 3) : M 2*L l=L 2*M l := by
    fin_cases l
    · change M 2*L 0=L 2*M 0
      linear_combination -h₁
    · change M 2*L 1=L 2*M 1
      linear_combination h₀
    · change M 2*L 2=L 2*M 2
      ring
  let y := head s t k
  have hMy : dot M y=0 := endpoint_dot s t f k hkf
  have hsum : M 2*dot L y=L 2*dot M y := by
    unfold dot
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = (M 2*L l)*y l := by ring
      _ = (L 2*M l)*y l := by rw [hprop]
      _ = _ := by ring
  rw [hMy,mul_zero] at hsum
  have hLy := (mul_eq_zero.mp hsum).resolve_left (line_two_ne_zero s t hs f)
  change dot (line s t e.val.1 e.val.2) (head s t k)=0 at hLy
  rw [dot_line_eq] at hLy
  exact hg e.val.1 e.val.2 k (ne_of_lt e.property)
    (fun h => hke (Or.inl h.symm)) (fun h => hke (Or.inr h.symm)) hLy

def Unmarked (s t : Fin m → ℂ) (x : Vec) : Prop :=
  ∀ k : Fin m,∀ c : ℂ,x ≠ fun l => c*head s t k l

/-- Two distinct lost edges through an unmarked nonzero direction
cannot share an endpoint. -/
theorem lost_disjoint (s t : Fin m → ℂ) (hs : Function.Injective s)
    (hg : ∀ i j k : Fin m,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (x : Vec) (hx : x ≠ 0) (hu : Unmarked s t x)
    (e f : Edge m) (hef : e ≠ f)
    (he : dot (edgeLine s t e) x=0) (hf : dot (edgeLine s t f) x=0)
    (k : Fin m) (hek : Endpoint e k) (hfk : Endpoint f k) : False := by
  have hy : head s t k ≠ 0 := by
    intro H
    have H' := congrFun H (0 : Fin 3)
    change (1 : ℂ)=0 at H'
    exact one_ne_zero H'
  obtain ⟨c,_,H⟩ := same_direction (edgeLine s t e) (edgeLine s t f)
    x (head s t k) (independent_edges s t hs hg e f hef) hx hy he hf
    (endpoint_dot s t e k hek) (endpoint_dot s t f k hfk)
  exact hu k c H

/-- Three distinct lost edges with disjoint endpoints would
contradict the nonzero determinant condition. -/
theorem no_three_disjoint (s t : Fin m → ℂ) (e : Fin 6 ↪ Fin m)
    (x : Vec) (hx : x ≠ 0)
    (hdet : dot (line s t (e 4) (e 5))
      (cross (line s t (e 0) (e 1)) (line s t (e 2) (e 3))) ≠ 0)
    (h₁ : dot (line s t (e 0) (e 1)) x=0)
    (h₂ : dot (line s t (e 2) (e 3)) x=0)
    (h₃ : dot (line s t (e 4) (e 5)) x=0) : False := by
  let L := line s t (e 0) (e 1)
  let M := line s t (e 2) (e 3)
  let N := line s t (e 4) (e 5)
  have hcross : cross L M ≠ 0 := by
    intro h
    apply hdet
    change dot N (cross L M)=0
    rw [h]
    simp [dot]
  obtain ⟨k,hxk,hck,_⟩ := two_covers L M x hcross hx h₁ h₂
  have hsum : cross L M k*dot N x=dot N (cross L M)*x k := by
    unfold dot
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = N l*(cross L M k*x l) := by ring
      _ = N l*(cross L M l*x k) := by rw [cross_proportional L M x h₁ h₂ k l]
      _ = _ := by ring
  change dot N x=0 at h₃
  rw [h₃,mul_zero] at hsum
  exact (mul_ne_zero hdet hxk) hsum.symm

noncomputable def lostEdges (s t : Fin m → ℂ) (x : Vec) :
    Finset (Edge m) := by
  classical
  let : Fintype (Edge m) := Fintype.ofFinite _
  exact Finset.univ.filter (fun e => dot (edgeLine s t e) x=0)

noncomputable def lostCells (s t : Fin m → ℂ) (x : Vec) :
    Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ secantEval s t x p.1 p.2=0)

theorem mem_lostEdges (s t : Fin m → ℂ) (x : Vec) (e : Edge m) :
    e ∈ lostEdges s t x ↔ dot (edgeLine s t e) x=0 := by
  classical
  simp [lostEdges]

theorem mem_lostCells (s t : Fin m → ℂ) (x : Vec) (i j : Fin m) :
    (i,j) ∈ lostCells s t x ↔ i ≠ j ∧ secantEval s t x i j=0 := by
  classical
  simp [lostCells]

/-- Each unoriented lost secant contributes at most two ordered
tensor cells; the proof uses the actual orientation reversal. -/
theorem lost_cells_bound (s t : Fin m → ℂ) (x : Vec) :
    (lostCells s t x).card ≤ 2*(lostEdges s t x).card := by
  classical
  let E := lostEdges s t x
  let A := E.image (fun e : Edge m => e.val)
  let B := E.image (fun e : Edge m => (e.val.2,e.val.1))
  have hsub : lostCells s t x ⊆ A ∪ B := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hne,hz⟩ := (mem_lostCells s t x i j).mp hp
    rcases lt_or_gt_of_ne hne with hij|hji
    · apply Finset.mem_union.mpr
      left
      refine Finset.mem_image.mpr ⟨⟨(i,j),hij⟩,?_,rfl⟩
      apply (mem_lostEdges s t x _).mpr
      change dot (line s t i j) x=0
      rwa [dot_line_eq]
    · apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨⟨(j,i),hji⟩,?_,rfl⟩
      apply (mem_lostEdges s t x _).mpr
      change dot (line s t j i) x=0
      rw [dot_line_eq,secant_swap,hz,neg_zero]
  have hA : A.card ≤ E.card := Finset.card_image_le
  have hB : B.card ≤ E.card := Finset.card_image_le
  have H := Finset.card_le_card hsub
  have H' := Finset.card_union_le A B
  change (lostCells s t x).card ≤ 2*E.card
  omega


end ResearchVerification.Friedland.TripleSecantGeometry

end

-- ResearchVerification.Friedland.TripleUnmarkedCharts
section


/-! Finite projective charts for every unmarked nonzero direction
of the actual three-plane conormal. Combine the secant geometry
with the zero/one/two-equation charts to obtain the precise
direction-plus-lost-cell budget at most four. -/

namespace ResearchVerification.Friedland.TripleUnmarkedCharts

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry MvPolynomial
open scoped BigOperators

variable {m : ℕ}

def DisjointEndpoints (e f : Edge m) : Prop :=
  ∀ k,Endpoint e k → Endpoint f k → False

def sixVec (e f g : Edge m) : Fin 6 → Fin m :=
  ![e.val.1,e.val.2,f.val.1,f.val.2,g.val.1,g.val.2]

/-- The actual six distinct endpoints form an embedding. -/
def sixEmbedding (e f g : Edge m)
    (hef : DisjointEndpoints e f)
    (heg : DisjointEndpoints e g)
    (hfg : DisjointEndpoints f g) : Fin 6 ↪ Fin m where
  toFun := sixVec e f g
  inj' := by
    have h01 := ne_of_lt e.property
    have h23 := ne_of_lt f.property
    have h45 := ne_of_lt g.property
    have h02 : e.val.1 ≠ f.val.1 := fun h => hef _ (Or.inl rfl) (Or.inl h)
    have h03 : e.val.1 ≠ f.val.2 := fun h => hef _ (Or.inl rfl) (Or.inr h)
    have h12 : e.val.2 ≠ f.val.1 := fun h => hef _ (Or.inr rfl) (Or.inl h)
    have h13 : e.val.2 ≠ f.val.2 := fun h => hef _ (Or.inr rfl) (Or.inr h)
    have h04 : e.val.1 ≠ g.val.1 := fun h => heg _ (Or.inl rfl) (Or.inl h)
    have h05 : e.val.1 ≠ g.val.2 := fun h => heg _ (Or.inl rfl) (Or.inr h)
    have h14 : e.val.2 ≠ g.val.1 := fun h => heg _ (Or.inr rfl) (Or.inl h)
    have h15 : e.val.2 ≠ g.val.2 := fun h => heg _ (Or.inr rfl) (Or.inr h)
    have h24 : f.val.1 ≠ g.val.1 := fun h => hfg _ (Or.inl rfl) (Or.inl h)
    have h25 : f.val.1 ≠ g.val.2 := fun h => hfg _ (Or.inl rfl) (Or.inr h)
    have h34 : f.val.2 ≠ g.val.1 := fun h => hfg _ (Or.inr rfl) (Or.inl h)
    have h35 : f.val.2 ≠ g.val.2 := fun h => hfg _ (Or.inr rfl) (Or.inr h)
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [sixVec,eq_comm]

def Good (s t : Fin m → ℂ) : Prop :=
  Function.Injective s ∧
    (∀ i j k : Fin m,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0) ∧
    (∀ e : Fin 6 ↪ Fin m,
      dot (line s t (e 4) (e 5))
        (cross (line s t (e 0) (e 1)) (line s t (e 2) (e 3))) ≠ 0)

theorem exists_good (m : ℕ) : ∃ s t : Fin m → ℂ,Good s t := by
  obtain ⟨s,hs,hdet⟩ := exists_generic_parabola m
  exact ⟨s,parabola s,hs,parabola_general s hs,hdet⟩

/-- At most two unordered lost secants for every unmarked
nonzero direction, including all exceptional directions. -/
theorem lost_edges_card (s t : Fin m → ℂ) (hg : Good s t)
    (x : Vec) (hx : x ≠ 0) (hu : Unmarked s t x) :
    (lostEdges s t x).card ≤ 2 := by
  classical
  let E := lostEdges s t x
  change E.card ≤ 2
  by_contra! H
  have hpos : 0<E.card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
  have hpos' : 0<(E.erase e).card := by
    rw [Finset.card_erase_of_mem he]
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos'
  have hpos'' : 0<((E.erase e).erase f).card := by
    rw [Finset.card_erase_of_mem hf,Finset.card_erase_of_mem he]
    omega
  obtain ⟨g,hg'⟩ := Finset.card_pos.mp hpos''
  obtain ⟨hfe,hfE⟩ := Finset.mem_erase.mp hf
  obtain ⟨hgf,hgE'⟩ := Finset.mem_erase.mp hg'
  obtain ⟨hge,hgE⟩ := Finset.mem_erase.mp hgE'
  have h₁ := (mem_lostEdges s t x e).mp he
  have h₂ := (mem_lostEdges s t x f).mp hfE
  have h₃ := (mem_lostEdges s t x g).mp hgE
  let z := sixEmbedding e f g
    (lost_disjoint s t hg.1 hg.2.1 x hx hu e f (Ne.symm hfe) h₁ h₂)
    (lost_disjoint s t hg.1 hg.2.1 x hx hu e g (Ne.symm hge) h₁ h₃)
    (lost_disjoint s t hg.1 hg.2.1 x hx hu f g (Ne.symm hgf) h₂ h₃)
  exact no_three_disjoint s t z x hx (hg.2.2 z) h₁ h₂ h₃

abbrev Pattern (m : ℕ) :=
  Fin 3 ⊕ ((Edge m × Fin 3 × Fin 3) ⊕ (Edge m × Edge m × Fin 3))

def Param : Pattern m → Type
  | .inl i => FreeZero i
  | .inr (.inl (_,i,j)) => FreeOne i j
  | .inr (.inr _) => Fin 0

noncomputable instance (p : Pattern m) : Fintype (Param p) := by
  classical
  rcases p with i|⟨e,i,j⟩|⟨e,f,k⟩
  · exact inferInstanceAs (Fintype (FreeZero i))
  · exact inferInstanceAs (Fintype (FreeOne i j))
  · exact inferInstanceAs (Fintype (Fin 0))

noncomputable def chart (s t : Fin m → ℂ) (p : Pattern m) (l : Fin 3) :
    MvPolynomial (Param p) ℂ :=
  match p with
  | .inl i => zeroChart i l
  | .inr (.inl (e,i,j)) => oneChart (edgeLine s t e) i j l
  | .inr (.inr (e,f,k)) => twoChart (edgeLine s t e) (edgeLine s t f) k l

theorem zero_param_card (i : Fin 3) :
    Fintype.card (Param (m:=m) (.inl i))=2 := zero_card i

theorem one_param_card (e : Edge m) (i j : Fin 3) (h : i ≠ j) :
    Fintype.card (Param (.inr (.inl (e,i,j))))=1 := one_card i j h

theorem two_param_card (e f : Edge m) (k : Fin 3) :
    Fintype.card (Param (.inr (.inr (e,f,k))))=0 := Fintype.card_fin 0

/-- Cover ALL unmarked projective directions with a finite
family of actual polynomial charts. The extra free tensor cells
and the direction parameters total at most four. -/
theorem covers (s t : Fin m → ℂ) (hg : Good s t)
    (x : Vec) (hx : x ≠ 0) (hu : Unmarked s t x) :
    ∃ (p : Pattern m) (u : Param p → ℂ) (c : ℂ),
      c ≠ 0 ∧ (∀ l,eval u (chart s t p l)=x l/c) ∧
      Fintype.card (Param p)+(lostCells s t x).card ≤ 4 := by
  classical
  let E := lostEdges s t x
  have hE : E.card ≤ 2 := lost_edges_card s t hg x hx hu
  have hL : (lostCells s t x).card ≤ 2*E.card := lost_cells_bound s t x
  by_cases h0 : E.card=0
  · obtain ⟨i,u,hi,he⟩ := zero_covers x hx
    refine ⟨.inl i,u,x i,hi,he,?_⟩
    rw [zero_param_card]
    omega
  · have hp : 0<E.card := by omega
    obtain ⟨e,he⟩ := Finset.card_pos.mp hp
    have hxe := (mem_lostEdges s t x e).mp he
    by_cases h1 : E.card=1
    · have hn : edgeLine s t e ≠ 0 := by
        intro H
        exact line_two_ne_zero s t hg.1 e (congrFun H 2)
      obtain ⟨i,j,u,hi,hij,_,H⟩ := one_covers (edgeLine s t e) x hn hx hxe
      refine ⟨.inr (.inl (e,i,j)),u,x i,hi,H,?_⟩
      rw [one_param_card e i j hij]
      omega
    · have hp' : 0<(E.erase e).card := by
        rw [Finset.card_erase_of_mem he]
        omega
      obtain ⟨f,hf⟩ := Finset.card_pos.mp hp'
      obtain ⟨hfe,hfE⟩ := Finset.mem_erase.mp hf
      have hxf := (mem_lostEdges s t x f).mp hfE
      obtain ⟨k,hk,_,H⟩ := two_covers (edgeLine s t e) (edgeLine s t f) x
        (independent_edges s t hg.1 hg.2.1 e f (Ne.symm hfe)) hx hxe hxf
      refine ⟨.inr (.inr (e,f,k)),fun i => Fin.elim0 i,x k,hk,H,?_⟩
      rw [two_param_card]
      omega

/-- Scaling to a chart does not introduce or remove lost secants. -/
theorem secant_div (s t : Fin m → ℂ) (x : Vec) (c : ℂ) (i j : Fin m) :
    secantEval s t (fun l => x l/c) i j=secantEval s t x i j/c := by
  unfold secantEval
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem lost_exact (s t : Fin m → ℂ) (x : Vec) (c : ℂ) (hc : c ≠ 0)
    (i j : Fin m) (hij : i ≠ j) :
    (i,j) ∈ lostCells s t x ↔ secantEval s t (fun l => x l/c) i j=0 := by
  rw [mem_lostCells,secant_div,and_iff_right hij]
  constructor
  · intro h
    rw [h,zero_div]
  · intro h
    by_contra hn
    exact div_ne_zero hn hc h


end ResearchVerification.Friedland.TripleUnmarkedCharts

end

-- ResearchVerification.Friedland.TripleUnmarkedRankCover
section


/-! Connect the actual finite direction charts to the actual
projectivized tensor charts. No independent contraction parameters
are counted beyond the genuine low-rank matrix factorization.
For a nonzero contraction of rank at most H in an unmarked direction,
the projective parameter count is strictly below H(2m-H)+4. -/

namespace ResearchVerification.Friedland.TripleUnmarkedRankCover

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry
open TripleUnmarkedCharts MvPolynomial
open scoped BigOperators

variable {m : ℕ}

theorem contraction_div (F : Tensor (Fin m)) (x : Vec) (c : ℂ) :
    contraction F (fun l => x l/c)=c⁻¹ • contraction F x := by
  ext i j
  change (∑ l,(x l/c)*F (l,i,j))=c⁻¹*(∑ l,x l*F (l,i,j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem contraction_div_rank_le (F : Tensor (Fin m)) (x : Vec) (c : ℂ) :
    (contraction F (fun l => x l/c)).rank ≤ (contraction F x).rank := by
  have he : contraction F (fun l => x l/c)=
      (c⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ))*contraction F x := by
    rw [Matrix.smul_mul,Matrix.one_mul,contraction_div]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem contraction_div_nonzero (F : Tensor (Fin m)) (x : Vec) (c : ℂ)
    (hc : c ≠ 0) (hx : contraction F x ≠ 0) :
    contraction F (fun l => x l/c) ≠ 0 := by
  intro hz
  apply hx
  rw [contraction_div] at hz
  ext i j
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M i j) hz
  change c⁻¹*contraction F x i j=0 at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hc)

abbrev Params (p : Pattern m) {h : ℕ} (e : Fin h ↪ Fin m)
    (q : Fin h × Fin m) (L : Finset (Fin m × Fin m)) :=
  TripleSecantPolynomialChart.Param (Param p) e q L

noncomputable def tensorChart (s t : Fin m → ℂ)
    (p : Pattern m) {h : ℕ} (e : Fin h ↪ Fin m)
    (q : Fin h × Fin m) (L : Finset (Fin m × Fin m))
    (l : Fin 3) (i j : Fin m) : MvPolynomial (Params p e q L) ℂ :=
  TripleSecantPolynomialChart.tensorChart s t e q L (chart s t p) l i j

set_option maxHeartbeats 500000 in
/-- Every actual tensor with a nonzero low-rank contraction at
an unmarked direction lies projectively in one of these finite
patterns. All parameters are counted, including the lost cells.
This is the unmarked stratum of the paper's three-plane dimension
bound, not a proof of the radial incidence exclusion itself. -/
theorem covers_nonzero (s t : Fin m → ℂ) (hg : Good s t)
    (F : Tensor (Fin m)) (hF : Conditions s t F) (x : Vec)
    (hx : x ≠ 0) (hu : Unmarked s t x) (hQ : contraction F x ≠ 0)
    (H : ℕ) (hm : H ≤ m) (hr : (contraction F x).rank ≤ H) :
    ∃ (p : Pattern m) (L : Finset (Fin m × Fin m)) (h : ℕ)
      (e : Fin h ↪ Fin m) (q : Fin h × Fin m) (c : ℂ),
      h ≤ H ∧ c ≠ 0 ∧
      Nat.card (Params p e q L)<H*(2*m-H)+4 ∧
      ∃ v : Params p e q L → ℂ,
        ∀ l i j,eval v (tensorChart s t p e q L l i j)=c*F (l,i,j) := by
  classical
  obtain ⟨p,u,c,hc,hu',hbudget⟩ := TripleUnmarkedCharts.covers s t hg x hx hu
  let L := lostCells s t x
  let y : Vec := fun l => x l/c
  have hyQ := contraction_div_nonzero F x c hc hQ
  have hyR : (contraction F y).rank ≤ H :=
    (contraction_div_rank_le F x c).trans hr
  have hL : ∀ i j : Fin m,i ≠ j →
      ((i,j) ∈ L ↔ secantEval s t y i j=0) :=
    fun i j hij => lost_exact s t x c hc i j hij
  obtain ⟨e,q,d,hd,v,hv⟩ :=
    TripleSecantPolynomialChart.covers_nonzero s t hg.1 F hF y hyQ
      L hL (chart s t p) u hu'
  refine ⟨p,L,(contraction F y).rank,e,q,d,hyR,hd,?_,v,hv⟩
  have hb := TripleSecantPolynomialChart.unmarked_budget
    (P:=Param p) e q L H hyR (by simpa only [Fintype.card_fin] using hm) hbudget
  simpa only [← Nat.card_eq_fintype_card,Params,Nat.card_fin,two_mul] using hb


end ResearchVerification.Friedland.TripleUnmarkedRankCover

end

-- ResearchVerification.Friedland.TripleFirstConcise
section



/-! First-conciseness for the square H2 triple rank strata.
For the range used by the paper it is enough to use 2(m-1)
external radial pairs, rather than the sharper m-1 star/matching
detector of lost-support-first-conciseness/PROOF.md.
The original applications have r0 >= 3m+2 and m own marks.
All first-axis directions, including the marked ones, are covered. -/

namespace ResearchVerification.Friedland.TripleFirstConcise

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry TripleUnmarkedCharts
open scoped BigOperators

variable {m : ℕ}

theorem secant_smul (s t : Fin m → ℂ) (c : ℂ) (x : Vec) (i j : Fin m) :
    secantEval s t (fun l => c*x l) i j=c*secantEval s t x i j := by
  unfold secantEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem marked_cells_card (s t : Fin m → ℂ) (hg : Good s t) (k : Fin m) :
    (lostCells s t (head s t k)).card=2*(m-1) := by
  classical
  let S := lostCells s t (head s t k)
  let e : {p : Fin m × Fin m // p ∈ S} ≃ Lost s t (head s t k) := {
    toFun := fun p => ⟨p.val,(mem_lostCells s t (head s t k) p.val.1 p.val.2).mp p.property⟩
    invFun := fun p => ⟨p.val,(mem_lostCells s t (head s t k) p.val.1 p.val.2).mpr p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have H := Nat.card_congr e
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at H
  change (lostCells s t (head s t k)).card = Nat.card (Lost s t (head s t k)) at H
  rw [H,marked_lost_card s t hg.2.1 k,Fintype.card_fin]

/-- Uniform cardinal bound, not merely a generic-direction assertion. -/
theorem lost_bound (s t : Fin m → ℂ) (hg : Good s t) (hm : 3 ≤ m)
    (x : Vec) (hx : x ≠ 0) :
    (lostCells s t x).card ≤ 2*(m-1) := by
  classical
  by_cases hu : Unmarked s t x
  · have H := lost_cells_bound s t x
    have h := lost_edges_card s t hg x hx hu
    omega
  · have hm' : ∃ (k : Fin m) (c : ℂ),x=fun l => c*head s t k l := by
      by_contra! h
      exact hu h
    obtain ⟨k,c,H⟩ := hm'
    have hc : c ≠ 0 := by
      intro he
      apply hx
      rw [H]
      funext l
      simp [he]
    have he : lostCells s t x=lostCells s t (head s t k) := by
      ext p
      obtain ⟨i,j⟩ := p
      rw [mem_lostCells,mem_lostCells,H,secant_smul]
      exact and_congr_right (fun _ => ⟨fun h => (mul_eq_zero.mp h).resolve_left hc,
        fun h => by rw [h,mul_zero]⟩)
    rw [he,marked_cells_card s t hg k]

/-- A zero contraction forces every slice of the original tensor
to be supported on the actual lost secants. -/
theorem slice_zero_outside (s t : Fin m → ℂ) (hs : Function.Injective s)
    (F : Tensor (Fin m)) (hF : Conditions s t F)
    (x : Vec) (hQ : contraction F x=0)
    (l : Fin 3) (i j : Fin m) (hnot : (i,j) ∉ lostCells s t x) :
    F (l,i,j)=0 := by
  by_cases hij : i=j
  · subst j
    exact hF.1 i l
  · have hn : secantEval s t x i j ≠ 0 := by
      intro hz
      exact hnot ((mem_lostCells s t x i j).mpr ⟨hij,hz⟩)
    have hr := recover_last s t F hF x i j hn
    rw [hQ] at hr
    have hlast : F (2,i,j)=0 := by simpa using hr
    have H := scaled_cell s t F hF i j l
    rw [hlast,zero_mul] at H
    have hd : s j-s i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hs h).symm)
    exact (mul_eq_zero.mp H).resolve_left hd

/-- The actual same radial tuple excludes zero contractions for every
nonzero first direction and every tensor satisfying all own marks.
The tensor and direction are quantified AFTER the tuple. -/
theorem exists_first_concise (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (E : ℕ) (hE : 2*(m-1) ≤ E) :
    ∃ Y Z : Fin E → Fin m → ℂ,
      ∀ (F : Tensor (Fin m)), Conditions s t F →
        (∀ r l,(∑ i,∑ j,F (l,i,j)*Y r i*Z r j)=0) →
        ∀ x : Vec,x ≠ 0 → contraction F x=0 → F=0 := by
  classical
  obtain ⟨Y,Z,hdet⟩ := SparseRadialExclusion.simultaneous_sparse
    (J:=Fin m) (C:=Fin m) (R:=Fin E)
  refine ⟨Y,Z,?_⟩
  intro F hF hrad x hx hQ
  have hcard : (lostCells s t x).card ≤ Fintype.card (Fin E) := by
    rw [Fintype.card_fin]
    exact (lost_bound s t hg hm x hx).trans hE
  have hz (l : Fin 3) : (fun p : Fin m × Fin m => F (l,p.1,p.2))=0 := by
    apply hdet (lostCells s t x) _ hcard
    · intro p hp
      exact slice_zero_outside s t hg.1 F hF x hQ l p.1 p.2 hp
    · intro r
      rw [Fintype.sum_prod_type]
      exact hrad r l
  funext q
  obtain ⟨l,i,j⟩ := q
  exact congrFun (hz l) (i,j)


end ResearchVerification.Friedland.TripleFirstConcise

end

-- ResearchVerification.Friedland.TripleMinrankOpen
section



/-! Simultaneous first-conciseness and ambient minrank on the
same external long-factor tuple. For E >= 2*m-1, all nonzero
contractions of a nonzero normalized triple conormal have rank >=2.
This supplies the intrinsic two-equation radial incidence stratum
without a separate common-divisor argument. A stronger external
budget E >= 4*m-4 similarly gives minrank >=3.
No use of independently selected, potentially incompatible tuples. -/

namespace ResearchVerification.Friedland.TripleMinrankOpen

open TripleOwnConormal TripleDirectionCharts TripleUnmarkedCharts
open TripleSecantGeometry MvPolynomial
open scoped BigOperators

variable {m E : ℕ}

abbrev Points (m E : ℕ) := Fin E × (Fin m ⊕ Fin m)

def Radial (v : Points m E → ℂ) (F : Tensor (Fin m)) : Prop :=
  ∀ r l,(∑ i,∑ j,F (l,i,j)*v (r,.inl i)*v (r,.inr j))=0

/-- Contracting the actual three radial equations gives the scalar
radial equation for every first-axis direction. -/
theorem contraction_radial (v : Points m E → ℂ) (F : Tensor (Fin m))
    (hrad : Radial v F) (x : Vec) (r : Fin E) :
    (∑ i,∑ j,contraction F x i j*v (r,.inl i)*v (r,.inr j))=0 := by
  have H : (∑ i : Fin m,∑ j : Fin m,contraction F x i j*v (r,.inl i)*v (r,.inr j))=
      ∑ l : Fin 3,x l*(∑ i : Fin m,∑ j : Fin m,F (l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
    simp only [contraction,Finset.sum_mul,Finset.mul_sum]
    calc
      _ = ∑ i : Fin m,∑ l : Fin 3,∑ j : Fin m,
          x l*F (l,i,j)*v (r,.inl i)*v (r,.inr j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [H]
  simp [hrad r]

/-- A nonzero polynomial suffices for both intrinsic conclusions.
The ambient budget counts only external pairs, not the fixed own
marks; this theorem does not claim the smaller total-pair gate. -/
theorem minrank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (H : ℕ) (hH : 0<H) (hHm : H ≤ m)
    (hsparse : 2*(m-1) ≤ E) (hamb : H*(2*m-H) ≤ E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hamb'⟩ := AmbientMinrank.radial_minrank_open
    (J:=Fin m) (C:=Fin m) (R:=Fin E) H hH
    (by simpa only [Fintype.card_fin] using hHm)
    (by simpa only [Fintype.card_fin] using hHm)
    (by simpa only [Fintype.card_fin,two_mul] using hamb)
  obtain ⟨B,hB,hsparse'⟩ := SparseRadialExclusion.simultaneous_sparse_open
    (J:=Fin m) (C:=Fin m) (R:=Fin E)
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  by_contra! hr
  have hzero : contraction F x=0 :=
    hamb' v ha (contraction F x) hr (contraction_radial v F hrad x)
  have hcard : (lostCells s t x).card ≤ Fintype.card (Fin E) := by
    rw [Fintype.card_fin]
    exact (TripleFirstConcise.lost_bound s t hg hm x hx).trans hsparse
  have hz (l : Fin 3) : (fun p : Fin m × Fin m => F (l,p.1,p.2))=0 := by
    apply hsparse' v hb (lostCells s t x) _ hcard
    · intro p hp
      exact TripleFirstConcise.slice_zero_outside s t hg.1 F hF x hzero l p.1 p.2 hp
    · intro r
      rw [Fintype.sum_prod_type]
      exact hrad r l
  apply hn
  funext q
  obtain ⟨l,i,j⟩ := q
  exact congrFun (hz l) (i,j)

/-- In the paper's E=r0-m >= 2*m+2 range, the two-equation
intrinsic minimum-rank hypothesis follows by this simpler gate. -/
theorem two_minrank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hE : 2*m-1 ≤ E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → 2 ≤ (contraction F x).rank := by
  obtain ⟨Q,hQ,hgood⟩ := minrank_open (E:=E) s t hg hm 1 (by omega) (by omega)
    (by omega) (by simpa using hE)
  refine ⟨Q,hQ,?_⟩
  intro v hv F hF hr hn x hx
  have H := hgood v hv F hF hr hn x hx
  omega


end ResearchVerification.Friedland.TripleMinrankOpen

end

-- ResearchVerification.Friedland.TripleLowRankCover
section




/-! One finite family covering both marked and unmarked nonzero
low-rank contractions of the actual normalized triple conormal.
The indexed tensors in the charts are projective representatives
of the ORIGINAL tensors, not freely chosen contraction entries. -/

namespace ResearchVerification.Friedland.TripleLowRankCover

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry
open MvPolynomial
open scoped BigOperators

variable {m : ℕ}

def budget (m H : ℕ) : ℕ :=
  max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1))

abbrev Marked (m H : ℕ) :=
  Σ k : Fin m, Σ h : Fin (H+1),
    (Fin h.val ↪ Other k) × (Fin h.val × Other k)

abbrev UnmarkedPattern (m H : ℕ) :=
  TripleUnmarkedCharts.Pattern m × Finset (Fin m × Fin m) ×
    (Σ h : Fin (H+1), (Fin h.val ↪ Fin m) × (Fin h.val × Fin m))

abbrev Pattern (m H : ℕ) := Marked m H ⊕ UnmarkedPattern m H

def Params {H : ℕ} : Pattern m H → Type
  | .inl ⟨_,_,e,q⟩ => TripleMarkedRankCharts.Param e q
  | .inr (p,L,⟨_,e,q⟩) => TripleUnmarkedRankCover.Params p e q L

noncomputable instance {H : ℕ} (p : Pattern m H) : Fintype (Params p) := by
  classical
  rcases p with ⟨k,h,e,q⟩|⟨p,L,h,e,q⟩
  · exact inferInstanceAs (Fintype (TripleMarkedRankCharts.Param e q))
  · exact inferInstanceAs (Fintype (TripleUnmarkedRankCover.Params p e q L))

noncomputable def chart {H : ℕ} (s t : Fin m → ℂ) (p : Pattern m H)
    (l : Fin 3) (i j : Fin m) : MvPolynomial (Params p) ℂ :=
  match p with
  | .inl ⟨_,_,e,q⟩ => TripleMarkedRankCharts.tensorChart s t e q l i j
  | .inr (p,L,⟨_,e,q⟩) => TripleUnmarkedRankCover.tensorChart s t p e q L l i j

theorem contraction_scale (F : Tensor (Fin m)) (x : Vec) (c : ℂ) :
    contraction F (fun l => c*x l)=c • contraction F x := by
  ext i j
  change (∑ l,(c*x l)*F (l,i,j))=c*(∑ l,x l*F (l,i,j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Nonzero full marked contraction implies nonzero complementary
submatrix since the actual marked row and column vanish. -/
theorem marked_nonzero (s t : Fin m → ℂ) (F : Tensor (Fin m))
    (hF : Conditions s t F) (k : Fin m)
    (hn : contraction F (head s t k) ≠ 0) :
    TripleMarkedRankCharts.markedMatrix s t F k ≠ 0 := by
  intro h
  apply hn
  ext i j
  change contraction F (head s t k) i j=0
  by_cases hi : i=k
  · subst i
    exact (marked_zero s t F hF k).1 j
  · by_cases hj : j=k
    · subst j
      exact (marked_zero s t F hF k).2 i
    · exact congrArg (fun M : Matrix (Other k) (Other k) ℂ => M ⟨i,hi⟩ ⟨j,hj⟩) h

set_option maxHeartbeats 800000 in
/-- Uniform projective cover of the low-rank contraction locus.
The parameter bound is strict, as required by algebraic incidence. -/
theorem covers (s t : Fin m → ℂ) (hg : TripleUnmarkedCharts.Good s t)
    (F : Tensor (Fin m)) (hF : Conditions s t F) (x : Vec)
    (hx : x ≠ 0) (hn : contraction F x ≠ 0)
    (H : ℕ) (hH : H ≤ m-1) (hr : (contraction F x).rank ≤ H) :
    ∃ (p : Pattern m H) (u : Params p → ℂ) (c : ℂ),
      c ≠ 0 ∧ Nat.card (Params p)<budget m H ∧
      ∀ l i j,eval u (chart s t p l i j)=c*F (l,i,j) := by
  classical
  by_cases hU : Unmarked s t x
  · obtain ⟨p,L,h,e,q,c,hh,hc,hcard,u,hu⟩ :=
      TripleUnmarkedRankCover.covers_nonzero s t hg F hF x hx hU hn H (by omega) hr
    let a : Pattern m H := .inr (p,L,⟨⟨h,by omega⟩,e,q⟩)
    refine ⟨a,u,c,hc,?_,hu⟩
    change Nat.card (TripleUnmarkedRankCover.Params p e q L)<budget m H
    exact hcard.trans_le (le_max_left _ _)
  · have he : ∃ (k : Fin m) (a : ℂ),x=fun l => a*head s t k l := by
      by_contra! h
      exact hU h
    obtain ⟨k,a,he⟩ := he
    have ha : a ≠ 0 := by
      intro h
      apply hx
      rw [he]
      funext l
      simp [h]
    have hscale : contraction F x=a • contraction F (head s t k) := by
      rw [he,contraction_scale]
    have hhead : contraction F (head s t k) ≠ 0 := by
      intro hz
      apply hn
      rw [hscale,hz,smul_zero]
    have hheadrank : (contraction F (head s t k)).rank ≤ H := by
      rw [hscale,Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero ha)] at hr
      exact hr
    have hMr : Module.finrank ℂ (Submodule.span ℂ
        (Set.range (TripleMarkedRankCharts.markedMatrix s t F k).col)) ≤ H := by
      have hh := (Matrix.rank_submatrix_le (contraction F (head s t k))
        (Subtype.val : Other k → Fin m) (Subtype.val : Other k → Fin m)).trans hheadrank
      rw [Matrix.rank_eq_finrank_span_cols] at hh
      exact hh
    obtain ⟨h,e,q,c,hh,hc,u,hu⟩ :=
      TripleMarkedRankCharts.covers_rank_bound s t hg.1 hg.2.1 F hF k
        (marked_nonzero s t F hF k hhead) H hMr
    let p : Pattern m H := .inl ⟨k,⟨h,Nat.lt_succ_of_le hh⟩,e,q⟩
    refine ⟨p,u,c⁻¹,inv_ne_zero hc,?_,?_⟩
    · change Nat.card (TripleMarkedRankCharts.Param e q)<budget m H
      have hb := TripleMarkedRankCharts.card_lt_bound e q H hh
        (by simpa only [Fintype.card_fin] using hH)
      simp only [← Nat.card_eq_fintype_card,Nat.card_fin,← two_mul] at hb
      exact hb.trans_le (le_max_right _ _)
    · intro l i j
      change eval u (TripleMarkedRankCharts.tensorChart s t e q l i j)=_
      rw [hu]
      ring


end ResearchVerification.Friedland.TripleLowRankCover

end

-- ResearchVerification.Friedland.TripleTwoRadialGate
section



/-! The two-equation branch of the triple minrank gate in the
existing square H2 proof. In the normalized situation m own
pairs are fixed and E is the number of EXTERNAL pairs.
Use the ambient rank-one gate plus the finite support detector
to ensure every nonzero contraction has rank >=2, then restrict
to two first-axis slices and apply actual multi-radial incidence.
The full low-rank locus is covered by the marked and unmarked
projective charts. No independence assumption on their entries. -/

namespace ResearchVerification.Friedland.TripleTwoRadialGate

open TripleOwnConormal TripleDirectionCharts TripleMinrankOpen
open TripleLowRankCover MultiRadialPairCharts MvPolynomial
open scoped BigOperators

variable {m E H : ℕ}

def axis (l : Fin 2) : Fin 3 := Fin.castLE (by decide : 2 ≤ 3) l

def extend (a : Fin 2 → ℂ) : Vec := ![a 0,a 1,0]

theorem extend_nonzero (a : Fin 2 → ℂ) (ha : a ≠ 0) : extend a ≠ 0 := by
  intro hz
  apply ha
  funext l
  fin_cases l
  · exact congrFun hz (0 : Fin 3)
  · exact congrFun hz (1 : Fin 3)

theorem two_combination (F : Tensor (Fin m)) (c : ℂ) (a : Fin 2 → ℂ) :
    MultiRadialSelection.combination (fun l i j => c*F (axis l,i,j)) a =
      c • (contraction F (extend a)).transpose := by
  ext j i
  change (∑ l : Fin 2,a l*(c*F (axis l,i,j))) =
    c*(∑ l : Fin 3,extend a l*F (l,i,j))
  rw [Fin.sum_univ_two,Fin.sum_univ_three]
  change a 0*(c*F (0,i,j))+a 1*(c*F (1,i,j)) =
    c*(a 0*F (0,i,j)+a 1*F (1,i,j)+0*F (2,i,j))
  ring

theorem two_intrinsic (F : Tensor (Fin m)) (c : ℂ) (hc : c ≠ 0)
    (hF : ∀ x : Vec,x ≠ 0 → 2 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (fun l : Fin 2 => fun i j => c*F (axis l,i,j)) := by
  intro a ha
  rw [two_combination,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc),Matrix.rank_transpose]
  exact hF (extend a) (extend_nonzero a ha)

noncomputable def family (s t : Fin m → ℂ) (p : Pattern m H) :
    Family (Params p) (Fin m) (Fin m) 2 :=
  fun l i j => chart s t p (axis l) i j

theorem family_minrank (s t : Fin m → ℂ) (p : Pattern m H)
    (u : Params p → ℂ) (F : Tensor (Fin m)) (c : ℂ) (hc : c ≠ 0)
    (hu : ∀ l i j,eval u (chart s t p l i j)=c*F (l,i,j))
    (hF : ∀ x : Vec,x ≠ 0 → 2 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (evalFamily (family s t p) u) := by
  have he : evalFamily (family s t p) u =
      fun l : Fin 2 => fun i j => c*F (axis l,i,j) := by
    funext l i j
    exact hu (axis l) i j
  rw [he]
  exact two_intrinsic F c hc hF

theorem family_radial (s t : Fin m → ℂ) (p : Pattern m H)
    (u : Params p → ℂ) (F : Tensor (Fin m)) (c : ℂ)
    (hu : ∀ l i j,eval u (chart s t p l i j)=c*F (l,i,j))
    (v : Points m E → ℂ) (hrad : Radial v F) (r : Fin E) :
    (MultiRadialSelection.rows (evalFamily (family s t p) u)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
  funext l
  change (∑ j : Fin m,(∑ i : Fin m,eval u (chart s t p (axis l) i j)*
    v (r,.inl i))*v (r,.inr j))=0
  simp_rw [hu]
  have h : (∑ j : Fin m,(∑ i : Fin m,c*F (axis l,i,j)*v (r,.inl i))*
      v (r,.inr j))=
      c*(∑ i : Fin m,∑ j : Fin m,F (axis l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h,hrad r (axis l),mul_zero]

set_option maxHeartbeats 1000000 in
/-- Common open gate, with the actual same E pairs for the ambient
minrank, sparse detection, and all projective tensor charts.
The theorem proves the two-equation inequality branch only.
The original proof's stronger total-pair three-equation gate and
the global allocation remain separate obligations. -/
theorem rank_open (s t : Fin m → ℂ) (hg : TripleUnmarkedCharts.Good s t)
    (hm : 3 ≤ m) (hH : H ≤ m-1)
    (hE : 2*m-1 ≤ E) (hbudget : budget m H ≤ 2*E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hmin⟩ := two_minrank_open (E:=E) s t hg hm hE
  let K := {p : Pattern m H // Nat.card (Params p)<budget m H}
  let : Fintype K := Fintype.ofFinite _
  have hcard (p : K) : Fintype.card (Params p.val)<Fintype.card (Fin E)*2 := by
    rw [← Nat.card_eq_fintype_card,Fintype.card_fin,mul_comm E 2]
    exact p.property.trans_le hbudget
  have hm2 : 2 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  choose B hB hbad using fun p : K =>
    MultiRadialIncidence.multi_radial_relation (R:=Fin E)
      (family s t p.val) hm2 hm2 (hcard p)
  refine ⟨A*(∏ p,B p),mul_ne_zero hA
    (Finset.prod_ne_zero_iff.mpr (fun p _ => hB p)),?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul,map_prod] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  have hminF := hmin v ha F hF hrad hn
  by_contra! hr
  have hnonzero : contraction F x ≠ 0 := by
    intro h
    have hh := hminF x hx
    rw [h,Matrix.rank_zero] at hh
    omega
  obtain ⟨p,u,c,hc,hp,hu⟩ := TripleLowRankCover.covers s t hg F hF x hx
    hnonzero H hH hr
  let k : K := ⟨p,hp⟩
  have Hzero := hbad k u v
    (family_minrank s t p u F c hc hu hminF)
    (family_radial s t p u F c hu v hrad)
  exact (Finset.prod_ne_zero_iff.mp hb k (Finset.mem_univ k)) Hzero


end ResearchVerification.Friedland.TripleTwoRadialGate

end

-- ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate
section





/-! The three-equation branch of the original square H2 triple
rank gate, counting the m own diagonal equations in the scalar
ambient gate. On a common nonempty open of the E actual external
pairs, the normalized nonzero conormal is first concise, and all
nonzero contractions have rank >=3 if m+E >= 4*m-4.
The finite projective low-rank cover is then excluded using the
three-equation incidence bound D <= 3*E. -/

namespace ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate

open TripleOwnConormal TripleDirectionCharts TripleMinrankOpen
open TripleSecantGeometry TripleUnmarkedCharts
open TripleLowRankCover MultiRadialPairCharts MvPolynomial
open scoped BigOperators

variable {m E H : ℕ}

/-- The actual fixed own diagonal equations survive contraction. -/
theorem contraction_diagonal (s t : Fin m → ℂ) (F : Tensor (Fin m))
    (hf : Conditions s t F) (a : Vec) (i : Fin m) :
    contraction F a i i=0 := by
  simp [contraction,hf.1]

/-- The total-pair ambient gate and the finite lost-support detector
hold on the same tuple. No extra m radial pairs are spent. -/
theorem ambient_rank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (H : ℕ) (hH : 0 < H) (hHm : H ≤ m)
    (hbudget : H*(2*m-H) ≤ m+E) (hE : 2*(m-1) ≤ E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hamb⟩ := NormalizedAmbientMinrank.normalized_open
    (m:=m) (E:=E) H hH hHm hbudget
  obtain ⟨B,hB,hsparse⟩ := SparseRadialExclusion.simultaneous_sparse_open
    (J:=Fin m) (C:=Fin m) (R:=Fin E)
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  by_contra! hr
  have hzero : contraction F x=0 :=
    hamb v ha (contraction F x) hr
      (contraction_diagonal s t F hF x) (contraction_radial v F hrad x)
  have hcard : (lostCells s t x).card≤Fintype.card (Fin E) := by
    rw [Fintype.card_fin]
    exact (TripleFirstConcise.lost_bound s t hg hm x hx).trans hE
  have hz (l : Fin 3) : (fun p : Fin m × Fin m => F (l,p.1,p.2))=0 := by
    apply hsparse v hb (lostCells s t x) _ hcard
    · intro p hp
      exact TripleFirstConcise.slice_zero_outside s t hg.1 F hF x hzero l p.1 p.2 hp
    · intro r
      rw [Fintype.sum_prod_type]
      exact hrad r l
  apply hn
  funext q
  obtain ⟨l,i,j⟩ := q
  exact congrFun (hz l) (i,j)

/-- The exact ambient total-pair rank-two exclusion implies the
intrinsic three-plane minrank required by multi-equation incidence. -/
theorem three_minrank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hE : 4*m-4 ≤ m+E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → 3 ≤ (contraction F x).rank := by
  obtain ⟨Q,hQ,hgood⟩ := ambient_rank_open (E:=E) s t hg hm 2
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨Q,hQ,?_⟩
  intro v hv F hf hr hn x hx
  exact hgood v hv F hf hr hn x hx

/-- Nonzero projective rescaling preserves the intrinsic minrank
of all three actual slices, using the transpose convention in
MultiRadialSelection.combination. -/
theorem three_intrinsic (F : Tensor (Fin m)) (c : ℂ) (hc : c≠0)
    (hf : ∀ x : Vec,x≠0 → 3 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (fun l : Fin 3 => fun i j => c*F (l,i,j)) := by
  intro a ha
  have he : MultiRadialSelection.combination
      (fun l : Fin 3 => fun i j => c*F (l,i,j)) a =
        c • (contraction F a).transpose := by
    ext j i
    change (∑ l : Fin 3,a l*(c*F (l,i,j)))=
      c*(∑ l : Fin 3,a l*F (l,i,j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc),Matrix.rank_transpose]
  exact hf a ha

noncomputable def family (s t : Fin m → ℂ) (p : TripleLowRankCover.Pattern m H) :
    Family (TripleLowRankCover.Params p) (Fin m) (Fin m) 3 :=
  fun l i j => TripleLowRankCover.chart s t p l i j

theorem family_minrank (s t : Fin m → ℂ) (p : TripleLowRankCover.Pattern m H)
    (u : TripleLowRankCover.Params p → ℂ) (F : Tensor (Fin m))
    (c : ℂ) (hc : c≠0)
    (hu : ∀ l i j,eval u (TripleLowRankCover.chart s t p l i j)=c*F (l,i,j))
    (hf : ∀ x : Vec,x≠0 → 3 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (evalFamily (family s t p) u) := by
  have he : evalFamily (family s t p) u =
      fun l : Fin 3 => fun i j => c*F (l,i,j) := by
    funext l i j
    exact hu l i j
  rw [he]
  exact three_intrinsic F c hc hf

theorem family_radial (s t : Fin m → ℂ) (p : TripleLowRankCover.Pattern m H)
    (u : TripleLowRankCover.Params p → ℂ) (F : Tensor (Fin m)) (c : ℂ)
    (hu : ∀ l i j,eval u (TripleLowRankCover.chart s t p l i j)=c*F (l,i,j))
    (v : Points m E → ℂ) (hrad : Radial v F) (r : Fin E) :
    (MultiRadialSelection.rows (evalFamily (family s t p) u)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
  funext l
  change (∑ j : Fin m,(∑ i : Fin m,
    eval u (TripleLowRankCover.chart s t p l i j)*v (r,.inl i))*v (r,.inr j))=0
  simp_rw [hu]
  have he : (∑ j : Fin m,(∑ i : Fin m,c*F (l,i,j)*v (r,.inl i))*v (r,.inr j))=
      c*(∑ i : Fin m,∑ j : Fin m,F (l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,hrad r l,mul_zero]

set_option maxHeartbeats 1000000 in
/-- The stronger three-equation gate with the exact original total
radial count. It does not assert local overmark corank or global
grouped detector, which require their own proofs. -/
theorem rank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hH : H ≤ m-1)
    (hE : 4*m-4 ≤ m+E) (hbudget : budget m H ≤ 3*E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hmin⟩ := three_minrank_open (E:=E) s t hg hm hE
  let K := {p : TripleLowRankCover.Pattern m H //
    Nat.card (TripleLowRankCover.Params p)<budget m H}
  let : Fintype K := Fintype.ofFinite _
  have hcard (p : K) :
      Fintype.card (TripleLowRankCover.Params p.val)<Fintype.card (Fin E)*3 := by
    rw [← Nat.card_eq_fintype_card,Fintype.card_fin,mul_comm E 3]
    exact p.property.trans_le hbudget
  choose B hB hbad using fun p : K =>
    MultiRadialIncidence.multi_radial_relation (R:=Fin E)
      (family s t p.val) (by simpa only [Fintype.card_fin] using hm)
      (by simpa only [Fintype.card_fin] using hm) (hcard p)
  refine ⟨A*(∏ p,B p),mul_ne_zero hA
    (Finset.prod_ne_zero_iff.mpr (fun p _ => hB p)),?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul,map_prod] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  have hminF := hmin v ha F hF hrad hn
  by_contra! hr
  have hnonzero : contraction F x≠0 := by
    intro hz
    have hh := hminF x hx
    rw [hz,Matrix.rank_zero] at hh
    omega
  obtain ⟨p,u,c,hc,hp,hu⟩ := TripleLowRankCover.covers s t hg F hF x hx
    hnonzero H hH hr
  let k : K := ⟨p,hp⟩
  have Hzero := hbad k u v
    (family_minrank s t p u F c hc hu hminF)
    (family_radial s t p u F c hu v hrad)
  exact (Finset.prod_ne_zero_iff.mp hb k (Finset.mem_univ k)) Hzero

/-- Exact disjunction used by the existing grouped schedule verifier.
The total radial count includes the m normalized own marks. The
common-open conclusion is the same in all three branches. -/
theorem rank_open_of_gate (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hH : 0 < H) (hHm : H ≤ m-1)
    (htotal : 3*m+2 ≤ m+E)
    (hgate : H*(2*m-H) ≤ m+E ∨ budget m H ≤ 2*E ∨
      (4*m-4 ≤ m+E ∧ budget m H ≤ 3*E)) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → H < (contraction F x).rank := by
  rcases hgate with ha|h2|⟨ha,h3⟩
  · exact ambient_rank_open (E:=E) s t hg hm H hH (by omega) ha (by omega)
  · exact TripleTwoRadialGate.rank_open s t hg hm hHm (by omega) h2
  · exact rank_open s t hg hm hHm ha h3


end ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate

end

-- ResearchVerification.Friedland.SatelliteJetLift
section


/-! The actual first-order specialization argument used in
uniform-satellite-overmark/PROOF.md. A fixed dependency at epsilon=0
produces a new column by division by epsilon. A nonzero minor of
the augmented system at zero is a genuine nonzero minor witness at
a nonzero epsilon. This formalizes the paper's perturbation step,
without assuming any new directions are independent. -/

namespace ResearchVerification.Friedland.SatelliteJetLift

open MvPolynomial GroupedCollisionGlue
open scoped BigOperators

abbrev Poly := MvPolynomial Unit ℂ

noncomputable def quadratic {I U : Type}
    (A B D : Matrix I U ℂ) : Matrix I U Poly :=
  fun i j => MvPolynomial.C (A i j)+(X () : Poly)*MvPolynomial.C (B i j)+
    (X () : Poly)^2*MvPolynomial.C (D i j)

noncomputable def augmented {I U V : Type} [Fintype U]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ) :
    Matrix I (U ⊕ V) Poly :=
  fun i j => match j with
    | .inl u => quadratic A B D i u
    | .inr v => MvPolynomial.C ((B*W) i v)+(X () : Poly)*MvPolynomial.C ((D*W) i v)

noncomputable def coefficients {U V : Type}
    (W : Matrix U V ℂ) : Matrix U (U ⊕ V) Poly := by
  classical
  exact fun i j => match j with
    | .inl u => if i=u then (X () : Poly) else 0
    | .inr v => MvPolynomial.C (W i v)

/-- This is an exact polynomial equality, not a limiting estimate.
The entire old constant term of the dependency is zero. -/
theorem dependency_identity {I U V : Type} [Fintype U]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ) (hW : A*W=0) :
    quadratic A B D*coefficients W = (X () : Poly) • augmented A B D W := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  rcases j with j|j
  · change (∑ k,quadratic A B D i k*(if k=j then (X () : Poly) else 0))=
      (X () : Poly)*quadratic A B D i j
    simp [mul_comm]
  · change (∑ k,quadratic A B D i k*MvPolynomial.C (W k j))=
      (X () : Poly)*(MvPolynomial.C ((B*W) i j)+(X () : Poly)*MvPolynomial.C ((D*W) i j))
    have hsum (M : Matrix I U ℂ) :
        (∑ k,(MvPolynomial.C (M i k) : Poly)*MvPolynomial.C (W k j))=
          (MvPolynomial.C ((M*W) i j) : Poly) := by
      simp only [Matrix.mul_apply,map_sum,map_mul]
    calc
      _ = (∑ k,MvPolynomial.C (A i k)*MvPolynomial.C (W k j))+
          (X () : Poly)*(∑ k,MvPolynomial.C (B i k)*MvPolynomial.C (W k j))+
          (X () : Poly)^2*(∑ k,MvPolynomial.C (D i k)*MvPolynomial.C (W k j)) := by
        simp only [quadratic,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hsum,hsum,hsum,hW]; simp; ring

/-- A nonzero minor at the jet specialization gives surjectivity at
some genuine nonzero epsilon, with no appeal to an unformalized
geometric continuity claim. -/
theorem lift {I U V : Type} [Fintype I] [DecidableEq I]
    [Fintype U] [Fintype V] (M : Matrix I U Poly)
    (L : Matrix U V Poly) (N : Matrix I V Poly)
    (hML : M*L = (X () : Poly) • N)
    (hzero : Function.Surjective (N.map (eval (fun _ => (0:ℂ)))).mulVec) :
    ∃ e : ℂ,e ≠ 0 ∧ Function.Surjective (M.map (eval (fun _ => e))).mulVec := by
  obtain ⟨Q,hQ,hgood⟩ := CommonBorderGlue.surjectivity_polynomial N
    (fun _ => 0) hzero
  have hn : Q*(X () : Poly) ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ p : Unit → ℂ,eval p (Q*(X () : Poly)) ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext
    intro p
    rw [h p,map_zero]
  obtain ⟨p,hp⟩ := hex
  rw [map_mul,eval_X] at hp
  have hqe := (mul_ne_zero_iff.mp hp).1
  have he := (mul_ne_zero_iff.mp hp).2
  have hpconst : p=(fun _ => p ()) := by funext x; cases x; rfl
  have hN := hgood p hqe
  let A := M.map (eval p)
  let B := L.map (eval p)
  let D := N.map (eval p)
  have H : A*B=p () • D := by
    ext i j
    have h := congrArg (fun M : Matrix I V Poly => eval p (M i j)) hML
    change eval p ((M*L) i j)=eval p (((X () : Poly) • N) i j) at h
    simpa [A,B,D,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,eval_X] using h
  refine ⟨p (),he,?_⟩
  rw [← hpconst]
  intro y
  obtain ⟨v,hv⟩ := hN ((p ())⁻¹ • y)
  refine ⟨B.mulVec v,?_⟩
  change A.mulVec (B.mulVec v)=y
  rw [Matrix.mulVec_mulVec,H,Matrix.smul_mulVec,hv,smul_smul,mul_inv_cancel₀ he,one_smul]

/-- The augmented columns at zero are precisely the old columns
and the derivative combinations, as used by the finite templates. -/
theorem augmented_zero {I U V : Type} [Fintype U]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ) :
    (augmented A B D W).map (eval (fun _ => (0:ℂ))) =
      Matrix.of (fun i (j : U ⊕ V) => j.elim (A i) ((B*W) i)) := by
  ext i j
  cases j <;> simp [augmented,quadratic,Matrix.map_apply]

theorem actual_quadratic_witness {I U V : Type} [Fintype I] [DecidableEq I]
    [Fintype U] [Fintype V]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ)
    (hW : A*W=0)
    (hspan : Function.Surjective
      (Matrix.of (fun i (j : U ⊕ V) => j.elim (A i) ((B*W) i))).mulVec) :
    ∃ e : ℂ,e ≠ 0 ∧
      Function.Surjective ((quadratic A B D).map (eval (fun _ => e))).mulVec := by
  apply lift (quadratic A B D) (coefficients W) (augmented A B D W)
    (dependency_identity A B D W hW)
  rw [augmented_zero]
  exact hspan

section Tangent

variable {I J C R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq C]

/-- First derivative of all three actual tangent arms when the two
long factors are perturbed linearly. -/
def derivative (x : R → I → ℂ) (y : R → J → ℂ) (z : R → C → ℂ)
    (dy : R → J → ℂ) (dz : R → C → ℂ) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) ℂ :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then dy t q.2.1*z t q.2.2+y t q.2.1*dz t q.2.2 else 0
    | .inr (.inl j) => if j=q.2.1 then x t q.1*dz t q.2.2 else 0
    | .inr (.inr k) => if k=q.2.2 then x t q.1*dy t q.2.1 else 0

def secondDerivative (dy : R → J → ℂ) (dz : R → C → ℂ) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) ℂ :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then dy t q.2.1*dz t q.2.2 else 0
    | .inr _ => 0

/-- Exact identification of the polynomial perturbation with the
literal original tangent matrix at every scalar epsilon. -/
theorem actual_tangent (x : R → I → ℂ) (y : R → J → ℂ) (z : R → C → ℂ)
    (dy : R → J → ℂ) (dz : R → C → ℂ) (e : ℂ) :
    (quadratic (tangent x y z) (derivative x y z dy dz)
        (secondDerivative (I:=I) dy dz)).map (eval (fun _ => e)) =
      tangent x (fun t j => y t j+e*dy t j) (fun t k => z t k+e*dz t k) := by
  ext q col
  rcases col with ⟨t,i|j|k⟩
  · by_cases h : i=q.1
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]; ring
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]
  · by_cases h : j=q.2.1
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]; ring
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]
  · by_cases h : k=q.2.2
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]; ring
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]

end Tangent


end ResearchVerification.Friedland.SatelliteJetLift

end

-- ResearchVerification.Friedland.CompactModularElimination
section


/-! Compact exact elimination certificates for the existing finite
satellite templates. Only the selected columns and one pivot-row
index per step are needed; no dense inverse matrices are stored.
The checker uses bounded integer arithmetic and its soundness is
proved by preservation of the original kernel. -/

namespace ResearchVerification.Friedland.CompactModularElimination

open Matrix
open scoped BigOperators

abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

def entry {n : ℕ} (A : Table n) (i j : Fin n) : ℤ :=
  A[i.val][j.val]

def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  Vector.ofFn (fun i => Vector.ofFn (A i))

def asMod {n : ℕ} (A : Table n) : Matrix (Fin n) (Fin n) (ZMod 101) :=
  fun i j => entry A i j

theorem asMod_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    asMod (ofMatrix A) = A.map (Int.castRingHom (ZMod 101)) := by
  ext i j
  simp [asMod,ofMatrix,entry,Matrix.map_apply]

/-- A row swap need not be recorded as a dense permutation matrix. -/
def swapRows {n : ℕ} (A : Table n) (k p : Fin n) : Table n :=
  Vector.ofFn (fun i => A[(Equiv.swap k p i).val])

theorem swap_entry {n : ℕ} (A : Table n) (k p i j : Fin n) :
    entry (swapRows A k p) i j=entry A (Equiv.swap k p i) j := by
  simp [swapRows,entry]

/-- Clear the pivot column below the diagonal using only integer
multiplication, subtraction and remainder. Rows whose entry already
vanishes are not modified. -/
def clearBelow {n : ℕ} (A : Table n) (k : Fin n) : Table n :=
  Vector.ofFn fun i =>
    if k < i ∧ entry A i k % 101 ≠ 0 then
      Vector.ofFn fun j =>
        (entry A k k*entry A i j-entry A i k*entry A k j)%101
    else A[i.val]

theorem clear_entry {n : ℕ} (A : Table n) (k i j : Fin n) :
    entry (clearBelow A k) i j =
      if k < i ∧ entry A i k % 101 ≠ 0 then
        (entry A k k*entry A i j-entry A i k*entry A k j)%101
      else entry A i j := by
  have hrow : (clearBelow A k)[i.val] =
      (if k < i ∧ entry A i k % 101 ≠ 0 then
        Vector.ofFn (fun j : Fin n =>
          (entry A k k*entry A i j-entry A i k*entry A k j)%101)
      else A[i.val]) := by
    unfold clearBelow
    rw [Vector.getElem_ofFn]
  by_cases h : k < i ∧ entry A i k % 101 ≠ 0
  · rw [if_pos h] at hrow
    rw [if_pos h]
    have H := congrArg (fun row : Vector ℤ n => row[j.val]) hrow
    simpa only [entry,Vector.getElem_ofFn] using H
  · rw [if_neg h] at hrow
    rw [if_neg h]
    exact congrArg (fun row : Vector ℤ n => row[j.val]) hrow

def step {n : ℕ} (A : Table n) (kp : Fin n × Fin n) : Table n :=
  clearBelow (swapRows A kp.1 kp.2) kp.1

def replay {n : ℕ} (A : Table n) : List (Fin n × Fin n) → Table n
  | [] => A
  | kp::rest => replay (step A kp) rest

/-- Every elimination row is a linear combination of the original
rows. This holds even for malformed traces or zero pivots. -/
theorem swap_kernel {n : ℕ} (A : Table n) (k p : Fin n)
    (v : Fin n → ZMod 101) (hv : (asMod A).mulVec v=0) :
    (asMod (swapRows A k p)).mulVec v=0 := by
  funext i
  have H := congrFun hv (Equiv.swap k p i)
  simpa only [Matrix.mulVec,dotProduct,asMod,swap_entry,Pi.zero_apply] using H

theorem clear_kernel {n : ℕ} (A : Table n) (k : Fin n)
    (v : Fin n → ZMod 101) (hv : (asMod A).mulVec v=0) :
    (asMod (clearBelow A k)).mulVec v=0 := by
  funext i
  by_cases h : k < i ∧ entry A i k % 101 ≠ 0
  · have hi : (∑ j,(entry A i j : ZMod 101)*v j)=0 := congrFun hv i
    have hk : (∑ j,(entry A k j : ZMod 101)*v j)=0 := congrFun hv k
    change (∑ j,(entry (clearBelow A k) i j : ZMod 101)*v j)=0
    have hcast (z : ℤ) : ((z % 101 : ℤ) : ZMod 101) = (z : ZMod 101) :=
      ZMod.intCast_mod z 101
    simp only [clear_entry,if_pos h]
    simp_rw [hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (entry A k k : ZMod 101)*(∑ j,(entry A i j : ZMod 101)*v j) -
          (entry A i k : ZMod 101)*(∑ j,(entry A k j : ZMod 101)*v j) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hi,hk,mul_zero,mul_zero,sub_zero]
  · have hi := congrFun hv i
    simpa only [Matrix.mulVec,dotProduct,asMod,clear_entry,if_neg h] using hi

theorem replay_kernel {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (v : Fin n → ZMod 101) (hv : (asMod A).mulVec v=0) :
    (asMod (replay A trace)).mulVec v=0 := by
  induction trace generalizing A with
  | nil => exact hv
  | cons kp rest ih =>
    exact ih (step A kp) (clear_kernel _ _ v (swap_kernel A kp.1 kp.2 v hv))

/-- The checker accepts exactly a triangular output with nonzero
diagonal. It does not trust the trace producer. -/
def upperOK {n : ℕ} (A : Table n) : Bool :=
  (List.finRange n).all fun i =>
    decide ((entry A i i : ZMod 101) ≠ 0) &&
      (List.finRange n).all fun j =>
        if j < i then decide ((entry A i j : ZMod 101)=0) else true

def check {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n)) : Bool :=
  upperOK (replay A trace)

theorem upper_sound {n : ℕ} (A : Table n) (h : upperOK A=true) :
    (asMod A).IsUpperTriangular ∧ ∀ i,(asMod A) i i ≠ 0 := by
  have hh (i : Fin n) :=
    List.all_eq_true.mp h i (List.mem_finRange i)
  constructor
  · intro i j hij
    change j < i at hij
    have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hh i)).2 j
      (List.mem_finRange j)
    simpa [asMod,hij] using H
  · intro i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hh i)).1

theorem check_unit {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (h : check A trace=true) : IsUnit (asMod A) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  obtain ⟨htri,hdiag⟩ := upper_sound (replay A trace) h
  have hu : IsUnit (asMod (replay A trace)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hk (v : Fin n → ZMod 101) (hv : (asMod A).mulVec v=0) : v=0 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [replay_kernel A trace v hv,Matrix.mulVec_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (asMod A).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  ext v
  simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
  exact ⟨hk v,fun h => by rw [h,Matrix.mulVec_zero]⟩

/-- A verified trace on the literal integer minor proves the original
complex minor invertible, without an external computation axiom. -/
theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (trace : List (Fin n × Fin n)) (h : check (ofMatrix A) trace=true) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hu := check_unit (ofMatrix A) trace h
  rw [asMod_ofMatrix] at hu
  have hdet : (A.map (Int.castRingHom (ZMod 101))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

/-- Apply a compact trace to an actual selected-column minor.
The selection is part of the finite certificate and must use
the original column matrix. -/
theorem selected_surjective {n : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (A : Matrix (Fin n) U ℤ) (c : Fin n → U)
    (trace : List (Fin n × Fin n))
    (h : check (ofMatrix (A.submatrix id c)) trace=true) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    (complex_unit (A.submatrix id c) trace h)
  intro T
  obtain ⟨v,hv⟩ := hs T
  refine ⟨fun u => ∑ j : Fin n,if c j=u then v j else 0,?_⟩
  funext i
  rw [TensorBorderGlue.mulVec_column_extension]
  exact congrFun hv i


end ResearchVerification.Friedland.CompactModularElimination

end

-- ResearchVerification.Friedland.SatelliteJetTemplates
section



/-! The literal finite jet template of the published uniform-satellite
proof. Integer dependencies have only 21 possible nonzero coefficients.
The selected augmented minor and its row-elimination trace are checked,
not a stored dense matrix or a claimed external rank. -/

namespace ResearchVerification.Friedland.SatelliteJetTemplates

open scoped BigOperators
open SatelliteJetLift

abbrev b (h j : ℕ) := h+2*j
abbrev c (h j e : ℕ) := b h j+e
abbrev r (t j : ℕ) := t+3*j
abbrev n (h j e : ℕ) := 3*(b h j*c h j e)

abbrev Row (h j e : ℕ) := Fin 3 × Fin (b h j) × Fin (c h j e)
abbrev Arm (h j e : ℕ) := Fin 3 ⊕ (Fin (b h j) ⊕ Fin (c h j e))
abbrev Own (h t j e : ℕ) := Fin (r t j) × Arm h j e
abbrev Orig (h t j e f p : ℕ) := Own h t j e ⊕ (Fin f ⊕ (Fin p × Fin 3))
abbrev Aug (h t j e f p : ℕ) := Orig h t j e f p ⊕ Fin (3*j)

structure Data (h t j e f p : ℕ) where
  x : Array ℤ
  y : Array ℤ
  z : Array ℤ
  dy : Array ℤ
  dz : Array ℤ
  py : Array ℤ
  pz : Array ℤ
  dep : Array ℤ

def get (A : Array ℤ) (w i k : ℕ) : ℤ := A[i*w+k]?.getD 0

def rowCode (h j e : ℕ) : Row h j e ≃ Fin (n h j e) :=
  ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def armCode (h j e : ℕ) : Arm h j e ≃ Fin (3+(b h j+c h j e)) :=
  ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def ownCode (h t j e : ℕ) :
    Own h t j e ≃ Fin (r t j*(3+(b h j+c h j e))) :=
  ((Equiv.refl (Fin (r t j))).prodCongr (armCode h j e)).trans finProdFinEquiv

def augCode (h t j e f p : ℕ) :
    Aug h t j e f p ≃
      Fin ((r t j*(3+(b h j+c h j e))+(f+p*3))+3*j) :=
  let extCode : Fin f ⊕ (Fin p × Fin 3) ≃ Fin (f+p*3) :=
    ((Equiv.refl (Fin f)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  let origCode : Orig h t j e f p ≃ Fin (r t j*(3+(b h j+c h j e))+(f+p*3)) :=
    ((ownCode h t j e).sumCongr extCode).trans finSumFinEquiv
  (origCode.sumCongr (Equiv.refl (Fin (3*j)))).trans finSumFinEquiv

variable {h t j e f p : ℕ}

def X (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin 3) : ℤ :=
  get d.x 3 s.val i.val
def Y (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (b h j)) : ℤ :=
  get d.y (b h j) s.val i.val
def Z (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (c h j e)) : ℤ :=
  get d.z (c h j e) s.val i.val
def dY (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (b h j)) : ℤ :=
  get d.dy (b h j) s.val i.val
def dZ (d : Data h t j e f p) (s : Fin (r t j)) (i : Fin (c h j e)) : ℤ :=
  get d.dz (c h j e) s.val i.val

def A (d : Data h t j e f p) : Matrix (Row h j e) (Orig h t j e f p) ℤ :=
  fun q u => match u with
  | .inl (s,.inl i) => if i=q.1 then Y d s q.2.1*Z d s q.2.2 else 0
  | .inl (s,.inr (.inl k)) => if k=q.2.1 then X d s q.1*Z d s q.2.2 else 0
  | .inl (s,.inr (.inr k)) => if k=q.2.2 then X d s q.1*Y d s q.2.1 else 0
  | .inr (.inl k) =>
    if q.2.1.val < h ∧ q.2.2.val < h ∧
      k.val=q.1.val*h*h+q.2.1.val*h+q.2.2.val then 1 else 0
  | .inr (.inr (s,i)) => if i=q.1 then
      get d.py (b h j) s.val q.2.1.val*get d.pz (c h j e) s.val q.2.2.val else 0

def B (d : Data h t j e f p) : Matrix (Row h j e) (Orig h t j e f p) ℤ :=
  fun q u => match u with
  | .inl (s,.inl i) => if i=q.1 then dY d s q.2.1*Z d s q.2.2+Y d s q.2.1*dZ d s q.2.2 else 0
  | .inl (s,.inr (.inl k)) => if k=q.2.1 then X d s q.1*dZ d s q.2.2 else 0
  | .inl (s,.inr (.inr k)) => if k=q.2.2 then X d s q.1*dY d s q.2.1 else 0
  | .inr _ => 0

def D (d : Data h t j e f p) : Matrix (Row h j e) (Orig h t j e f p) ℤ :=
  fun q u => match u with
  | .inl (s,.inl i) => if i=q.1 then dY d s q.2.1*dZ d s q.2.2 else 0
  | _ => 0

/-- Each dependency uses only the three actual marks of its satellite,
and at each mark only its three first-axis and four local long-axis
columns. This is the exact 21-column system in the paper. -/
def localCol (u : Fin (3*j)) (l : Fin 21) : Orig h t j e f p := by
  have hu := u.isLt
  have hl := l.isLt
  let s : Fin (r t j) := ⟨t+3*(u.val/3)+l.val/7,by dsimp [r]; omega⟩
  let k := l.val%7
  exact .inl (s,if hk : k < 3 then .inl ⟨k,hk⟩ else
    if hk' : k < 5 then
      .inr (.inl ⟨h+2*(u.val/3)+(k-3),by dsimp [b,k] at *; omega⟩)
    else .inr (.inr ⟨h+2*(u.val/3)+(k-5),by dsimp [b,c,k] at *; omega⟩))

def W (d : Data h t j e f p) : Matrix (Orig h t j e f p) (Fin (3*j)) ℤ :=
  fun i u => ∑ l : Fin 21, if localCol u l=i then get d.dep 21 u.val l.val else 0

def shortProd (M : Matrix (Row h j e) (Orig h t j e f p) ℤ)
    (d : Data h t j e f p) : Matrix (Row h j e) (Fin (3*j)) ℤ :=
  fun q u => ∑ l : Fin 21, M q (localCol u l)*get d.dep 21 u.val l.val

theorem product_eq (M : Matrix (Row h j e) (Orig h t j e f p) ℤ)
    (d : Data h t j e f p) : M*W d=shortProd M d := by
  ext q u
  simp only [Matrix.mul_apply,W,shortProd,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_ite]

def aug (d : Data h t j e f p) : Matrix (Row h j e) (Aug h t j e f p) ℤ :=
  fun q u => u.elim (A d q) (shortProd (B d) d q)

def minor (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p) :
    Matrix (Fin (n h j e)) (Fin (n h j e)) ℤ :=
  (aug d).submatrix (rowCode h j e).symm sel

def stage : Aug h t j e f p → ℕ
  | .inl (.inl _) => 0
  | .inr u => 1+u.val/3
  | .inl (.inr (.inl _)) => j+1
  | .inl (.inr (.inr (s,_))) => j+2+s.val

def expectedStage (j baseRank fillRank k : ℕ) : ℕ :=
  if k < baseRank then 0 else if k < baseRank+3*j then
    1+(k-baseRank)/3 else if k < baseRank+3*j+fillRank then j+1
    else j+2+(k-(baseRank+3*j+fillRank))/3

def StagesOK (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) : Prop :=
  ∀ k,stage (sel k)=expectedStage j baseRank fillRank k.val

def markAllowed (h t s k : ℕ) : Prop :=
  if s < t then if h=6 then k < h else k=s
  else h ≤ k ∧ (k-h)/2=(s-t)/3

/-- The saved factors are on precisely the marked singleton/general
anchor and width-two satellite supports, with perturbations only from
satellites into the anchor. -/
def Respects (d : Data h t j e f p) : Prop :=
  (∀ s k, ¬markAllowed h t s.val k.val → Y d s k=0) ∧
  (∀ s k, ¬markAllowed h t s.val k.val → Z d s k=0) ∧
  (∀ s k, s.val < t ∨ h ≤ k.val → dY d s k=0) ∧
  (∀ s k, s.val < t ∨ h ≤ k.val → dZ d s k=0) ∧
  (∀ s : Fin (r t j),∀ k : Fin (b h j),
    h ≠ 6 → s.val < t → k.val=s.val → Y d s k=1) ∧
  (∀ s : Fin (r t j),∀ k : Fin (c h j e),
    h ≠ 6 → s.val < t → k.val=s.val → Z d s k=1)

structure Verified (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) : Prop where
  support : Respects d
  stages : StagesOK sel baseRank fillRank
  dependency : A d*W d=0
  independent : IsUnit ((minor d sel).map (Int.castRingHom ℂ))

/-- The integer dependency check and compact elimination trace certify
the exact selected minor of the actual finite jet template. -/
theorem checked (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ)
    (trace : List (Fin (n h j e) × Fin (n h j e)))
    (hs : Respects d) (hstage : StagesOK sel baseRank fillRank)
    (hdep : ∀ q u,shortProd (A d) d q u=0)
    (hc : CompactModularElimination.check
      (CompactModularElimination.ofMatrix (minor d sel)) trace=true) :
    Verified d sel baseRank fillRank := by
  refine ⟨hs,hstage,?_,CompactModularElimination.complex_unit _ _ hc⟩
  rw [product_eq]
  ext q u
  exact hdep q u

/-- Use any independently kernel-proved unit certificate for the
same actual minor. The support, stages and exact integer dependency
checks remain mandatory. -/
theorem checked_of_unit (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) (hs : Respects d)
    (hstage : StagesOK sel baseRank fillRank)
    (hdep : ∀ q u,shortProd (A d) d q u=0)
    (hu : IsUnit ((minor d sel).map (Int.castRingHom ℂ))) :
    Verified d sel baseRank fillRank := by
  refine ⟨hs,hstage,?_,hu⟩
  rw [product_eq]
  ext q u
  exact hdep q u

/-- Every selected prefix is independent over the complex numbers.
The rank evidence is about the same selected columns of the full
actual augmented matrix, not new independent choices of factors. -/
theorem prefix_independent (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p) (baseRank fillRank : ℕ)
    (hc : Verified d sel baseRank fillRank) (k : ℕ) (hk : k ≤ n h j e) :
    LinearIndependent ℂ (fun i : Fin k =>
      ((minor d sel).map (Int.castRingHom ℂ)).col (Fin.castLE hk i)) :=
  (Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr
    hc.independent)).comp (Fin.castLE hk) (by
      intro i k H
      apply Fin.ext
      exact congrArg (fun u : Fin (n h j e) => u.val) H)

/-- An exact certified template produces a genuine nonzero parameter
at which the original quadratic matrix spans. -/
theorem lift_verified (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p) (baseRank fillRank : ℕ)
    (hc : Verified d sel baseRank fillRank) :
    ∃ eps : ℂ, eps ≠ 0 ∧ Function.Surjective
      ((quadratic ((A d).map (Int.castRingHom ℂ)) ((B d).map (Int.castRingHom ℂ))
        ((D d).map (Int.castRingHom ℂ))).map (MvPolynomial.eval (fun _ => eps))).mulVec := by
  classical
  let E := Int.castRingHom ℂ
  let a := (A d).map E
  let b₀ := (B d).map E
  let w := (W d).map E
  have hw : a*w=0 := by
    change (A d).map E*(W d).map E=0
    rw [← Matrix.map_mul,hc.dependency]
    ext i k
    simp [Matrix.map_apply]
  have hAug : (aug d).map E =
      Matrix.of (fun q (u : Aug h t j e f p) => u.elim (a q) ((b₀*w) q)) := by
    have hprod : b₀*w=(shortProd (B d) d).map E := by
      change (B d).map E*(W d).map E=_
      rw [← Matrix.map_mul,product_eq]
    rw [hprod]
    ext q u
    cases u <;> rfl
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hc.independent
  have hsurj : Function.Surjective ((aug d).map E).mulVec := by
    intro T
    obtain ⟨v,hv⟩ := hs (fun i => T ((rowCode h j e).symm i))
    refine ⟨fun u => ∑ i : Fin (n h j e), if sel i=u then v i else 0,?_⟩
    funext q
    rw [TensorBorderGlue.mulVec_column_extension]
    have H := congrFun hv (rowCode h j e q)
    simpa [minor,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.submatrix_apply,E] using H
  rw [hAug] at hsurj
  exact actual_quadratic_witness a b₀ ((D d).map E) w hw hsurj


end ResearchVerification.Friedland.SatelliteJetTemplates

end

-- ResearchVerification.Friedland.SatellitePrefixRank
section



/-! Rank preservation and simultaneous specialization for the finite
tiles of uniform-satellite-overmark/PROOF.md, sections 3--4.
This handles nonsaturated prefixes, not just the full-row-rank case.
Each witness uses one common polynomial parameter space. -/

namespace ResearchVerification.Friedland.SatellitePrefixRank

open MvPolynomial
open scoped BigOperators

/-- The number of actual independent columns equals the matrix rank. -/
theorem rank_of_injective {I U : Type} [Fintype I] [Fintype U]
    (A : Matrix I U ℂ) (h : Function.Injective A.mulVec) :
    A.rank = Fintype.card U := by
  have H : LinearIndependent ℂ A.transpose.row :=
    Matrix.mulVec_injective_iff.mp h
  have hr := H.rank_matrix
  rwa [Matrix.rank_transpose] at hr

/-- A single specialization with independent columns supplies a
nonzero polynomial whose nonvanishing preserves their independence.
The chosen left inverse is constant, and the determinant is of an
actual square product on the column index set. -/
theorem injectivity_polynomial {I U P : Type} [Fintype I] [Fintype U]
    (M : Matrix I U (MvPolynomial P ℂ)) (x₀ : P → ℂ)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ, Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Function.Injective (M.map (eval x)).mulVec := by
  classical
  let A := M.map (eval x₀)
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  let D := B.map (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ)*M
  have hEval (x : P → ℂ) : eval x D.det=(B*M.map (eval x)).det := by
    have hconst : (B.map (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ)).map
        (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=_ from rfl,
      Matrix.map_mul,hconst]
  have hvalue : eval x₀ D.det=1 := by rw [hEval,← show A=M.map (eval x₀) from rfl,hBA,Matrix.det_one]
  refine ⟨D.det,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [hEval] at hx
    have hi : Function.Injective (B*M.map (eval x)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro v w h
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]

/-- Arbitrarily many different local independent-column requirements
can be enforced at the same point. Their witness specializations
are allowed to differ; the polynomial variables are not. -/
theorem common_injective {K P : Type} [Fintype K]
    (I U : K → Type) [∀ k,Fintype (I k)] [∀ k,Fintype (U k)]
    (M : ∀ k,Matrix (I k) (U k) (MvPolynomial P ℂ))
    (h : ∀ k,∃ x : P → ℂ,Function.Injective ((M k).map (eval x)).mulVec) :
    ∃ x : P → ℂ,∀ k,Function.Injective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose Q hQ hgood using fun k => injectivity_polynomial (M k) (x k) (hx k)
  have hprod : (∏ k,Q k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k)
  have he : ∃ v : P → ℂ,eval v (∏ k,Q k) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨v,hv⟩ := he
  have H : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  exact ⟨v,fun k => hgood k v
    (Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ k))⟩

/-- Unlike the full-row-rank jet lift, this theorem preserves an
arbitrary independent family of columns, possibly a proper prefix.
The identity is checked for the actual polynomial column combinations. -/
theorem jet_rank_polynomial {I U V P : Type}
    [Fintype I] [Fintype U] [Fintype V]
    (M : Matrix I U (MvPolynomial P ℂ))
    (L : Matrix U V (MvPolynomial P ℂ))
    (N : Matrix I V (MvPolynomial P ℂ))
    (d : MvPolynomial P ℂ) (hd : d ≠ 0)
    (hML : M*L=d • N) (x₀ : P → ℂ)
    (hi : Function.Injective (N.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Fintype.card V ≤ (M.map (eval x)).rank := by
  obtain ⟨Q,hQ,hgood⟩ := injectivity_polynomial N x₀ hi
  refine ⟨Q*d,mul_ne_zero hQ hd,?_⟩
  intro x hx
  rw [map_mul] at hx
  have hNx := hgood x (mul_ne_zero_iff.mp hx).1
  have hdx := (mul_ne_zero_iff.mp hx).2
  let A := M.map (eval x)
  let B := L.map (eval x)
  let C₀ := N.map (eval x)
  have hEq : A*B=eval x d • C₀ := by
    ext i j
    have H := congrArg (fun W : Matrix I V (MvPolynomial P ℂ) =>
      eval x (W i j)) hML
    simpa [A,B,C₀,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul] using H
  have hAB : Function.Injective (A*B).mulVec := by
    intro v w h
    apply hNx
    rw [hEq,Matrix.smul_mulVec,Matrix.smul_mulVec] at h
    funext i
    have H := congrFun h i
    change eval x d*C₀.mulVec v i=eval x d*C₀.mulVec w i at H
    exact mul_left_cancel₀ hdx H
  have hr := rank_of_injective (A*B) hAB
  exact hr.symm.le.trans (Matrix.rank_mul_le_left A B)

/-- The selected jet rank condition is a genuine nonempty
polynomial open condition, so different external prefixes can use
one common perturbation parameter. -/
theorem selected_jet_polynomial {I U V S : Type}
    [Fintype I] [Fintype U] [Fintype V] [Fintype S]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ)
    (hW : A*W=0) (sel : S → U ⊕ V)
    (hi : Function.Injective
      (((SatelliteJetLift.augmented A B D W).submatrix id sel).map
        (eval (fun _ => (0:ℂ)))).mulVec) :
    ∃ Q : SatelliteJetLift.Poly,Q ≠ 0 ∧ ∀ e : ℂ,
      eval (fun _ => e) Q ≠ 0 →
      e ≠ 0 ∧ Fintype.card S ≤
        ((SatelliteJetLift.quadratic A B D).map (eval (fun _ => e))).rank := by
  let M := SatelliteJetLift.quadratic A B D
  let L := (SatelliteJetLift.coefficients W).submatrix id sel
  let N := (SatelliteJetLift.augmented A B D W).submatrix id sel
  have heq : M*L=(X () : SatelliteJetLift.Poly) • N := by
    apply Matrix.ext
    intro i j
    exact congrFun₂ (SatelliteJetLift.dependency_identity A B D W hW) i (sel j)
  obtain ⟨Q,hQ,hgood⟩ := jet_rank_polynomial M L N
    (X () : SatelliteJetLift.Poly) (X_ne_zero ()) heq (fun _ => 0) hi
  refine ⟨Q*(X () : SatelliteJetLift.Poly),mul_ne_zero hQ (X_ne_zero ()),?_⟩
  intro e he
  rw [map_mul,eval_X] at he
  exact ⟨(mul_ne_zero_iff.mp he).2,hgood (fun _ => e) (mul_ne_zero_iff.mp he).1⟩

/-- In the quadratic case the denominator is the actual perturbation
parameter. The selected augmented columns can be any subset, so the
rank lower bound does not require saturation. -/
theorem selected_jet_rank {I U V S : Type}
    [Fintype I] [Fintype U] [Fintype V] [Fintype S]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ)
    (hW : A*W=0) (sel : S → U ⊕ V)
    (hi : Function.Injective
      (((SatelliteJetLift.augmented A B D W).submatrix id sel).map
        (eval (fun _ => (0:ℂ)))).mulVec) :
    ∃ e : ℂ,e ≠ 0 ∧ Fintype.card S ≤
      ((SatelliteJetLift.quadratic A B D).map (eval (fun _ => e))).rank := by
  let M := SatelliteJetLift.quadratic A B D
  let L := (SatelliteJetLift.coefficients W).submatrix id sel
  let N := (SatelliteJetLift.augmented A B D W).submatrix id sel
  have heq : M*L=(X () : SatelliteJetLift.Poly) • N := by
    apply Matrix.ext
    intro i j
    exact congrFun₂ (SatelliteJetLift.dependency_identity A B D W hW) i (sel j)
  obtain ⟨Q,hQ,hgood⟩ := jet_rank_polynomial M L N
    (X () : SatelliteJetLift.Poly) (X_ne_zero ()) heq (fun _ => 0) hi
  have hprod : Q*(X () : SatelliteJetLift.Poly) ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → ℂ,eval v (Q*(X () : SatelliteJetLift.Poly)) ≠ 0 := by
    by_contra! H
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  rw [← hc]
  exact hgood v (mul_ne_zero_iff.mp hv).1


end ResearchVerification.Friedland.SatellitePrefixRank

end

-- ResearchVerification.Friedland.SatelliteTriangularTiles
section


/-! Finite block triangular independence for the actual ordered
quotient sectors of uniform-satellite-overmark/PROOF.md. Earlier
probes may contribute to later sectors (in particular the final
anchor diagonal); later probes must vanish in earlier sectors. -/

namespace ResearchVerification.Friedland.SatelliteTriangularTiles

open scoped BigOperators

variable {B : Type} [Fintype B] [LinearOrder B]
    {I U : B → Type} [∀ b,Fintype (I b)] [∀ b,Fintype (U b)]

def diagonalTile (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (b : B) :
    Matrix (I b) (U b) ℂ :=
  M.submatrix (fun i => ⟨b,i⟩) (fun j => ⟨b,j⟩)

omit [∀ b,Fintype (I b)] in
/-- Every actual selected column is independent if the projected
columns are independent on their own sector and the cross-sector
matrix has the stated triangular zero entries. -/
theorem columns_independent (M : Matrix (Σ b,I b) (Σ b,U b) ℂ)
    (hz : ∀ (b d : B),b < d → ∀ (i : I b) (j : U d),
      M ⟨b,i⟩ ⟨d,j⟩=0)
    (hi : ∀ b,LinearIndependent ℂ (diagonalTile M b).col) :
    LinearIndependent ℂ M.col := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf u
  by_contra hu
  let S : Finset B := Finset.univ.filter (fun b => ∃ j : U b,f ⟨b,j⟩ ≠ 0)
  have hS : S.Nonempty :=
    ⟨u.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u.2,hu⟩⟩⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S id hS
  have hbefore (d : B) (hd : d < b) (j : U d) : f ⟨d,j⟩=0 := by
    by_contra hn
    have H : d∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,hn⟩⟩
    exact (not_le_of_gt hd) (hmin d H)
  have hrow (i : I b) :
      (∑ j : U b,f ⟨b,j⟩*M ⟨b,i⟩ ⟨b,j⟩)=0 := by
    have H : (∑ d,∑ j : U d,f ⟨d,j⟩*M ⟨b,i⟩ ⟨d,j⟩)=0 := by
      have H' := congrFun hf (⟨b,i⟩ : Σ d,I d)
      simpa [Matrix.col,Fintype.sum_sigma] using H'
    rw [Finset.sum_eq_single b] at H
    · exact H
    · intro d _ hd
      apply Finset.sum_eq_zero
      intro j _
      rcases lt_or_gt_of_ne hd with h|h
      · rw [hbefore d h j,zero_mul]
      · rw [hz b d h i j,mul_zero]
    · intro h
      exact (h (Finset.mem_univ b)).elim
  have hlocal : (∑ j : U b,f ⟨b,j⟩ • (diagonalTile M b).col j)=0 := by
    funext i
    simpa [diagonalTile,Matrix.col] using hrow i
  have hzero := Fintype.linearIndependent_iff.mp (hi b)
    (fun j : U b => f ⟨b,j⟩) hlocal
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hb).2
  exact hj (hzero j)

/-- No independence assumption between off-diagonal entries is made.
This is the precise rank conclusion needed after the local finite
tiles have been specialized on their common factor space. -/
theorem rank_eq (M : Matrix (Σ b,I b) (Σ b,U b) ℂ)
    (hz : ∀ (b d : B),b < d → ∀ (i : I b) (j : U d),
      M ⟨b,i⟩ ⟨d,j⟩=0)
    (hi : ∀ b,LinearIndependent ℂ (diagonalTile M b).col) :
    M.rank=∑ b,Fintype.card (U b) := by
  rw [SatellitePrefixRank.rank_of_injective M
    (Matrix.mulVec_injective_iff.mpr (columns_independent M hz hi)),
    Fintype.card_sigma]


end ResearchVerification.Friedland.SatelliteTriangularTiles

end

-- ResearchVerification.Friedland.UniformSatelliteBudget
section


namespace ResearchVerification

/-- Signed expected conormal budget for singleton and two-width satellite blocks. -/
theorem uniformSatelliteBudget (u v e : ℤ) :
    3 * (v + 2 * u) * (v + 2 * u + e) -
        (v + 3 * u) * (2 * (v + 2 * u) + e + 1) =
      v * (v - 1) + u * (2 * v - 3) + e * (2 * v + 3 * u) := by
  ring

/-- The fixed six-width/eight-mark anchor has the same signed budget for v=2. -/
theorem uniformSatelliteSixAnchor (u e : ℤ) :
    3 * (6 + 2 * u) * (6 + 2 * u + e) -
        (8 + 3 * u) * (2 * (6 + 2 * u) + e + 1) =
      4 + u + e * (10 + 3 * u) := by
  ring

/-- The generic anchor plus all satellite sectors conserve the expected budget. -/
theorem uniformSatelliteAnchorBudget (h t u e : ℤ) :
    3 * (h + 2 * u) * (h + 2 * u + e) -
        (t + 3 * u) * (2 * (h + 2 * u) + e + 1) =
      (3 * h ^ 2 - t * (2 * h + 1)) + u * (2 * (3 * h - 2 * t) - 3) +
        e * (3 * h - t + 3 * u) := by
  ring


end ResearchVerification

end

-- ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget
section


/-! Exact ordered-sector budget for the existing uniform overmark
construction. k ordinary singleton triples, l complete satellite
triples, j residual satellites, s unmarked column triples, e residual
columns. All counts are signed until the geometric nonnegativity
conditions are established. The compatibility condition is essential:
a width-six/eight-mark anchor is only used without ordinary triples. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget

def earlier (h t k l j s e : ℤ) : ℤ :=
  6*k + 9*k*(k-1) + 6*h*k + 6*k*(3*l+j) +
  3*l*(2*(3*h-2*t)-3) +
  3*s*(3*h-t+6*k+3*(3*l+j)) + e*(6*k+9*l)

def joint (h t j e : ℤ) : ℤ :=
  3*h^2-t*(2*h+1)+j*(2*(3*h-2*t)-3)+e*(3*h-t+3*j)

/-- Include the exact compatibility correction even outside the two
allowed anchor architectures; do not use truncated subtraction. -/
theorem budget_with_correction (h t k l j s e : ℤ) :
    let b := h+3*k+2*(3*l+j)
    let c := b+3*s+e
    let T := t+3*k+3*(3*l+j)
    3*b*c-T*(b+c+1) =
      earlier h t k l j s e + joint h t j e - 6*(k*(t-h)) := by
  dsimp [earlier,joint]
  ring

theorem budget (h t k l j s e : ℤ) (hc : k*(t-h)=0) :
    let b := h+3*k+2*(3*l+j)
    let c := b+3*s+e
    let T := t+3*k+3*(3*l+j)
    3*b*c-T*(b+c+1) = earlier h t k l j s e + joint h t j e := by
  simpa only [hc,mul_zero,sub_zero] using budget_with_correction h t k l j s e

/-- All sectors preceding the final joint sector have a combined
corank divisible by three. The explicit witness retains each term. -/
theorem earlier_multiple (h t k l j s e : ℤ) :
    ∃ K : ℤ, earlier h t k l j s e = 3*K := by
  refine ⟨2*k+3*k*(k-1)+2*h*k+2*k*(3*l+j)+
    l*(2*(3*h-2*t)-3)+s*(3*h-t+6*k+3*(3*l+j))+
    e*(2*k+3*l),?_⟩
  unfold earlier
  ring

/-- Every prefix of the prescribed external probes: the full earlier
sectors use K labels, and only the joint sector can waste the final
one or two directions. No separate ceiling in the earlier sectors. -/
theorem prefix_capacity (E K J : ℕ) :
    min (3*E) (3*K+J) =
      3*min E K + min (3*(E-K)) J := by
  by_cases h : E ≤ K
  · rw [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
    have hh : 3*E ≤ 3*K+J := by omega
    simp [Nat.min_eq_left hh]
  · have hK : K ≤ E := by omega
    rw [Nat.min_eq_right hK]
    by_cases hJ : 3*(E-K) ≤ J
    · have hh : 3*E ≤ 3*K+J := by omega
      rw [Nat.min_eq_left hh,Nat.min_eq_left hJ]
      omega
    · have hh : 3*K+J ≤ 3*E := by omega
      have hJ' : J ≤ 3*(E-K) := by omega
      rw [Nat.min_eq_right hh,Nat.min_eq_right hJ']


end ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget

end

-- ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly
section




/-! Common polynomial specialization and arbitrary-rank triangular
prefix assembly for the existing uniform satellite proof.
A local sector need only supply its actual rank lower bound at one
specialization. Select a genuine minor, multiply the resulting
nonzero polynomials on the common domain, and use the triangular
support on the actual selected columns. The final joint sector
need not fill every row at a short prefix.

This is a conditional assembly interface. The actual embeddings of
all local geometric sectors and their common factors remain to be
connected to the literal full tangent matrix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly

open Matrix MvPolynomial
open scoped BigOperators

theorem select_columns {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (k : ℕ) (hk : k ≤ M.rank) :
    ∃ e : Fin k ↪ J,Function.Injective (M.submatrix id e).mulVec := by
  classical
  obtain ⟨r,e,hdet⟩ := RankPivotSelection.exists_minor M k hk
  have hu : IsUnit (M.submatrix r e) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨e,?_⟩
  intro v w h
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  funext i
  exact congrFun h (r i)

/-- A rank lower bound on a literal polynomial matrix is a
nonempty polynomial open condition. -/
theorem local_rank_open {I J P : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial P ℂ)) (x : P → ℂ)
    (k : ℕ) (hk : k ≤ (M.map (eval x)).rank) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧
      ∀ u : P → ℂ,eval u Q ≠ 0 → k ≤ (M.map (eval u)).rank := by
  classical
  obtain ⟨r,e,hdet⟩ := RankPivotSelection.exists_minor (M.map (eval x)) k hk
  let A := M.submatrix r e
  have he (u : P → ℂ) : eval u A.det=((M.map (eval u)).submatrix r e).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rfl
  refine ⟨A.det,?_,?_⟩
  · intro hz
    apply hdet
    rw [← he x,hz,map_zero]
  · intro u hu
    have hd : ((M.map (eval u)).submatrix r e).det ≠ 0 := by
      rwa [← he u]
    have hr := Matrix.rank_of_det_ne_zero hd
    rw [Fintype.card_fin] at hr
    exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

section
variable {B : Type} [Fintype B] [LinearOrder B]
variable {I U : B → Type} [∀ b,Fintype (I b)] [∀ b,Fintype (U b)]

/-- A block triangular matrix has rank at least the sum of any
actual lower bounds on its diagonal tile ranks. This includes
partially filled and rank-zero diagonal tiles. -/
theorem rank_ge (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (k : B → ℕ)
    (hz : ∀ b d : B,b < d → ∀ (i : I b) (j : U d),M ⟨b,i⟩ ⟨d,j⟩=0)
    (hk : ∀ b,k b ≤ (SatelliteTriangularTiles.diagonalTile M b).rank) :
    (∑ b,k b) ≤ M.rank := by
  classical
  choose e he using fun b => select_columns (SatelliteTriangularTiles.diagonalTile M b)
    (k b) (hk b)
  let N := M.submatrix id (fun a : Σ b,Fin (k b) => ⟨a.1,e a.1 a.2⟩)
  have hN (b d : B) (hbd : b < d) (i : I b) (j : Fin (k d)) :
      N ⟨b,i⟩ ⟨d,j⟩=0 := hz b d hbd i (e d j)
  have hi (b : B) : LinearIndependent ℂ (SatelliteTriangularTiles.diagonalTile N b).col := by
    have H : Function.Injective (SatelliteTriangularTiles.diagonalTile N b).mulVec := he b
    exact Matrix.mulVec_injective_iff.mp H
  have hRank := SatelliteTriangularTiles.rank_eq N hN hi
  simp only [Fintype.card_fin] at hRank
  rw [← hRank]
  exact Matrix.rank_submatrix_le M _ _
end

/-- Arbitrarily many prefixes of one actual polynomial family may
use different selected columns in each sector. Their nonzero
minor requirements coexist on one common specialization of P. -/
theorem common_prefix_rank {T B P : Type} [Fintype T] [Fintype B] [LinearOrder B]
    (I U : T → B → Type) [∀ t b,Fintype (I t b)] [∀ t b,Fintype (U t b)]
    (M : ∀ t,Matrix (Σ b,I t b) (Σ b,U t b) (MvPolynomial P ℂ))
    (k : T → B → ℕ)
    (hz : ∀ t b d,b < d → ∀ (i : I t b) (j : U t d),M t ⟨b,i⟩ ⟨d,j⟩=0)
    (hlocal : ∀ t b,∃ x : P → ℂ,
      k t b ≤ (((M t).submatrix (fun i : I t b => ⟨b,i⟩)
        (fun j : U t b => ⟨b,j⟩)).map (eval x)).rank) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧
      ∀ x : P → ℂ,eval x Q ≠ 0 → ∀ t,(∑ b,k t b) ≤ ((M t).map (eval x)).rank := by
  classical
  let A (t : T) (b : B) :=
    (M t).submatrix (fun i : I t b => ⟨b,i⟩) (fun j : U t b => ⟨b,j⟩)
  choose u hu using hlocal
  choose Q hQ hgood using fun a : T × B =>
    local_rank_open (A a.1 a.2) (u a.1 a.2) (k a.1 a.2) (hu a.1 a.2)
  refine ⟨∏ a,Q a,Finset.prod_ne_zero_iff.mpr (fun a _ => hQ a),?_⟩
  intro x hx t
  rw [map_prod] at hx
  apply rank_ge ((M t).map (eval x)) (k t)
  · intro b d hd i j
    change eval x (M t ⟨b,i⟩ ⟨d,j⟩)=0
    rw [hz t b d hd i j,map_zero]
  · intro b
    exact hgood (t,b) x (Finset.prod_ne_zero_iff.mp hx (t,b) (Finset.mem_univ _))

/-- Exact two-tier prefix allocation. All earlier sectors have
combined corank 3K; only the final joint sector may have a
nonmultiple of three deficit J. The diagonal tile ranks needed
here concern actual shared polynomial matrices. -/
theorem two_tier_prefix_open {T P : Type} [Fintype T]
    (I U : T → Fin 2 → Type) [∀ t b,Fintype (I t b)] [∀ t b,Fintype (U t b)]
    (M : ∀ t,Matrix (Σ b,I t b) (Σ b,U t b) (MvPolynomial P ℂ))
    (E : T → ℕ) (K J : ℕ)
    (hz : ∀ t b d,b < d → ∀ (i : I t b) (j : U t d),M t ⟨b,i⟩ ⟨d,j⟩=0)
    (hlocal : ∀ t b,∃ x : P → ℂ,
      (if b=0 then 3*min (E t) K else min (3*(E t-K)) J) ≤
      (((M t).submatrix (fun i : I t b => ⟨b,i⟩)
        (fun j : U t b => ⟨b,j⟩)).map (eval x)).rank) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧
      ∀ x : P → ℂ,eval x Q ≠ 0 → ∀ t,
        min (3*E t) (3*K+J) ≤ ((M t).map (eval x)).rank := by
  let k (t : T) (b : Fin 2) :=
    if b=0 then 3*min (E t) K else min (3*(E t-K)) J
  obtain ⟨Q,hQ,hgood⟩ := common_prefix_rank I U M k hz hlocal
  refine ⟨Q,hQ,?_⟩
  intro x hx t
  have H := hgood x hx t
  rw [Fin.sum_univ_two] at H
  change 3*min (E t) K+min (3*(E t-K)) J ≤ _ at H
  rw [← SatelliteSectorBudget.prefix_capacity] at H
  exact H


end ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly

end

-- ResearchVerification.Friedland.SquareH2.TripleKernelGroupMatrix
section





/-! From the actual overmarked triple tangent matrix to its residual
kernel and then to the outgoing groups. The remaining overmark
rank-witness hypothesis is explicit; this is not a postulate of the
triple corank theorem. The normalized first m marks and the extra
marks belong to the very same partial matrix. -/

namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

abbrev Arm (m : ℕ) := Fin 3 ⊕ (Fin m ⊕ Fin m)
abbrev Marks (m d : ℕ) := Fin m ⊕ Fin d
abbrev Col (m d E : ℕ) := (Marks m d × Arm m) ⊕ (Fin E × Fin 3)
abbrev Param (m d E : ℕ) := (Fin d × Arm m) ⊕ Points m E

variable {m d E : ℕ}

/-- The normalized m own points plus d arbitrary additional own
points, and E external radial pairs. Only the latter two families
are variables here. -/
noncomputable def ownX (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Marks m d → Fin 3 → ℂ
  | .inl i => head s t i
  | .inr j => fun l => u (.inl (j,.inl l))

noncomputable def ownY (u : Param m d E → ℂ) : Marks m d → Fin m → ℂ
  | .inl i => EvenBorderWitness.unit i
  | .inr j => fun l => u (.inl (j,.inr (.inl l)))

noncomputable def ownZ (u : Param m d E → ℂ) : Marks m d → Fin m → ℂ
  | .inl i => EvenBorderWitness.unit i
  | .inr j => fun l => u (.inl (j,.inr (.inr l)))

def ext (u : Param m d E → ℂ) : Points m E → ℂ := u ∘ Sum.inr

/-- The complete literal partial tangent, with no outgoing points
included in this matrix. -/
noncomputable def partialMapData (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Matrix ((Fin 3 × Fin m × Fin m)) (Col m d E) ℂ := by
  classical
  exact fun q c => match c with
    | .inl c => tangent (ownX s t u) (ownY u) (ownZ u) q c
    | .inr (r,l) => if l=q.1 then ext u (r,.inl q.2.1)*ext u (r,.inr q.2.2) else 0


/-- Exact polynomial family for the same partial tangent. -/
noncomputable def poly (s t : Fin m → ℂ) :
    Matrix (Fin 3 × Fin m × Fin m) (Col m d E)
      (MvPolynomial (Param m d E) ℂ) := by
  classical
  let x : Marks m d → Fin 3 → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (head s t i l)
    | .inr j => fun l => X (.inl (j,.inl l))
  let y : Marks m d → Fin m → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (EvenBorderWitness.unit i l : ℂ)
    | .inr j => fun l => X (.inl (j,.inr (.inl l)))
  let z : Marks m d → Fin m → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (EvenBorderWitness.unit i l : ℂ)
    | .inr j => fun l => X (.inl (j,.inr (.inr l)))
  exact fun q c => match c with
  | .inl (p,.inl l) => if l=q.1 then y p q.2.1*z p q.2.2 else 0
  | .inl (p,.inr (.inl j)) => if j=q.2.1 then x p q.1*z p q.2.2 else 0
  | .inl (p,.inr (.inr k)) => if k=q.2.2 then x p q.1*y p q.2.1 else 0
  | .inr (r,l) => if l=q.1 then X (.inr (r,.inl q.2.1))*X (.inr (r,.inr q.2.2)) else 0

theorem eval_poly (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    (poly s t).map (eval u)=partialMapData s t u := by
  classical
  ext q c
  change eval u (poly s t q c)=partialMapData s t u q c
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · cases p <;> by_cases h : l=q.1 <;>
      simp [poly,partialMapData,tangent,ownY,ownZ,h]
  · cases p <;> by_cases h : j=q.2.1 <;>
      simp [poly,partialMapData,tangent,ownX,ownZ,h]
  · cases p <;> by_cases h : k=q.2.2 <;>
      simp [poly,partialMapData,tangent,ownX,ownY,h]
  · by_cases h : l=q.1 <;> simp [poly,partialMapData,ext,h]


end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

end

-- ResearchVerification.Friedland.SquareH2.TripleKernelGroupKernel
section


namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

noncomputable abbrev Ker (s t : Fin m → ℂ) (u : Param m d E → ℂ) :=
  LinearMap.ker (partialMapData s t u).transpose.mulVecLin

/-- Each column is literally one evaluation of the corresponding
original arm. This identity also fixes the transpose convention. -/
theorem column_eval (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (c : Col m d E) :
    (∑ q,F q*partialMapData s t u q c)=
      match c with
      | .inl (p,.inl l) => eval3 F (EvenBorderWitness.unit l) (ownY u p) (ownZ u p)
      | .inl (p,.inr (.inl j)) => eval3 F (ownX s t u p) (EvenBorderWitness.unit j) (ownZ u p)
      | .inl (p,.inr (.inr k)) => eval3 F (ownX s t u p) (ownY u p) (EvenBorderWitness.unit k)
      | .inr (r,l) => eval3 F (EvenBorderWitness.unit l)
          (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i)) := by
  classical
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;> simp [partialMapData,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : j=q.2.1 <;> simp [partialMapData,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : k=q.2.2 <;> simp [partialMapData,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;> simp [partialMapData,EvenBorderWitness.unit,h,eq_comm]; ring

theorem mem_of_tests (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m))
    (hown : Conormal (ownX s t u) (ownY u) (ownZ u) F)
    (hrad : Radial (ext u) F) : F ∈ Ker s t u := by
  rw [LinearMap.mem_ker]
  funext c
  change (∑ q,partialMapData s t u q c*F q)=0
  rw [show (∑ q,partialMapData s t u q c*F q)=(∑ q,F q*partialMapData s t u q c) by
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _,column_eval]
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · exact hown.1 p _
  · exact hown.2.1 p _
  · exact hown.2.2 p _
  · change eval3 F (EvenBorderWitness.unit l)
        (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i))=0
    rw [EvenBorderWitness.eval_first]
    exact hrad r l

theorem tests_of_mem (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (h : F ∈ Ker s t u) :
    Conormal (ownX s t u) (ownY u) (ownZ u) F ∧ Radial (ext u) F := by
  have hz := LinearMap.mem_ker.mp h
  have H (c : Col m d E) : (∑ q,F q*partialMapData s t u q c)=0 := by
    have hc := congrFun hz c
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Pi.zero_apply,mul_comm] using hc
  constructor
  · apply TensorBorderDuality.conormal_of_columns
    intro c
    exact H (.inl c)
  · intro r l
    have hc := H (.inr (r,l))
    rw [column_eval] at hc
    change eval3 F (EvenBorderWitness.unit l)
      (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i))=0 at hc
    rw [EvenBorderWitness.eval_first] at hc
    exact hc

theorem normalized_of_mem (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (h : F ∈ Ker s t u) :
    Conditions s t F ∧ Radial (ext u) F := by
  obtain ⟨ho,hr⟩ := tests_of_mem s t u F h
  refine ⟨(TripleOwnConormal.conditions_iff s t F).mpr ?_,hr⟩
  exact ⟨fun i a => ho.1 (.inl i) a,
    fun i a => ho.2.1 (.inl i) a,fun i a => ho.2.2 (.inl i) a⟩

/-- The exact rank-nullity identity on the actual overmarked matrix. -/
theorem corank (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Module.finrank ℂ (Ker s t u)+(partialMapData s t u).rank=3*m*m := by
  have h := ((partialMapData s t u).transpose.mulVecLin).finrank_range_add_finrank_ker
  change (partialMapData s t u).transpose.rank+Module.finrank ℂ (Ker s t u)=
    Module.finrank ℂ (Fin 3 × Fin m × Fin m → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  simpa only [Nat.add_comm,Nat.mul_assoc] using h

theorem capacity_of_rank (s t : Fin m → ℂ) (u : Param m d E → ℂ) (B S : ℕ)
    (h : 3*m*m-(3*B+S)≤(partialMapData s t u).rank) :
    Module.finrank ℂ (Ker s t u)≤3*B+S := by
  have H := corank s t u
  omega


end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

end

-- ResearchVerification.Friedland.SquareH2.TripleKernelGroupBasis
section


namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

noncomputable def basis (s t : Fin m → ℂ) (u : Param m d E → ℂ) :=
  Module.finBasis ℂ (Ker s t u)

noncomputable def coeff (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    ProjectiveLinearRadial.Coeff (Fin (Module.finrank ℂ (Ker s t u))) (Fin m) (Fin m) 3 :=
  fun k l i j => (basis s t u k).val (l,i,j)

theorem value_basis (s t : Fin m → ℂ) (u : Param m d E → ℂ) (F : Ker s t u) :
    ProjectiveLinearRadial.value (coeff s t u) ((basis s t u).equivFun F)=
      fun l i j => F.val (l,i,j) := by
  classical
  let b := basis s t u
  have H := b.sum_equivFun F
  funext l i j
  have h := congrArg (fun X : Ker s t u => X.val (l,i,j)) H
  simpa only [ProjectiveLinearRadial.value,coeff,b,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

noncomputable def dirs : TripleGroupedDetector.Directions :=
  fun i j => if i=j then 1 else 0

theorem dirs_injective (a : Fin 3 → ℂ) (ha : a≠0) :
    (fun l => ∑ k,a k*dirs k l)≠0 := by
  have H : (fun l => ∑ k,a k*dirs k l)=a := by
    funext l
    simp [dirs,mul_ite]
  rwa [H]


end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

end

-- ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly
section


namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

variable {O : Type} [Fintype O]

/-- Choose the outgoing pairs for the actual fixed residual kernel.
The three-component minrank bound is on that kernel itself. -/
theorem outgoing (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (g : O → ℕ) (G B S : ℕ)
    (hg : ∀ o,g o ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount g=B)
    (hS : GroupedScheduleCapacity.carry g=S)
    (hdim : Module.finrank ℂ (Ker s t u) ≤ 3*B+S)
    (hmin : ∀ F : Tensor (Fin m),F∈Ker s t u → F ≠ 0 →
      ∀ a : Fin 3 → ℂ,a ≠ 0 → 2*G+1 ≤ (contraction F a).rank) :
    ∃ y z : ∀ o,Fin (g o) → Fin m → ℂ,
      ∀ F : Tensor (Fin m),F∈Ker s t u →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
  classical
  let K := Fin (Module.finrank ℂ (Ker s t u))
  have hcard : Fintype.card K ≤ 3*B+S := by
    simpa only [K,Fintype.card_fin] using hdim
  obtain ⟨Q,hQ,hgood⟩ := TripleGroupedDetector.grouped_open
    (coeff s t u) g (fun _ => dirs) (fun _ a ha => dirs_injective a ha)
    G B S hg hB hS hcard
  have hex : ∃ w : (Σ o,Fin (g o) × (Fin m ⊕ Fin m)) → ℂ,eval w Q ≠ 0 := by
    by_contra! H
    apply hQ
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  let y (o : O) (j : Fin (g o)) (l : Fin m) := w ⟨o,j,.inl l⟩
  let z (o : O) (j : Fin (g o)) (l : Fin m) := w ⟨o,j,.inr l⟩
  have he : (fun q : Σ o,Fin (g o) × (Fin m ⊕ Fin m) =>
      TripleGroupChartCover.actual (y q.1) (z q.1) q.2)=w := by
    funext q
    rcases q with ⟨o,j,l|l⟩ <;> rfl
  refine ⟨y,z,?_⟩
  intro F hF hi
  by_contra hn
  let F₀ : Ker s t u := ⟨F,hF⟩
  let f : K → ℂ := (basis s t u).equivFun F₀
  have hvalue : ProjectiveLinearRadial.value (coeff s t u) f=
      fun l i j => F (l,i,j) := value_basis s t u F₀
  have hrank (a : Fin 3 → ℂ) (ha : a ≠ 0) :
      2*G+1 ≤ (MultiRadialSelection.combination
        (ProjectiveLinearRadial.value (coeff s t u) f) a).rank := by
    rw [hvalue,show MultiRadialSelection.combination (fun l i j => F (l,i,j)) a=
      (contraction F a).transpose from rfl,Matrix.rank_transpose]
    exact hmin F hF hn a ha
  have hzero := hgood y z (by rw [he]; exact hw) f hrank (by simpa only [hvalue] using hi)
  have hz : F₀=0 := (basis s t u).equivFun.injective (by
    change f=(basis s t u).equivFun 0
    simpa only [map_zero] using hzero)
  exact hn (congrArg (fun X : Ker s t u => X.val) hz)

/-- The previously proved normalized minrank gate and a rank
witness of the actual overmarked partial matrix coexist on one
polynomial specialization. The still-needed witness is hRank,
not an unspecified compatibility between local matrices. -/
theorem detector (s t : Fin m → ℂ) (hgood : TripleUnmarkedCharts.Good s t)
    (hm : 3 ≤ m) (g : O → ℕ) (G B S H : ℕ)
    (hg : ∀ o,g o ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount g=B)
    (hS : GroupedScheduleCapacity.carry g=S)
    (hRank : ∃ u : Param m d E → ℂ,
      3*m*m-(3*B+S) ≤ (partialMapData s t u).rank)
    (hH : 0 < H) (hHm : H ≤ m-1) (hneed : 2*G ≤ H)
    (htotal : 3*m+2 ≤ m+d+E)
    (hgate : H*(2*m-H) ≤ m+d+E ∨ TripleLowRankCover.budget m H ≤ 2*(d+E) ∨
      (4*m-4 ≤ m+d+E ∧ TripleLowRankCover.budget m H ≤ 3*(d+E))) :
    ∃ (u : Param m d E → ℂ) (y z : ∀ o,Fin (g o) → Fin m → ℂ),
      ∀ F : Tensor (Fin m),Conormal (ownX s t u) (ownY u) (ownZ u) F →
        Radial (ext u) F →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
  classical
  -- Count the additional own marks as radial pairs for the minrank
  -- test. Their long arms remain in the partial matrix for rank.
  let e : Fin (d+E) ≃ Fin d ⊕ Fin E := finSumFinEquiv.symm
  let proj (q : Points m (d+E)) : Param m d E :=
    match e q.1,q.2 with
    | .inl j,.inl l => .inl (j,.inr (.inl l))
    | .inl j,.inr l => .inl (j,.inr (.inr l))
    | .inr j,l => .inr (j,l)
  let lift (w : Points m (d+E) → ℂ) : Param m d E → ℂ :=
    fun q => match q with
    | .inl (_, .inl _) => 0
    | .inl (j,.inr (.inl l)) => w (e.symm (.inl j),.inl l)
    | .inl (j,.inr (.inr l)) => w (e.symm (.inl j),.inr l)
    | .inr (j,l) => w (e.symm (.inr j),l)
  have hLift (w : Points m (d+E) → ℂ) : lift w ∘ proj=w := by
    funext q
    rcases q with ⟨j,l⟩
    have h (p : Fin d ⊕ Fin E) (hp : e j=p) : e.symm p=j := by
      rw [← hp,Equiv.symm_apply_apply]
    rcases l with l|l <;> cases he : e j <;>
      simp [lift,proj,Function.comp_apply,he,h _ he]
  obtain ⟨u₀,hu₀⟩ := hRank
  obtain ⟨A,hA,hA'⟩ := SatelliteOrderedPrefixAssembly.local_rank_open
    (poly s t) u₀ (3*m*m-(3*B+S)) (by rwa [eval_poly])
  obtain ⟨P,hP,hP'⟩ := TripleThreeRadialGate.rank_open_of_gate (E:=d+E)
    s t hgood hm hH hHm (by omega) (by simpa only [Nat.add_assoc] using hgate)
  let Q := rename proj P
  have hQ : Q ≠ 0 := by
    intro hz
    apply hP
    apply MvPolynomial.funext
    intro w
    have h := congrArg (eval (lift w)) hz
    simpa only [Q,eval_rename,hLift,map_zero] using h
  have hex : ∃ u : Param m d E → ℂ,eval u (A*Q) ≠ 0 := by
    by_contra! H'
    apply mul_ne_zero hA hQ
    apply MvPolynomial.funext
    intro u
    rw [H' u,map_zero]
  obtain ⟨u,hu⟩ := hex
  rw [map_mul] at hu
  have hdim := capacity_of_rank s t u B S (by
    have h := hA' u (left_ne_zero_of_mul hu)
    rwa [eval_poly] at h)
  have hPval : eval (u ∘ proj) P ≠ 0 := by
    have h := right_ne_zero_of_mul hu
    simpa only [Q,eval_rename] using h
  have hmin (F : Tensor (Fin m)) (hF : F∈Ker s t u) (hn : F ≠ 0)
      (a : Fin 3 → ℂ) (ha : a ≠ 0) : 2*G+1 ≤ (contraction F a).rank := by
    obtain ⟨hc,_⟩ := normalized_of_mem s t u F hF
    obtain ⟨ho,hr⟩ := tests_of_mem s t u F hF
    have hrad : Radial (u ∘ proj) F := by
      intro r l
      cases he : e r with
      | inl j =>
        have h := ho.1 (.inr j) (EvenBorderWitness.unit l)
        rw [EvenBorderWitness.eval_first] at h
        simpa [proj,he,ownY,ownZ,Function.comp_apply] using h
      | inr j => simpa [proj,he,ext,Function.comp_apply] using hr j l
    have hh := hP' (u ∘ proj) hPval F hc hrad hn a ha
    omega
  obtain ⟨y,z,hkill⟩ := outgoing s t u g G B S hg hB hS hdim hmin
  exact ⟨u,y,z,fun F ho hr hi => hkill F (mem_of_tests s t u F ho hr) hi⟩

/-- If there are no outgoing labels and the actual partial rank is
full, no minrank premise is needed. -/
theorem terminal (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (hRank : 3*m*m ≤ (partialMapData s t u).rank)
    (F : Tensor (Fin m))
    (ho : Conormal (ownX s t u) (ownY u) (ownZ u) F)
    (hr : Radial (ext u) F) : F=0 := by
  have hc := corank s t u
  have hd : Module.finrank ℂ (Ker s t u)=0 := by omega
  let : Subsingleton (Ker s t u) := Module.finrank_zero_iff.mp hd
  let f : Ker s t u := ⟨F,mem_of_tests s t u F ho hr⟩
  exact congrArg (fun X : Ker s t u => X.val) (Subsingleton.elim f 0)

/-- Arithmetic consequence of the paper's overmark rank formula.
Its geometric proof is deliberately not assumed implicitly. -/
theorem rank_target (a m k B S : ℕ)
    (hk : k+B ≤ SquareWidthAnchors.expected a m)
    (hc : 3*(m*m-SquareWidthAnchors.expected a m) ≤ k*(2*m-2)+S)
    (hr : SquareWidthAnchors.expected a m ≤ m*m) :
    3*m*m-(3*B+S) ≤ min (3*m*m) (k*(2*m+1)+3*(SquareWidthAnchors.expected a m-B-k)) := by
  let r := SquareWidthAnchors.expected a m
  change k+B ≤ r at hk
  change 3*(m*m-r) ≤ k*(2*m-2)+S at hc
  change r ≤ m*m at hr
  have h₁ : r-B-k+B+k=r := by omega
  by_cases hm : m=0
  · subst m
    simp
  have h₂ : k*(2*m-2)+3*k=k*(2*m+1) := by
    calc
      _ = k*(2*m-2+3) := by ring
      _ = _ := by rw [show 2*m-2+3=2*m+1 by omega]
  have h₃ : m*m-r+r=m*m := Nat.sub_add_cancel hr
  have h₄ : 3*(m*m-r)+3*r=3*(m*m) := by rw [← Nat.mul_add,h₃]
  apply le_min (Nat.sub_le _ _)
  change 3*m*m-(3*B+S) ≤ k*(2*m+1)+3*(r-B-k)
  rw [Nat.mul_assoc 3 m m]
  omega


end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

end

-- ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization
section


/-! Odd first space: one triple, then consecutive pairs. The pair
proof is reused unchanged from the parity-independent local theorem.
The triple local witness remains an explicit premise, not an axiom. -/

namespace ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization

open MvPolynomial Matrix ScheduleLabelRealization GroupedPolynomialAssembly
open scoped BigOperators Classical

variable {G : Type} [Fintype G] {s : ℕ}

def block (i : Fin (2*s+1)) : ℕ := (i.val-1)/2

/-- The first three coordinates are the actual head block. -/
def head (hs : 1 ≤ s) : Fin 3 ≃ {j : Fin (2*s+1) // block j=0} where
  toFun j := ⟨⟨j.val,by have h := j.isLt; omega⟩,by
    change (j.val-1)/2=0
    have h := j.isLt
    omega⟩
  invFun j := ⟨j.val.val,by
    have h : (j.val.val-1)/2=0 := j.property
    omega⟩
  left_inv := by intro j; apply Fin.ext; rfl
  right_inv := by intro j; apply Subtype.ext; apply Fin.ext; rfl

/-- Every positive block index has exactly two first-axis coordinates.
No additional point or dummy coordinate is introduced. -/
def pair (i : Fin s) (hi : 0 < i.val) :
    Fin 2 ≃ {j : Fin (2*s+1) // block j=i.val} where
  toFun l := ⟨⟨2*i.val+1+l.val,by
    have h := i.isLt
    have hl := l.isLt
    omega⟩,by
    change (2*i.val+1+l.val-1)/2=i.val
    have hl := l.isLt
    omega⟩
  invFun j := ⟨(j.val.val-1)%2,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro l
    apply Fin.ext
    change (2*i.val+1+l.val-1)%2=l.val
    have hl := l.isLt
    omega
  right_inv := by
    intro j
    apply Subtype.ext
    apply Fin.ext
    have h : (j.val.val-1)/2=i.val := j.property
    change 2*i.val+1+(j.val.val-1)%2=j.val.val
    omega

theorem block_lt (hs : 1 ≤ s) (i : Fin (2*s+1)) : block i < s := by
  change (i.val-1)/2 < s
  have h : i.val < 2*s+1 := i.isLt
  omega

/-- The same actual group labels and sender scales are used in all
pair blocks, even when a triple precedes them. -/
theorem local_pair (b g : G → ℕ) (m : ℕ) (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s+1) m)
    (i : Fin s) (hi : 0 < i.val)
    (hg : EvenScheduleRealization.Gate b g (2*s+1) m i.val) :
    ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block (owner b g) Sigma.fst (code (Points g)) i.val).map (eval v)).mulVec :=
  EvenScheduleRealization.pair_local_witness b g (2*s+1) m i.val
    block (pair i hi) ha hm hr hg

/-- Exact odd-square global integration. The only geometric premise
not discharged by the pair proof is the single actual triple local
matrix. In particular no independent compatibility assumption or
additional witness is imposed on later pairs. -/
theorem bounded_of_head (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s+1) m)
    (hhead : ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block (owner b g) Sigma.fst (code (Points g)) 0).map (eval v)).mulVec)
    (hpair : ∀ i : Fin s,0 < i.val →
      EvenScheduleRealization.Gate b g (2*s+1) m i.val) :
    SquareWidthAnchors.BoundedSquare (2*s+1) m := by
  classical
  have hlocal (i : Fin s) :
      ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m) (Points g) G → ℂ,
        Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
          block (owner b g) Sigma.fst (code (Points g)) i.val).map (eval v)).mulVec := by
    by_cases hi : 0 < i.val
    · exact local_pair b g m ha hm hr i hi (hpair i hi)
    · have hzero : i.val=0 := by omega
      rw [hzero]
      exact hhead
  have H := GroupedPolynomialAssembly.assemble s block (owner b g) Sigma.fst
    (code (Points g)) (block_lt (by omega)) hlocal
  let er : Fin (SquareWidthAnchors.expected (2*s+1) m) ≃ Points g :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hr])
  apply GenericSquareGrowth.bounded_of_spans
  exact GenericSquareGrowth.reindex (Equiv.refl _) (Equiv.refl _) er H


end ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization

end

-- ResearchVerification.Friedland.SquareH2.OddCountSchedule
section




/-! Exact numeric certificate for the existing odd grouped allocation:
one three-plane head, followed by pair blocks. This is a finite
arithmetic statement, not a claim of a verified triple detector.
The pair conditions invoke the same literal group count realization
as in the even proof. -/

namespace ResearchVerification.Friedland.SquareH2.OddCountSchedule

open SquareWidthAnchors EvenCountSchedule
open ScheduleLabelRealization GroupedPolynomialAssembly
open scoped BigOperators Nat

variable {s : ℕ}

def pairNumeric (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expected (2*s+1) m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ k*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ closedCost k u Gin H E ∨ exactCost k u Gin H E)

instance (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) :
    Decidable (pairNumeric C m i Gin Gout H) := by
  unfold pairNumeric
  infer_instance

def tripleRank (m r0 H : ℕ) : Prop :=
  0 < H ∧ H < m ∧ 3*m+2 ≤ r0 ∧
    (H*(2*m-H) ≤ r0 ∨ TripleLowRankCover.budget m H ≤ 2*(r0-m) ∨
      (4*m-4 ≤ r0 ∧ TripleLowRankCover.budget m H ≤ 3*(r0-m)))

instance (m r0 H : ℕ) : Decidable (tripleRank m r0 H) := by
  unfold tripleRank
  infer_instance

/-- All arithmetic assumptions of the triple head, including the
overmark range and the original exact residual radial budget. -/
def headNumeric (C : Counts s) (m : ℕ) (i : Fin s) (G H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expected (2*s+1) m
  m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
    inBound C i 1 ∧ outBound C i G ∧
    3*(m*m-r) ≤ k*(2*m-2)+nextCarry C i ∧
    (B=0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))

instance (C : Counts s) (m : ℕ) (i : Fin s) (G H : ℕ) :
    Decidable (headNumeric C m i G H) := by
  unfold headNumeric
  infer_instance

def Valid (s m : ℕ) (hs : 0 < s) (rows : Array (Array ℕ)) : Prop :=
  let C := counts s rows
  let Gin := parameter s 6 rows
  let Gout := parameter s 7 rows
  let H := parameter s 8 rows
  (∑ i,marks C i)=expected (2*s+1) m ∧
    headNumeric C m ⟨0,hs⟩ (Gout ⟨0,hs⟩) (H ⟨0,hs⟩) ∧
    ∀ i : Fin s,0 < i.val → pairNumeric C m i (Gin i) (Gout i) (H i)

theorem actual_pair_gate (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ)
    (h : pairNumeric C m i Gin Gout H) :
    EvenScheduleRealization.Gate (EvenCountSchedule.owner C) (size C) (2*s+1) m i.val := by
  obtain ⟨hk,hs⟩ := own_counts C i
  obtain ⟨hb,ht⟩ := out_counts C i
  obtain ⟨hn,hq,hgin,hgout,hcarrier,hcarry,hpos,hmax,hneed,hg⟩ := h
  refine ⟨by rw [hk]; exact hn,by rw [hb]; exact hq,?_⟩
  refine ⟨Gin,Gout,H,own_bound C i Gin hgin,out_bound C i Gout hgout,?_,?_,
    hpos,hmax,hneed,?_⟩
  · rw [hk,hb]
    exact hcarrier
  · rw [hk,hs,ht]
    exact hcarry
  · rw [hk,hb]
    rcases hg with ha|hclosed|hexact
    · exact Or.inl ha
    · right
      intro c x y z hr hc _ hx hxu hy hyu hzx hzy
      obtain ⟨hG,hHk,hHu,hgap,hE⟩ := hclosed
      have HH := StructuredClosedBudget.cost_closed _ _ Gin H c x y z
        hG hHk hHu hgap hr hc hx hxu hy hyu hzx hzy
      exact_mod_cast HH.trans hE
    · right
      intro c x y z hr hc h0 hx hxu hy hyu hzx hzy
      exact hexact ⟨c,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
        hr hc h0 hx hxu hy hyu hzx hzy

/-- Every positive block of a valid odd certificate has an actual
local witness; the common triple witness is still a stated premise.
No rank or compatibility condition on other blocks remains. -/
theorem bounded_of_valid_head (s m : ℕ) (hs : 0 < s)
    (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : Valid s m hs rows)
    (hhead : let C := counts s rows
      ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m)
          (Points (size C)) (Groups C) → ℂ,
        Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
          OddPairScheduleRealization.block
          (ScheduleLabelRealization.owner (EvenCountSchedule.owner C) (size C))
          Sigma.fst (code (Points (size C))) 0).map (MvPolynomial.eval v)).mulVec) :
    BoundedSquare (2*s+1) m := by
  classical
  let C := counts s rows
  obtain ⟨hr,_,hp⟩ := h
  have ht : Nat.card (Points (size C))=expected (2*s+1) m := by
    rw [total_count]
    exact hr
  apply OddPairScheduleRealization.bounded_of_head (EvenCountSchedule.owner C)
    (size C) m ha hm ht hhead
  intro i hi
  exact actual_pair_gate C m i (parameter s 6 rows i) (parameter s 7 rows i)
    (parameter s 8 rows i) (hp i hi)


end ResearchVerification.Friedland.SquareH2.OddCountSchedule

end

-- ResearchVerification.Friedland.SquareH2.TripleHeadRealization
section




/-! Transport the actual overmarked triple detector into the common
grouped polynomial space. The only extra geometric input of this
module is the *stated* normalized overmark rank theorem. All factor
labels and sender differences are those of the original construction. -/

namespace ResearchVerification.Friedland.SquareH2.TripleHeadRealization

open Matrix MvPolynomial GroupedCollisionGlue GroupedPolynomialAssembly
open TripleKernelGroupAssembly
open scoped BigOperators Classical

variable {I R G O : Type} {m d E : ℕ}

abbrev Labels (m d E : ℕ) (g : O → ℕ) :=
  PairLocalRealization.Labels (Marks m d) (Fin E) (fun o => Fin (g o))

def own (g : O → ℕ) (e : Labels m d E g ≃ R) (p : Marks m d) : R :=
  e (.inl p)
def external (g : O → ℕ) (e : Labels m d E g ≃ R) (p : Fin E) : R :=
  e (.inr (.inl p))
def outgoingLabel (g : O → ℕ) (e : Labels m d E g ≃ R)
    (o : O) (i : Fin (g o)) : R := e (.inr (.inr ⟨o,i⟩))

noncomputable def recv (g : O → ℕ) (e : Labels m d E g ≃ R)
    (group : R → G) (X : Marks m d → Fin 3 → ℂ) (j : G) : Fin 3 → ℂ :=
  if h : ∃ p,group (own g e p)=j then X (Classical.choose h) else 0

theorem recv_eq (g : O → ℕ) (e : Labels m d E g ≃ R)
    (group : R → G) (X : Marks m d → Fin 3 → ℂ)
    (hinj : Function.Injective (group ∘ own g e)) (p : Marks m d) :
    recv g e group X (group (own g e p))=X p := by
  classical
  have h : ∃ q,group (own g e q)=group (own g e p) := ⟨p,rfl⟩
  unfold recv
  rw [dif_pos h]
  exact congrArg X (hinj (Classical.choose_spec h))

/-- For the identity basis in the triple grouped detector, the
matrix pairing equals a literal trilinear evaluation. -/
theorem dot_eq (F : TripleOwnConormal.Tensor (Fin m)) (l : Fin 3)
    (y z : Fin m → ℂ) :
    dotProduct (((TripleGroupedDetector.transform
      (fun a i j => F (a,i,j)) dirs) l).mulVec y) z =
      eval3 F (EvenBorderWitness.unit l) y z := by
  classical
  have H : TripleGroupedDetector.transform (fun a i j => F (a,i,j)) dirs l =
      (fun j i => F (l,i,j)) := by
    ext j i
    simp [TripleGroupedDetector.transform,dirs,ite_mul]
  rw [H,EvenBorderWitness.eval_first]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_comm

theorem diff_eval (F : TripleOwnConormal.Tensor (Fin m))
    (x : Fin 3 → ℂ) (y z : Fin m → ℂ) (a b : ℂ) :
    eval3 F (fun i => a*x i-b*x i) y z=(a-b)*eval3 F x y z := by
  unfold eval3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 2500000 in
/-- The head has singleton own groups. Hence arbitrary receiver
vectors for its overmarks can be assigned to the actual shared
group variables, with no constraint from a preceding block. -/
theorem realize [Fintype I] [Fintype R] [Fintype O]
    (block : I → ℕ) (owner : R → ℕ) (group : R → G) (scale : R → ℂ)
    (first : Fin 3 ≃ {i : I // block i=0})
    (g : O → ℕ) (label : Labels m d E g ≃ R)
    (hown : ∀ p,owner (own g label p)=0)
    (hout : ∀ o (j : Fin (g o)),owner (outgoingLabel g label o j)=1)
    (hgroup : ∀ o (i j : Fin (g o)),
      group (outgoingLabel g label o i)=group (outgoingLabel g label o j))
    (hscale : Function.Injective scale)
    (hownGroup : Function.Injective (group ∘ own g label))
    (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (y z : ∀ o,Fin (g o) → Fin m → ℂ)
    (hdet : ∀ F : TripleOwnConormal.Tensor (Fin m),
      Conormal (ownX s t u) (ownY u) (ownZ u) F →
      TripleMinrankOpen.Radial (ext u) F →
      (∀ o,TripleGroupZPivot.Incident
        (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
        (y o) (z o)) → F=0) :
    ∃ v : P I (Fin m) (Fin m) R G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block owner group scale 0).map (eval v)).mulVec := by
  classical
  let Y (q : R) : Fin m → ℂ :=
    match label.symm q with
    | .inl p => ownY u p
    | .inr (.inl p) => fun j => ext u (p,.inl j)
    | .inr (.inr p) => y p.1 p.2
  let Z (q : R) : Fin m → ℂ :=
    match label.symm q with
    | .inl p => ownZ u p
    | .inr (.inl p) => fun j => ext u (p,.inr j)
    | .inr (.inr p) => z p.1 p.2
  let w : P I (Fin m) (Fin m) R G → ℂ := fun q => match q with
    | .inl (.inl (j,i)) => if hi : block i=0 then
        recv g label group (ownX s t u) j (first.symm ⟨i,hi⟩) else 0
    | .inl (.inr (_,i)) => if hi : block i=0 then
        EvenBorderWitness.unit (0 : Fin 3) (first.symm ⟨i,hi⟩) else 0
    | .inr (p,.inl j) => Y p j
    | .inr (p,.inr j) => Z p j
  let X (q : R) (l : Fin 3) := eval w (xp block owner group scale q (first l).val)
  have hY (q : R) : (fun j => eval w (yp q j))=Y q := by
    funext j
    simp [yp,w]
  have hZ (q : R) : (fun j => eval w (zp q j))=Z q := by
    funext j
    simp [zp,w]
  have hXown (p : Marks m d) : X (own g label p)=ownX s t u p := by
    funext l
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hown p,hb,w,H,recv_eq g label group (ownX s t u) hownGroup p]
  have hXout (o : O) (j : Fin (g o)) (l : Fin 3) :
      X (outgoingLabel g label o j) l=
        scale (outgoingLabel g label o j)*EvenBorderWitness.unit 0 l := by
    have hb := (first l).property
    have H : first.symm ⟨(first l).val,hb⟩=l := first.symm_apply_apply l
    simp [X,xp,hout o j,hb,w,H]
  have hyOwn (p : Marks m d) : Y (own g label p)=ownY u p := by
    simp [Y,own]
  have hzOwn (p : Marks m d) : Z (own g label p)=ownZ u p := by
    simp [Z,own]
  have hyExt (p : Fin E) : Y (external g label p)=fun j => ext u (p,.inl j) := by
    simp [Y,external]
  have hzExt (p : Fin E) : Z (external g label p)=fun j => ext u (p,.inr j) := by
    simp [Z,external]
  have hyOut (o : O) (j : Fin (g o)) : Y (outgoingLabel g label o j)=y o j := by
    simp [Y,outgoingLabel]
  have hzOut (o : O) (j : Fin (g o)) : Z (outgoingLabel g label o j)=z o j := by
    simp [Z,outgoingLabel]
  refine ⟨w,ActualLocalMatrixBridge.surj block owner group scale 0 first
    (Equiv.refl (Fin m)) w ?_⟩
  change ActualLocalMatrixBridge.Test owner group 0 X
    (fun p j => eval w (yp p j)) (fun p j => eval w (zp p j))
  rw [funext hY,funext hZ]
  intro F hrad hlocal hcross
  have ho : Conormal (ownX s t u) (ownY u) (ownZ u) F := by
    refine ⟨?_,?_,?_⟩
    · intro p a
      simpa only [hyOwn,hzOwn] using hrad (own g label p) a
    · intro p a
      simpa only [hXown,hzOwn] using (hlocal (own g label p) (hown p)).1 a
    · intro p a
      simpa only [hXown,hyOwn] using (hlocal (own g label p) (hown p)).2 a
  have hr : TripleMinrankOpen.Radial (ext u) F := by
    intro p l
    have H := hrad (external g label p) (EvenBorderWitness.unit l)
    rw [hyExt,hzExt,EvenBorderWitness.eval_first] at H
    exact H
  apply hdet F ho hr
  intro o
  constructor
  · intro j i
    change dotProduct (((TripleGroupedDetector.transform
      (fun l i j => F (l,i,j)) dirs) 0).mulVec (y o j)) (z o i)=0
    rw [dot_eq]
    by_cases he : i=j
    · subst j
      simpa only [hyOut,hzOut] using hrad (outgoingLabel g label o i)
        (EvenBorderWitness.unit (0:Fin 3))
    · have hn : outgoingLabel g label o i≠outgoingLabel g label o j := by
        intro h
        have H := label.injective h
        have H' : (⟨o,i⟩ : Σ o,Fin (g o))=⟨o,j⟩ :=
          Sum.inr.inj (Sum.inr.inj H)
        exact he (Sigma.mk.inj_iff.mp H').2.eq
      have H := hcross (outgoingLabel g label o i) (outgoingLabel g label o j)
        (hout o i) (hout o j) (hgroup o i j)
      simp only [hXout,hyOut,hzOut,diff_eval] at H
      exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (fun h => hn (hscale h)))
  · intro i l
    change dotProduct (((TripleGroupedDetector.transform
      (fun l i j => F (l,i,j)) dirs) l).mulVec (y o i)) (z o i)=0
    rw [dot_eq]
    simpa only [hyOut,hzOut] using hrad (outgoingLabel g label o i)
      (EvenBorderWitness.unit l)

end ResearchVerification.Friedland.SquareH2.TripleHeadRealization

end

-- ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration
section


/-! Combine the actual head and pair gates of the existing odd
schedule. The single remaining geometric input is a normalized
overmark rank witness; no additional genericity or compatibility
hypothesis is imposed on later blocks. -/

namespace ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration

open Matrix MvPolynomial GroupedPolynomialAssembly
open SquareWidthAnchors ScheduleLabelRealization
open TripleKernelGroupAssembly
open scoped BigOperators Classical

/-- Precisely the normalization of theorem (T) in the retained paper.
This proposition is an explicit argument, not a global axiom. -/
def NormalizedOvermark : Prop :=
  ∀ m d E : ℕ,5 ≤ m → 2*(m+d) ≤ 3*m-2 →
    ∃ s t : Fin m → ℂ,TripleUnmarkedCharts.Good s t ∧
      ∃ u : Param m d E → ℂ,
        min (3*m*m) ((m+d)*(2*m+1)+3*E) ≤ (partialMapData s t u).rank

variable {G : Type} [Fintype G] {n : ℕ}

/-- Actual numerical head condition on the same group identifiers
used by the pair witness. -/
structure HeadGate (b g : G → ℕ) (a m : ℕ) : Prop where
  own_ge : m ≤ EvenScheduleRealization.k b g 0
  own_le : 2*EvenScheduleRealization.k b g 0 ≤ 3*m-2
  total : EvenScheduleRealization.k b g 0+EvenScheduleRealization.B b g 0 ≤ expected a m
  out_le : EvenScheduleRealization.B b g 0 ≤ m
  singleton : ∀ j : OwnGroup b 0,g j.val ≤ 1
  carry : 3*(m*m-expected a m) ≤
    EvenScheduleRealization.k b g 0*(2*m-2)+EvenScheduleRealization.Sout b g 0
  gate : EvenScheduleRealization.B b g 0=0 ∨
    ∃ G₀ H : ℕ,(∀ j : OutGroup b g 0,g j.val ≤ G₀) ∧
      2*G₀ ≤ H ∧ OddCountSchedule.tripleRank m (expected a m-EvenScheduleRealization.B b g 0) H

/- No two distinct own head labels can have the same receiver group,
since every own group contains at most one point. -/
omit [Fintype G] in
theorem own_group_injective (b g : G → ℕ)
    (h : ∀ j : OwnGroup b 0,g j.val ≤ 1) :
    Function.Injective (fun p : Own b g 0 => p.1.val) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ H
  have he : i=j := Subtype.ext H
  subst j
  have hx : x.val < g i.val := x.isLt
  have hy : y.val < g i.val := y.isLt
  have hg : g i.val ≤ 1 := h i
  have hxy : x=y := Fin.ext (by omega)
  subst y
  rfl

set_option maxHeartbeats 2500000 in
theorem local_head (hT : NormalizedOvermark) (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*n+1) (hm : 2*n+1 ≤ m)
    (hr : Nat.card (Points g)=expected (2*n+1) m)
    (hg : HeadGate b g (2*n+1) m) :
    ∃ v : P (Fin (2*n+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        OddPairScheduleRealization.block (owner b g) Sigma.fst
        (code (Points g)) 0).map (eval v)).mulVec := by
  classical
  let a := 2*n+1
  let r := expected a m
  let k := EvenScheduleRealization.k b g 0
  let B := EvenScheduleRealization.B b g 0
  let S := EvenScheduleRealization.Sout b g 0
  let d := k-m
  let E := r-B-k
  let O := OutGroup b g 0
  let L (j : O) := g j.val
  have hk : m ≤ k := hg.own_ge
  have hkd : m+d=k := by dsimp [d]; omega
  have htotal : k+B ≤ r := hg.total
  have hE : m+d+E=r-B := by dsimp [E]; omega
  have hE' : d+E=r-B-m := by omega
  have hcardOwn : Fintype.card (Own b g 0)=k := Nat.card_eq_fintype_card.symm
  have hcardExt : Fintype.card (Rest b g 0)=E := by
    rw [← Nat.card_eq_fintype_card,count_partition b g 0,hr]
    change r-k-B=r-B-k
    omega
  let ek : Marks m d ≃ Own b g 0 := Fintype.equivOfCardEq (by
    simp only [Marks,Fintype.card_sum,Fintype.card_fin,hcardOwn,hkd])
  let ee : Fin E ≃ Rest b g 0 := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcardExt])
  let label : TripleHeadRealization.Labels m d E L ≃ Points g :=
    (ek.sumCongr (ee.sumCongr (Equiv.refl (Σ j : O,Fin (L j))))).trans
      (partition b g 0)
  have hown (p : Marks m d) : owner b g (TripleHeadRealization.own L label p)=0 :=
    own_owner b g 0 (ek p)
  have hout (o : O) (j : Fin (L o)) :
      owner b g (TripleHeadRealization.outgoingLabel L label o j)=1 :=
    out_owner b g 0 ⟨o,j⟩
  have hgroup (o : O) (i j : Fin (L o)) :
      (TripleHeadRealization.outgoingLabel L label o i).1=
        (TripleHeadRealization.outgoingLabel L label o j).1 := rfl
  have hinj : Function.Injective (Sigma.fst ∘ TripleHeadRealization.own L label) := by
    intro p q h
    apply ek.injective
    apply own_group_injective b g hg.singleton
    exact h
  have hcardOut : Fintype.card (Σ j : O, Fin (L j))=B :=
    Nat.card_eq_fintype_card.symm
  have hB : GroupedScheduleCapacity.outgoingCount L=B := by
    rw [← hcardOut,Fintype.card_sigma]
    simp only [GroupedScheduleCapacity.outgoingCount,Fintype.card_fin]
  have hS : GroupedScheduleCapacity.carry L=S := rfl
  obtain ⟨s,t,hgood,u,hu⟩ := hT m d E (by omega) (by rw [hkd]; exact hg.own_le)
  have hRank : 3*m*m-(3*B+S) ≤ (partialMapData s t u).rank := by
    apply (rank_target a m k B S htotal hg.carry
      (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).1).trans
    simpa only [hkd,E,r] using hu
  have hdet : ∃ (w : Param m d E → ℂ) (y z : ∀ o,Fin (L o) → Fin m → ℂ),
      ∀ F : TripleOwnConormal.Tensor (Fin m),
        GroupedCollisionGlue.Conormal (ownX s t w) (ownY w) (ownZ w) F →
        TripleMinrankOpen.Radial (ext w) F →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
    rcases hg.gate with hz|⟨G₀,H,hG,hneed,hgate⟩
    · change B=0 at hz
      have hzero : ∀ o,L o=0 := by
        intro o
        have hle := Finset.single_le_sum (f:=L) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ o)
        change L o ≤ GroupedScheduleCapacity.outgoingCount L at hle
        rw [hB,hz] at hle
        omega
      have hSzero : S=0 := by
        rw [← hS]
        simp [GroupedScheduleCapacity.carry,hzero]
      have hfull : 3*m*m ≤ (partialMapData s t u).rank := by
        simpa [hz,hSzero] using hRank
      exact ⟨u,fun _ _ _ => 0,fun _ _ _ => 0,
        fun F ho hp _ => terminal s t u hfull F ho hp⟩
    · obtain ⟨hH,hHm,hbudget,hdisj⟩ := hgate
      change 3*m+2 ≤ r-B at hbudget
      change H*(2*m-H) ≤ r-B ∨
        TripleLowRankCover.budget m H ≤ 2*(r-B-m) ∨
        (4*m-4 ≤ r-B ∧ TripleLowRankCover.budget m H ≤ 3*(r-B-m)) at hdisj
      exact detector s t hgood (by omega) L G₀ B S H hG hB hS
        ⟨u,hRank⟩ hH (by omega) hneed (by rw [hE]; exact hbudget)
        (by simpa only [hE,hE'] using hdisj)
  obtain ⟨w,y,z,hw⟩ := hdet
  exact TripleHeadRealization.realize OddPairScheduleRealization.block
    (owner b g) Sigma.fst (code (Points g)) (OddPairScheduleRealization.head (by omega))
    L label hown hout hgroup (code_injective _) hinj s t w y z hw

open EvenCountSchedule in
theorem numeric_head (C : Counts n) (m : ℕ) (hn : 0 < n) (G₀ H : ℕ)
    (h : OddCountSchedule.headNumeric C m ⟨0,hn⟩ G₀ H) :
    HeadGate (EvenCountSchedule.owner C) (size C) (2*n+1) m := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨hk,_⟩ := own_counts C i
  obtain ⟨hb,ht⟩ := out_counts C i
  obtain ⟨hmin,hmax,hfit,hB,hin,hout,hcarry,hgate⟩ := h
  refine ⟨by rw [← show i.val=0 from rfl,hk]; exact hmin,
    by rw [← show i.val=0 from rfl,hk]; exact hmax,
    by rw [← show i.val=0 from rfl,hk,hb]; exact hfit,
    by rw [← show i.val=0 from rfl,hb]; exact hB,
    own_bound C i 1 hin,?_,?_⟩
  · rw [← show i.val=0 from rfl,hk,ht]
    exact hcarry
  · rw [← show i.val=0 from rfl,hb]
    rcases hgate with h0|⟨hneed,hg⟩
    · exact Or.inl h0
    · exact Or.inr ⟨G₀,H,out_bound C i G₀ hout,hneed,hg⟩

/-- Endpoint for every finite arithmetic schedule already emitted.
Only the global normalized overmark rank theorem is an extra premise. -/
theorem bounded_of_valid (hT : NormalizedOvermark) (s m : ℕ) (hs : 0 < s)
    (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : OddCountSchedule.Valid s m hs rows) :
    BoundedSquare (2*s+1) m := by
  classical
  let C := EvenCountSchedule.counts s rows
  have hr := h.1
  have hhead := h.2.1
  have hcard : Nat.card (Points (EvenCountSchedule.size C))=expected (2*s+1) m := by
    rw [EvenCountSchedule.total_count]
    exact hr
  apply OddCountSchedule.bounded_of_valid_head s m hs ha hm rows
    h
  exact local_head hT (EvenCountSchedule.owner C) (EvenCountSchedule.size C) m ha hm hcard
    (numeric_head C m hs _ _ hhead)


end ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration

end

