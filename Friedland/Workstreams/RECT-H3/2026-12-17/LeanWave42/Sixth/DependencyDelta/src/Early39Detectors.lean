import AxisSplitWidth

/-! A dual detector on one colour. The pivot is inserted in place
of the private label of that colour. The available augmented chart
gives an actual linear functional, not a distinguishing placeholder. -/
namespace RectangularH3.AxisGraph.Many
open MvPolynomial Nodal Gale
noncomputable section
variable {I B A G : Type} [Fintype I] [Fintype B] [Fintype A] [DecidableEq I]
variable [DecidableEq A] [DecidableEq B] [DecidableEq G]
variable (p : B ⊕ A → G) (v : B ⊕ A → ℂ) (w : G → ℂ)

abbrev Jet (g : G) := Option (Slots p g) → ℂ

def jet (g : G) (b : B) : Jet p g
  | none => 1
  | some j => weight p v w j.val (.inl b)

def view (r : G → B) (g : G) (F : B → Row A → ℂ) : Jet p g
  | none => F (r g) none
  | some j => F (read p r j.val).1 (read p r j.val).2

omit [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B]
     [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem jet_col (e : I ↪ B) (g : G) (i : Outside (realMarks e A) p g) :
    ((chart (realMarks e A) p v g).map (eval w)).col i=jet p v w g (e i.val) := by
  funext t
  cases t with
  | none => simp [chart,jet]
  | some j =>
    change eval w (chart (realMarks e A) p v g (some j) i) = _
    simp [chart,jet,weight,realMarks,div_eq_mul_inv]
    rfl

omit [DecidableEq G] in
theorem view_eq {r : G → B} (hv : Function.Injective v)
    (g : G) {i : B} {F : B → Row A → ℂ}
    (hF : Ann (left p r v w) (right p r) (.inl i) F) :
    view p r g F = F (r g) none • jet p v w g i := by
  funext t
  cases t with
  | none => simp [view,jet]
  | some j =>
    simp only [view,Pi.smul_apply,smul_eq_mul,jet]
    rw [read_eq hv hF,j.property,mul_comm]

omit [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem detector (e : I ↪ B) (k : I) (u : B) (hu : ∀ i, e i≠u)
    (g : G) (hg : p (.inl (e k))=g) (hp : p (.inl u)≠g)
    (h : Function.Injective ((chart (realMarks (Split.replace e k u hu) A) p v g).map
      (eval w)).mulVec) :
    ∃ φ : Module.Dual ℂ (Jet p g), φ (jet p v w g u)=1 ∧
      ∀ j, p (.inl (e j))≠g → φ (jet p v w g (e j))=0 := by
  classical
  let f := Split.replace e k u hu
  let T := Outside (realMarks f A) p g
  let C := (chart (realMarks f A) p v g).map (eval w)
  have hk : f k=u := if_pos rfl
  let i : T := ⟨k, by change p (.inl (f k))≠g;rw [hk];exact hp⟩
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective C.mulVecLin
    (LinearMap.ker_eq_bot.mpr h)
  let φ : Module.Dual ℂ (Jet p g) := (LinearMap.proj i).comp L
  have ht (j : T) : φ (jet p v w g (f j.val)) = if i=j then 1 else 0 := by
    have he : L (C.mulVecLin (Pi.single j 1)) = Pi.single j 1 := DFunLike.congr_fun hL _
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,jet_col] at he
    change L _ i = _
    rw [he,Pi.single_apply]
  refine ⟨φ,?_,?_⟩
  · have hh := ht i
    change φ (jet p v w g (f k))=_ at hh
    rwa [hk,if_pos rfl] at hh
  · intro j hj
    have hne : j≠k := fun h => hj (h.symm ▸ hg)
    have hf : f j=e j := if_neg hne
    let t : T := ⟨j, by change p (.inl (f j))≠g;rw [hf];exact hj⟩
    have hh := ht t
    have hn : i≠t := fun h => hne (congrArg Subtype.val h.symm)
    change φ (jet p v w g (f j))=_ at hh
    rwa [hf,if_neg hn] at hh

#print axioms detector
end
end RectangularH3.AxisGraph.Many


/-! Read one actual relation through a single colour detector. -/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split
noncomputable section
variable {I B A G P : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype P]
variable [DecidableEq A] [DecidableEq B]
variable {p : B ⊕ A → G} {v : B ⊕ A → ℂ} {r : G → B} {w : G → ℂ}

theorem zero_at {F : B → Row A → ℂ} {i : B} {g : G}
    (hF : Ann (left p r v w) (right p r) (.inl i) F)
    (hi : p (.inl i)=g) : F (r g) none=0 := by
  subst g
  rw [← base_eq hF i]
  exact mark_zero hF _

theorem read_many (e : I ↪ B) (u : P → B)
    (hv : Function.Injective v) (g : G) (φ : Module.Dual ℂ (Jet p g))
    (hφ : ∀ i, p (.inl (e i))≠g → φ (jet p v w g (e i))=0)
    (V : I → B → Row A → ℂ)
    (hV : ∀ i, Ann (left p r v w) (right p r) (.inl (e i)) (V i))
    (F : P → B → Row A → ℂ)
    (hF : ∀ j, Ann (left p r v w) (right p r) (.inl (u j)) (F j))
    (M : P → ℂ) (hs : ∀ b a, (∑ i, V i b a)+(∑ j, M j*F j b a)=0) :
    ∑ j, M j * (F j (r g) none * φ (jet p v w g (u j)))=0 := by
  have hx : (∑ i, view p r g (V i))+(∑ j, M j • view p r g (F j))=0 := by
    funext t
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    cases t with
    | none => exact hs _ _
    | some j => exact hs _ _
  have ht : φ (∑ i, view p r g (V i))=0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [view_eq p v w hv _ (hV i),map_smul,smul_eq_mul]
    by_cases h : p (.inl (e i))=g
    · rw [zero_at (hV i) h,zero_mul]
    rw [hφ i h,mul_zero]
  have hy := congrArg φ hx
  rw [map_add,ht,zero_add,map_zero,map_sum] at hy
  refine Eq.trans ?_ hy
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,view_eq p v w hv _ (hF j),map_smul,smul_eq_mul,smul_eq_mul]

#print axioms read_many
end
end RectangularH3.AxisGraph.Many

/-!
Local diagonal witnesses can be entirely different for each colour.
Their common unknowns are a single matrix, one row per group. The
linear conditions on this matrix arise from extracted dual readings,
not from independence claims for arbitrary auxiliary subspaces.
-/
namespace RectangularH3.AxisGraph.Many
open MvPolynomial
noncomputable section

theorem weights {H P G : Type} [Fintype P] [Fintype G]
    (a : G → P ↪ H) (f : G → P → P → ℂ) (hf : ∀ g i, f g i i=1) :
    ∃ M : H → P → ℂ, ∀ g (z : P → ℂ),
      (∀ i, ∑ j, M (a g i) j * (z j * f g i j)=0) → ∀ j, z j=0 := by
  classical
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let W (g : G) : Matrix P P (MvPolynomial (H × P) ℂ) :=
    fun i j => X (a g i,j) * C (f g i j)
  have ho (g : G) : Contact.Generic (fun x : H × P → ℂ =>
      Function.Injective ((W g).map (eval x)).mulVec) := by
    apply Contact.generic_injective
    let one (t : H × P) : ℂ := if t.1=a g t.2 then 1 else 0
    refine ⟨one,?_⟩
    have h : (W g).map (eval one)=1 := by
      ext i j
      change eval one (W g i j)=_
      by_cases h : i=j
      · subst j
        simp [W,one,hf]
      · have hn : a g i≠a g j := fun he => h ((a g).injective he)
        simp [W,one,hn,h]
    rw [h]
    intro x y e
    simpa only [Matrix.one_mulVec] using e
  obtain ⟨x,hx⟩ := (Contact.generic_forall ho).nonempty
  refine ⟨fun i j => x (i,j),?_⟩
  intro g z h j
  have hz : ((W g).map (eval x)).mulVec z = ((W g).map (eval x)).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    simp only [Pi.zero_apply,Matrix.mulVec,dotProduct]
    refine Eq.trans ?_ (h i)
    apply Finset.sum_congr rfl
    intro k _
    change eval x (W g i k)*z k = _
    simp [W]
    ring
  exact congrFun (hx g hz) j

theorem sparse_weights {H P G : Type} [Fintype P] [Fintype G]
    (a : G → P ↪ H) (f : G → P → P → ℂ) (hf : ∀ g i, f g i i=1) :
    ∃ M : H → P → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      ∀ g (z : P → ℂ), (∀ i, ∑ j, M (a g i) j * (z j * f g i j)=0) → ∀ j, z j=0 := by
  classical
  let live (i : H) (j : P) := ∃ g, a g j=i
  obtain ⟨M,hM⟩ := weights a
    (fun g i j => if live (a g i) j then f g i j else 0)
    (fun g i => by rw [if_pos (show live (a g i) i from ⟨g,rfl⟩),hf])
  refine ⟨fun i j => if live i j then M i j else 0,?_,?_⟩
  · intro i j h
    have hn : ¬ live i j := fun ⟨g,he⟩ => h g he
    exact if_neg hn
  intro g z h
  apply hM g z
  intro i
  refine Eq.trans ?_ (h i)
  apply Finset.sum_congr rfl
  intro j _
  by_cases v : live (a g i) j <;> simp [v]

#print axioms weights
#print axioms sparse_weights
end
end RectangularH3.AxisGraph.Many

/-!
Overlapping chart with several pivots. Pivots are genuine distinct
labels of colour zero. At each nonzero colour it suffices to have
one injective assignment from pivots to detecting rows. Assignments
need not agree from one colour to another.
-/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split Pivot MvPolynomial
noncomputable section
variable {I B A H P : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype H] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq H]
variable {d : ℕ} {p : B ⊕ A → Fin (d+1)} {v : B ⊕ A → ℂ}
variable {r : Fin (d+1) → B} {w : Fin (d+1) → ℂ}

theorem ensemble (e : H → I ↪ B) (u : P → B)
    (hu : ∀ i j t, e i j≠u t) (hc : ∀ t, p (.inl (u t))=0)
    (hv : Function.Injective v)
    (he : ∀ i, Simultaneous (realMarks (e i) A) p v w)
    (a : Fin d → P ↪ H)
    (hd : ∀ (g : Fin d) (t : P), ∃ k, p (.inl (e (a g t) k))=g.succ ∧
        Function.Injective ((chart (realMarks
          (replace (e (a g t)) k (u t) (fun j => hu _ j t)) A) p v g.succ).map
            (eval w)).mulVec) :
    ∃ M : H → P → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      GaleDirect (tag (fun i j => .inl (e i j)) (fun t => .inl (u t)))
      (wt M) (left p r v w) (right p r) := by
  have ht (g : Fin d) (t : P) :
      ∃ φ : Module.Dual ℂ (Jet p g.succ), φ (jet p v w g.succ (u t))=1 ∧
        ∀ j, p (.inl (e (a g t) j))≠g.succ →
          φ (jet p v w g.succ (e (a g t) j))=0 := by
    obtain ⟨k,hk,hi⟩ := hd g t
    exact detector p v w _ k (u t) (fun j => hu _ j t) g.succ hk
      (by rw [hc];exact (Fin.succ_ne_zero _).symm) hi
  choose φ hφ hno using ht
  obtain ⟨M,hsparse,hM⟩ := sparse_weights a (fun g i j => φ g i (jet p v w g.succ (u j))) hφ
  refine ⟨M,hsparse,?_⟩
  intro F hF hs t
  let Y (j : P) := F (.inr j)
  let V (i : H) (j : I) := F (.inl (i,j))
  have hY (j : P) : Ann (left p r v w) (right p r) (.inl (u j)) (Y j) := hF (.inr j)
  have hV (i : H) (j : I) : Ann (left p r v w) (right p r) (.inl (e i j)) (V i j) :=
    hF (.inl (i,j))
  have hsum (i : H) (b : B) (l : Row A) : (∑ j, V i j b l)+(∑ j, M i j*Y j b l)=0 := by
    have h := hs i b l
    rw [wt_sum] at h
    exact h
  have hz (j : P) : Y j=0 := by
    apply ann_zero_of_base hv (hY j)
    intro g
    cases g using Fin.cases with
    | zero => exact zero_at (hY j) (hc j)
    | succ g =>
      apply hM g (fun k => Y k (r g.succ) none) _ j
      intro i
      exact read_many (e (a g i)) u hv g.succ (φ g i) (hno g i)
        (V (a g i)) (hV (a g i)) Y hY (M (a g i)) (hsum (a g i))
  rcases t with ⟨i,j⟩|l
  · apply direct_at (r:=r) hv (he i) (V i) (hV i) _ j
    intro b l
    simpa only [hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using hsum i b l
  · exact hz l

#print axioms ensemble
end
end RectangularH3.AxisGraph.Many
