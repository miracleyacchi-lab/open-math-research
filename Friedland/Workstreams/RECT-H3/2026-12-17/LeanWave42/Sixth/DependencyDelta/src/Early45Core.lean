import AxisGraphDirect
import Early39Colour
import Early39Detectors
import Mathlib.Data.Fintype.Sum

/-! A separate centre for each auxiliary edge.
An ordinary arm contributes only old coordinates. Each additional
axis contributes b−1 actual rank-one products. Its central coordinate
reads zero at ordinary marks, and an arbitrary prescribed colour at
a driver mark. No affine rescaling, limit or derivative is used. -/
namespace RectangularH3.AxisGraph.Many.Spatial
open Nodal
noncomputable section
variable {B A G Z : Type} [Fintype B] [Fintype A] [Fintype Z]
variable [DecidableEq B] [DecidableEq A] [DecidableEq Z]
variable (p : B ⊕ A → G) (r : G → B) (v : B ⊕ A → ℂ) (w : G → ℂ)
variable (θ : B) (τ : Z → B → Option G)

abbrev Rows (A Z : Type) := Row A ⊕ Z
abbrev Labels (Z : Type) := Label p r ⊕ Z × {j : B // j ≠ θ}

def X : Labels p r θ Z → Rows A Z → ℂ
  | .inl i, .inl a => left p r v w i a
  | .inl _, .inr _ => 0
  | .inr (k,j), .inl l =>
    if l=none then (τ k j.val).elim 0 (fun _ => -1) else 0
  | .inr (k,_), .inr l => if l=k then 1 else 0

def Y : Labels p r θ Z → B → ℂ
  | .inl i => right p r i
  | .inr (k,j) => fun l => atom j.val l - atom ((τ k j.val).elim θ r) l

def old (F : B → Rows A Z → ℂ) : B → Row A → ℂ := fun j a => F j (.inl a)

variable {p r v w θ τ} {i : B} {F : B → Rows A Z → ℂ}

abbrev Mark (p : B ⊕ A → G) (r : G → B) (v : B ⊕ A → ℂ) (w : G → ℂ)
    (θ : B) (τ : Z → B → Option G) (i : B) (F : B → Rows A Z → ℂ) :=
  Ann (X p r v w θ τ) (Y p r θ τ) (.inl (.inl i)) F

theorem ordinary (h : Mark p r v w θ τ i F) :
    Ann (left p r v w) (right p r) (.inl i) (old F) := by
  refine ⟨?_,fun l => h.2.1 (.inl l),?_⟩
  · intro q
    simpa [Fintype.sum_sum_type,X,Y,old] using h.1 (.inl q)
  · intro j
    simpa [Fintype.sum_sum_type,X,old] using h.2.2 j

theorem vanishes (h : Mark p r v w θ τ i F) (k : Z) : F i (.inr k)=0 := by
  simpa only [Y,right,atom_sum] using h.2.1 (.inr k)

theorem equation (h : Mark p r v w θ τ i F) (k : Z) (j : B) (hj : j ≠ θ) :
    F j (.inr k) + ((τ k j).elim 0 (fun _ => -1)) * F j (.inl none) =
    F ((τ k j).elim θ r) (.inr k) + ((τ k j).elim 0 (fun _ => -1)) *
      F ((τ k j).elim θ r) (.inl none) := by
  have he := h.1 (.inr (k,⟨j,hj⟩))
  simp only [Y,diff_sum] at he
  apply sub_eq_zero.mp
  simpa [Fintype.sum_sum_type,X,ite_mul,add_comm] using he

theorem anchored (h : Mark p r v w θ τ i F) (k : Z) (j : B) (hj : τ k j=none) :
    F j (.inr k)=F θ (.inr k) := by
  by_cases hex : j=θ
  · rw [hex]
  simpa [hj] using equation h k j hex

theorem driver (h : Mark p r v w θ τ i F) (k : Z) (g : G)
    (hθ : τ k θ=none) (hr : τ k (r g)=none) (hi : τ k i=some g) :
    F θ (.inr k)=old F (r g) none := by
  have ne : i≠θ := by intro he;rw [he,hθ] at hi;cases hi
  have hzero : F i (.inl none)=0 := mark_zero (ordinary h) _
  have ht := equation h k i ne
  simp only [hi,Option.elim_some,vanishes h,hzero,mul_zero,add_zero,anchored h k _ hr,
    neg_one_mul] at ht
  change _= F (r g) (.inl none)
  linear_combination -ht

theorem neutral (h : Mark p r v w θ τ i F) (k : Z) (hi : τ k i=none) :
    F θ (.inr k)=0 := (anchored h k i hi).symm.trans (vanishes h k)

theorem determined (h : Mark p r v w θ τ i F)
    (hθ : ∀ k, τ k θ=none) (hr : ∀ k g, τ k (r g)=none)
    (hz : old F=0) : F=0 := by
  have z (j : B) (l : Row A) : F j (.inl l)=0 := congrFun (congrFun hz j) l
  have t (k : Z) : F θ (.inr k)=0 := by
    cases hki : τ k i with
    | none => exact neutral h k hki
    | some g => exact (driver h k g (hθ k) (hr k g) hki).trans (z _ _)
  funext j l
  rcases l with l|k
  · exact z j l
  by_cases hj : j=θ
  · rw [hj];exact t k
  have he := equation h k j hj
  cases hk : τ k j with
  | none => exact (anchored h k j hk).trans (t k)
  | some g => simpa [hk,z,anchored h k (r g) (hr k g),t] using he

omit [DecidableEq A] [DecidableEq Z] in
theorem labels_card [Fintype G] (hr : ∀ g, p (.inl (r g))=g) (θ : B) (Z : Type) [Fintype Z] :
    Fintype.card (Labels p r θ Z)=Fintype.card B+(Fintype.card B-Fintype.card G)+
      (Fintype.card A+Fintype.card Z)*(Fintype.card B-1) := by
  have hh : Fintype.card {j : B // j≠θ}=Fintype.card B-1 := by
    refine (Fintype.card_subtype_compl (fun j => j=θ)).trans ?_
    simp
  rw [Fintype.card_sum,Fintype.card_prod,label_card p r hr,hh]
  ring

#print axioms driver
#print axioms determined
#print axioms labels_card
end
end RectangularH3.AxisGraph.Many.Spatial

/-! Replace one private label by the pivot in a Cauchy minor.
Only the coefficient of the replaced label must be zero. It
can vanish by a mixed slot rather than its own colour. -/
namespace RectangularH3.AxisGraph.Many
open MvPolynomial Nodal Gale Split
noncomputable section
variable {I B A G P : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype P]
variable [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq G]
variable (p : B ⊕ A → G) (v : B ⊕ A → ℂ) (w : G → ℂ)

omit [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem loose_detector (e : I ↪ B) (k : I) (u : B) (hu : ∀ i, e i≠u)
    (g : G) (hp : p (.inl u)≠g)
    (h : Function.Injective ((chart (realMarks (Split.replace e k u hu) A) p v g).map
      (eval w)).mulVec) :
    ∃ φ : Module.Dual ℂ (Jet p g), φ (jet p v w g u)=1 ∧
      ∀ j, j≠k → p (.inl (e j))≠g → φ (jet p v w g (e j))=0 := by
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
  · intro j hne hj
    have hf : f j=e j := if_neg hne
    let t : T := ⟨j, by change p (.inl (f j))≠g;rw [hf];exact hj⟩
    have hh := ht t
    have hn : i≠t := fun h => hne (congrArg Subtype.val h.symm)
    change φ (jet p v w g (f j))=_ at hh
    rwa [hf,if_neg hn] at hh

variable {p v w} {r : G → B}

omit [DecidableEq I] [DecidableEq G] in
theorem read_soft (k : I) (e : I ↪ B) (u : P → B)
    (hv : Function.Injective v) (g : G) (φ : Module.Dual ℂ (Jet p g))
    (hφ : ∀ i, i≠k → p (.inl (e i))≠g → φ (jet p v w g (e i))=0)
    (V : I → B → Row A → ℂ)
    (hV : ∀ i, Ann (left p r v w) (right p r) (.inl (e i)) (V i))
    (hk : V k (r g) none=0)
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
    by_cases he : i=k
    · subst i;rw [hk,zero_mul]
    rw [hφ i he h,mul_zero]
  have hy := congrArg φ hx
  rw [map_add,ht,zero_add,map_zero,map_sum] at hy
  refine Eq.trans ?_ hy
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,view_eq p v w hv _ (hF j),map_smul,smul_eq_mul,smul_eq_mul]


#print axioms loose_detector
#print axioms read_soft
end
end RectangularH3.AxisGraph.Many

/-! Detect a pivot either through a genuinely omitted private coefficient
or through one selected auxiliary coordinate in the same row relation. -/
namespace RectangularH3.AxisGraph.Many.Spatial
open MvPolynomial Nodal Gale Pivot Split
noncomputable section
variable {I B A H P Z G : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype H] [Fintype P]
variable [Fintype Z] [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq H]
variable [DecidableEq Z]
variable {d : ℕ} {p : B ⊕ A → G} {v : B ⊕ A → ℂ}
variable {r : G → B} {w : G → ℂ} {θ : B} {τ : Z → B → Option G}

def Free (p : B ⊕ A → G) (τ : Z → B → Option G)
    (e : I ↪ B) (k : I) (g : G) : Prop :=
  p (.inl (e k))=g ∨ ∃ z, τ z (e k)=some g ∧ ∀ j, j≠k → τ z (e j)=none

omit [DecidableEq I] in
theorem read_free (e : I ↪ B) (u : P → B)
    (hθ : ∀ z, τ z θ=none) (hr : ∀ z g, τ z (r g)=none) (hu : ∀ z t, τ z (u t)=none)
    (V : I → B → Rows A Z → ℂ) (U : P → B → Rows A Z → ℂ)
    (hV : ∀ j, Mark p r v w θ τ (e j) (V j)) (hU : ∀ t, Mark p r v w θ τ (u t) (U t))
    (M : P → ℂ) (hs : ∀ b a, (∑ j, V j b a)+(∑ t, M t*U t b a)=0)
    {k : I} {g : G} (hf : Free p τ e k g) :
    old (V k) (r g) none=0 := by
  classical
  rcases hf with hg|⟨z,hzg,hj⟩
  · exact zero_at (ordinary (hV k)) hg
  have h0 : ∑ t, M t*U t θ (.inr z)=0 := by
    apply Finset.sum_eq_zero
    intro t _
    rw [neutral (hU t) z (hu z t),mul_zero]
  have h1 : ∑ j, V j θ (.inr z)=V k θ (.inr z) := by
    apply Finset.sum_eq_single k
    · exact fun j _ h => neutral (hV j) z (hj j h)
    · simp
  have h := hs θ (.inr z)
  rw [h0,add_zero,h1,driver (hV k) z g (hθ z) (hr z g) hzg] at h
  exact h

variable {p' : B ⊕ A → Fin (d+1)} {r' : Fin (d+1) → B} {w' : Fin (d+1) → ℂ}
variable {τ' : Z → B → Option (Fin (d+1))}

set_option maxHeartbeats 900000 in
theorem signals (e : H → I ↪ B) (u : P → B)
    (hu : ∀ i j t, e i j≠u t)
    (hθ : ∀ z, τ' z θ=none) (hr : ∀ z g, τ' z (r' g)=none) (hn : ∀ z t, τ' z (u t)=none)
    (hv : Function.Injective v)
    (he : ∀ i, Simultaneous (realMarks (e i) A) p' v w')
    (a : Fin (d+1) → P ↪ H)
    (hd : ∀ (g : Fin (d+1)) (t : P), p' (.inl (u t))≠g →
        ∃ k, Free p' τ' (e (a g t)) k g ∧
        Function.Injective ((chart (realMarks
          (replace (e (a g t)) k (u t) (fun j => hu _ j t)) A) p' v g).map
            (eval w')).mulVec) :
    ∃ M : H → P → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      GaleDirect (tag (fun i j => .inl (.inl (e i j))) (fun t => .inl (.inl (u t))))
      (wt M) (X p' r' v w' θ τ') (Y p' r' θ τ') := by
  classical
  have ht (g : Fin (d+1)) (t : P) :
      ∃ φ : Module.Dual ℂ (Jet p' g), p' (.inl (u t))≠g →
        φ (jet p' v w' g (u t))=1 ∧
        ∃ k, Free p' τ' (e (a g t)) k g ∧
          ∀ j, j≠k → p' (.inl (e (a g t) j))≠g → φ (jet p' v w' g (e (a g t) j))=0 := by
    by_cases h : p' (.inl (u t))=g
    · exact ⟨0,fun h' => False.elim (h' h)⟩
    obtain ⟨k,hk,hi⟩ := hd g t h
    obtain ⟨φ,hφ⟩ := loose_detector p' v w' _ k (u t) (fun j => hu _ j t) g h hi
    exact ⟨φ,fun _ => ⟨hφ.1,k,hk,hφ.2⟩⟩
  choose φ hφ using ht
  let D (g : Fin (d+1)) (i j : P) : ℂ :=
    if p' (.inl (u i))=g then (if i=j then 1 else 0)
    else φ g i (jet p' v w' g (u j))
  have hD (g : Fin (d+1)) (i : P) : D g i i=1 := by
    by_cases h : p' (.inl (u i))=g
    · unfold D;rw [if_pos h,if_pos rfl]
    · unfold D;rw [if_neg h];exact (hφ g i h).1
  obtain ⟨M,hsparse,hM⟩ := sparse_weights a D hD
  refine ⟨M,hsparse,?_⟩
  intro F hF hs t
  let U (j : P) := F (.inr j)
  let V (i : H) (j : I) := F (.inl (i,j))
  have hU (j : P) : Mark p' r' v w' θ τ' (u j) (U j) := hF (.inr j)
  have hV (i : H) (j : I) : Mark p' r' v w' θ τ' (e i j) (V i j) := hF (.inl (i,j))
  have hsum (i : H) (b : B) (l : Rows A Z) :
      (∑ j, V i j b l)+(∑ j, M i j*U j b l)=0 := by
    have h := hs i b l
    rw [wt_sum] at h
    exact h
  have hz (j : P) : U j=0 := by
    apply determined (hU j) hθ hr
    apply ann_zero_of_base hv (ordinary (hU j))
    intro g
    apply hM g (fun k => old (U k) (r' g) none) _ j
    intro i
    by_cases hx : p' (.inl (u i))=g
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hi : i=k
      · subst k
        simp only [zero_at (ordinary (hU i)) hx,zero_mul,mul_zero]
      · simp only [D,if_pos hx,if_neg hi,mul_zero]
    · obtain ⟨k,hk,hh⟩ := (hφ g i hx).2
      have hh' := read_free _ _ hθ hr hn _ _ (hV (a g i)) hU _ (hsum (a g i)) hk
      simpa only [D,if_neg hx] using read_soft k (e (a g i)) u hv g (φ g i) hh
        (fun j => old (V (a g i) j)) (fun j => ordinary (hV _ j)) hh'
        (fun j => old (U j)) (fun j => ordinary (hU j)) (M (a g i))
        (fun b l => hsum (a g i) b (.inl l))
  rcases t with ⟨i,j⟩|l
  · apply determined (hV i j) hθ hr
    apply direct_at (r:=r') hv (he i) (fun m => old (V i m)) (fun m => ordinary (hV i m)) _ j
    intro b l
    simpa only [old,hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using
      hsum i b (.inl l)
  · exact hz l

#print axioms signals
end
end RectangularH3.AxisGraph.Many.Spatial

/-! A common chart specialization for all driver and ordinary tests. -/
namespace RectangularH3.AxisGraph.Many.Spatial
open Nodal Gale Pivot Split
noncomputable section
variable {B A Z : Type} [Fintype B] [Fintype A] [Fintype Z]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Z]
variable {d u h q : ℕ}

set_option maxHeartbeats 900000 in
theorem witness (e : Fin h → Fin (q+1) ↪ B) (y : Fin u → B)
    (he : ∀ i j t, e i j≠y t) (p : B ⊕ A → Fin (d+1))
    (a : Fin (d+1) → Fin u ↪ Fin h)
    (r : Fin (d+1) → B) (θ : B) (τ : Z → B → Option (Fin (d+1)))
    (hθ : ∀ z, τ z θ=none) (hr : ∀ z g, τ z (r g)=none) (hn : ∀ z t, τ z (y t)=none)
    (ha : ∀ g t, p (.inl (y t))≠g → ∃ j, Free p τ (e (a g t)) j g)
    (hc : ∀ t : Fin (q+1) ↪ B, Capacity (realMarks t A) p) :
    ∃ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      ∃ x : Labels p r θ Z → Rows A Z → ℂ, ∃ z : Labels p r θ Z → B → ℂ,
        GaleDirect (tag (fun i j => .inl (.inl (e i j))) (fun t => .inl (.inl (y t))))
          (wt M) x z := by
  classical
  let T := Fin (q+1) ↪ B
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let σ := Fintype.equivFin (B ⊕ A)
  let v (t : B ⊕ A) : ℂ := ((σ t).val+1 : ℕ)
  have hv : Function.Injective v := fun _ _ h =>
    σ.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hnv (j : B ⊕ A) : v j ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero _ (Nat.cast_injective (show ((σ j).val+1 : ℕ) = ((0 : ℕ) : ℂ) from
      h.trans Nat.cast_zero.symm))
  obtain ⟨w,hw,hA⟩ := ((Contact.generic_forall
    (fun t : T => generic_simultaneous _ _ v hv hnv (hc t))).and
      (Contact.generic_forall (fun t : T =>
        Contact.generic_forall (chart_open _ _ v hv hnv (hc t))))).nonempty
  have hz' : ∃ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      GaleDirect (tag (fun i j => .inl (.inl (e i j))) (fun t => .inl (.inl (y t))))
        (wt M) (X p r v w θ τ) (Y p r θ τ) := by
    refine signals e y he hθ hr hn hv (fun i => hw (e i)) a ?_
    intro g t hne
    obtain ⟨k,hk⟩ := ha g t hne
    exact ⟨k,hk,hA (replace (e (a g t)) k (y t) (fun j => he _ j t)) g⟩
  obtain ⟨M,hsparse,hM⟩ := hz'
  exact ⟨M,hsparse,X p r v w θ τ,Y p r θ τ,hM⟩

#print axioms witness
end
end RectangularH3.AxisGraph.Many.Spatial
