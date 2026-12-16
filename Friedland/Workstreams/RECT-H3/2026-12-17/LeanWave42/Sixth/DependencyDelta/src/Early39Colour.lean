import Early39Cross
import Early39Joint

/-!
A multicolour pivot theorem. The own-colour scalar is already
zero by the local annihilator condition. Insert a diagonal
identity in the sparse test matrix on these coordinates only:
the corresponding equations are identically zero, so do not
alter the actual row system. Other coordinates are read using
one genuine replacement chart. All pivots and all colours use
the same sparse row matrix and one ambient specialization.
-/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split Pivot MvPolynomial
noncomputable section
variable {I B A H P : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype H] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq H]
variable {d : ℕ} {p : B ⊕ A → Fin (d+1)} {v : B ⊕ A → ℂ}
variable {r : Fin (d+1) → B} {w : Fin (d+1) → ℂ}

set_option maxHeartbeats 600000 in
theorem dyed (e : H → I ↪ B) (u : P → B)
    (hu : ∀ i j t, e i j≠u t)
    (hv : Function.Injective v)
    (he : ∀ i, Simultaneous (realMarks (e i) A) p v w)
    (a : Fin (d+1) → P ↪ H)
    (hd : ∀ (g : Fin (d+1)) (t : P), p (.inl (u t))≠g → ∃ k, p (.inl (e (a g t) k))=g ∧
        Function.Injective ((chart (realMarks
          (replace (e (a g t)) k (u t) (fun j => hu _ j t)) A) p v g).map
            (eval w)).mulVec) :
    ∃ M : H → P → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      GaleDirect (tag (fun i j => .inl (e i j)) (fun t => .inl (u t)))
      (wt M) (left p r v w) (right p r) := by
  classical
  have ht (g : Fin (d+1)) (t : P) :
      ∃ φ : Module.Dual ℂ (Jet p g), p (.inl (u t))≠g →
        φ (jet p v w g (u t))=1 ∧
        ∀ j, p (.inl (e (a g t) j))≠g →
          φ (jet p v w g (e (a g t) j))=0 := by
    by_cases h : p (.inl (u t))=g
    · exact ⟨0,fun h' => False.elim (h' h)⟩
    obtain ⟨k,hk,hi⟩ := hd g t h
    obtain ⟨φ,hφ⟩ := detector p v w _ k (u t) (fun j => hu _ j t) g hk h hi
    exact ⟨φ,fun _ => hφ⟩
  choose φ hφ using ht
  let K (g : Fin (d+1)) (i j : P) : ℂ :=
    if p (.inl (u i))=g then (if i=j then 1 else 0)
    else φ g i (jet p v w g (u j))
  have hK (g : Fin (d+1)) (i : P) : K g i i=1 := by
    by_cases hn : p (.inl (u i))=g
    · unfold K;rw [if_pos hn,if_pos rfl]
    · unfold K;rw [if_neg hn];exact (hφ g i hn).1
  obtain ⟨M,hsparse,hM⟩ := sparse_weights a K hK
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
    apply hM g (fun k => Y k (r g) none) _ j
    intro i
    by_cases hn : p (.inl (u i))=g
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hi : i=k
      · subst k
        simp only [zero_at (hY i) hn,zero_mul,mul_zero]
      · simp only [K,if_pos hn,if_neg hi,mul_zero]
    · simpa only [K,if_neg hn] using read_many (e (a g i)) u hv g (φ g i) (hφ g i hn).2
        (V (a g i)) (hV (a g i)) Y hY (M (a g i)) (hsum (a g i))
  rcases t with ⟨i,j⟩|l
  · apply direct_at (r:=r) hv (he i) (V i) (hV i) _ j
    intro b l
    simpa only [hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using hsum i b l
  · exact hz l

#print axioms dyed
end
end RectangularH3.AxisGraph.Many

namespace RectangularH3.AxisGraph.Many
open Nodal Gale Pivot Split
noncomputable section
variable {B A : Type} [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B]
variable {d u h q : ℕ}

set_option maxHeartbeats 600000 in
theorem dyed_chart (e : Fin h → Fin (q+1) ↪ B) (y : Fin u → B)
    (he : ∀ i j t, e i j≠y t) (p : B ⊕ A → Fin (d+1))
    (a : Fin (d+1) → Fin u ↪ Fin h)
    (ha : ∀ g t, p (.inl (y t))≠g → ∃ j, p (.inl (e (a g t) j))=g)
    (hc : ∀ t : Fin (q+1) ↪ B, Capacity (realMarks t A) p)
    (r : Fin (d+1) → B) :
    ∃ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      ∃ x : Label p r → Row A → ℂ, ∃ z : Label p r → B → ℂ,
        GaleDirect (tag (fun i j => .inl (e i j)) (fun t => .inl (y t)))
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
      GaleDirect (tag (fun i j => .inl (e i j)) (fun t => .inl (y t)))
        (wt M) (left p r v w) (right p r) := by
    refine dyed e y he hv (fun i => hw (e i)) a ?_
    intro g t hn
    obtain ⟨k,hk⟩ := ha g t hn
    exact ⟨k,hk,hA (replace (e (a g t)) k (y t) (fun j => he _ j t)) g⟩
  obtain ⟨M,hsparse,hM⟩ := hz'
  exact ⟨M,hsparse,left p r v w,right p r,hM⟩

#print axioms dyed_chart
end
end RectangularH3.AxisGraph.Many

/-!
Coloured incidence when s=q+1< d. Give one distinct omitted
colour to each pivot. The interval of length d owned by that
pivot carries every other colour, in order. A private row sees
a segment of length s< d; its colours remain distinct even across
the seam between two consecutive pivot intervals.
-/
namespace RectangularH3.AxisGraph.Many
noncomputable section
variable {b x q d h u s : ℕ}

abbrev Tones (d u : ℕ) := Fin (d+1) ⊕ Fin u

theorem painted_slots (hq : 2≤ q) (hu : u≤ d+1) (hn : d+1+u≤ b)
    (hL : (d+1)*q≤ b+x) :
    ∃ l : Tones d u ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin (d+1),
      (∀ g, p (.inl (l (.inl g))) = g) ∧
      (∀ t, p (.inl (l (.inr t))) = Fin.castLE hu t) ∧
      ∀ t : Fin (q+1) ↪ Fin b, Capacity (realMarks t (Fin x)) p := by
  classical
  let D := Fin (d+1) × Fin q
  let Q := Fin b ⊕ Fin x
  let w : Tones d u ↪ D :=
    ⟨Sum.elim (fun g => (g,⟨0,by omega⟩))
      (fun t => (Fin.castLE hu t,⟨1,by omega⟩)), by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (congrArg Prod.fst h)
      · exact False.elim (Nat.zero_ne_one (congrArg (fun z : D => z.2.val) h))
      · exact False.elim (Nat.zero_ne_one (congrArg (fun z : D => z.2.val) h.symm))
      · exact congrArg Sum.inr (Fin.ext (congrArg (fun z : D => z.1.val) h))⟩
  obtain ⟨l⟩ : Nonempty (Tones d u ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Tones] using hn)
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [D,Q] using hL)
  let l' := realMarks l (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w) l'
    (e.injective.comp w.injective) l'.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin (d+1) := Function.extend z Prod.fst (fun _ => 0)
  have he (t : D) : p (z t) = t.1 := hz.extend_apply _ _ _
  have hm (i : Tones d u) : p (l' i) = (w i).1 := by
    rw [← hσ]
    exact he _
  refine ⟨l,p,fun g => hm (.inl g),fun t => hm (.inr t),?_⟩
  intro t j
  let T := realMarks t (Fin x)
  let eK : Fin q ↪ Slots p j :=
    ⟨fun k => ⟨z (j,k),he _⟩,fun _ _ h => congrArg Prod.snd (hz (congrArg Subtype.val h))⟩
  have h1 := Fintype.card_le_of_embedding eK
  rw [Fintype.card_fin] at h1
  have h3 := Fintype.card_subtype_compl (fun i : Fin (q+1) => p (T i)=j)
  rw [Fintype.card_fin] at h3
  change Fintype.card (Outside T p j) ≤ _
  exact h3.trans_le (by omega)

/-- Skip position t in interval t of length d. -/
def rainbow (hd : 0< d) (n : ℕ) : Fin (d+1) :=
  ⟨n%d + if n%d< n/d then 0 else 1,by have := Nat.mod_lt n hd;split <;> omega⟩

theorem rainbow_close (hd : 0< d) {n m : ℕ} (h : n< m) (hf : m+1< n+d) :
    rainbow hd n ≠ rainbow hd m := by
  intro he
  have hc := congrArg Fin.val he
  simp only [rainbow] at hc
  have hn := Nat.mod_add_div n d
  have hm := Nat.mod_add_div m d
  have hle : n/d≤ m/d := Nat.div_le_div_right h.le
  rcases hle.eq_or_lt with ht|ht
  · rw [ht] at hn hc
    split at hc <;> split at hc <;> omega
  have hw := Nat.mul_le_mul_left d (Nat.succ_le_of_lt ht)
  rw [Nat.mul_succ] at hw
  split at hc <;> split at hc <;> omega

def inverse_tone (hd : 0< d) (g : Fin (d+1)) (t : Fin u) : Fin d :=
  ⟨if g.val< t.val then min g.val (d-1) else g.val-1,by split <;> omega⟩

/-- A pivot already completed by this row cannot occur later. -/
def Finished (d s : ℕ) (M : Fin h → Fin u → ℂ) : Prop :=
  ∀ (i : Fin h) (t : Fin u), d*(t.val+1)≤ i.val*s → M i t=0

set_option maxHeartbeats 600000 in
theorem painted_rows (hs : 0< s) (hd : s< d) (hu : u≤ d+1) (hdeal : d*u≤ h*s) :
    ∃ e : Fin h → Fin s ↪ Fin (d+1), ∃ a : Fin (d+1) → Fin u ↪ Fin h,
    (∀ g t, Fin.castLE hu t≠g → ∃ j, e (a g t) j=g) ∧
    ∀ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) → Seamed M ∧ Finished d s M := by
  have hd' := hs.trans hd
  obtain ⟨_,m,_,hm⟩ := straight hs hd.le hdeal
  let e (i : Fin h) : Fin s ↪ Fin (d+1) :=
    ⟨fun j => rainbow hd' (i.val*s+j.val),by
      intro j k eq
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · exact rainbow_close hd' (by omega : i.val*s+j.val< i.val*s+k.val) (by omega) eq
      · exact rainbow_close hd' (by omega : i.val*s+k.val< i.val*s+j.val) (by omega) eq.symm⟩
  let n (g : Fin (d+1)) (t : Fin u) := (inverse_tone hd' g t).val+d*t.val
  have step (g : Fin (d+1)) (j k : Fin u) (hjk : j.val< k.val) : n g j+s≤ n g k := by
    have hw := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hjk)
    rw [Nat.mul_succ] at hw
    simp only [n,inverse_tone]
    split <;> split <;> omega
  let a (g : Fin (d+1)) : Fin u ↪ Fin h :=
    ⟨fun t => m (inverse_tone hd' g t) t,by
      intro j k he
      have hdiv := congrArg Fin.val he
      rw [hm,hm] at hdiv
      change n g j/s=n g k/s at hdiv
      have hw := Nat.mod_add_div (n g j) s
      have hz := Nat.mod_add_div (n g k) s
      have hj := Nat.mod_lt (n g j) hs
      have hk := Nat.mod_lt (n g k) hs
      rw [hdiv] at hw
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · have := step g j k hlt
        omega
      · have := step g k j hgt
        omega⟩
  refine ⟨e,a,?_,?_⟩
  · intro g t hne
    have hne' : t.val≠g.val := fun he => hne (Fin.ext he)
    refine ⟨⟨n g t%s,Nat.mod_lt _ hs⟩,?_⟩
    have hk : (a g t).val=n g t/s := hm _ _
    change rainbow hd' ((a g t).val*s+n g t%s)=g
    rw [hk,Nat.mul_comm (n g t/s),Nat.add_comm (s*(n g t/s)),Nat.mod_add_div]
    have hi := (inverse_tone hd' g t).isLt
    apply Fin.ext
    simp only [rainbow,n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ hd',Nat.div_eq_of_lt hi,zero_add]
    simp only [inverse_tone]
    split_ifs <;> omega
  · intro M hM
    have hh : ∀ i j, (∀ g, m g j≠i) → M i j=0 :=
      fun i j h => hM i j (fun g => h (inverse_tone hd' g j))
    refine ⟨cuttable hs hd' m hm M hh,?_⟩
    intro i t hi
    apply hh
    intro g he
    have ht : (m g t).val< i.val := by
      rw [hm,Nat.div_lt_iff_lt_mul hs]
      rw [Nat.mul_succ] at hi
      omega
    rw [he] at ht
    omega

#print axioms painted_slots
#print axioms painted_rows
end
end RectangularH3.AxisGraph.Many
