import DoubleThree43

/-! Keep enough independent, unmarked columns in each directional
quotient. The auxiliary spanning property can be enforced on a specified
sublist without changing the slopes in the completed derivative tests. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open scoped BigOperators
variable {b h l m r c : ℕ}

theorem vectors (T : Vec r) (V : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (H : Present b l T V S E) (ι : Fin l ↪ Fin m) (κ : Fin l ↪ Fin h) :
    ∃ (y : Team m b) (Y : Team r b) (B : Team h b) (z : Team m l) (Z : Team h l),
      Law T V S E y Y B z 0 Z ∧ Function.Surjective (synth (z ∘ ι)) ∧
        Function.Surjective (synth (Z ∘ κ)) := by
  obtain ⟨y,Y,B,z,Z,G⟩ := H
  let M := fun q : Team m l × Team h l => Law T V S E y Y B q.1 0 q.2
  have hM : Regular M := by
    intro x x' hx
    have h := third_law T V S E y Y B x.1 0 x.2 x'.1 0 x'.2 0 (by simpa [line] using hx)
    exact h.mono fun q hq => by
      rw [show line (q ()) (0 : Team r l) 0=0 by simp [line]] at hq
      exact hq
  let g : Bool → Team m l × Team h l → Team l l :=
    fun i x => if i then x.1 ∘ ι else x.2 ∘ κ
  have h₀ (i : Bool) : ∃ q,Function.Surjective (synth (g i q)) := by
    obtain ⟨e,he⟩ := synth_exists (le_refl l)
    have lift (n : ℕ) (f : Fin l ↪ Fin n) : ∃ x : Team n l,x ∘ f=e :=
      ⟨Function.extend f e 0,funext fun j => f.injective.extend_apply _ _ j⟩
    obtain ⟨v,hv⟩ := lift _ ι
    obtain ⟨w,hw⟩ := lift _ κ
    refine ⟨(v,w),?_⟩
    cases i <;> simpa [g,hv,hw] using he
  have h₁ (i : Bool) (x x') (e : ℂ) (v) : synth (g i (line e x x')) v=
      synth (g i x) v+e • ((synth (g i x')-synth (g i x)) v) := by
    cases i
    · exact synth_line (x.2 ∘ κ) (x'.2 ∘ κ) e v
    exact synth_line (x.1 ∘ ι) (x'.1 ∘ ι) e v
  obtain ⟨x,hx,hs⟩ := force_all hM ⟨(z,Z),G⟩ (fun i q => synth (g i q)) h₁ h₀
  exact ⟨y,Y,B,x.1,x.2,hx,hs true,hs false⟩

theorem extra {T : Vec r} {V : Rate m} {S : Finset (Fin h)} {E : Rate h}
    {y : Team m b} {Y : Team r b} {B : Team h b} {z : Team m c}
    {W : Team r c} {Z Z' : Team h c}
    (H : Law T V S E y Y B z W Z)
    (hs : ∀ i,Z' i=Z i ∨ ∃ j,Z' i=Z i+W j) :
    Law T V S E y Y B z W Z' := by
  intro f g A M h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have he (F : Team c b) (h0 : ∀ i p,sample (W i) p F=0) (i : Fin h) (p : Vec b) :
      sample (Z i) p F=sample (Z' i) p F := by
    rcases hs i with hi|⟨j,hj⟩
    · rw [hi]
    rw [hj,show sample (Z i+W j) p F=sample (Z i) p F+sample (W j) p F by
      simp [sample,add_mul,Finset.sum_add_distrib],h0,add_zero]
  have hf := he f (fun i p => (h₇ i p).1)
  have hg := he g (fun i p => (h₇ i p).2)
  exact H f g A M h₁ h₂ h₃ h₄
    (fun i => by rw [hf,hg];exact h₅ i)
    (fun i j => by rw [hf];exact h₆ i j) h₇

variable (S : Finset (Fin h)) (T : Finset (Fin m))
abbrev Sender (l : ℕ) := ((Fin l ⊕ ↥T) ↪ {i : Fin h // i∉S}) ×
  {u : Fin (l+1) ↪ Fin h // T.Nonempty → ∀ i,u i∉S}
abbrev Chord (l : ℕ) := ↥T → Vec l × Vec (l+1)

/-- The spare sublist is used only if there is a marked B label.
When the second transfer is empty, it may reuse the marked H indices. -/
theorem surplus_if (hi : l+T.card+S.card≤h) (hl : l+1≤h)
    (hj : T.Nonempty → l+1+S.card≤h) :
    Nonempty (Sender S T l) := by
  have hm : Fintype.card {i : Fin h // i∉S}=h-S.card := by
    rw [Fintype.card_subtype_compl]
    simp
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin l ⊕ ↥T)
    (β:={i : Fin h // i∉S}) (by rw [hm,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe];omega)
  by_cases ht : T.Nonempty
  · have hh := hj ht
    obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (l+1))
      (β:={i : Fin h // i∉S}) (by rw [hm,Fintype.card_fin];omega)
    exact ⟨x,⟨fun i => (y i).val,fun _ _ eq => y.injective (Subtype.ext eq)⟩,
      fun _ i => (y i).property⟩
  exact ⟨x,Fin.castLEEmb hl,fun h => (ht h).elim⟩

theorem surplus (hi : l+T.card+S.card≤h) (hj : l+1+S.card≤h) :
    Nonempty (Sender S T l) :=
  surplus_if S T hi (by omega) (fun _ => hj)

variable (ρ : Sender S T l)

def first : Fin l ↪ Fin h :=
  ⟨fun i => (ρ.1 (.inl i)).val,fun _ _ h => Sum.inl.inj (ρ.1.injective (Subtype.ext h))⟩
def rest : ↥T ↪ Fin h :=
  ⟨fun i => (ρ.1 (.inr i)).val,fun _ _ h => Sum.inr.inj (ρ.1.injective (Subtype.ext h))⟩

def other : Fin (l+1) ↪ Fin h :=
  ρ.2.val

theorem disjoint (i : Fin l) (j : ↥T) : first S T ρ i≠rest S T ρ j :=
  by
    intro h
    have he : (Sum.inl i : Fin l ⊕ ↥T) = Sum.inr j := ρ.1.injective (Subtype.ext h)
    cases he

def reserve {a : ℕ} (e : Fin m ⊕ Fin a ≃ Fin c) (Z : Team h a) (i : Fin h) : Vec c :=
  push e (Z i)+Function.extend (rest S T ρ) (fun j => axis (e (.inl j.val))) 0 i

theorem reserve_eq {a : ℕ} (e : Fin m ⊕ Fin a ≃ Fin c) (Z : Team h a) (i : Fin h) :
    reserve S T ρ e Z i=push e (Z i) ∨
      ∃ j,reserve S T ρ e Z i=push e (Z i)+axis (e (.inl j)) := by
  classical
  by_cases h : ∃ j,rest S T ρ j=i
  · obtain ⟨j,rfl⟩ := h
    exact Or.inr ⟨j.val,by rw [reserve,(rest S T ρ).injective.extend_apply]⟩
  exact Or.inl (by rw [reserve,Function.extend_apply' _ _ _ h];simp)

#print axioms vectors
#print axioms extra
#print axioms surplus_if
#print axioms surplus
#print axioms reserve_eq
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57


/-! Realize the second marked edge in the span of *unmarked* H labels.
The nonzero coefficient on its private H label carries the reserved
owner column, while a spanning sublist corrects its quotient projection. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open scoped BigOperators
variable {h l m c : ℕ}
variable (S : Finset (Fin h)) (T : Finset (Fin m)) (ρ : Sender S T l)
variable (β : Chord T l)

def bridge (i : Fin m) (j : Fin h) : ℂ :=
  if hi : i∈T then
    (if j=rest S T ρ ⟨i,hi⟩ then 1 else 0) +
      (∑ k,if j=first S T ρ k then (β ⟨i,hi⟩).1 k else 0) +
      (∑ k,if j=other S T ρ k then (β ⟨i,hi⟩).2 k else 0)
  else 0

theorem expansion (H : Team h c) (i : Fin m) (hi : i∈T) :
    (∑ j,bridge S T ρ β i j • H j)=
      H (rest S T ρ ⟨i,hi⟩) + synth (H ∘ first S T ρ) (β ⟨i,hi⟩).1 +
      synth (H ∘ other S T ρ) (β ⟨i,hi⟩).2 := by
  simp only [bridge,dif_pos hi,add_smul,Finset.sum_smul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin h)) (t:=Finset.univ (α:=Fin l)),
    Finset.sum_comm (s:=Finset.univ (α:=Fin h)) (t:=Finset.univ (α:=Fin (l+1)))]
  simp [ite_smul,synth]

theorem unchanged {a : ℕ} (α : Team h a) (A : Team a c) (H : Team h c) (B : Team m c)
    (e f : ℂ) :
    shifted T (bridge S T ρ β) (shifted S α A H e) B f=
      shifted T (bridge S T ρ β) H B f := by
  have hx (i : Fin l ⊕ ↥T) : shifted S α A H e (ρ.1 i).val=H (ρ.1 i).val := by
    rw [shifted,if_neg (ρ.1 i).property]
  have he : shifted S α A H e ∘ first S T ρ=H ∘ first S T ρ :=
    funext (fun i => hx (.inl i))
  funext i
  by_cases hi : i∈T
  · have he' : shifted S α A H e ∘ other S T ρ=H ∘ other S T ρ := by
      funext j
      exact if_neg (ρ.2.property ⟨i,hi⟩ j)
    rw [shifted,if_pos hi]
    conv_rhs => rw [shifted,if_pos hi]
    rw [expansion S T ρ β _ i hi,expansion S T ρ β H i hi,he,he',
      show shifted S α A H e (rest S T ρ ⟨i,hi⟩)=H (rest S T ρ ⟨i,hi⟩) from hx (.inr ⟨i,hi⟩)]
  rw [shifted,if_neg hi,shifted,if_neg hi]

variable {a p : ℕ} (e : Fin p ⊕ Fin a ≃ Fin c) (z : Team h a)

theorem push_synth {r : ℕ} (u : Fin r ↪ Fin h) (x : Vec r) :
    synth ((fun i => push e (z i)) ∘ u) x =
      push e (synth (z ∘ u) x) := by
  funext i
  obtain ⟨p|p,rfl⟩ := e.surjective i <;>
    simp [synth,push,Finset.sum_apply]

theorem push_add (x X : Vec a) : push e (x+X)=push e x+push e X := by
  funext i
  obtain ⟨p|p,rfl⟩ := e.surjective i <;> simp [push]

theorem left (Z : Team m a) (hz : Function.Surjective (synth (z ∘ other S T ρ))) :
    ∃ β : Chord T l, shifted T (bridge S T ρ β) (fun i => push e (z i))
      (fun i => push e (Z i)) 0=(fun i => push e (Z i)) := by
  choose aa ha using fun i : ↥T => hz (Z i.val-z (rest S T ρ i))
  refine ⟨fun i => (0,aa i),?_⟩
  funext i
  by_cases hi : i∈T
  · rw [shifted,if_pos hi,zero_smul,add_zero,expansion _ _ _ _ _ _ hi,
      map_zero,add_zero,push_synth,←push_add,ha,add_sub_cancel]
  simp only [shifted,if_neg hi]

variable (eB : Fin m ⊕ Fin a ≃ Fin c)

theorem right (hz : Function.Surjective (synth (z ∘ first S T ρ))) :
    ∃ β : Chord T l,shifted T (bridge S T ρ β) (reserve S T ρ eB z)
      (fun i => axis (eB (.inl i))) 0=(fun i => axis (eB (.inl i))) := by
  choose aa ha using fun i : ↥T => hz (-z (rest S T ρ i))
  have he : reserve S T ρ eB z ∘ first S T ρ=(fun j => push eB (z j)) ∘ first S T ρ := by
    funext j
    have h : ¬∃ k,rest S T ρ k=first S T ρ j :=
      fun ⟨k,hk⟩ => disjoint S T ρ j k hk.symm
    simp only [Function.comp_apply,reserve,Function.extend_apply' _ _ _ h,Pi.zero_apply,add_zero]
  refine ⟨fun i => (aa i,0),?_⟩
  funext i
  by_cases hi : i∈T
  · rw [shifted,if_pos hi,zero_smul,add_zero,expansion _ _ _ _ _ _ hi,he,map_zero,add_zero,push_synth,ha,
      reserve,(rest S T ρ).injective.extend_apply,add_right_comm,←push_add,add_neg_cancel]
    have hzero : push eB (0 : Vec a)=0 := by
      funext j
      obtain ⟨p|p,rfl⟩ := eB.surjective j <;> simp [push]
    rw [hzero,zero_add]
  simp only [shifted,if_neg hi]

#print axioms unchanged
#print axioms left
#print axioms right
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
