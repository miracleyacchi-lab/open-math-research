import MidColorReceiver

/-! The owner, second-axis destination, actual colour, and level are
shared by all receivers. Only the third-axis slot assignments vary. -/
namespace RectangularH3.Packet.Color
open Duo
open AllMask (digit valid)
open Crop (cut cut_inj)
noncomputable section
variable {a b c r : ℕ}

structure Spec (M D : Fin a → ℕ) (T : Fin a → ℕ → Fin a)
    (A U V W : Fin a → ℕ) (g p : Fin a) (b c r : ℕ) : Prop where
  wide : b ≤ M g + M p
  row : M g ≤ b
  slots : M g + M p ≤ c
  labels : M g + M p ≤ r
  apart : ∀ i, 0<M i-A i → i≠g ∧ i≠p
  pref : ∀ i, 0<M i-A i → prefixOK (D i) g.val (A i) (Fin.val ∘ T i) = true
  inject : ∀ i, 0<M i-A i → valid (M i-A i) (c-M g-M p) (U i) (V i) = true
  creditOK : ∀ (i : Fin a) (j : Fin (M i-A i)),
    digit (W i) j.val ≤ width (D i) (j.val+A i) g.val (Fin.val ∘ T i)
  capacity : ∀ z : Fin (c-M g-M p), (∑ i : Fin a,
    load (M i-A i) (U i) (V i) (W i) z.val) ≤ b-M g
  room : (b-M g)*(c-M g-M p) ≤
    r-M g-M p + ∑ i : Fin a, ∑ j : Fin (M i-A i), digit (W i) j.val

theorem arrange (M D : Fin a → ℕ) (T : Fin a → ℕ → Fin a)
    (A U V W : Fin a → Fin a → ℕ) (σ : Equiv.Perm (Fin a))
    (hr : ∑ i, M i=r) (hc : 0<c) (hne : ∀ i, σ i≠i)
    (hgeom : ∀ i, M (σ i) ≤ b ∧ M i=b-M (σ i)+D i ∧ D i<M i)
    (hrec : ∀ g, Spec M D T (A g) (U g) (V g) (W g) g (σ.symm g) b c r) :
    GridSpan a b c r := by
  classical
  let e : (Σ i, Fin (M i)) ≃ Fin r :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr)
  let j : ∀ i, Fin (M i) → Fin r := fun i l => e ⟨i,l⟩
  let own : Fin r → Fin a := fun l => (e.symm l).1
  let idx : Fin r → ℕ := fun l => (e.symm l).2.val
  let color (l : Fin r) := T (own l) (idx l)
  let level (l : Fin r) := l.val+r*idx l
  have hiLevel : Function.Injective level := by
    intro i l he
    have h := congrArg (fun q : ℕ => q%r) he
    simp only [level,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt l.isLt] at h
    exact Fin.ext h
  let P : Layout a r := ⟨own,σ ∘ own,color,fun _ => 0,level,hiLevel⟩
  have ho (i : Fin a) (l : Fin (M i)) : own (j i l)=i := by simp [own,j]
  have hi (i : Fin a) (l : Fin (M i)) : idx (j i l)=l.val := by
    unfold idx j
    rw [e.symm_apply_apply]
  have inj (i : Fin a) : Function.Injective (j i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj (e.injective h)).2
  have hdiff {i l : Fin a} (h : i≠l) (x : Fin (M i)) (y : Fin (M l)) : j i x ≠ j l y :=
    fun he => h (Sigma.mk.inj (e.injective he)).1
  have hs (i : Fin a) : Supply P b c (D i) (T i) (j i) := by
    obtain ⟨hp,hm,hd⟩ := hgeom i
    refine supply (j i) (j (σ i)) hp
      ((inj _).sumElim (inj _) (hdiff (hne i))) ?_ ?_ ?_ hm hd (fun _ _ => rfl) ?_ (T i) ?_
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intro v l hv
      have hm' := Nat.mul_le_mul_left r (show v.val+1≤l.val from hv)
      rw [Nat.mul_succ] at hm'
      have := (j i v).isLt
      simp only [P,level,Function.comp_apply,hi]
      omega
    intro l
    simp only [P,color,ho,hi]
  have hall (g : Fin a) : Nonempty (Placement P b c g) := by
    let p := σ.symm g
    let S (i : Fin a) := M i-A g i
    let J (x : Support S) := j x.1 (cut (A g x.1) x.2)
    have hp : p≠g := by
      intro h
      apply hne g
      calc σ g = σ p := congrArg σ h.symm
           _ = g := σ.apply_symm_apply g
    have hJ : Function.Injective J := by
      rintro ⟨i,x⟩ ⟨l,y⟩ he
      have hJ' : (⟨i,cut (A g i) x⟩ : Σ t : Fin a, Fin (M t)) =
          ⟨l,cut (A g l) y⟩ := e.injective he
      obtain ⟨h₁,h₂⟩ := Sigma.mk.inj hJ'
      subst l
      exact congrArg (Sigma.mk i) (cut_inj _ (eq_of_heq h₂))
    have hinj : Function.Injective (Sum.elim (j g) (Sum.elim (j p) J)) := by
      apply (inj g).sumElim ((inj p).sumElim hJ ?_) ?_
      · intro l x
        have hx := (hrec g).apart x.1 ((Nat.zero_le _).trans_lt x.2.isLt)
        exact hdiff hx.2.symm l _
      intro l x
      rcases x with v|v
      · exact hdiff hp.symm l v
      have hx := (hrec g).apart v.1 ((Nat.zero_le _).trans_lt v.2.isLt)
      exact hdiff hx.1.symm l _
    have hf (l : Fin (M p)) : P.dest (j p l)=g := by
      simp only [P,Function.comp_apply,ho,p,σ.apply_symm_apply]
    have hprev (v l : Fin (M p)) : Allowed P b c g (.inl (j p l),.inl (j p v)) := by
      have q := Allowed.full (L:=P) (b:=b) (c:=c) (j p v) (j p l)
        (by simp only [P,ho]) ((hf l).trans (hf v).symm)
      rwa [hf] at q
    have h := hrec g
    refine receive M D (A g) (U g) (V g) (W g) T j (j g) (j p)
      hs h.pref h.inject h.creditOK hinj (ho g) hprev h.capacity hc h.wide
      (Nat.add_sub_of_le h.row) ?_ h.labels h.room
    rw [Nat.sub_sub]
    exact Nat.add_sub_of_le h.slots
  exact grid_of_placements P (fun i => Classical.choice (hall i))

end
#print axioms arrange
end RectangularH3.Packet.Color
