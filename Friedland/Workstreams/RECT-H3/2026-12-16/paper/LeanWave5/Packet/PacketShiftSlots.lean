import PacketDuoSlots

/-!
# Exact complementary slotting with nonuniform packet sizes

The first target uses a suffix of e slots in increasing weight order;
the other target uses a prefix in decreasing weight order. The four
overlap tests and the single-list bounds are only natural arithmetic.
-/
namespace RectangularH3.Packet.Shift
open Duo

noncomputable section

variable {t u n d t' u' d' e k : ℕ}

abbrev Labels (u n t' u' : ℕ) := Left u n ⊕ Right t' u'

def weight (d t d' : ℕ) : Labels u n t' u' → ℕ :=
  Sum.elim (Sum.elim (fun _ => d-t) (fun _ => d))
    (Sum.elim (fun _ => d') (fun _ => t'))

theorem total : (∑ v : Labels u n t' u', weight d t d' v) =
    u*(d-t)+n*d+(t'*d'+u'*t') := by
  simp only [Labels,Left,Right,Fintype.sum_sum_type,weight,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

def suffixSlot (he : u+n ≤ e) : Left u n → Fin e :=
  Sum.elim (fun i => ⟨e-(u+n)+i.val,by omega⟩) (fun j => ⟨e-n+j.val,by omega⟩)

theorem suffix_inj (he : u+n ≤ e) : Function.Injective (suffixSlot he) := by
  rintro (i|i) (j|j) heq <;> apply_fun Fin.val at heq <;>
    simp only [suffixSlot,Sum.elim_inl,Sum.elim_inr] at heq
  · exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel heq))
  · omega
  · omega
  exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel heq))

def loc (he : u+n ≤ e) (he' : t'+u' ≤ e) : Labels u n t' u' → Fin e :=
  Sum.elim (suffixSlot he) (offset (le_refl t') he')

def side : Labels u n t' u' → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem separate (he : u+n ≤ e) (he' : t'+u' ≤ e)
    {v w : Labels u n t' u'} (hl : loc he he' v = loc he he' w)
    (hs : side v = side w) : v = w := by
  rcases v with v|v <;> rcases w with w|w
  · exact congrArg Sum.inl (suffix_inj he hl)
  · cases hs
  · cases hs
  exact congrArg Sum.inr (offset_inj (le_refl t') he' hl)

def Fits (d t u n d' t' u' k e : ℕ) : Prop :=
  d-t+1 ≤ k ∧ (n=0 ∨ d+1≤k) ∧ (t'=0 ∨ d'+1≤k) ∧ t'+1≤k ∧
  (t'+u'+u+n≤e ∨ t'+(d-t)+2≤k) ∧ (t'+u'+n≤e ∨ t'+d+2≤k) ∧
  (t'+u+n≤e ∨ d'+(d-t)+2≤k) ∧ (t'+n≤e ∨ d'+d+2≤k)

def limit (d t u n d' t' u' e z : ℕ) : Bool → ℕ
  | false => if z+u+n<e then 0 else if z+n<e then d-t+1 else d+1
  | true => if z<t' then d'+1 else if z<t'+u' then t'+1 else 0

theorem limit_ok (h : Fits d t u n d' t' u' k e) (z : Fin e) :
    (∑ b, limit d t u n d' t' u' e z.val b) ≤ k := by
  obtain ⟨ha,hb,hc,hd,h₁,h₂,h₃,h₄⟩ := h
  simp [limit]
  split_ifs <;> omega

theorem load_ok (he : u+n ≤ e) (he' : t'+u' ≤ e)
    (h : Fits d t u n d' t' u' k e) (z : Fin e) :
    load (loc he he') (weight d t d') z ≤ k := by
  let I := {v : Labels u n t' u' // loc he he' v = z}
  let f : I → Bool := fun v => side v.val
  let w := limit d t u n d' t' u' e z.val
  have fi : Function.Injective f := fun v v' hv => Subtype.ext
    (separate he he' (v.property.trans v'.property.symm) hv)
  have fw (i : I) : weight d t d' i.val + 1 ≤ w (f i) := by
    rcases i with ⟨(i|i)|(i|i),hi⟩ <;> have hv := congrArg Fin.val hi <;>
      simp only [loc,suffixSlot,offset,Sum.elim_inl,Sum.elim_inr] at hv <;>
      simp only [weight,w,f,limit,side,Sum.elim_inl,Sum.elim_inr] <;>
      split_ifs <;> omega
  calc
    load (loc he he') (weight d t d') z ≤ ∑ i : I, w (f i) :=
      Finset.sum_le_sum (fun i _ => fw i)
    _ = ∑ b ∈ Finset.univ.image f, w b := (Finset.sum_image fi.injOn).symm
    _ ≤ ∑ b, w b := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; omega)
    _ ≤ k := limit_ok h z

end
#print axioms load_ok
#print axioms total
end RectangularH3.Packet.Shift
