import PacketOverlay

/-!
# Two simultaneous receivers from one donor: exact slot costs

A donor is an early block t and a late block u at one centre, and a
monochrome block n at a second centre. The first receiver keeps the
late block and monochrome block. The second keeps the full first centre.
The two receivers occupy the same slot system with complementary loads.
-/
namespace RectangularH3.Packet.Duo

noncomputable section

variable {t u n d e k : ℕ}

abbrev Left (u n : ℕ) := Fin u ⊕ Fin n
abbrev Right (t u : ℕ) := Fin t ⊕ Fin u
abbrev Index (t u n : ℕ) := Left u n ⊕ Right t u

def cost (d : ℕ) : Index t u n → ℕ :=
  Sum.elim (Sum.elim (fun _ => u-1) (fun _ => d))
    (Sum.elim (fun _ => d) (fun _ => t))

theorem accounting : (∑ v : Index t u n, cost d v) = u*(u-1)+n*d+(t*d+u*t) := by
  simp only [Index,Left,Right,Fintype.sum_sum_type,cost,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

def offset {x y : ℕ} (h : x ≤ u) (h' : u+y ≤ e) : Fin x ⊕ Fin y → Fin e :=
  Sum.elim (fun i => ⟨i.val,by omega⟩) (fun j => ⟨u+j.val,by omega⟩)

theorem offset_inj {x y : ℕ} (h : x ≤ u) (h' : u+y ≤ e) :
    Function.Injective (offset h h') := by
  rintro (i|i) (j|j) he <;> apply_fun Fin.val at he <;>
    simp only [offset,Sum.elim_inl,Sum.elim_inr] at he
  · exact congrArg Sum.inl (Fin.ext he)
  · omega
  · omega
  exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel he))

def slot (h : t ≤ u) (h' : u ≤ n) (he : u+n ≤ e) : Index t u n → Fin e :=
  Sum.elim (offset (le_refl u) he) (offset h (by omega : u+u ≤ e))

theorem capacity (h : t ≤ u) (h' : u ≤ n) (he : u+n ≤ e)
    (hk : u+d+1 ≤ k) (hk' : d+t+2 ≤ k) (z : Fin e) :
    load (slot h h' he) (cost d) z ≤ k := by
  let I := {v : Index t u n // slot h h' he v = z}
  let f : I → Bool := fun v => Sum.elim (fun _ => false) (fun _ => true) v.val
  let w : Bool → ℕ := fun b =>
    if b then (if z.val < u then d+1 else t+1) else (if z.val < u then u else d+1)
  have fi : Function.Injective f := by
    rintro ⟨i|i,hi⟩ ⟨j|j,hj⟩ hij
    · exact Subtype.ext (congrArg Sum.inl
        (offset_inj (le_refl u) he (hi.trans hj.symm)))
    · exact absurd hij (by simp [f])
    · exact absurd hij (by simp [f])
    exact Subtype.ext (congrArg Sum.inr
      (offset_inj h (by omega : u+u ≤ e) (hi.trans hj.symm)))
  have fw (i : I) : cost d i.val + 1 ≤ w (f i) := by
    rcases i with ⟨(i|i)|(i|i),hi⟩ <;> have hv := congrArg Fin.val hi <;>
      simp only [slot,offset,Sum.elim_inl,Sum.elim_inr] at hv <;>
      simp only [cost,w,f,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,if_true] <;>
      split <;> omega
  calc
    load (slot h h' he) (cost d) z ≤ ∑ i : I, w (f i) :=
      Finset.sum_le_sum (fun i _ => fw i)
    _ = ∑ b ∈ Finset.univ.image f, w b := (Finset.sum_image fi.injOn).symm
    _ ≤ ∑ b, w b := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; omega)
    _ ≤ k := by simp [w]; split <;> omega

end

#print axioms capacity
#print axioms accounting

end RectangularH3.Packet.Duo
