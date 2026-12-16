import AxisSplitBlock

/-! Critical period assembly using only the full and actual tail
overlap tests, with the zero-pivot tail supplied internally. -/
namespace RectangularH3.AxisGraph.Split

def Overlap (a b R m j v : ℕ) : Prop :=
  ∃ p : Fin v ↪ Fin R, ∃ M : Fin j → Fin v → ℂ, ∃ g : Fin j → Fin m → Fin R,
    Good a b p M g

variable {a b R c d q s h j u v : ℕ}

theorem overlap_block (ha : 4≤a) (hb : a≤b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=(q+1)*d+s)
    (hsize : j*(q+1)+v+(j*s).choose s ≤ R+1)
    (ho : Overlap a b R (q+1) j v) : Block a b R (j*(q+1)+v) j := by
  obtain ⟨p,M,g,hg⟩ := ho
  have hE' : L a b+d=Fintype.card (Fin (q+1))*d+s := by simpa using hE
  simpa using block ha hb hR hE' p.injective hg (by simpa using hsize)

theorem strict_overlap (hs : Strict a b c) (hd : 3≤d) (hq : 2≤q)
    (hE : deficit a b c=L a b+d) (hL : L a b+d=(q+1)*d+s)
    (hh : 0<h) (hper : h*s=d*u)
    (hsize : h*(q+1)+u+(h*s).choose s ≤ expected a b c+1)
    (ho : Overlap a b (expected a b c) (q+1) h u)
    (ht : let j := (expected a b c-c)%h
          0<j*u/h → Overlap a b (expected a b c) (q+1) j (j*u/h)) :
    GridSpan a b c (expected a b c) := by
  let R := expected a b c
  let D := R-c
  let j := D%h
  let v := j*u/h
  let n := h*(q+1)+u
  have ha := hs.first
  have hb := hs.ordered₁
  obtain ⟨hc,hb'⟩ := budget hs (by omega : 0<d) hE
  have hR : a*b=R+(L a b+d) := by unfold deficit at hE; unfold R; omega
  have hfit : R*h ≤ D*((q+1)*h+u) := by
    have h1 : R*d ≤ D*(L a b+d) := by
      unfold D
      rw [Nat.sub_mul,Nat.mul_add R,Nat.mul_comm c]
      change (L a b+d)*c ≤ R*L a b at hb'
      omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<d)
    calc
      _ = R*d*h := by ring
      _ ≤ D*(L a b+d)*h := Nat.mul_le_mul_right h h1
      _ = D*((q+1)*d*h+h*s) := by rw [hL]; ring
      _ = _ := by rw [hper]; ring
  have hcap : R ≤ D/h*n + j*(q+1)+v := by
    have hc' := rational_cost hh hfit
    rw [Nat.mul_comm (q+1) h] at hc'
    exact hc'
  have hsle : s ≤ h*s := by simpa using Nat.mul_le_mul_right s hh
  have hhpos := Nat.choose_pos hsle
  have hnR : n ≤ R := by omega
  have hje : D/h*h+j = D := by rw [Nat.mul_comm,add_comm]; exact Nat.mod_add_div _ _
  have hjh : j ≤ h := (Nat.mod_lt _ hh).le
  have hv : v ≤ u := by
    calc
      _ ≤ h*u/h := Nat.div_le_div_right (Nat.mul_le_mul_right u hjh)
      _ = _ := Nat.mul_div_cancel_left u hh
  have htail : j*(q+1)+v ≤ n := Nat.add_le_add (Nat.mul_le_mul_right _ hjh) hv
  have full := overlap_block ha hb hR hL hsize ho
  apply grid_of_complex
  by_cases h0 : v=0
  · let T := Fin (D/h) ⊕ Fin j
    let N : T → ℕ := Sum.elim (fun _ => n) (fun _ => q+1)
    let H : T → ℕ := Sum.elim (fun _ => h) (fun _ => 1)
    have hqL : d*q ≤ L a b := by rw [Nat.add_mul,one_mul,Nat.mul_comm q d] at hL;omega
    have hqb := (widths ha hb hd hq hqL).1
    have hbc := hs.ordered₂
    apply assemble N H
    · rintro (i|i) <;> simp only [N,Sum.elim_inl,Sum.elim_inr] <;> omega
    · simp only [H,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      rw [hje]
      exact (Nat.add_sub_of_le hc).le
    · simp only [N,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    · rintro (i|i)
      · exact full
      · exact single_block ha hb hd hR hq hqL
  · have hsize' : j*(q+1)+v+(j*s).choose s ≤ R+1 :=
      (Nat.add_le_add htail (Nat.choose_le_choose s (Nat.mul_le_mul_right s hjh))).trans hsize
    have tail := overlap_block ha hb hR hL hsize' (ht (Nat.pos_of_ne_zero h0))
    let T := Option (Fin (D/h))
    let N (t : T) := t.elim (j*(q+1)+v) (fun _ => n)
    let H (t : T) := t.elim j (fun _ => h)
    apply assemble N H
    · rintro (_|i) <;> simp only [N,Option.elim] <;> omega
    · simp only [H,T,Fintype.sum_option,Option.elim,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [add_comm j,hje]
      exact (Nat.add_sub_of_le hc).le
    · simp only [N,T,Fintype.sum_option,Option.elim,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    · rintro (_|i)
      · exact tail
      · exact full

#print axioms strict_overlap
end RectangularH3.AxisGraph.Split
