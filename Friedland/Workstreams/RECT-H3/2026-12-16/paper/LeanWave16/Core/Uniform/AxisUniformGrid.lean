import AxisUniformSlots

/-! Exact balanced palette periods without a row bound. In particular the
width-free small-deficit case uses any common factor at least three. -/
namespace RectangularH3.AxisGraph
variable {a b c d k g h u : ℕ}

theorem strict_uniform (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hg : 2 ≤ g) (hh : 1 ≤ h) (hu : 1 ≤ u) (hd : d=g*h)
    (hk : k+1=g*u) (hL : L a b=k*(d+1)+1) (hN : deficit a b c ≤ g*b) :
    GridSpan a b c (expected a b c) := by
  let R := expected a b c
  let D := R-c
  let n := (k+1)*h+u
  let j := D%h
  let v := j*u/h
  have ha := hs.first
  have hbc := hs.ordered₂
  have hd' : 0<d := by rw [hd]; exact Nat.mul_pos (by omega) hh
  have hus : u ≤ k := by
    have := Nat.mul_le_mul_right u hg
    omega
  have he : n = u*(d+1) := by unfold n; rw [hk,hd]; ring
  have hgn : g*n = L a b+d := by
    rw [he,← Nat.mul_assoc,← hk,hL]
    ring
  have hnB : n ≤ b := Nat.le_of_mul_le_mul_left (by rw [hgn,← hE]; exact hN) (by omega : 0<g)
  have hdb : d+1 ≤ b := by
    have := Nat.mul_le_mul_right (d+1) hu
    rw [one_mul,← he] at this
    exact this.trans hnB
  have hmax : n ≤ k*(d+1) := he.trans_le (Nat.mul_le_mul_right _ hus)
  obtain ⟨hc,hb⟩ := budget hs hd' hE
  have hR : a*b=R+(L a b+d) := by unfold deficit at hE; unfold R; omega
  have hfit : R*h ≤ D*n := by
    have h1 : R*d ≤ (R-c)*(L a b+d) := by
      rw [Nat.sub_mul,Nat.mul_add R,Nat.mul_comm c]
      change (L a b+d)*c ≤ R*L a b at hb
      omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<g)
    rw [← hgn,hd] at h1
    unfold D
    convert h1 using 1 <;> ring
  have hcap : R ≤ D/h*n + j*(k+1)+v := rational_cost hh hfit
  have hje : D/h*h+j = D := by rw [Nat.mul_comm,add_comm]; exact Nat.mod_add_div _ _
  have hjh : j ≤ h := (Nat.mod_lt _ hh).le
  have hv : v ≤ u := by
    calc
      _ ≤ h*u/h := Nat.div_le_div_right (Nat.mul_le_mul_right u hjh)
      _ = _ := Nat.mul_div_cancel_left u hh
  have htail : (k+1)*j+v ≤ n := Nat.add_le_add (Nat.mul_le_mul_left _ hjh) hv
  have hcost : v*(d+1) ≤ (k+1)*j+v := by
    rw [Nat.mul_add,mul_one]
    apply Nat.add_le_add_right
    calc
      _ = g*(h*v) := by rw [hd]; ring
      _ ≤ g*(j*u) := Nat.mul_le_mul_left g (Nat.mul_div_le _ _)
      _ = _ := by rw [hk]; ring
  have full : Block a b R n h := uniform_block ha hdb hR (by omega : 1≤k) hnB
    hL.ge hmax he.ge (by unfold n; rw [Nat.mul_comm h])
  have tail : Block a b R ((k+1)*j+v) j :=
    uniform_block ha hdb hR (by omega : 1≤k) (htail.trans hnB) hL.ge (htail.trans hmax)
      hcost (by rw [Nat.mul_comm j])
  let T := Option (Fin (D/h))
  let N (t : T) := t.elim ((k+1)*j+v) (fun _ => n)
  let H (t : T) := t.elim j (fun _ => h)
  apply grid_of_complex
  apply assemble N H
  · rintro (_|i) <;> simp only [N,Option.elim] <;> omega
  · simp only [H,T,Fintype.sum_option,Option.elim,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [add_comm j,hje]
    exact (Nat.add_sub_of_le hc).le
  · simp only [N,T,Fintype.sum_option,Option.elim,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [Nat.mul_comm (k+1) j]
    omega
  · rintro (_|i)
    · exact tail
    · exact full

#print axioms strict_uniform
end RectangularH3.AxisGraph
