import ThirdG9ActualSpecialPlacement0245

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section
variable {B : Type*} {s : ℕ}

/-- The bridge uses the floor demand, leaving its one remaining original
cross direction for the single special chart. The original ceiling
lemma gives the upper bound on the occupied donor count; only the
floor lower bound on that count is new. -/
private theorem g9_bridge_floor_donor_count0245 {t L q v : ℕ}
    (ht : 6 ≤ t) (hL : 4*t ≤ L) (hq : 1 ≤ q) (hqt : q ≤ t-2)
    (hv : (L-t+1)/2 ≤ v) :
    let w := max 3 q
    let H := L-2*t+q+1
    let h := q*H/2
    let m := h/w
    let k := h%w
    3≤w ∧ w+1≤t-1 ∧ k≤m ∧ m<v ∧ (m-k)*w+k*(w+1)=h := by
  dsimp only
  let w := max 3 q
  let H := L-2*t+q+1
  let h := q*H/2
  let u := (q*H+1)/2
  let m := h/w
  let k := h%w
  change 3≤w ∧ w+1≤t-1 ∧ k≤m ∧ m<v ∧ (m-k)*w+k*(w+1)=h
  have hu := special_source_star_budget ht hL hq hqt hv
  change 3≤w ∧ w+1≤t-1 ∧ u%w≤u/w ∧ u/w<v ∧ (u/w-u%w)*w+u%w*(w+1)=u at hu
  have hwu : 0<w := by have := hu.1; omega
  have hUpper : m<v := (Nat.div_le_div_right (show h≤u by dsimp [h,u]; omega)).trans_lt hu.2.2.2.1
  have hku : k<w := Nat.mod_lt _ hwu
  have hLower : k≤m := by
    by_cases hq3 : 3≤q
    · have hw : w=q := max_eq_right hq3
      have hH : 2*(q-1)≤H := by dsimp [H]; omega
      have hle := Nat.mul_le_mul_left q hH
      have hex : q*(2*(q-1)) = (q-1)*q*2 := by ac_rfl
      rw [hex] at hle
      have hm : q-1≤m := by
        change q-1≤h/w
        rw [hw, Nat.le_div_iff_mul_le (by omega : 0<q)]
        dsimp [h]
        omega
      omega
    · have hw : w=3 := max_eq_left (by omega)
      have hH : 12≤H := by dsimp [H]; omega
      have hqh : H≤q*H := Nat.le_mul_of_pos_left _ (by omega)
      have hm : 2≤m := by
        change 2≤h/w
        rw [hw,Nat.le_div_iff_mul_le (by decide : 0<3)]
        dsimp [h]
        omega
      omega
  refine ⟨hu.1,hu.2.1,hLower,hUpper,?_⟩
  have hm : h=k+w*m := (Nat.mod_add_div h w).symm
  rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm m w]
  have hle : k*w≤w*m := by rw [Nat.mul_comm k w]; exact Nat.mul_le_mul_left w hLower
  omega

/-- Exact original donor labels for the ordinary graph of an odd special
demand. The number D−1 is not imposed by changing the parity routing. -/
theorem g9_original_special_bridge_placement0245 [Fintype B]
    (part : ℕ → B) (t L q v : ℕ) (eligible : Fin v ↪ B)
    (hEligible : ∀ i, t ≤ g8LiteralFibreLength0245 s part (eligible i))
    (ht : 6≤t) (hL : 4*t≤L) (hq : 1≤q) (hqt : q≤t-2)
    (hv : (L-t+1)/2≤v) (hOdd : q*(L-2*t+q+1)%2=1) :
    ∃ slot : G8OriginalStarPlacement0245 s part,
      let shape := g8_original_star_shape0245 part slot
      (∀ b, g8ActualFibreSelections0134 (s:=s) part (g8_original_star_selector0245 part slot) b =
        (shape b).flags) ∧
      (∀ b, (shape b).legal (max 3 q+1)) ∧
      2*(∑ b, (shape b).degree) = q*(L-2*t+q+1)-1 := by
  classical
  let w := max 3 q
  let d := q*(L-2*t+q+1)/2
  let m := d/w
  let k := d%w
  have h := g9_bridge_floor_donor_count0245 ht hL hq hqt hv
  change 3≤w ∧ w+1≤t-1 ∧ k≤m ∧ m<v ∧ (m-k)*w+k*(w+1)=d at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  let e₀ : Fin (m-k) ⊕ Fin k ↪ Fin v :=
    (finSumFinEquiv.toEmbedding).trans (Fin.castLEEmb (by omega : (m-k)+k≤v))
  let e : Fin (m-k) ⊕ Fin k ↪ B := e₀.trans eligible
  let deg : Fin (m-k) ⊕ Fin k → ℕ := Sum.elim (fun _ => w) (fun _ => w+1)
  have hFit (i) : deg i < g8LiteralFibreLength0245 s part (e i) := by
    have hh := hEligible (e₀ i)
    change t ≤ g8LiteralFibreLength0245 s part (e i) at hh
    cases i <;> simp only [deg,Sum.elim_inl,Sum.elim_inr] <;> omega
  let slot := g8_original_slots_of_injection0245 part e deg hFit
  refine ⟨slot, g8_original_star_shape_flags0245 part slot,?_,?_⟩
  · intro b
    by_cases hb : ∃ i, e i=b
    · obtain ⟨i,rfl⟩ := hb
      have he : ∃ j, e j=e i := ⟨i,rfl⟩
      have hEq : Classical.choose he=i := e.injective (Classical.choose_spec he)
      simp only [g8_original_star_shape0245,slot,g8_original_slots_of_injection0245,dif_pos he,
        G8SingleStarFibre0245.legal,hEq]
      have hf := hFit i
      cases i <;> simp only [deg,Sum.elim_inl,Sum.elim_inr] at * <;> omega
    · simp [g8_original_star_shape0245,slot,g8_original_slots_of_injection0245,hb,
        G8SingleStarFibre0245.legal]
  · have hsum : (∑ b, (g8_original_star_shape0245 part slot b).degree)=d := by
      rw [g8_original_injected_degree_sum0245 part e deg hFit,Fintype.sum_sum_type]
      simp only [deg,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      exact h4
    rw [hsum]
    dsimp [d]
    omega

#print axioms g9_original_special_bridge_placement0245
end
end RectangularH3.ThirdG9
