import CoreFanCatalog230
import Mathlib.Data.Fintype.Basic

/-! One bounded selection on the six-row roster, for arbitrary width.
No numerical rank proof is used to decide an integer multiplicity. -/
namespace RectangularH3.FortyEight.SmallWide

def fanBracket231 (r : Fin 6) (B d : ℕ) : FanVertex230 × FanVertex230 :=
  if r.val < 2 then
    if 2*d ≤ B then ((1,0),(2,1)) else ((2,1),(1,1))
  else if 3*d ≤ B then
    if r.val = 5 then ((4,1),(3,1)) else ((1,0),(3,1))
  else if 2*d ≤ B then ((3,1),(2,1)) else ((2,1),(1,1))

theorem fan_bracket231 (r : Fin 6) (B d : ℕ) (hi : d ≤ B)
    (lo : r.val = 5 → B ≤ 4*d) :
    let e := fanBracket231 r B d
    e ∈ fanEdges230 (fanVertices230 r) ∧
      e.1.2*B ≤ e.1.1*d ∧ e.2.1*d ≤ e.2.2*B := by
  fin_cases r <;>
    simp [fanBracket231] at lo ⊢ <;>
    split_ifs <;> simp [fanVertices230,fanEdges230] <;> omega

abbrev FanGroup231 (A C : ℕ) := Fin A ⊕ Fin C

def fanGroupVertex231 {A C : ℕ} (e : FanVertex230 × FanVertex230)
    (g : FanGroup231 A C) : FanVertex230 := Sum.elim (fun _ => e.1) (fun _ => e.2) g

/-- Same type does not mean self: the final flag is equality of physical
group occurrences, not equality of the two vertices. -/
theorem fan_pair_key231 {r : Fin 6} {e : FanVertex230 × FanVertex230}
    (he : e ∈ fanEdges230 (fanVertices230 r)) {A C : ℕ} (g h : FanGroup231 A C) :
    fanKey230 r (fanGroupVertex231 e g) (fanGroupVertex231 e h) (decide (g=h)) ∈
      fanCatalog230 := by
  have hv := fan_edge_vertices230 he
  have hk := fan_edge_keys230 he
  cases g with
  | inl i =>
    cases h with
    | inl j => exact fan_vertex_keys230 hv.1 _
    | inr j => exact hk.1
  | inr i =>
    cases h with
    | inl j => exact hk.2
    | inr j => exact fan_vertex_keys230 hv.2 _

theorem fan_multiplicities231 (r : Fin 6) (B d E : ℕ)
    (heq : E = (fanHeight230 r-1)*B+d) (hi : d ≤ B)
    (lo : r.val = 5 → B ≤ 4*d) :
    let e := fanBracket231 r B d
    ∃ A C : ℕ,
      (A : ℤ) = (e.2.2 : ℤ)*B-(e.2.1 : ℤ)*d ∧
      (C : ℤ) = (e.1.1 : ℤ)*d-(e.1.2 : ℤ)*B ∧
      A*e.1.1+C*e.2.1=B ∧
      A*fanDim230 r e.1+C*fanDim230 r e.2=E ∧
      A*(fanFirst230 r*e.1.1-fanDim230 r e.1)+
        C*(fanFirst230 r*e.2.1-fanDim230 r e.2)=fanFirst230 r*B-E ∧
      ∀ g h : FanGroup231 A C,
        fanKey230 r (fanGroupVertex231 e g) (fanGroupVertex231 e h) (decide (g=h)) ∈
          fanCatalog230 := by
  let e := fanBracket231 r B d
  obtain ⟨he,hl,hr⟩ := fan_bracket231 r B d hi lo
  change e ∈ fanEdges230 (fanVertices230 r) at he
  have hd := fan_cert_edge_data230 r e he
  have hd' : (e.1.1:ℤ)*e.2.2 - (e.2.1:ℤ)*e.1.2 = 1 := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (show e.1.1 * e.2.2 = 1 + e.2.1 * e.1.2 by simpa only [Nat.add_comm] using hd)
  obtain ⟨A,C,hA,hC,hw,hdim⟩ := coreUnimodularRoster149
    (e.1.1 : ℤ) (e.1.2 : ℤ) (e.2.1 : ℤ) (e.2.2 : ℤ) B d
    hd' (by exact_mod_cast hr) (by exact_mod_cast hl)
  have hw' : A*e.1.1+C*e.2.1=B := by exact_mod_cast hw
  have hd' : A*e.1.2+C*e.2.2=d := by exact_mod_cast hdim
  have hDim : A*fanDim230 r e.1+C*fanDim230 r e.2=E := by
    unfold fanDim230
    rw [heq,← hw',← hd']
    ring
  obtain ⟨hu,hv⟩ := fan_edge_vertices230 he
  have hU := (fan_cert_vertex_data230 r e.1 hu).2
  have hV := (fan_cert_vertex_data230 r e.2 hv).2
  have hE : E ≤ fanFirst230 r*B := by
    rw [← hDim,← hw']
    conv_rhs => rw [Nat.mul_add]
    exact Nat.add_le_add
      (by simpa only [mul_left_comm] using Nat.mul_le_mul_left A hU)
      (by simpa only [mul_left_comm] using Nat.mul_le_mul_left C hV)
  exact ⟨A,C,hA,hC,hw',hDim,
    coreRadialCount149 _ _ _ _ _ _ _ hU hV hE _ _ hw' hDim,
    fun g h => fan_pair_key231 he g h⟩

#print axioms fan_multiplicities231
end RectangularH3.FortyEight.SmallWide
