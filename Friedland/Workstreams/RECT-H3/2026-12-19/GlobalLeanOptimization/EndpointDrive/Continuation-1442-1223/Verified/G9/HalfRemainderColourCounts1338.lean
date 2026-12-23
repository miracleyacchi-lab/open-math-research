import AxisGraphCoverage

namespace RectangularH3.AxisGraph
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false

/-- Exact two-row period in the half-remainder branch d=2s,
E=s(2m+1). Unlike periodic mark colouring, every colour gets an odd
mark count, so the integer row rounding loss is exactly zero. -/
theorem half_remainder_colour_counts1338 {a b m s : ℕ}
    (ha : 4≤a) (hs : 2≤s) (hm : 5≤m) (hsm : s≤m)
    (htb : 2*m+1≤b) (hE : s*(2*m+1)=L a b+2*s) :
    ∃ n D : Fin (2*s+1)→ℕ,
      (∑ g,n g=2*m+1) ∧ (∑ g,D g≤b+(a-3)) ∧
      (∀ g,n g≤D g ∧ 0<D g) ∧
      ((2*m+1)+Fintype.card {g : Fin (2*s+1) // n g=0}≤b) ∧
      (∀g,(2*m+1)-n g≤2*(D g+1)) := by
  let hp : 0 < 2*s+1 := by omega
  let x (g : Fin (2*s+1)) := visits (m-s) hp g
  let n (g : Fin (2*s+1)) := 1+2*x g
  let D (g : Fin (2*s+1)) := m-x g-1
  have hx (g : Fin (2*s+1)) : 3*x g≤m-2 := by
    have h0 := visits_le (m-s) hp g
    change x g ≤ (m-s-1)/(2*s+1)+1 at h0
    have hq : 5*((m-s-1)/(2*s+1)) ≤ m-s-1 :=
      (Nat.mul_le_mul_right _ (by omega : 5≤2*s+1)).trans (Nat.mul_div_le _ _)
    have hq' : 3*((m-s-1)/(2*s+1)+1)≤m-2 := by omega
    exact (Nat.mul_le_mul_left _ h0).trans hq'
  have hxs : ∑ g,x g=m-s := visits_sum _ _
  have hn : ∑ g,n g=2*m+1 := by
    calc
      _ = (2*s+1)+2*(m-s) := by
        simp [n,Finset.sum_add_distrib,←Finset.mul_sum,hxs]
      _ = _ := by omega
  have hD (g : Fin (2*s+1)) : D g+x g+1=m := by
    dsimp [D]
    have := hx g
    omega
  have hsum : (∑ g,D g)+(m-s)+(2*s+1)=(2*s+1)*m := by
    have h : (∑ g,(D g+x g+1))=∑ _ : Fin (2*s+1),m :=
      Finset.sum_congr rfl (fun g _=>hD g)
    simpa only [Finset.sum_add_distrib,hxs,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using h
  have he' : 2*s*m+s=L a b+2*s := by
    calc
      _ = s*(2*m+1) := by ring
      _ = _ := hE
  have hf : (2*s+1)*m=2*s*m+m := by ring
  rw [hf] at hsum
  refine ⟨n,D,hn,?_,?_,?_,?_⟩
  · unfold L at he'
    omega
  · intro g
    have h := hx g
    dsimp [D,n]
    omega
  · letI : IsEmpty {g : Fin (2*s+1) // n g=0} := ⟨fun g=>by
      have h := g.property
      dsimp [n] at h
      omega⟩
    simpa using htb
  · intro g
    have h := hx g
    dsimp [D,n]
    omega
#print axioms half_remainder_colour_counts1338
end
end RectangularH3.AxisGraph
