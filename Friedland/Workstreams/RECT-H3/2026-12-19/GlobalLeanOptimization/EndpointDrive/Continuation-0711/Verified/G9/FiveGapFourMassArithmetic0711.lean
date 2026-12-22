import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107

private def need5gap4 (m p q : ℕ) : ℕ :=
  (2*m-p)*(2*m+4-(p+q))-(5*m+1-p-q)

private theorem profile5gap4_0 (m M0 M1 M2 M3 M4 : ℕ) (hm : 5≤m)
    (h0 : M0+M1=2*m+1)
    (h1 : M1+M2=2*m+1)
    (h2 : M2+M3=2*m+0)
    (h3 : M3+M4=2*m+0)
    (h4 : M4+M0=2*m+0)
    (hMass : need5gap4 m M0 M4+need5gap4 m M1 M0+need5gap4 m M2 M1+need5gap4 m M3 M2+need5gap4 m M4 M3≤1*M0+1*M1+0*M2+0*M3+0*M4) : False := by
  have mm0 : M0=m := by omega
  have mm1 : M1=m+1 := by omega
  have mm2 : M2=m := by omega
  have mm3 : M3=m := by omega
  have mm4 : M4=m := by omega
  have nn0 : need5gap4 m M0 M4=m-1 := by
    unfold need5gap4
    rw [mm0,mm4]
    rw [show 2*m+4-((m)+(m))=4 by omega]
    omega
  have nn1 : need5gap4 m M1 M0=0 := by
    unfold need5gap4
    rw [mm1,mm0]
    rw [show 2*m+4-((m+1)+(m))=3 by omega]
    omega
  have nn2 : need5gap4 m M2 M1=0 := by
    unfold need5gap4
    rw [mm2,mm1]
    rw [show 2*m+4-((m)+(m+1))=3 by omega]
    omega
  have nn3 : need5gap4 m M3 M2=m-1 := by
    unfold need5gap4
    rw [mm3,mm2]
    rw [show 2*m+4-((m)+(m))=4 by omega]
    omega
  have nn4 : need5gap4 m M4 M3=m-1 := by
    unfold need5gap4
    rw [mm4,mm3]
    rw [show 2*m+4-((m)+(m))=4 by omega]
    omega
  rw [nn0,nn1,nn2,nn3,nn4] at hMass
  omega

private theorem profile5gap4_1 (m M0 M1 M2 M3 M4 : ℕ) (hm : 5≤m)
    (h0 : M0+M1=2*m+1)
    (h1 : M1+M2=2*m+0)
    (h2 : M2+M3=2*m+1)
    (h3 : M3+M4=2*m+0)
    (h4 : M4+M0=2*m+0)
    (hMass : need5gap4 m M0 M4+need5gap4 m M1 M0+need5gap4 m M2 M1+need5gap4 m M3 M2+need5gap4 m M4 M3≤1*M0+0*M1+1*M2+0*M3+0*M4) : False := by
  have mm0 : M0=m+1 := by omega
  have mm1 : M1=m := by omega
  have mm2 : M2=m := by omega
  have mm3 : M3=m+1 := by omega
  have mm4 : M4=m-1 := by omega
  have nn0 : need5gap4 m M0 M4=m-5 := by
    unfold need5gap4
    rw [mm0,mm4]
    rw [show 2*m+4-((m+1)+(m-1))=4 by omega]
    omega
  have nn1 : need5gap4 m M1 M0=0 := by
    unfold need5gap4
    rw [mm1,mm0]
    rw [show 2*m+4-((m)+(m+1))=3 by omega]
    omega
  have nn2 : need5gap4 m M2 M1=m-1 := by
    unfold need5gap4
    rw [mm2,mm1]
    rw [show 2*m+4-((m)+(m))=4 by omega]
    omega
  have nn3 : need5gap4 m M3 M2=0 := by
    unfold need5gap4
    rw [mm3,mm2]
    rw [show 2*m+4-((m+1)+(m))=3 by omega]
    omega
  have nn4 : need5gap4 m M4 M3=m+3 := by
    unfold need5gap4
    rw [mm4,mm3]
    rw [show 2*m+4-((m-1)+(m+1))=4 by omega]
    omega
  rw [nn0,nn1,nn2,nn3,nn4] at hMass
  omega

private theorem widthCases5gap4 (d0 d1 d2 d3 d4 : ℕ)
    (w0 : d0≤1) (w1 : d1≤1) (w2 : d2≤1) (w3 : d3≤1) (w4 : d4≤1)
    (hSum : d0+d1+d2+d3+d4=2) :
      (d0=1 ∧ d1=1 ∧ d2=0 ∧ d3=0 ∧ d4=0) ∨
      (d0=1 ∧ d1=0 ∧ d2=1 ∧ d3=0 ∧ d4=0) ∨
      (d0=1 ∧ d1=0 ∧ d2=0 ∧ d3=1 ∧ d4=0) ∨
      (d0=1 ∧ d1=0 ∧ d2=0 ∧ d3=0 ∧ d4=1) ∨
      (d0=0 ∧ d1=1 ∧ d2=1 ∧ d3=0 ∧ d4=0) ∨
      (d0=0 ∧ d1=1 ∧ d2=0 ∧ d3=1 ∧ d4=0) ∨
      (d0=0 ∧ d1=1 ∧ d2=0 ∧ d3=0 ∧ d4=1) ∨
      (d0=0 ∧ d1=0 ∧ d2=1 ∧ d3=1 ∧ d4=0) ∨
      (d0=0 ∧ d1=0 ∧ d2=1 ∧ d3=0 ∧ d4=1) ∨
      (d0=0 ∧ d1=0 ∧ d2=0 ∧ d3=1 ∧ d4=1) := by
  have hb0 : d0=0∨d0=1 := by omega
  have hb1 : d1=0∨d1=1 := by omega
  have hb2 : d2=0∨d2=1 := by omega
  have hb3 : d3=0∨d3=1 := by omega
  have hb4 : d4=0∨d4=1 := by omega
  rcases hb0 with rfl|rfl <;> rcases hb1 with rfl|rfl <;> rcases hb2 with rfl|rfl <;>
    rcases hb3 with rfl|rfl <;> rcases hb4 with rfl|rfl <;> simp_all

theorem no_gap_four_mass_arithmetic0711 (m M0 M1 M2 M3 M4 d0 d1 d2 d3 d4 : ℕ)
    (hm : 5≤m) (w0 : d0≤1) (w1 : d1≤1) (w2 : d2≤1) (w3 : d3≤1) (w4 : d4≤1)
    (hSum : d0+d1+d2+d3+d4=2)
    (h0 : M0+M1=2*m+d0)
    (h1 : M1+M2=2*m+d1)
    (h2 : M2+M3=2*m+d2)
    (h3 : M3+M4=2*m+d3)
    (h4 : M4+M0=2*m+d4)
    (hMass : ((2*m-M0)*(2*m+4-(M0+M4))-(5*m+1-M0-M4))+((2*m-M1)*(2*m+4-(M1+M0))-(5*m+1-M1-M0))+((2*m-M2)*(2*m+4-(M2+M1))-(5*m+1-M2-M1))+((2*m-M3)*(2*m+4-(M3+M2))-(5*m+1-M3-M2))+((2*m-M4)*(2*m+4-(M4+M3))-(5*m+1-M4-M3))≤(d0*M0)+(d1*M1)+(d2*M2)+(d3*M3)+(d4*M4)) : False := by
  change need5gap4 m M0 M4+need5gap4 m M1 M0+need5gap4 m M2 M1+need5gap4 m M3 M2+need5gap4 m M4 M3≤(d0*M0)+(d1*M1)+(d2*M2)+(d3*M3)+(d4*M4) at hMass
  have hcases := widthCases5gap4 d0 d1 d2 d3 d4 w0 w1 w2 w3 w4 hSum
  rcases hcases with ⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩|⟨hd0,hd1,hd2,hd3,hd4⟩
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_0 m M0 M1 M2 M3 M4 hm h0 h1 h2 h3 h4 hMass
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_1 m M0 M1 M2 M3 M4 hm h0 h1 h2 h3 h4 hMass
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_1 m M3 M4 M0 M1 M2 hm h3 h4 h0 h1 h2 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_0 m M4 M0 M1 M2 M3 hm h4 h0 h1 h2 h3 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_0 m M1 M2 M3 M4 M0 hm h1 h2 h3 h4 h0 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_1 m M1 M2 M3 M4 M0 hm h1 h2 h3 h4 h0 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_1 m M4 M0 M1 M2 M3 hm h4 h0 h1 h2 h3 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_0 m M2 M3 M4 M0 M1 hm h2 h3 h4 h0 h1 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_1 m M2 M3 M4 M0 M1 hm h2 h3 h4 h0 h1 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)
  · subst d0; subst d1; subst d2; subst d3; subst d4
    exact profile5gap4_0 m M3 M4 M0 M1 M2 hm h3 h4 h0 h1 h2 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hMass)

#print axioms no_gap_four_mass_arithmetic0711
end RectangularH3.Backwards107
