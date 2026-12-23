import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107

private def gm1059 (m d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  (2*m+d0+d2+d4-d1-d3)/2
private def mass1059 (M d : ℕ) : ℕ := if d=2 then M else 0
private def cap1059 (m M dprev : ℕ) : ℕ := if dprev=0 then 5*((2*m-M)/3) else 0

private theorem profile1059 : ∀ m : Fin 22, ∀ d0 d1 d2 d3 d4 : Fin 3,
  (m.val=10∨m.val=11∨m.val=12∨m.val=13∨m.val=15∨m.val=16∨m.val=18∨m.val=21) →
  d0.val+d1.val+d2.val+d3.val+d4.val=6 →
  let M0:=gm1059 m.val d0.val d1.val d2.val d3.val d4.val
  let M1:=gm1059 m.val d1.val d2.val d3.val d4.val d0.val
  let M2:=gm1059 m.val d2.val d3.val d4.val d0.val d1.val
  let M3:=gm1059 m.val d3.val d4.val d0.val d1.val d2.val
  let M4:=gm1059 m.val d4.val d0.val d1.val d2.val d3.val
  cap1059 m.val M0 d4.val+cap1059 m.val M1 d0.val+cap1059 m.val M2 d1.val+
    cap1059 m.val M3 d2.val+cap1059 m.val M4 d3.val <
  mass1059 M0 d0.val+mass1059 M1 d1.val+mass1059 M2 d2.val+
    mass1059 M3 d3.val+mass1059 M4 d4.val := by decide +kernel

theorem five_gap5_width_two_profile1059 (m M0 M1 M2 M3 M4 d0 d1 d2 d3 d4 : ℕ)
  (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21)
  (w0:d0≤2) (w1:d1≤2) (w2:d2≤2) (w3:d3≤2) (w4:d4≤2)
  (hSum:d0+d1+d2+d3+d4=6)
  (h0:M0+M1=2*m+d0) (h1:M1+M2=2*m+d1) (h2:M2+M3=2*m+d2)
  (h3:M3+M4=2*m+d3) (h4:M4+M0=2*m+d4) :
  (if d4=0 then 5*((2*m-M0)/3) else 0)+
  (if d0=0 then 5*((2*m-M1)/3) else 0)+
  (if d1=0 then 5*((2*m-M2)/3) else 0)+
  (if d2=0 then 5*((2*m-M3)/3) else 0)+
  (if d3=0 then 5*((2*m-M4)/3) else 0) <
  (if d0=2 then M0 else 0)+(if d1=2 then M1 else 0)+(if d2=2 then M2 else 0)+
  (if d3=2 then M3 else 0)+(if d4=2 then M4 else 0) := by
  have mm0 : M0=gm1059 m d0 d1 d2 d3 d4 := by unfold gm1059;omega
  have mm1 : M1=gm1059 m d1 d2 d3 d4 d0 := by unfold gm1059;omega
  have mm2 : M2=gm1059 m d2 d3 d4 d0 d1 := by unfold gm1059;omega
  have mm3 : M3=gm1059 m d3 d4 d0 d1 d2 := by unfold gm1059;omega
  have mm4 : M4=gm1059 m d4 d0 d1 d2 d3 := by unfold gm1059;omega
  have h:=profile1059 ⟨m,by omega⟩ ⟨d0,by omega⟩ ⟨d1,by omega⟩ ⟨d2,by omega⟩
    ⟨d3,by omega⟩ ⟨d4,by omega⟩ hm hSum
  rw [←mm0,←mm1,←mm2,←mm3,←mm4] at h
  exact h
#print axioms five_gap5_width_two_profile1059
end RectangularH3.Backwards107
