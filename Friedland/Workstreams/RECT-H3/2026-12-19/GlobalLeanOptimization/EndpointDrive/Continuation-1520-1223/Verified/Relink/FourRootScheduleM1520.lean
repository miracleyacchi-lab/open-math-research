import FourRootSchedule1520
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

theorem root_schedule_m1520 {l m k D:ℕ}
    (hl:0<l) (hlm:l≤m) (hD:0<D)
    (hk:D+2≤k) (hcap:k*l≤(D+2)*m) :
    ∃ (W:Fin (D+2)→ℕ) (col:∀j:Fin (D+2),Fin (W j)→Fin k)
      (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ),
      ((∑j,W j)=k ∨ ((∑j,W j)≤k+D+1 ∧ 2≤W (⟨0,by omega⟩) ∧ 2≤W (⟨1,by omega⟩))) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0 := by
  let q:=m/l
  let v:=m%l
  have hq:0<q := Nat.div_pos hlm hl
  have hv:v<l := Nat.mod_lt _ hl
  have hm:q*l+v=m := by dsimp [q,v]; nlinarith [Nat.mod_add_div m l]
  have hS:=root_schedule1520 hl hq hv hD hk (by rw [hm];exact hcap)
  rwa [hm] at hS

#print axioms root_schedule_m1520
end
end RectangularH3.Four.V24
