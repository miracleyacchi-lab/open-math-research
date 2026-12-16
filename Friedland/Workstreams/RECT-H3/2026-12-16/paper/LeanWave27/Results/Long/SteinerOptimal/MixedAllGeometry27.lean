import SkolemLocal27
import BoseMix26
import AllSteinerGate26

namespace RectangularH3.ShortPencil.Steiner
open MvPolynomial
noncomputable section

theorem triple_local {a b t r : ℕ} (h : AdmissibleHead t) (ha : t≤a) (hb : t≤b)
    (hcost : 3*(a*b)≤3*r+t*L a b) (q : Fin t ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (eval p)).mulVec := by
  have h₂ : ∀ n : ℕ, 6*n+1=3*(2*n)+1 := fun _ => by omega
  have h₃ : ∀ n : ℕ, 6*n+3=3*(2*n+1) := fun _ => by omega
  have H : (∃ n, 0<n ∧ t=3*(2*n)+1) ∨ (∃ n, t=3*(2*n+1)) := by
    simpa only [h₂,h₃] using (admissible_head_iff t).mp h
  rcases H with ⟨n,hn,rfl⟩|⟨n,rfl⟩
  · exact skolem_local hn ha hb hcost q
  · exact Bose.bose_local ha hb hcost q

theorem two_three_grid {a b u v t j r : ℕ} (hab : a≤b)
    (ht : 3≤t) (ha : t≤a) (hj : AdmissibleHead j) (h₃ : j≤a)
    (hmark : u*t+v*j≤r) (hpair : 2*(a*b)≤2*r+t*L a b)
    (htriple : 3*(a*b)≤3*r+j*L a b) :
    GridSpan a b (2*u+3*v) r := by
  classical
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local ht ha hab hpair
  let : Fintype P := fp
  have hm : u*Fintype.card P+v*Fintype.card (Fin j)≤r := by rwa [hP,Fintype.card_fin]
  have h := Hetero.join_mix hm mark (moment (t:=j)) hF
    (triple_local hj h₃ (h₃.trans hab) htriple)
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using h

#print axioms triple_local
#print axioms two_three_grid
end
end RectangularH3.ShortPencil.Steiner
