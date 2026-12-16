import FourLocal30
import ModTwoGate29

/-! Arbitrary common-specialization mixtures of exact three-plane
charts of every order q≥3 and the four-plane charts of order 4s+3.
In particular this repairs the exceptional single unit of global slack
whenever the larger head still fits the first axis. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open MvPolynomial

theorem triple_local {a b r q : ℕ} (h0 : 3≤q) (ha : q≤a) (hb : q≤b)
    (hcost : 3*(a*b)≤3*r+q*L a b) (e : Fin q ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix e moment).map (eval p)).mulVec := by
  by_cases h2 : q%3=2
  · obtain ⟨n,rfl⟩ : ∃ n, q=ModTwo.t n := ⟨(q-5)/3,by unfold ModTwo.t; omega⟩
    exact ModTwo.actual_local ha hb hcost e
  by_cases h3 : q%6=3
  · obtain ⟨n,rfl⟩ : ∃ n, q=3*(2*n+1) := ⟨q/6,by omega⟩
    exact Bose.bose_local ha hb hcost e
  by_cases h4 : q%6=4
  · obtain ⟨n,rfl⟩ : ∃ n, q=size n := ⟨q/6,by unfold size; omega⟩
    exact even_local ha hb hcost e
  by_cases h1 : q%6=1
  · obtain ⟨n,rfl⟩ : ∃ n, q=3*(2*n)+1 := ⟨q/6,by omega⟩
    exact skolem_local (by omega) ha hb hcost e
  obtain ⟨n,rfl⟩ : ∃ n, q=3*(2*n) := ⟨q/6,by omega⟩
  exact Six.six_local (by omega) ha hb hcost e

theorem three_four {a b r q z u v : ℕ} (hab : a≤b)
    (hq : 3≤q) (hqa : q≤a) (hz : 7≤z) (hz3 : z%4=3) (hza : z≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hcost4 : 4*(a*b)≤4*r+z*L a b)
    (hm : u*q+v*z≤r) : GridSpan a b (3*u+4*v) r := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, z=Four.size n := ⟨(z-7)/4,by unfold Four.size; omega⟩
  have hM : u*Fintype.card (Fin q)+v*Fintype.card (Four.Point n)≤r := by
    simpa only [Four.Point,Fintype.card_fin] using hm
  have h := Hetero.join_mix hM (moment (t:=q)) (Four.mark (t:=Four.size n))
    (triple_local hq hqa (hqa.trans hab) hcost)
    (Four.actual_local hza (hza.trans hab) hcost4)
  simpa only [Fintype.card_fin,Nat.mul_comm u 3,Nat.mul_comm v 4] using h

theorem two_four {a b r p z u v : ℕ} (hab : a≤b)
    (hp : 3≤p) (hpa : p≤a) (hz : 7≤z) (hz3 : z%4=3) (hza : z≤a)
    (hcost : 2*(a*b)≤2*r+p*L a b) (hcost4 : 4*(a*b)≤4*r+z*L a b)
    (hm : u*p+v*z≤r) : GridSpan a b (2*u+4*v) r := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, z=Four.size n := ⟨(z-7)/4,by unfold Four.size; omega⟩
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local hp hpa hab hcost
  let : Fintype P := fp
  have hM : u*Fintype.card P+v*Fintype.card (Four.Point n)≤r := by
    simpa only [hP,Four.Point,Fintype.card_fin] using hm
  have h := Hetero.join_mix hM mark (Four.mark (t:=Four.size n)) hF
    (Four.actual_local hza (hza.trans hab) hcost4)
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 4] using h

theorem repair_one {a b c r q : ℕ} (hab : a≤b) (hc : c≠1)
    (h0 : 4≤q) (h2 : q%3=2) (h1 : c%3=1) (ha : 4*q≤3*a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q+1≤3*r) : GridSpan a b c r := by
  let z := (4*q+1)/3
  let u := (c-4)/3
  have hcv : c=3*u+4*1 := by unfold u; omega
  have hz : 3*z=4*q+1 := by unfold z; omega
  have hz3 : z%4=3 := by unfold z; omega
  have hcost4 : 4*(a*b) ≤ 4*r+z*L a b := by
    have h := Nat.mul_le_mul_right (L a b) (show 4*q≤3*z by omega)
    rw [Nat.mul_assoc 4 q,Nat.mul_assoc 3 z] at h
    omega
  have hbudget : 3*(u*q+1*z)=c*q+1 := by
    calc
      _ = 3*u*q+3*z := by ring
      _ = _ := by rw [hz,hcv]; ring
  rw [hcv]
  exact three_four hab (by omega : 3≤q) (by omega) (by omega : 7≤z) hz3 (by omega)
    hcost hcost4 (by omega)

theorem unpadded30 {a b c r q : ℕ} (hab : a≤b) (hc : c≠1)
    (h0 : 4≤q) (ha : q≤a) (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hready : Ready29 a b c q r ∨ 4*q≤3*a) : GridSpan a b c r := by
  by_cases h : Ready29 a b c q r
  · exact all_residues_grid hab hc h0 ha hcost hm h
  have hfit := hready.resolve_left h
  unfold Ready29 at h
  exact repair_one hab hc h0 (by omega) (by omega) hfit hcost (by omega)

#print axioms triple_local
#print axioms three_four
#print axioms two_four
#print axioms repair_one
#print axioms unpadded30
end RectangularH3.ShortPencil.Steiner.Directed
