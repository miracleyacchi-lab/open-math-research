import DirectedEntry27
import SkolemBreak27

namespace RectangularH3.ShortPencil.Steiner.Directed
open _root_.RectangularH3.ShortPencil.Steiner.Break

theorem failures {a b c r : ℕ} (ha : 7≤a) (ha' : a%6=4)
    (hb : 2*a+1≤b) (hc : c+a=2*b+2)
    (he : 3*(a*b)=a*(L a b+c)) (hr : 3*r≤c*a+2) :
    ¬ AllSteinerGate a b c r ∧ ¬ MixedOptimalGate a b c r ∧
    ¬ Wide.Gate a b c r ∧ ¬ Wide.OddGate a b c r := by
  have hx : ∀ q, AdmissibleHead q → q≤a → 3*(a*b)≤3*r+q*L a b → False := by
    intro q hq hqa hcost
    have hle := force_whole_head (by unfold L; omega) hr he hcost
    unfold AdmissibleHead at hq
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨q,hq,hqa,_,_,hcost⟩ := all_steiner_gate_iff.mp h
    exact hx q hq hqa hcost
  · rintro ⟨_,hl,hm⟩
    obtain ⟨_,_,_,q,_,_,_,hq,hqa,_,_,hcost⟩ := (optimized_mix_budget_iff hl).mp hm
    rw [Nat.mul_sub_left_distrib] at hcost
    exact hx q hq hqa (by omega)
  · intro h
    obtain ⟨_,_,_,p,_,_,hp,hcost⟩ := Wide.gate_iff.mp h
    have hpt : 2*a≤3*p := by
      by_contra! hfalse
      have h := Nat.mul_le_mul_right (L a b) (show 3*p+1≤2*a by omega)
      rw [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_assoc] at h
      rw [Nat.mul_add,Nat.mul_comm a c] at he
      have hl : 4<L a b := by unfold L; omega
      omega
    have hn := Nat.mul_le_mul_left (c/2) (show 2*a+1≤3*p by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (c/2) 3] at hn
    have hca : c*a=c/2*(2*a) := by
      rw [←Nat.mul_assoc,show c/2*2=c by omega]
    omega
  · rintro ⟨h,_⟩; omega

theorem full_failure {x y z r : ℕ}
    (h : 2*r+x*L x y<2*(x*y) ∧ 3*r+x*L x y<3*(x*y)) :
    ¬ AllSteinerGate x y z r ∧ ¬ MixedOptimalGate x y z r ∧
    ¬ Wide.Gate x y z r ∧ ¬ Wide.OddGate x y z r := by
  have h' := no_alternate (z:=z) h
  refine ⟨h'.1,?_,?_,h'.2.2⟩
  · rintro ⟨_,hl,hm⟩
    obtain ⟨_,_,_,q,_,_,_,_,hqa,_,_,hcost⟩ := (optimized_mix_budget_iff hl).mp hm
    rw [Nat.mul_sub_left_distrib] at hcost
    have := Nat.mul_le_mul_right (L x y) hqa
    omega
  · intro hg
    obtain ⟨_,_,_,_,_,hp,_,hcost⟩ := Wide.gate_iff.mp hg
    have := Nat.mul_le_mul_right (L x y) hp
    omega

/-- On the entire aligned even family, the selector from the first
part of this wave and the old homogeneous and two-plane gates all fail.
Both divisible and nondivisible third-axis cases are included. -/
theorem directed_gain {a b c : ℕ} (ha : 7≤a) (ha' : a%6=4)
    (hb : 2*a+1≤b) (hc : c+a=2*b+2) :
    Strict a b c ∧ L a b+5≤c ∧
    ¬ AllSteinerCertified a b c ∧ ¬ MixedOptimalCertified a b c ∧
    ¬ Wide.Certified a b c ∧ ¬ Wide.OddCertified a b c ∧
    GridSpan a b c (expected a b c) := by
  let r := expected a b c
  have hL : L a b+c=3*b := by unfold L; omega
  have he : 3*(a*b)=a*(L a b+c) := by rw [hL]; ring
  have hs : Strict a b c := by
    refine ⟨by omega,by omega,by omega,?_⟩
    unfold Upper
    have := Nat.mul_le_mul_right (b-1) (show 3≤a-1 by omega)
    omega
  have hr : c*a≤3*r ∧ 3*r≤c*a+2 := expected_between_thirds (by omega) he
  have hmain := failures ha ha' hb hc he hr.2
  have hx := full_failure (z:=b) (y:=c) (x:=a) (r:=r)
    (alternate_cost ha le_rfl (by omega) (by omega) (by unfold L; omega) hr.2)
  have hy := full_failure (z:=a) (y:=c) (x:=b) (r:=r)
    (alternate_cost ha (by omega) (by omega) (by omega) (by unfold L; omega) hr.2)
  refine ⟨hs,by unfold L; omega,?_,?_,?_,?_,?_⟩
  · rintro (h|h|h)
    · exact hmain.1 h
    · exact hx.1 h
    · exact hy.1 h
  · rintro (h|h|h)
    · exact hmain.2.1 h
    · exact hx.2.1 h
    · exact hy.2.1 h
  · rintro (h|h|h)
    · exact hmain.2.2.1 h
    · exact hx.2.2.1 h
    · exact hy.2.2.1 h
  · rintro (h|h|h)
    · exact hmain.2.2.2 h
    · exact hx.2.2.2 h
    · exact hy.2.2.2 h
  · have heq : size (a/6)=a := by unfold size; omega
    exact even_aligned (by omega) (by omega) heq.le (by rwa [heq])

#print axioms directed_gain
end RectangularH3.ShortPencil.Steiner.Directed
