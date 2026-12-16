import PacketRankJumpOpen

namespace RectangularH3.Packet.RankJump
open Matrix MvPolynomial
noncomputable section
variable {a b c r k : ℕ}

def axis {n : ℕ} (j : Fin n) (i : Fin n) : ℂ := if i=j then 1 else 0

theorem jump (h : ComplexSpan (k+a) (k+b) c r) (hr : a*b≤r) :
    ComplexSpan (k+a) (k+b) (c+1) (r+k) := by
  classical
  obtain ⟨p,hjac,hbot⟩ := ((jac_chart h).pair (bottom_chart (c:=c) k hr)).ex
  let x (t : Fin r) (i : Fin (k+a)) := p (t,.inl i)
  let y (t : Fin r) (j : Fin (k+b)) := p (t,.inr (.inl j))
  let z (t : Fin r) (l : Fin c) := p (t,.inr (.inr l))
  refine ⟨Fin.addCases x (fun t => axis (Fin.castAdd a t)),
    Fin.addCases y (fun t => axis (Fin.castAdd b t)),
    Fin.addCases (fun t => Fin.lastCases 0 (z t)) (fun _ => axis (Fin.last c)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hjac (fun v => T v.1 v.2.1 v.2.2.castSucc)
  obtain ⟨w,hw⟩ := hbot (fun v => T (v.1.natAdd k) (v.2.natAdd k) (Fin.last c))
  let S (i : Fin (k+a)) (j : Fin (k+b)) :=
    T i j (Fin.last c) - ∑ t, x t i * (y t j * w t)
  have hS (i : Fin a) (j : Fin b) : S (i.natAdd k) (j.natAdd k) = 0 := by
    have hh := congrFun hw (i,j)
    rw [Matrix.mulVec_apply_eq_sum] at hh
    unfold S
    rw [← hh]
    simp [bottom,x,y,mul_assoc]
  let u' (t : Fin k) : Fin (k+a) → ℂ :=
    Fin.addCases (fun _ => 0) (fun i => S (i.natAdd k) (Fin.castAdd b t))
  let v' (t : Fin k) (j : Fin (k+b)) := S (Fin.castAdd a t) j
  have neq {n : ℕ} (i : Fin n) (j : Fin k) : i.natAdd k ≠ j.castAdd n := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
    omega
  have hend (i : Fin (k+a)) (j : Fin (k+b)) :
      (∑ t : Fin k, (u' t i * axis (Fin.castAdd b t) j +
          axis (Fin.castAdd a t) i * v' t j)) = S i j := by
    revert j
    refine Fin.addCases ?_ ?_ i
    · intro i j
      simp [u',axis,v']
    · intro i
      apply Fin.addCases
      · intro j
        simp [u',axis,v',neq]
      · intro j
        simp [u',axis,v',hS,neq]
  refine ⟨Fin.addCases (fun t i => q (t,.inl i)) u',
    Fin.addCases (fun t j => q (t,.inr (.inl j))) v',
    Fin.addCases (fun t => Fin.lastCases (w t) (fun l => q (t,.inr (.inr l)))) (fun _ _ => 0), ?_⟩
  intro i j
  apply Fin.lastCases
  · rw [Fin.sum_univ_add]
    simpa [axis,S] using (show T i j (Fin.last c) =
      (∑ t, x t i * (y t j * w t)) +
        ∑ t : Fin k, (u' t i * axis (Fin.castAdd b t) j +
          axis (Fin.castAdd a t) i * v' t j) by rw [hend]; unfold S; ring)
  · intro l
    rw [Fin.sum_univ_add]
    have hh := congrFun hq (i,j,l)
    rw [action] at hh
    simpa [axis,x,y,z] using hh.symm

#print axioms jump
end
end RectangularH3.Packet.RankJump
