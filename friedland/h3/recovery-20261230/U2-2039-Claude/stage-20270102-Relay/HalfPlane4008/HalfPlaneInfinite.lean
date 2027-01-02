import HalfPlaneFamily
namespace RectangularH3.U2Jan.HalfFamily
open Boundary Submission CentralRate
set_option Elab.async false
set_option maxHeartbeats 5000000

theorem old_upper (n:ℕ) (h:300≤n) :
    Front109.Upper 8 (width n) (56*n+44) ∧ Goal 8 (width n) (56*n+44) := by
  obtain ⟨core,edge,frac,wid,goal⟩:=family n h
  have ht : 8+width n-2+(56*n+44)=height n := by unfold width height;omega
  have hr : CertificateScope.rank 8 (width n) (height n)=rank n :=
    (Room.rank_eq (by decide)).trans (rank_eq n)
  refine ⟨⟨⟨core,edge,?_,by unfold width;omega⟩,frac,wid,High77.returns core edge (by omega),Front109.miss_of_size ?_⟩,goal⟩
  · rw [ht]
    constructor
    · apply Bool.eq_false_iff.mpr
      intro e
      rcases Bool.or_eq_true_iff.mp e with e|e
      · have f:=Room.conditions e
        dsimp only at f
        have lo:=f.low
        rw [hr] at lo
        unfold width rank at lo
        omega
      · unfold Compact.check at e
        dsimp only at e
        rw [hr] at e
        have x:=(of_decide_eq_true e).2.2.2 (0:Fin 8)
        unfold Compact.good at x
        dsimp only at x
        have y:=x.2.2.2.2.1
        have v : (Compact.A (0:Fin 8)).val=2 := by decide
        unfold Compact.maxD count59 dist59 at y
        rw [v] at y
        unfold width rank at y
        omega
    · rintro ⟨_,_,t,e,o⟩
      unfold width height at e
      unfold width at o
      rcases o with ⟨_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
  · have x : mass 8 (width n) (56*n+44) = rank n /8 := by
      unfold mass
      unfold CertificateScope.rank at hr
      rw [←ht] at hr
      rw [show 8+width n-2+(8+width n-2+(56*n+44))=2*(8+width n-2)+(56*n+44) by omega] at hr
      exact congrArg (·/8) hr
    rw [x]
    unfold width rank
    omega

#print axioms old_upper
end RectangularH3.U2Jan.HalfFamily
