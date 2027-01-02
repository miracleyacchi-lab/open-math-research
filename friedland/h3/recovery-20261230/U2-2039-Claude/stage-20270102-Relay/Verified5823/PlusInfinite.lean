import PlusPell
namespace RectangularH3.U2Jan.PlusPell
open Boundary CentralRate Submission
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 45000
variable {b u:ℕ}
theorem old_false (h:Valid b u) : MultiPlane.check 8 b (H b u)=false := by
  have n:=nonhalf h
  apply Bool.eq_false_iff.mpr
  unfold MultiPlane.check
  rw [rank h]
  intro e
  apply n
  rcases Bool.or_eq_true_iff.mp e with z|z
  · obtain ⟨s,m,f,g,_⟩:=MultiPlane.unpack z
    exact .inl ⟨m,by rw [f,g,Nat.mul_assoc]⟩
  obtain ⟨s,m,f,g,_⟩:=MultiPlane.unpack z
  exact .inr ⟨m,by rw [g,f,Nat.mul_assoc]⟩

theorem upper (h:Valid b u) : Front109.Upper 8 b (T b u) := by
  have ht:=(relations h).1
  have hr : CertificateScope.rank 8 b (H b u)=R b u :=
    (Room.rank_eq (by decide)).trans (rank h)
  obtain ⟨_,big,lo,hi⟩:=h
  have eq : T b u=11*u-2*(b+6) := rfl
  have core:Core 8 b (T b u) := by unfold Core;omega
  have edge:¬Edge 8 b (T b u) := by unfold Edge;dsimp only;omega
  refine ⟨⟨core,edge,?_,by omega⟩,by omega,by omega,High77.returns core edge (by omega),
    Front109.miss_of_size ?_⟩
  · rw [ht]
    constructor
    · apply Bool.eq_false_iff.mpr
      intro e
      rcases Bool.or_eq_true_iff.mp e with e|e
      · have f:=Room.conditions e
        dsimp only at f
        have lb:=f.low
        rw [hr] at lb
        unfold R M at lb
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
        unfold R M at y
        omega
    · rintro ⟨_,_,t,e,o⟩
      rcases o with ⟨_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
  · have x : mass 8 b (T b u) = R b u/8 := by
      unfold mass
      unfold CertificateScope.rank at hr
      rw [←ht] at hr
      rw [show 8+b-2+(8+b-2+T b u)=2*(8+b-2)+T b u by omega] at hr
      exact congrArg (·/8) hr
    rw [x]
    unfold R M
    omega

theorem strictly_more (n:ℕ) : ∃ b t,
    n≤b ∧ Front109.Upper 8 b t ∧ High77.RoutedBand 8 b t ∧
    let c:=8+b-2+t
    let r:=expected 8 b c
    c=r*(8+b-2)/(8*b-r) ∧ ¬HalfBox.Half 8 b r ∧ MultiPlane.check 8 b c=false ∧
      PlusPlane.check 8 b c=true ∧ GridSpan 8 b c r := by
  obtain ⟨b,u,lb,h⟩:=arbitrarily n
  have out:=upper h
  have v:=out.2.1
  refine ⟨b,T b u,lb,out,High77.realized out.1.1 out.1.2.1 (by omega),?_⟩
  dsimp only
  rw [(relations h).1]
  exact ⟨by rw [rank h,last h],by rw [rank h];exact nonhalf h,old_false h,check h,
    PlusPlane.sound (check h)⟩

#print axioms upper
#print axioms old_false
#print axioms strictly_more
end RectangularH3.U2Jan.PlusPell
