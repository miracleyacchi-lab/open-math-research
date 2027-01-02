import U2Wide
import U2RoomCone
import U2CompactSearch
namespace RectangularH3.U2Jan.Uniform
/-- Two-group interpolation. The three alternatives are a uniform
    interval, a scalar capacity test, and a cyclic allocation test. -/
def Family : Prop :=
  ∀ a b c : ℕ, 4≤a → a≤b → b<c → c<(a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (5≤a ∧ a≤8 ∧ 41≤b ∧ a+b-2+5≤c ∧ (
      (let t := c-(a+b-2)
       let m := r/a
       (6000≤b ∧ b≤20*t ∧ 6*t≤b) ∨
       (2001≤b ∧ b≤7*t ∧ 3*t+150≤b ∧
           (a ∣ r ∨ a*(2*m-b+1)≤r*(a+b-2+c)-a*b*c))) ∨
      (let t := c-(a+b-2)
       let m := r/a
       let D := 2*m-b
       ∃ F : ℕ, b+D=2*m ∧ 2*D≤t ∧ 1≤D ∧
         (7*(2*b+t+4)+32)/8 + F*(2*D+2)<m*D ∧ 3*(D+2)≤F ∧
         2*(m+1)+(D+2)+5≤c ∧ c≤2*m+F ∧ a+2*(D+2)+m+1≤b ∧
         F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1))) ∨
      (let nxt : Fin a → Fin a := fun i => ⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
       let prev : Fin a → Fin a := fun i => ⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
       let M : Fin a → ℕ := fun i => (i.val+1)*r/a-i.val*r/a
       let h : Fin a → ℕ := fun i => M i + M (nxt i) - b
       ∃ D F : ℕ, ∃ x : Fin a → ℕ, 2*D≤F ∧ ∀ i,
         let j := prev i
         let g := nxt (nxt i)
         let n := M g+M (prev g)
         let l := c-n
         b+h i=M i+M (nxt i) ∧ h i≤D ∧ F+1≤x i ∧ x i+F≤M i ∧
         a+2*D+M g≤b ∧ h i+5≤l ∧ h j+5≤l ∧ l+x i≤M i ∧ l+1≤x j ∧
         F+(a+2*D)≤(F-2*D)*l ∧ (b-M g)*l+n+x i*h i≤r+M i*h i+x j*h j))) →
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

open RectangularH3 RectangularH3.U2Jan
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem all_inputs : Family := by
  intro a b c ha hab hbc htop r cond
  obtain ⟨lo,up,hb,edge,h⟩ := cond
  have cc : c=a+b-2+(c-(a+b-2)) := by omega
  change GridSpan a b c (expected a b c)
  rcases h with h|h|h
  · rcases h with ⟨big,l,u⟩|⟨big,l,u,w⟩
    · exact (congrArg (fun d => GridSpan a b d (expected a b d)) cc).mpr (Room.cone lo up big l u)
    · exact Compact.wideStrip lo up big l u cc w
  · obtain ⟨F,md,dt,pos,pay,wide,tall,short,low,space⟩ := h
    let D := 2*(r/a)-b
    have ok : Room.Conditions a b c (c-(a+b-2)) r (r/a) D F :=
      ⟨lo,up,hb,by omega,rfl,md,dt,pos,pay,wide,tall,short,low,space⟩
    exact Room.grid ok (Room.slack lo (Room.rank_eq lo).symm)
  · obtain ⟨D,F,x,bd,localData⟩ := h
    exact Compact.grid (a:=a) (b:=b) (c:=c) (r:=r) (D:=D) (F:=F) (x:=x)
      ⟨lo,up,bd,localData⟩

#print axioms all_inputs
end RectangularH3.U2Jan.Uniform
