import U2Bare127
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
def vv128 (a h g:Nat):Nat:=count a h g+count a h (next a g)
def shape128 (a h s:Nat):Prop:=(a=5 ∨ a=6) ∧ h<a ∧
  (4*(h-1)<a*s ∧ a*s≤4*h)

theorem form128 (ha:shape128 a h s) (hg:g<a):
    let i:=ar127 a g
    let j:=br127 a g
    let v:=vv128 a h (prev a g)
    let w:=vv128 a h i
    let z:=vv128 a h j
    i<a ∧ j<a ∧ i≠g ∧ j≠g ∧ i≠j ∧ next a i≠g ∧ next a j≠g ∧
    prev a g<a ∧ next a (prev a g)=g ∧ count a h g≤1 ∧ vv128 a h g≤2 ∧
    s≤v+w ∧ v+w+4≤a+s ∧ s≤v+z ∧ v+z+4≤a+s:=by
  have all:∀a:Fin 7,∀h:Fin a.val,∀s:Fin 4,
      (a.val=5 ∨ a.val=6) ∧ 4*(h.val-1)<a.val*s.val ∧ a.val*s.val≤4*h.val→
      ∀g:Fin a.val,
        let i:=ar127 a.val g.val
        let j:=br127 a.val g.val
        let v:=vv128 a.val h.val (prev a.val g.val)
        let w:=vv128 a.val h.val i
        let z:=vv128 a.val h.val j
        i<a.val ∧ j<a.val ∧ i≠g.val ∧ j≠g.val ∧ i≠j ∧ next a.val i≠g.val ∧ next a.val j≠g.val ∧
        prev a.val g.val<a.val ∧ next a.val (prev a.val g.val)=g.val ∧
        count a.val h.val g.val≤1 ∧ vv128 a.val h.val g.val≤2 ∧
        s.val≤v+w ∧ v+w+4≤a.val+s.val ∧ s.val≤v+z ∧ v+z+4≤a.val+s.val:=by decide +kernel
  obtain ⟨a56,sm,lo,up⟩:=ha
  have t:s<4:=by
    rcases a56 with rfl|rfl <;>omega
  exact all ⟨a,by omega⟩ ⟨h,sm⟩ ⟨s,t⟩ ⟨a56,lo,up⟩ ⟨g,hg⟩

theorem val128 (ha:0<a) (eq:r=a*m+h) (i:Nat):
    count a r i=m+count a h i:=by
  have f (t:Nat):t*r/a=t*h/a+t*m:=by
    rw [eq,Nat.mul_add,Nat.mul_left_comm t a m,Nat.add_comm (a*(t*m)),
      Nat.add_mul_div_left _ _ ha]
  have step:i*h/a≤(i+1)*h/a:=Nat.div_le_div_right (Nat.mul_le_mul_right h (Nat.le_succ i))
  unfold count
  rw [f,f,Nat.succ_mul i m]
  omega

theorem share128 (ha:0<a) (eq:r=a*m+h) (cost:b+d=2*m) (i:Nat):
    shared a b r i=d+vv128 a h i:=by
  unfold shared vv128
  rw [val128 ha eq,val128 ha eq]
  omega

theorem bounds128 (ha:shape128 a h s) (eq:r=a*m+h) (cost:b+d=2*m)
    (hi:i<a):
    m≤count a r i ∧ count a r i≤m+1 ∧ shared a b r i≤d+2 ∧
    m-2*(d+2)≤spare a b r i:=by
  have ha':0<a:=by omega
  obtain ⟨_,_,_,_,_,_,_,hp,_,u,v,_⟩:=form128 ha hi
  have old:vv128 a h (prev a i)≤2:=(form128 ha hp).2.2.2.2.2.2.2.2.2.2.1
  unfold spare
  rw [val128 ha' eq,share128 ha' eq cost,share128 ha' eq cost]
  omega

#print axioms form128
#print axioms bounds128
end RectangularH3.U2Jan.Num120
