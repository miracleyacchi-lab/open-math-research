import U2Counts63
import U2Stage61
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

theorem half64 (st:Strict a b c) (h:base a b c) (lc:L a b≤c) :
    2*expected a b c≤a*c:=by
  obtain ⟨_,eq,_,_,_⟩:=facts (project h)
  have ha:=st.first
  have ab:=st.ordered₁
  have hl:L a b+2=a+b:=by unfold L;omega
  obtain ⟨sum,_,rev⟩:=Reduction980.volume (c:=c) ha ab (by omega)
  have tiny:2*(c+L a b)≤a*c:=by
    have t:=Nat.mul_le_mul_right c ha
    omega
  have room:=Nat.mul_le_mul_left (a*c) (show 2*b+1≤c+L a b by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0<c+L a b by omega)
  nlinarith only [tiny,room,rev,congrArg (fun z=>z*(c+L a b)) sum]

theorem fit64 (ha:3≤a) (ac:2*r≤a*c) (g:Fin a) :
    count59 r g + count59 r (prev59 g) ≤ c:=by
  have hp:0<a:=by omega
  have n1 (j:Fin a):count59 r (next59 j)=dist59 a r (j.val+1):=by
    unfold count59 next59
    dsimp only
    split
    · rfl
    rename_i h
    rw [show j.val+1=0+a by omega,periodic59 hp]
  have aux (i:Fin a):count59 r i + count59 r (next59 i) ≤ c:=by
    rw [n1]
    change dist59 a r i.val+_≤_
    have p:=step59 a r i.val
    have q:=step59 a r (i.val+1)
    have upper:=Nat.div_le_div_right (c:=a) (Nat.add_le_add_left ac (i.val*r))
    rw [Nat.add_mul_div_left _ _ hp,←Nat.add_mul] at upper
    rw [show i.val+1+1=i.val+2 by omega] at q
    omega
  have h:=aux (prev59 g)
  rwa [(cycle59 ha g).2.1,Nat.add_comm] at h

def rec64 (c:ℕ) (lc uo vsc:Pt61 a b r→ℂ) (dst:Pt61 a b r→Fin a) (g:Fin a)
    (y:Pt61 a b r→Fin b→ℂ) (X:∀i:Fin a,Fin (shared59 b r i)→Fin b→ℂ)
    (P:Matrix (Fin (K63 b r g)) (Fin b) ℂ) (ζ:Pt61 a b r→Fin (ell63 c r g)→ℂ) :=
  {x | ∃ t, x=tens (P.mulVec (y t)) (ζ t)} ∪
  {x | ∃ u, dst u=g ∧ ∃ w∈WspC y (X u.1) u.1, x=tens (P.mulVec (jvec lc uo vsc y u w)) (ζ u)}

def Local64 (c:ℕ) (lc uo vsc:Pt61 a b r→ℂ) (dst:Pt61 a b r→Fin a) (g:Fin a):Prop:=
  ∃ (y:Pt61 a b r→Fin b→ℂ) (X:∀i:Fin a,Fin (shared59 b r i)→Fin b→ℂ)
    (P:Matrix (Fin (K63 b r g)) (Fin b) ℂ) (ζ:Pt61 a b r→Fin (ell63 c r g)→ℂ),
    BlockOK y X ∧ (∀v,P.mulVec v=0 → v∈Ublk y g) ∧ (∀t,t∈D63 b r g→ζ t=0) ∧
    span ℂ (rec64 c lc uo vsc dst g y X P ζ)=⊤

theorem localGrid64 (ha:3≤a) (hc:0<c) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (ac:2*r≤a*c)
    (lc uo vsc:Pt61 a b r→ℂ) (dst:Pt61 a b r→Fin a)
    (dist:∀j u,j≠u→j.1=u.1→lc j≠lc u ∨ uo j≠uo u)
    (same:∀j u,j.1=u.1→lc j=lc u→dst j=dst u)
    (recv:∀g,Local64 c lc uo vsc dst g):GridSpan a b c r:=by
  refine planGrid61 ha hc lo up ⟨lc,uo,vsc,dst,dist,same,fun g=>?_⟩
  obtain ⟨y,X,P,ζ,bl,ker,zero,all⟩:=recv g
  obtain ⟨z,Q,sur,kq,proj⟩:=Q63 ha lo up g (fit64 ha ac g) ζ zero
  refine ⟨y,X,z,bl,recv_of_quot Sigma.fst next59 lc uo vsc dst y z
    (fun u=>WspC y (X u.1) u.1) Prod.fst Prod.snd g P Q sur ?_ kq ?_⟩
  · intro v hv
    apply (show Ublk y g ≤ span ℂ (y '' {t|t.1=g}) from ?_) (ker v hv)
    apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨g,j⟩,rfl,rfl⟩
  rw [eq_top_iff,←all]
  apply span_mono
  rintro _ (⟨t,rfl⟩|⟨u,hg,w,hw,rfl⟩)
  · exact .inl ⟨(t,g),rfl,by rw [proj]⟩
  exact .inr ⟨u,hg,w,hw,by rw [proj]⟩
#print axioms half64
#print axioms fit64
#print axioms localGrid64
end
end RectangularH3.U2Jan
