import U2Receive99
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

section
variable {I J:Type} [Fintype I] [DecidableEq I]
  {P Q h h' s z m:ℕ}

structure Fits100 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a)
    (Y:I→Fin K→ℂ) (Z:I→Fin (m+2)→ℂ) (W:I→Submodule ℂ (I→ℂ))
    (A:Pack77 P h K (m+2) ℂ) (B:Pack77 Q h' K (m+2) ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (R:J→Fin K→ℂ) (T:J→Fin (m+2)→ℂ) : Prop where
  first:∃e:Fin P↪I,Matches99 lc uo vsc dst g Y Z W A e
  second:∃e:Fin Q↪I,Matches99 lc uo vsc dst g Y Z W B e
  additional:∀k,newColumn91 m extra k ∈space99 lc uo vsc dst g Y Z W
  ordinary:∀j,∃t,Y t=R j ∧ Z t=T j

theorem Fits100.top {lc uo vsc:I→ℂ} {dst:I→Fin a} {g:Fin a}
    {Y:I→Fin K→ℂ} {Z:I→Fin (m+2)→ℂ} {W:I→Submodule ℂ (I→ℂ)}
    {A:Pack77 P h K (m+2) ℂ} {B:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {R:J→Fin K→ℂ} {T:J→Fin (m+2)→ℂ}
    (fit:Fits100 lc uo vsc dst g Y Z W A B extra R T)
    (full:added91 A B extra ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    space99 lc uo vsc dst g Y Z W=⊤:=by
  obtain ⟨⟨_,left⟩,⟨_,right⟩,add,ord⟩:=fit
  rw [eq_top_iff,←full]
  refine sup_le (sup_le (sup_le left.embedded right.embedded) (span_le.mpr ?_)) (span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact add i
  rintro _ ⟨j,rfl⟩
  obtain ⟨t,hy,hz⟩:=ord j
  change tensor (R j) (T j)∈space99 lc uo vsc dst g Y Z W
  rw [←hy,←hz]
  exact ordinary99 _ _ _ _ _ _ _ _ t

variable {U:Type} [Fintype U] [DecidableEq U] [Fintype J]
theorem transport100 (hp:h+1≤P) (hq:h'+1≤Q) (slots:J→Finset U)
    (cond:Cond95 P h Q h' K m s z slots)
    (goal:Prop)
    (assign:∀ (A:Pack77 P h K (m+2) ℂ) (B:Pack77 Q h' K (m+2) ℂ)
      (extra:Extra91 s z→Fin K→ℂ) (y:U→Fin K→ℂ)
      (R:J→Fin K→ℂ) (T:J→Fin (m+2)→ℂ),
      A.Proper→B.Proper→(∀j,R j∈allowed96 y (slots j))→
      (∃(lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ)
        (Z:I→Fin (m+2)→ℂ) (W:I→Submodule ℂ (I→ℂ)),
        Fits100 lc uo vsc dst g Y Z W A B extra R T ∧
        (space99 lc uo vsc dst g Y Z W=⊤→goal))):goal:=by
  obtain ⟨A,B,extra,y,R,T,ha,hb,hy,top⟩:=eq84_96 hp hq slots cond
  obtain ⟨_,_,_,_,_,_,_,_,fit,close⟩:=assign A B extra y R T ha hb hy
  exact close (fit.top top)

end

def Local100 (K l:ℕ) (nxt:Fin a→Fin a) (lc uo vsc:IBPt prv d f→ℂ)
    (dst:IBPt prv d f→Fin a) (g:Fin a):Prop:=
  ∃(C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (Z:IBPt prv d f→Fin l→ℂ),
    C g=1 ∧ (∀k:Lab prv d f g,D (tag57 (prv:=prv) g k)=0) ∧
    (∀t:IBPt prv d f,t.1=g ∨ nxt t.1=g→Z t=0) ∧
    space99 lc uo vsc dst g (draw98 C D) Z (W97 nxt C)=⊤

theorem receiver100 (g:Fin a) (ne:prv g≠g) (dim:b=d g+d (prv g)+f g+K)
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (dimZ:∀Z:IBPt prv d f→Fin l→ℂ,(∀t,t.1=g ∨ nxt t.1=g→Z t=0)→
      ∃(z:IBPt prv d f→Fin c→ℂ) (Q:Matrix (Fin l) (Fin c) ℂ),
      Function.Surjective Q.mulVec ∧
      (∀v,Q.mulVec v=0→v∈span ℂ (z '' {t:IBPt prv d f|t.1=g ∨ nxt t.1=g})) ∧
      ∀t,Q.mulVec (z t)=Z t)
    (localH:Local100 K l nxt lc uo vsc dst g):
    ∃(X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ)
      (C:Mix97 prv d f) (z:IBPt prv d f→Fin c→ℂ),
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (yC X F C) z (W97 nxt C)
        (Prod.fst:IBPt prv d f × Fin a→_) Prod.snd g)=⊤:=by
  obtain ⟨C,D,Z,unit,zero,dro,top⟩:=localH
  obtain ⟨X,F,P,ker,hy⟩:=lift98 g ne dim C D unit zero
  obtain ⟨z,Q,sur,kq,hz⟩:=dimZ Z dro
  exact ⟨X,F,C,z,quotient99 Sigma.fst nxt lc uo vsc dst g _ z (W97 nxt C) P Q sur ker kq _ _ hy hz top⟩
#print axioms Fits100.top
#print axioms receiver100
end
end RectangularH3.U2Jan
