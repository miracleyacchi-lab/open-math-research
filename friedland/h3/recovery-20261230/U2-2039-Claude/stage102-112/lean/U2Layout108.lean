import U2Mix107
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}

structure Pins108 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (i:Fin a) (P:ℕ) where
  q:Fin P↪Lab prv d f i
  p:Fin (d i)↪Fin P
  pos:∀k,q (p k)=.inl k

def Pins108.addr (L:Pins108 prv d f i P) (hi:prv i≠i):Fin P↪ID57 d f:=
  L.q.trans ⟨tag57 (prv:=prv) i,tagInj57 i hi⟩

def name108 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (i:Fin a):Lab prv d f i→ID57 d f:=
  tag57 (prv:=prv) i

structure Layout108 (g:Fin a) (L:Pins108 prv d f i P) (R:Pins108 prv d f j Q)
    (ord:J↪IBPt prv d f) (free:U↪ID57 d f) (slots:J→Finset U):Prop where
  ni:prv i≠i
  nj:prv j≠j
  apart:∀r t,name108 prv d f i (L.q r)≠name108 prv d f j (R.q t)
  left:∀r t,free r≠name108 prv d f i (L.q t)
  right:∀r t,free r≠name108 prv d f j (R.q t)
  ownL:∀r t,name108 prv d f i (L.q r)≠name108 prv d f g t
  ownR:∀r t,name108 prv d f j (R.q r)≠name108 prv d f g t
  ownF:∀r t,free r≠name108 prv d f g t
  available:∀r,∀t∈slots r,∃k,free t=name108 prv d f (ord r).1 k

variable {L:Pins108 prv d f i P} {R:Pins108 prv d f j Q}
    {ord:J↪IBPt prv d f} {free:U↪ID57 d f} {slots:J→Finset U}

theorem Layout108.assign (h:Layout108 g L R ord free slots)
    (A:Fin P→Fin K→ℂ) (B:Fin Q→Fin K→ℂ) (y:U→Fin K→ℂ) (T:J→Fin K→ℂ)
    (ht:∀r,T r∈allowed96 y (slots r)):
    ∃D:ID57 d f→Fin K→ℂ,
      (∀k,D (name108 prv d f g k)=0) ∧
      (∀k,D (name108 prv d f i (L.q k))=A k) ∧
      (∀k,D (name108 prv d f j (R.q k))=B k) ∧
      ∀r,T r∈span ℂ (Set.range (fun k=>D (name108 prv d f (ord r).1 k))):=by
  let W:=fun _:ID57 d f=>Fin K→ℂ
  obtain ⟨X,hx,nx⟩:=patch106 (V:=W) (L.addr h.ni) A (fun _=>0)
  obtain ⟨Y,hy,ny⟩:=patch106 (V:=W) (R.addr h.nj) B X
  obtain ⟨D,hd,nd⟩:=patch106 (V:=W) free y Y
  refine ⟨D,fun k=>?_,fun k=>?_,fun k=>?_,fun r=>?_⟩
  · exact (nd _ (fun t=>h.ownF t k)).trans
      ((ny _ (fun t=>h.ownR t k)).trans (nx _ (fun t=>h.ownL t k)))
  · exact (nd _ (fun t=>h.left t k)).trans
      ((ny _ (fun t=>Ne.symm (h.apart k t))).trans (hx k))
  · exact (nd _ (fun t=>h.right t k)).trans (hy k)
  apply (show allowed96 y (slots r)≤_ from ?_) (ht r)
  apply span_mono
  rintro _ ⟨t,hin,rfl⟩
  obtain ⟨k,hk⟩:=h.available r t hin
  exact ⟨k,(congrArg D hk.symm).trans (hd t)⟩

structure Signal108 (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (g i:Fin a) (e:Fin P↪Lab prv d f i) (A:Pack77 P (d i) K l ℂ):Prop where
  level:∀t r,lc (seat104 i e t)=lc (seat104 i e r)
  slope:∀t,uo (seat104 i e t)=A.s t
  speed:∀t,vsc (seat104 i e t)=A.v t
  target:∀t,dst (seat104 i e t)=g

theorem match108 (L:Pins108 prv d f i P) (e:Fin P↪Lab prv d f i)
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (A:Pack77 P (d i) K l ℂ) (sig:Signal108 lc uo vsc dst g i e A)
    (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (Z:IBPt prv d f→Fin l→ℂ)
    (T:Fin P→Lab prv d f i→ℂ) (V:Fin P→Fin K→ℂ)
    (h:Ready103 L.q L.p A.W A.Y T V) (hc:∀k,(C k).det≠0) (ct:∀r,C i (e r)=T r)
    (dv:∀j,D (name108 prv d f i (L.q j))=V j) (hz:∀r,Z (seat104 i e r)=A.z r):
    Matches99 lc uo vsc dst g (draw98 C D) Z (W97 nxt C) A (seat104 i e):=by
  obtain ⟨hy,hw⟩:=active104 i e L.q L.p L.pos nxt C D A T V h (hc _) (hc _) ct dv
  exact ⟨sig.level,sig.slope,sig.speed,hy,hz,sig.target,fun w h0 k=>⟨_,hw w h0 k,fun _ _=>rfl⟩⟩

#print axioms Layout108.assign
#print axioms match108
end
end RectangularH3.U2Jan
