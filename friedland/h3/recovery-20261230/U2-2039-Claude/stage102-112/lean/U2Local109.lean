import U2Layout108
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}
open Pack77
variable {e:Fin P↪Lab prv d f i} {e':Fin Q↪Lab prv d f j}
    {ord:J↪IBPt prv d f} {free:U↪ID57 d f} {slots:J→Finset U}
    {L:Pins108 prv d f i P} {R:Pins108 prv d f j Q}

theorem local109 [Fintype J] (ok:Blocks107 nxt g i j e e' ord)
    (layout:Layout108 g L R ord free slots)
    (A:Pack77 P (d i) K l ℂ) (B:Pack77 Q (d j) K l ℂ)
    (ha:A.Proper) (hb:B.Proper) (y:U→Fin K→ℂ) (Y:J→Fin K→ℂ) (T:J→Fin l→ℂ)
    (hy:∀r,Y r∈allowed96 y (slots r))
    (top:combined A B ⊔ span ℂ (Set.range (fun r=>tensor (Y r) (T r)))=⊤)
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (sA:Signal108 lc uo vsc dst g i e A) (sB:Signal108 lc uo vsc dst g j e' B):
    Local100 K l nxt lc uo vsc dst g:=by
  obtain ⟨t,V,pa⟩:=assign103 L.q L.p A.W A.Y ha.2
  obtain ⟨t',V',pb⟩:=assign103 R.q R.p B.W B.Y hb.2
  obtain ⟨D,zero,da,db,sub⟩:=layout.assign V V' y Y hy
  obtain ⟨C,det,cg,ci,cj,all⟩:=ok.mix t t' pa.1 pb.1 D Y T (combined A B) sub top
  obtain ⟨Z,drop,za,zb,zt⟩:=ok.z A.z B.z T
  have ap:=match108 (nxt:=nxt) L e lc uo vsc dst A sA C D Z t V pa det ci da za
  have bp:=match108 (nxt:=nxt) R e' lc uo vsc dst B sB C D Z t' V' pb det cj db zb
  refine ⟨C,D,Z,cg,zero,drop,?_⟩
  rw [eq_top_iff,←all]
  refine sup_le (sup_le ap.embedded bp.embedded) (span_le.mpr ?_)
  rintro _ ⟨k,rfl⟩
  have o:=ordinary99 lc uo vsc dst g (draw98 C D) Z (W97 nxt C) (ord k)
  rw [zt] at o
  exact o

theorem clear109 {A:Pack77 P (d i) K (l+2) ℂ} {B:Pack77 Q (d j) K (l+2) ℂ}
    (w:Extra91 0 0→Fin K→ℂ):added91 A B w=combined A B:=by
  unfold added91
  have hz:Set.range (newColumn91 (l+2-2) w)=∅:=Set.range_eq_empty _
  change Set.range (newColumn91 l w)=∅ at hz
  rw [hz,span_empty,sup_bot_eq]

structure Tokens109 (prv:Fin a→Fin a) (d f:Fin a→ℕ)
    (i j:Fin a) (e:Fin P↪Lab prv d f i) (e':Fin Q↪Lab prv d f j) where
  s:Fin P→ℂ
  v:Fin P→ℂ
  s':Fin Q→ℂ
  v':Fin Q→ℂ
  hs:Function.Injective s
  hs':Function.Injective s'

def aligned109 (g:Fin a) (τ:Tokens109 prv d f i j e e')
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a):Prop:=
  (∀t r,lc (seat104 i e t)=lc (seat104 i e r)) ∧
  (∀t,uo (seat104 i e t)=τ.s t) ∧ (∀t,vsc (seat104 i e t)=τ.v t) ∧
  (∀t,dst (seat104 i e t)=g) ∧
  (∀t r,lc (seat104 j e' t)=lc (seat104 j e' r)) ∧
  (∀t,uo (seat104 j e' t)=τ.s' t) ∧ (∀t,vsc (seat104 j e' t)=τ.v' t) ∧
  (∀t,dst (seat104 j e' t)=g)

theorem site109 [Fintype J] [Fintype U] [DecidableEq U] (ok:Blocks107 nxt g i j e e' ord)
    (layout:Layout108 g L R ord free slots)
    (hp:d i+1≤P) (hq:d j+1≤Q)
    (cond:Cond95 P (d i) Q (d j) K l 0 0 slots):
    ∃τ:Tokens109 prv d f i j e e',∀(lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a),
      aligned109 g τ lc uo vsc dst→Local100 K (l+2) nxt lc uo vsc dst g:=by
  obtain ⟨A,B,w,y,Y,T,ha,hb,hy,h⟩:=eq84_96 hp hq slots cond
  rw [clear109] at h
  refine ⟨⟨A.s,A.v,B.s,B.v,ha.1,hb.1⟩,?_⟩
  intro lc uo vsc dst data
  obtain ⟨cl,sa,va,da,cr,sb,vb,db⟩:=data
  exact local109 ok layout A B ha hb y Y T hy h lc uo vsc dst
    ⟨cl,sa,va,da⟩ ⟨cr,sb,vb,db⟩

#print axioms local109
#print axioms site109
end
end RectangularH3.U2Jan
