import U2Lift98
import U2Group96
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
section
variable {I:Type} [Fintype I] [DecidableEq I] {P h:ℕ}

def space99 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (W:I→Submodule ℂ (I→ℂ)):Submodule ℂ (Tx82 K l):=
  span ℂ ({x|∃t,x=tens (Y t) (Z t)} ∪
    {x|∃u,dst u=g ∧ ∃w∈W u,x=tens (jvec lc uo vsc Y u w) (Z u)})

theorem ordinary99 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (W:I→Submodule ℂ (I→ℂ)) (i:I):
    tensor (Y i) (Z i)∈space99 lc uo vsc dst g Y Z W:=subset_span (Or.inl ⟨i,rfl⟩)

def Matches99 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (W:I→Submodule ℂ (I→ℂ)) (A:Pack77 P h K l ℂ) (e:Fin P↪I):Prop:=
  (∀i j,lc (e i)=lc (e j)) ∧ (∀i,uo (e i)=A.s i) ∧ (∀i,vsc (e i)=A.v i) ∧
  (∀i,Y (e i)=A.Y i) ∧ (∀i,Z (e i)=A.z i) ∧ (∀i,dst (e i)=g) ∧
  ∀w₀∈span ℂ (Set.range A.W),∀i,∃w∈W (e i),∀t,lc t=lc (e i)→w t=wext (le_refl P) e w₀ t

theorem Matches99.embedded {lc uo vsc:I→ℂ} {dst:I→Fin a} {g:Fin a} {Y:I→Fin K→ℂ} {Z:I→Fin l→ℂ}
    {W:I→Submodule ℂ (I→ℂ)} {A:Pack77 P h K l ℂ} {e:Fin P↪I}
    (ok:Matches99 lc uo vsc dst g Y Z W A e):
    A.space≤space99 lc uo vsc dst g Y Z W:=by
  obtain ⟨hl,hs,hv,hy,hz,hd,hw⟩:=ok
  have hh:=group_embed' (le_refl P) lc uo vsc dst Y Z W id (fun _=>g) g
    1 1 e e.injective A.s A.v 0 A.Y A.z (span ℂ (Set.range A.W)) hl hs hv
    (fun i=>by rw [Matrix.one_mulVec,hy]) (fun i=>by rw [Matrix.one_mulVec,hz])
    hd (fun i=>⟨e i,rfl,rfl⟩) hw
  apply hh.trans
  apply span_mono
  rintro _ (⟨t,_,rfl⟩|⟨u,hu,w,hw',rfl⟩)
  · exact .inl ⟨t,by simp⟩
  exact .inr ⟨u,hu,w,hw',by simp⟩

theorem quotient99 (blk:I→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a)
    (y:I→Fin b→ℂ) (z:I→Fin c→ℂ) (W:I→Submodule ℂ (I→ℂ))
    (P:Matrix (Fin K) (Fin b) ℂ) (Q:Matrix (Fin l) (Fin c) ℂ)
    (sur:Function.Surjective Q.mulVec)
    (ker:∀v,P.mulVec v=0→v∈span ℂ (y '' {t|blk t=g}))
    (kq:∀v,Q.mulVec v=0→v∈span ℂ (z '' {t|blk t=g ∨ nxt (blk t)=g}))
    (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (hy:∀t,P.mulVec (y t)=Y t) (hz:∀t,Q.mulVec (z t)=Z t)
    (all:space99 lc uo vsc dst g Y Z W=⊤):
    span ℂ (recvSet blk nxt lc uo vsc dst y z W (Prod.fst:I × Fin a→_) Prod.snd g)=⊤:=by
  apply recv_of_quot blk nxt lc uo vsc dst y z W Prod.fst Prod.snd g P Q sur ker kq
  rw [eq_top_iff,←all]
  apply span_mono
  rintro _ (⟨t,rfl⟩|⟨u,hg,w,hw,rfl⟩)
  · exact .inl ⟨(t,g),rfl,by rw [hy,hz]⟩
  exact .inr ⟨u,hg,w,hw,by rw [jvec98 lc uo vsc P y Y hy,hz]⟩

end
#print axioms Matches99.embedded
#print axioms quotient99
end
end RectangularH3.U2Jan
