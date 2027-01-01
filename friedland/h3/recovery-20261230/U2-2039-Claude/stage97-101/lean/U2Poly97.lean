import U2Central58
import DuetU2.GroupEmbed2
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

abbrev Mix97 (prv:Fin a→Fin a) (d f:Fin a→ℕ) :=
  (i:Fin a)→Matrix (Lab prv d f i) (Lab prv d f i) ℂ

def coeff97 (nxt:Fin a→Fin a) (C:Mix97 prv d f) (u:IBPt prv d f) (r:Fin (d u.1))
    (t:IBPt prv d f):ℂ:=
  if h:t.1=u.1 then (C (nxt u.1)).det * (C u.1).adjugate (Sum.inl r) (h ▸ t.2) else 0

def W97 (nxt:Fin a→Fin a) (C:Mix97 prv d f) (u:IBPt prv d f):=span ℂ (Set.range (coeff97 nxt C u))

theorem exact97 (nxt:Fin a→Fin a) (X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ)
    (C:Mix97 prv d f) (z:IBPt prv d f→Fin c→ℂ):
    WspAt (nw:=fun u=>d u.1) (wZ (b:=b) (c:=c) nxt) (ptZ X F C z)=W97 nxt C:=by
  funext u
  rw [WspAt_wZ]
  unfold WspAt W97
  apply congrArg (span ℂ)
  apply congrArg Set.range
  funext i t
  obtain ⟨j,k⟩:=t
  by_cases h:j=u.1
  · subst j
    rw [eval_wv,CmE_ptZ,CmE_ptZ]
    simp [coeff97]
  simp [wv,coeff97,h]

/-- At the individual receiver only the polynomial columns need full span.
No separate regularity assumption is made on its intermediate bases. -/
theorem send97 (hc:0<c) (hpn:∀i,prv (nxt i)=i)
    (ne:∀i,prv i≠i) (ji:∀i,nxt i≠i) (jp:∀i,nxt i≠prv i)
    (sz:∀i,d i+d (prv i)+f i+d (nxt i)+f (nxt i)=b)
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (hdist:∀j u:IBPt prv d f,j≠u→j.1=u.1→lc j≠lc u ∨ uo j≠uo u)
    (hdst:∀j u:IBPt prv d f,j.1=u.1→lc j=lc u→dst j=dst u)
    (hcv:∀g,∃ (X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ)
      (C:Mix97 prv d f) (z:IBPt prv d f→Fin c→ℂ),
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (yC X F C) z (W97 nxt C)
        (Prod.fst:IBPt prv d f × Fin a→_) Prod.snd g)=⊤):
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)):=by
  refine intbasisZ_generic (le_refl 2) hc hpn lc uo vsc dst hdist hdst
    (Prod.fst:IBPt prv d f × Fin a→_) Prod.snd (fun u=>?_) (fun g=>?_)
  · obtain ⟨y,X,hB,all⟩:=source58 ne ji jp sz
    obtain ⟨F,C,det,_,sp,_⟩:=concrete_of_vectors y X hB
    refine ⟨ptZ X F C (fun _ _=>0),?_⟩
    simp_rw [evV_yZ]
    refine hF_of_basis _ nxt u.1 (by rw [CmE_ptZ];exact det _) (by rw [CmE_ptZ];exact det _) ?_
    rw [basisE_ptZ,basisE_ptZ,sp,sp]
    exact all _
  obtain ⟨X,F,C,z,top⟩:=hcv g
  refine ⟨ptZ X F C z,?_⟩
  rw [exact97,show (fun t=>evV (ptZ X F C z) (yZ (c:=c) t))=yC X F C from
      funext (evV_yZ_ptZ X F C z),
      show (fun t=>evV (ptZ X F C z) (zZ (b:=b) t))=z from funext (evV_zZ_ptZ X F C z)]
  exact top

#print axioms exact97
#print axioms send97
end
end RectangularH3.U2Jan
