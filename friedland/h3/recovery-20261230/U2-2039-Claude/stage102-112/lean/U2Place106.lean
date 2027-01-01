import U2Regular105
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {I J:Type} {P Q:ℕ}

theorem patch106 {V:I→Type} (e:J↪I) (w:∀j,V (e j)) (fallback:∀i,V i):
    ∃u:∀i,V i,(∀j,u (e j)=w j) ∧ ∀i,(∀j,e j≠i)→u i=fallback i:=by
  classical
  let u (i:I):V i:=if h:∃j,e j=i then (Classical.choose_spec h) ▸ w (Classical.choose h)
    else fallback i
  refine ⟨u,fun j=>?_,fun i h=>?_⟩
  · have hm:∃k,e k=e j:=⟨j,rfl⟩
    unfold u
    rw [dif_pos hm]
    have aux:∀k (h:e k=e j),(h ▸ w k:V (e j))=w j:=by
      intro k hk
      have e1:=e.injective hk
      subst k
      rfl
    exact aux _ (Classical.choose_spec hm)
  unfold u
  exact dif_neg (not_exists.mpr h)

theorem replace106 (C:Mix97 prv d f) (ord:J↪IBPt prv d f)
    (w:∀j,Lab prv d f (ord j).1→ℂ):
    ∃A:Mix97 prv d f,(∀j,A (ord j).1 (ord j).2=w j) ∧
      ∀t:IBPt prv d f,(∀j,ord j≠t)→A t.1 t.2=C t.1 t.2:=by
  obtain ⟨u,hu,keep⟩:=patch106 (V:=fun t:IBPt prv d f=>Lab prv d f t.1→ℂ) ord w
    (fun t=>C t.1 t.2)
  exact ⟨fun i=>Matrix.of fun k=>u ⟨i,k⟩,hu,keep⟩

theorem ready106 (g i j:Fin a) (ig:i≠g) (jg:j≠g) (ij:i≠j)
    (e:Fin P↪Lab prv d f i) (e':Fin Q↪Lab prv d f j)
    (T:Fin P→Lab prv d f i→ℂ) (T':Fin Q→Lab prv d f j→ℂ)
    (h:LinearIndependent ℂ T) (h':LinearIndependent ℂ T'):
    ∃B:Mix97 prv d f,(∀k,(B k).det≠0) ∧ B g=1 ∧ (∀r,B i (e r)=T r) ∧ (∀r,B j (e' r)=T' r):=by
  obtain ⟨A,ha,ta⟩:=complete102 e T h
  obtain ⟨A',ha',ta'⟩:=complete102 e' T' h'
  let U:Mix97 prv d f:=fun _=>1
  let B:Mix97 prv d f:=Function.update (Function.update U i A) j A'
  have bi:B i=A:=by simp [B,ij]
  have bj:B j=A':=by simp [B]
  have bg:B g=1:=by simp [B,Ne.symm ig,Ne.symm jg,U]
  refine ⟨B,fun k=>?_,bg,by rw [bi];exact ta,by rw [bj];exact ta'⟩
  by_cases hi:k=i
  · subst k;rw [bi];exact ha
  by_cases hj:k=j
  · subst k;rw [bj];exact ha'
  simp [B,hi,hj,U]

theorem rows106 (D:ID57 d f→Fin K→ℂ) (ord:J→IBPt prv d f)
    (R:J→Fin K→ℂ)
    (h:∀j,R j∈span ℂ (Set.range (fun k:Lab prv d f (ord j).1=>D (tag57 (prv:=prv) (ord j).1 k)))):
    ∃w:∀j,Lab prv d f (ord j).1→ℂ,∀j,∑k,w j k • D (tag57 (prv:=prv) (ord j).1 k)=R j:=by
  have chooseR:=fun j=>(Submodule.mem_span_range_iff_exists_fun ℂ).mp (h j)
  choose w hw using chooseR
  exact ⟨w,hw⟩
#print axioms patch106
#print axioms replace106
#print axioms ready106
#print axioms rows106
end
end RectangularH3.U2Jan
