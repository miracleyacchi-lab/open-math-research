import U2Place106
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}

structure Blocks107 (nxt:Fin a→Fin a) (g i j:Fin a) (e:Fin P↪Lab prv d f i)
    (e':Fin Q↪Lab prv d f j) (ord:J↪IBPt prv d f):Prop where
  ig:i≠g
  jg:j≠g
  ij:i≠j
  ni:nxt i≠g
  nj:nxt j≠g
  avoid:∀r,(ord r).1≠g
  after:∀r,nxt (ord r).1≠g
  left:∀r k,ord r≠seat104 i e k
  right:∀r k,ord r≠seat104 j e' k

variable {e:Fin P↪Lab prv d f i} {e':Fin Q↪Lab prv d f j} {ord:J↪IBPt prv d f}

theorem Blocks107.mix [Fintype J] (ok:Blocks107 nxt g i j e e' ord)
    (T:Fin P→Lab prv d f i→ℂ) (T':Fin Q→Lab prv d f j→ℂ)
    (li:LinearIndependent ℂ T) (li':LinearIndependent ℂ T')
    (D:ID57 d f→Fin K→ℂ) (R:J→Fin K→ℂ) (Z:J→Fin l→ℂ)
    (S:Submodule ℂ (Tx82 K l))
    (h:∀r,R r∈span ℂ (Set.range (fun k:Lab prv d f (ord r).1=>D (tag57 (prv:=prv) (ord r).1 k))))
    (top:S ⊔ span ℂ (Set.range (fun r=>tensor (R r) (Z r)))=⊤):
    ∃C:Mix97 prv d f,(∀t,(C t).det≠0) ∧ C g=1 ∧ (∀r,C i (e r)=T r) ∧
      (∀r,C j (e' r)=T' r) ∧ S ⊔ ord105 D ord Z C=⊤:=by
  obtain ⟨B,hb,bg,bi,bj⟩:=ready106 g i j ok.ig ok.jg ok.ij e e' T T' li li'
  obtain ⟨w,hw⟩:=rows106 D ord R h
  obtain ⟨A,ha,keep⟩:=replace106 B ord w
  have eq:S ⊔ ord105 D ord Z A=⊤:=by
    have eq':(fun t=>tensor (draw98 A D (ord t)) (Z t))=(fun t=>tensor (R t) (Z t)):=by
      funext t
      unfold draw98
      rw [ha,hw]
    rw [ord105,eq']
    exact top
  obtain ⟨C,hc,all,same⟩:=regular105 A B D ord Z S eq hb
  have fix (t:IBPt prv d f) (ne:∀r,ord r≠t):C t.1 t.2=B t.1 t.2:=
    (same _ _ (keep t ne)).trans (keep t ne)
  refine ⟨C,hc,?_,fun k=>(fix (seat104 i e k) (fun r=>ok.left r k)).trans (bi k),
    fun k=>(fix (seat104 j e' k) (fun r=>ok.right r k)).trans (bj k),all⟩
  rw [←bg]
  ext k s
  exact congrFun (fix ⟨g,k⟩ (fun r a=>ok.avoid r (congrArg Sigma.fst a))) s

theorem Blocks107.z (ok:Blocks107 nxt g i j e e' ord)
    (x:Fin P→Fin l→ℂ) (y:Fin Q→Fin l→ℂ) (z:J→Fin l→ℂ):
    ∃Z:IBPt prv d f→Fin l→ℂ,
    (∀t:IBPt prv d f,t.1=g ∨ nxt t.1=g→Z t=0) ∧
    (∀r,Z (seat104 i e r)=x r) ∧ (∀r,Z (seat104 j e' r)=y r) ∧ (∀r,Z (ord r)=z r):=by
  let V:=IBPt prv d f
  let W:=fun _:V=>Fin l→ℂ
  obtain ⟨X,hx,nx⟩:=patch106 (V:=W) (seat104 i e) x (fun _=>0)
  obtain ⟨Y,hy,ny⟩:=patch106 (V:=W) (seat104 j e') y X
  obtain ⟨Z,hz,nz⟩:=patch106 (V:=W) ord z Y
  refine ⟨Z,?_,?_,?_,hz⟩
  · intro t ht
    have a:∀r,ord r≠t:=by
      intro r eq
      subst t
      exact ht.elim (ok.avoid r) (ok.after r)
    have b:∀r,seat104 j e' r≠t:=by
      intro r eq
      subst t
      exact ht.elim ok.jg ok.nj
    have c:∀r,seat104 i e r≠t:=by
      intro r eq
      subst t
      exact ht.elim ok.ig ok.ni
    exact (nz t a).trans ((ny t b).trans (nx t c))
  · intro k
    have ne:∀r,seat104 j e' r≠seat104 i e k:=fun r eq=>ok.ij (congrArg Sigma.fst eq.symm)
    exact (nz _ (fun r=>ok.left r k)).trans ((ny _ ne).trans (hx k))
  exact fun k=>(nz _ (fun r=>ok.right r k)).trans (hy k)

#print axioms Blocks107.mix
#print axioms Blocks107.z
end
end RectangularH3.U2Jan
