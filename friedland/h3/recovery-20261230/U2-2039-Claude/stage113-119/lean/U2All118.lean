import U2Load117
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {k t:Fin a→ℕ}
abbrev Plans118 (prv nxt:Fin a→Fin a) (d f k t:Fin a→ℕ):=
  ∀g,Quota116 prv nxt d f (k g) (t g) g

def origin118 (u:Plans118 prv nxt d f k t):Fin a ⊕ Fin a→Fin a:=
  Sum.elim (fun g=>(u g).i) (fun g=>(u g).j)
def amount118 (u:Plans118 prv nxt d f k t):Fin a ⊕ Fin a→ℕ:=
  Sum.elim (fun g=>(u g).P) (fun g=>(u g).Q)

def pays118 (u:Plans118 prv nxt d f k t):Prop:=
  ∀i,(∑g,if (u g).i=i then (u g).P else 0) +
    (∑g,if (u g).j=i then (u g).Q else 0)≤size115 prv d f i

theorem sites118 (u:Plans118 prv nxt d f k t)
    (ne:∀i,prv i≠i) (pn:∀i,prv (nxt i)=i) (np:∀i,nxt (prv i)=i) (pay:pays118 u):
    ∃p:Site111.Family prv nxt d f k t, Function.Injective (Site111.addr p):=by
  have fits:∀i,load117 (origin118 u) (amount118 u) i≤size115 prv d f i:=by
    intro i
    unfold load117
    rw [Fintype.sum_sum_type]
    exact pay i
  obtain ⟨e,inj⟩:=allocate117 (origin118 u) (amount118 u) fits
  choose p hp using fun g=>(u g).site ne pn np (e (.inl g)) (e (.inr g))
  refine ⟨p,disjoint117 p ?_⟩
  let fun118: (Σs,Fin (amount118 u s))→IBPt prv d f:=
    fun r=>seat104 (origin118 u r.1) (e r.1) r.2
  let dst:(Σs,Fin (amount118 u s))→Fin a:=fun r=>Sum.elim id id r.1
  have pick:∀g x,uses116 (p g) x→∃r,fun118 r=x ∧ dst r=g:=by
    intro g x hx
    rcases hp g x hx with ⟨r,hr⟩|⟨r,hr⟩
    · exact ⟨⟨.inl g,r⟩,hr,rfl⟩
    exact ⟨⟨.inr g,r⟩,hr,rfl⟩
  intro g h x hg hh
  obtain ⟨r,rx,rg⟩:=pick g x hg
  obtain ⟨s,sx,sh⟩:=pick h x hh
  exact rg.symm.trans ((congrArg dst (inj (rx.trans sx.symm))).trans sh)

#print axioms sites118
end
end RectangularH3.U2Jan
