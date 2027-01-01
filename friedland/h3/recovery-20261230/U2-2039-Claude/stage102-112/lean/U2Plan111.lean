import U2Glue110
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

/-- Data for one receiver. All fields are finite assignments or arithmetic. -/
structure Site111 (prv nxt:Fin a→Fin a) (d f:Fin a→ℕ) (K l:ℕ) (g:Fin a) where
  i:Fin a
  j:Fin a
  P:ℕ
  Q:ℕ
  e:Fin P↪Lab prv d f i
  e':Fin Q↪Lab prv d f j
  L:Pins108 prv d f i P
  R:Pins108 prv d f j Q
  num:ℕ
  ndir:ℕ
  ord:Fin num↪IBPt prv d f
  free:Fin ndir↪ID57 d f
  slots:Fin num→Finset (Fin ndir)
  ok:Blocks107 nxt g i j e e' ord
  layout:Layout108 g L R ord free slots
  hp:d i+1≤P
  hq:d j+1≤Q
  hl:2≤l
  cond:Cond95 P (d i) Q (d j) K (l-2) 0 0 slots

namespace Site111
variable {g:Fin a}
abbrev Token (p:Site111 prv nxt d f K l g):=Tokens109 prv d f p.i p.j p.e p.e'

theorem one (p:Site111 prv nxt d f K l g):
    ∃τ:p.Token,∀(lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a),
      aligned109 g τ lc uo vsc dst→Local100 K l nxt lc uo vsc dst g:=by
  have h:=site109 p.ok p.layout p.hp p.hq p.cond
  rw [Nat.sub_add_cancel p.hl] at h
  exact h

variable {k t:Fin a→ℕ}
abbrev Family (prv nxt:Fin a→Fin a) (d f k t:Fin a→ℕ) :=
  ∀g,Site111 prv nxt d f (k g) (t g) g

def count (p:Family prv nxt d f k t):Fin a ⊕ Fin a→ℕ:=
  Sum.elim (fun g=>(p g).P) (fun g=>(p g).Q)

def addr (p:Family prv nxt d f k t) : (Σs,Fin (count p s))→IBPt prv d f
  | ⟨.inl g,r⟩=>seat104 (p g).i (p g).e r
  | ⟨.inr g,r⟩=>seat104 (p g).j (p g).e' r

def slope (p:Family prv nxt d f k t) (τ:∀g,(p g).Token):
    ∀s,Fin (count p s)→ℂ
  | .inl g=>(τ g).s
  | .inr g=>(τ g).s'

def speed (p:Family prv nxt d f k t) (τ:∀g,(p g).Token):
    ∀s,Fin (count p s)→ℂ
  | .inl g=>(τ g).v
  | .inr g=>(τ g).v'

theorem global111 (p:Family prv nxt d f k t) (distinct:Function.Injective (addr p)):
    ∃(lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a),
      (∀j u,j≠u→j.1=u.1→lc j≠lc u ∨ uo j≠uo u) ∧
      (∀j u,j.1=u.1→lc j=lc u→dst j=dst u) ∧
      ∀g,Local100 (k g) (t g) nxt lc uo vsc dst g:=by
  choose τ hτ using fun g=>(p g).one
  have hs:∀s,Function.Injective (slope p τ s):=by
    rintro (g|g)
    · exact (τ g).hs
    exact (τ g).hs'
  obtain ⟨lc,uo,vsc,dst,dist,same,lev,sl,sp,ds⟩:=
    glue110 ⟨addr p,distinct⟩ (slope p τ) (speed p τ) hs (Sum.elim id id) Sigma.fst
  refine ⟨lc,uo,vsc,dst,fun j u ne _=>dist j u ne,fun j u _=>same j u,fun g=>?_⟩
  exact hτ g lc uo vsc dst ⟨lev (.inl g),sl (.inl g),sp (.inl g),ds (.inl g),
    lev (.inr g),sl (.inr g),sp (.inr g),ds (.inr g)⟩

end Site111
#print axioms Site111.one
#print axioms Site111.global111
end
end RectangularH3.U2Jan
