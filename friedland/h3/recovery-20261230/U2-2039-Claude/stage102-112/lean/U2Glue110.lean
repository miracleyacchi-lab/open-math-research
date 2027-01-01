import U2Local109
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

section
variable {I G:Type} [Fintype I] [Fintype G] {M:G→ℕ}

theorem glue110 (e:(Σg,Fin (M g))↪I) (s v:∀g,Fin (M g)→ℂ)
    (hs:∀g,Function.Injective (s g)) (dest:G→Fin a) (fallback:I→Fin a):
    ∃(lc uo vsc:I→ℂ) (dst:I→Fin a),
    (∀t r,t≠r→lc t≠lc r ∨ uo t≠uo r) ∧ (∀t r,lc t=lc r→dst t=dst r) ∧
    (∀g i j,lc (e ⟨g,i⟩)=lc (e ⟨g,j⟩)) ∧
    (∀g i,uo (e ⟨g,i⟩)=s g i) ∧ (∀g i,vsc (e ⟨g,i⟩)=v g i) ∧
    (∀g i,dst (e ⟨g,i⟩)=dest g):=by
  classical
  let V:=(Σg,Fin (M g)) ⊕ I
  let f:V→I:=Sum.elim e id
  obtain ⟨u,hu,nu⟩:=patch106 (V:=fun _=>V) e Sum.inl Sum.inr
  have fu:Function.LeftInverse f u:=by
    intro t
    by_cases h:∃j,e j=t
    · obtain ⟨j,rfl⟩:=h
      rw [hu];rfl
    rw [nu _ (not_exists.mp h)]
    rfl
  let key:V→G ⊕ I:=Sum.elim (fun t=>.inl t.1) Sum.inr
  let F:G ⊕ I→ℂ:=fun x=>((Fintype.equivFin (G ⊕ I) x).val:ℂ)
  have fi:Function.Injective F:=fun _ _ eq=>
    (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (R:=ℂ) eq))
  let U:V→ℂ:=Sum.elim (fun t=>s t.1 t.2) (fun _=>0)
  let V':V→ℂ:=Sum.elim (fun t=>v t.1 t.2) (fun _=>0)
  have inj:∀x y,key x=key y→U x=U y→x=y:=by
    rintro (⟨g,i⟩|t) (⟨h,j⟩|r) eq eu
    · have gh:g=h:=Sum.inl.inj eq
      subst h
      rw [hs g (show s g i=s g j from eu)]
    · contradiction
    · contradiction
    exact eq_of_heq (by rw [show t=r from Sum.inr.inj eq])
  refine ⟨F ∘ key ∘ u,U ∘ u,V' ∘ u,Sum.elim dest fallback ∘ key ∘ u,?_,?_,?_,?_,?_,?_⟩
  · intro t r ne
    exact or_iff_not_imp_left.mpr fun nn he=>ne (fu.injective (inj _ _ (fi (not_not.mp nn)) he))
  · intro t r he
    exact congrArg (Sum.elim dest fallback) (fi he)
  · intro g i j
    simp [hu,key]
  · intro g i
    simp [hu,U]
  · intro g i
    simp [hu,V']
  intro g i
  simp [hu,key]
end

#print axioms glue110
end
end RectangularH3.U2Jan
