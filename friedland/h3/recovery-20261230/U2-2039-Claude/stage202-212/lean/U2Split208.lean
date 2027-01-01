import U2Split207
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 45000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P Q:ℕ}

def entire208 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι):Prop:=
  ∀i t,blk (e i)=blk t→tag (e i)=tag t→∃j,e j=t

omit [DecidableEq ι] in
theorem slopes208 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι) (f:Fin Q↪ι) (off:∀i j,e i≠f j)
    (he:entire208 blk tag e) (hf:entire208 blk tag f)
    (s:Fin P→ℂ) (t:Fin Q→ℂ) (injS:Function.Injective s) (it:Function.Injective t):
    ∃u:ι→ℂ,(∀i,u (e i)=s i) ∧ (∀j,u (f j)=t j) ∧
      ∀i j,i≠j→blk i=blk j→tag i=tag j→u i≠u j:=by
  let fallback:ι→ℂ:=fun i=>((Fintype.equivFin ι i).val:ℂ)
  have inject:Function.Injective fallback:=by
    intro i j h
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact Nat.cast_injective (R:=ℂ) h
  obtain ⟨u,v,w,z⟩:=fill206 e f off s t fallback
  refine ⟨u,v,w,fun i j ne hb ht eq=>?_⟩
  by_cases ei:∃k,e k=i
  · obtain ⟨k,rfl⟩:=ei
    obtain ⟨l,rfl⟩:=he k j hb ht
    rw [v,v] at eq
    exact ne (congrArg e (injS eq))
  by_cases fi:∃k,f k=i
  · obtain ⟨k,rfl⟩:=fi
    obtain ⟨l,rfl⟩:=hf k j hb ht
    rw [w,w] at eq
    exact ne (congrArg f (it eq))
  have ej:∀k,e k≠j:=by
    rintro k rfl
    exact ei (he k _ hb.symm ht.symm)
  have fj:∀k,f k≠j:=by
    rintro k rfl
    exact fi (hf k _ hb.symm ht.symm)
  rw [z _ (not_exists.mp ei) (not_exists.mp fi),z _ ej fj] at eq
  exact ne (inject eq)

#print axioms slopes208
end
end RectangularH3.U2Jan
