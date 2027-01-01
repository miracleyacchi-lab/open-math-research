import U2Split226
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

theorem keepAdj (g:Fin a) (x:u.Link)
    (h:u.blk (u.head x)=g ∨ u.blk (u.head x)=next59 g)
    (t:u.blk (u.tail x)=g ∨ u.blk (u.tail x)=next59 g):
    ∃j,u.head x=u.L g j:=by
  rw [(u.shape x).1] at h
  have v:=u.dist x
  rcases h with e|e
  · rcases t with p|p
    · exact (v.1 (p.trans e.symm)).elim
    have s:=v.2.2 (p.trans (congrArg next59 e.symm))
    rcases x with ⟨i,j,k⟩
    change i=g at e
    change k=false at s
    subst i k
    exact ⟨j,rfl⟩
  rcases t with p|p
  · exact (v.2.1 ((congrArg next59 p).trans e.symm)).elim
  exact (v.1 (p.trans e.symm)).elim

theorem cover (g:Fin a) (size:b+u.h g=u.M g+u.M (next59 g)):
    ∃e:Fin b↪u.Point,∀i,At218 u.blk u.frame g (e i) ∨ At218 u.blk u.frame (next59 g) (e i):=by
  classical
  let S:={p:u.Point//u.blk p=g ∨ u.blk p=next59 g}
  let f:Fin (u.h g)→S:=fun j=>⟨u.L g j,.inl rfl⟩
  have inj:Function.Injective f:=by
    intro i j he
    exact Fin.ext (congrArg (fun x:S=>u.num x.val) he)
  let T:={p:S//p∉Set.range f}
  have cnt:Fintype.card T=b:=by
    change Fintype.card {p:S//¬p∈Set.range f}=b
    rw [Fintype.card_subtype_compl (fun p:S=>p∈Set.range f)]
    have v:Fintype.card {p:S//p∈Set.range f}=u.h g:=by
      rw [←Fintype.card_congr (Equiv.ofInjective f inj),Fintype.card_fin]
    rw [v]
    have z:Fintype.card S=u.M g+u.M (next59 g):=u.adj g
    omega
  let E:Fin b ≃ T:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,cnt])
  let v:T→u.Point:=fun p=>u.label p.val.val
  let H:u.Point→Prop:=fun p=>(u.blk p=g ∨ u.blk p=next59 g) ∧ ∀j,p≠u.L g j
  have safe (p:T):H p.val.val:=
    ⟨p.val.property,fun j h=>p.property ⟨j,Subtype.ext h.symm⟩⟩
  have no (x:u.Link) (h:H (u.head x)) (t:H (u.tail x)):False:=by
    obtain ⟨j,e⟩:=u.keepAdj g x h.1 t.1
    exact h.2 j e
  have sep:Function.Injective v:=by
    intro p q eq
    exact Subtype.ext (Subtype.ext (u.unique H no (safe p) (safe q) eq))
  refine ⟨E.toEmbedding.trans ⟨v,sep⟩,fun i=>?_⟩
  have w:=u.own (E i).val.val
  rcases (E i).val.property with h|h
  · rw [h] at w;exact .inl w
  rw [h] at w;exact .inr w

#print axioms cover
end Plan
end
end RectangularH3.U2Jan.Split
