import U2Split225
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

abbrev Row (i:Fin a):=Σ t:Fin 3,Fin (u.n i t)
def M (i:Fin a):ℕ:=u.n i 0+u.n i 1+1
theorem row (i:Fin a):Fintype.card (u.Row i)=u.M i:=by
  simp only [Row,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_succ]
  change u.n i 0+(u.n i 1+(u.n i 2+0))=_
  rw [u.one,M];omega

theorem total:Fintype.card u.Point=∑i,u.M i:=by
  change Fintype.card (Σi,u.Row i)=_
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _=>u.row i

theorem adj (g:Fin a):Fintype.card {x:u.Point//u.blk x=g ∨ u.blk x=next59 g}=
    u.M g+u.M (next59 g):=by
  let f:u.Row g ⊕ u.Row (next59 g)→{x:u.Point//u.blk x=g ∨ u.blk x=next59 g}:=
    Sum.elim (fun j=>⟨⟨g,j⟩,.inl rfl⟩) (fun j=>⟨⟨next59 g,j⟩,.inr rfl⟩)
  have ne:next59 g≠g:=(cycle59 (by have:=u.lo;omega) g).2.2.2.1
  have inj:Function.Injective f:=by
    rintro (x|x) (y|y) h <;> have hh:=congrArg Subtype.val h <;> simp [f,ne,Ne.symm ne] at hh ⊢ <;> exact hh
  have sur:Function.Surjective f:=by
    rintro ⟨⟨i,j⟩,h⟩
    change i=g ∨ i=next59 g at h
    rcases h with h|h
    · subst i;exact ⟨.inl j,rfl⟩
    subst i;exact ⟨.inr j,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Fintype.card_sum,u.row,u.row]

theorem dropped (g:Fin a):Nat.card (zset193 u.blk next59 g)=u.M g+u.M (prev59 g):=by
  have eq:zset193 u.blk next59 g={x|u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}:=by
    ext x
    have f:next59 (u.blk x)=g ↔ u.blk x=prev59 g:=by
      constructor
      · intro h;rw [←h,u.back]
      intro h;rw [h,(cycle59 (by have:=u.lo;omega) g).2.1]
    change u.blk x=g ∨ next59 (u.blk x)=g ↔ _
    rw [f]
    simp only [Set.mem_ofPred_eq,(cycle59 (by have:=u.lo;omega) g).2.1,or_comm]
  rw [eq]
  change Nat.card {x:u.Point//u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}=_
  rw [Nat.card_eq_fintype_card,u.adj,(cycle59 (by have:=u.lo;omega) g).2.1,Nat.add_comm]

theorem dist (x:u.Link):
    u.blk (u.tail x)≠x.1 ∧ next59 (u.blk (u.tail x))≠x.1 ∧
    (u.blk (u.tail x)=next59 x.1→x.2.2=false):=by
  rcases x with ⟨i,j,_|_⟩ <;>obtain ⟨aa,an,bb,bn,_,aa',bb',ab,_⟩:=routes u.lo u.hi i
  · exact ⟨(cycle59 (by have:=u.lo;omega) i).2.2.2.1,ab,fun _=>rfl⟩
  rw [tail]
  split
  · exact ⟨aa,aa',fun e=>(an e).elim⟩
  exact ⟨bb,bb',fun e=>(bn e).elim⟩

#print axioms dropped
end Plan
end
end RectangularH3.U2Jan.Split
