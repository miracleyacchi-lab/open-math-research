import U2Split223
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

@[simp] theorem bpos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.blk (u.atPos i t j)=i:=rfl
@[simp] theorem tpos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.tag (u.atPos i t j)=t:=rfl
@[simp] theorem npos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.num (u.atPos i t j)=j.val:=rfl
@[simp] theorem sta (i:Fin a) (t:Fin 3) (h:t≠2) (j:Fin (u.h i)):
    (u.start i t h j).val=j.val:=rfl
theorem shape (x:u.Link):u.blk (u.head x)=x.1 ∧ u.num (u.head x)=x.2.1.val ∧
    u.tag (u.head x)=(if x.2.2 then 1 else 0) ∧
    u.D≤u.num (u.tail x) ∧ u.num (u.tail x)<3*u.D ∧ u.tag (u.tail x)≠2:=by
  rcases x with ⟨i,j,_|_⟩ <;>have :=u.last i
  · exact ⟨rfl,rfl,rfl,show u.D≤u.D+j.val by omega,show u.D+j.val<3*u.D by omega,by exact (by decide : (1:Fin 3)≠2)⟩
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [tail]
  split
  · exact ⟨show u.D≤u.D+j.val by omega,show u.D+j.val<3*u.D by omega,by exact (by decide : (0:Fin 3)≠2)⟩
  exact ⟨show u.D≤u.D+(u.D+j.val) by omega,show u.D+(u.D+j.val)<3*u.D by omega,
    show sel a≠2 by unfold sel;split<;>decide⟩

theorem hinj:Function.Injective u.head:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ eq
  have a:=congrArg u.blk eq
  rw [(u.shape _).1,(u.shape _).1] at a
  change i=k at a
  subst k
  have h:=congrArg u.num eq
  rw [(u.shape _).2.1,(u.shape _).2.1] at h
  have e:j=l:=Fin.ext h
  subst l
  have y:=congrArg u.tag eq
  rw [(u.shape _).2.2.1,(u.shape _).2.2.1] at y
  cases t <;>cases s <;> first|rfl|exact ((by decide : (0:Fin 3)≠1) y).elim|exact ((by decide : (1:Fin 3)≠0) y).elim

include u in
theorem back (i:Fin a):prev59 (next59 i)=i:=(cycle59 (by have:=u.lo;omega) i).1

def source (a:ℕ) (x:Fin a) (t:Fin 3) (n D:ℕ):Fin a:=
  if 2*D≤n then prev59 (prev59 (prev59 x)) else
  if t=1 then prev59 x else prev59 (prev59 x)

theorem recover (x:u.Link):
    source a (u.blk (u.tail x)) (u.tag (u.tail x)) (u.num (u.tail x)) u.D=x.1 ∧
    (if 2*u.D≤u.num (u.tail x) then u.num (u.tail x)-2*u.D else u.num (u.tail x)-u.D)=x.2.1.val ∧
    (decide (2*u.D≤u.num (u.tail x) ∨ u.tag (u.tail x)≠1))=x.2.2:=by
  rcases x with ⟨i,j,_|_⟩ <;>have :=u.last i
  · simp [source,tail,place,show ¬2*u.D≤u.D+j.val by omega,u.back]
  simp only [tail]
  split
  · change source a (A i) 0 (u.D+j.val) u.D=i ∧
      (if 2*u.D≤u.D+j.val then u.D+j.val-2*u.D else u.D+j.val-u.D)=j.val ∧
      (decide (2*u.D≤u.D+j.val ∨ (0:Fin 3)≠1))=true
    simp [source,A,show ¬2*u.D≤u.D+j.val by omega,u.back]
  change source a (B i) (sel a) (u.D+(u.D+j.val)) u.D=i ∧
    (if 2*u.D≤u.D+(u.D+j.val) then u.D+(u.D+j.val)-2*u.D else u.D+(u.D+j.val)-u.D)=j.val ∧
    (decide (2*u.D≤u.D+(u.D+j.val) ∨ sel a≠1))=true
  simp [source,B,A,show 2*u.D≤u.D+(u.D+j.val) by omega,u.back]
  omega

theorem tinj:Function.Injective u.tail:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ eq
  have h:=u.recover ⟨i,j,t⟩
  rw [eq] at h
  have a:=u.recover ⟨k,l,s⟩
  have b:k=i:=a.1.symm.trans h.1
  subst k
  have c:l=j:=Fin.ext (a.2.1.symm.trans h.2.1)
  have d:s=t:=a.2.2.symm.trans h.2.2
  subst s l
  rfl

theorem apart (x y:u.Link):u.head x≠u.tail y:=by
  intro e
  have h:=(u.shape x).2.1
  rw [e] at h
  have:=u.last x.1
  have:=(u.shape y).2.2.2.1
  omega
#print axioms tinj
end Plan
end
end RectangularH3.U2Jan.Split
