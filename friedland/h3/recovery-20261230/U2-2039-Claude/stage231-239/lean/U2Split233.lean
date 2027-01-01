import U2Split232
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
variable {i j g:Fin a} {s:ℕ} {I:Type}
variable {marks:Extra91 s 0↪u.Point} {free:I↪u.Point}

theorem locate (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g) (ne:i≠j):
    Locate219 (u.kill g) u.frame (u.atPos i 0) (u.atPos j 1) marks free (u.code d w v ne):=by
  let V:=u.code d w v ne
  have agree {k:Fin a} (e:recv k g) (l:Fin (u.h k)):Agree219 V (u.R k l):=
    ⟨fun x=>u.remote l e (u.plive i 0 w x),fun y=>u.remote l e (u.plive j 1 v y)⟩
  refine ⟨fun _=>rfl,?_,?_,fun x=>d.copy x,?_⟩
  · intro x
    change Safe219 V (u.frame (u.atPos i 0 x)) (u.label (u.pivot i 0 x))
    rw [pivot]
    split
    · rename_i h
      let l:Fin (u.h i):=⟨x.val,h⟩
      have eq:u.label (u.L i l)=u.L i l:=u.keep ⟨i,l,false⟩
      rw [eq]
      exact .inr ⟨_,.inl (u.pair i l).1,agree (direct w) l⟩
    rename_i h
    exact .inl (by rw [frame,dif_neg (u.notHead (p:=u.atPos i 0 x) (Nat.le_of_not_gt h))])
  · intro x
    change Safe219 V (u.frame (u.atPos j 1 x)) (u.label (u.pivot j 1 x))
    rw [pivot]
    split
    · rename_i h
      let l:Fin (u.h j):=⟨x.val,h⟩
      have eq:u.label (u.L j l)=u.L j l:=u.keep ⟨j,l,false⟩
      rw [eq]
      exact .inr ⟨_,.inr (u.pair j l).2,agree (direct v) l⟩
    rename_i h
    exact .inl (by rw [frame,dif_neg (u.notHead (p:=u.atPos j 1 x) (Nat.le_of_not_gt h))])
  intro x
  have h:=u.spare (d.rest x).2.1
  change u.frame (free x)=.base (u.label (free x))
  rw [h.1,h.2.1]

#print axioms locate
end Plan
end
end RectangularH3.U2Jan.Split
