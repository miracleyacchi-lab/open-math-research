import U2Split180
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

def level181 (i:Fin 3):ℂ:=if i=0 then 1 else if i=1 then -1 else 0

theorem inject181 :Function.Injective level181:=by
  intro i j
  fin_cases i <;>fin_cases j <;>norm_num [level181]

def mark181 (tag:ι→Fin 3) (blk:ι→Fin a) (A B:Fin a→Fin a) (i:ι):Fin a→ℂ:=
  if tag i=2 then fun g=>if g=A (blk i) ∨ g=B (blk i) then 1 else 0 else 0

def out181 (tag:ι→Fin 3) (blk:ι→Fin a) (A B:Fin a→Fin a) (i:ι):Fin a:=
  if tag i=1 then B (blk i) else A (blk i)

def sub181 (tag:ι→Fin 3) (y:ι→Fin b→ℂ) (w:ι→ℂ) (k:Fin 3):Fin b→ℂ:=
  ∑j,if tag j=k then w j • y j else 0

omit [DecidableEq ι] in
theorem ordinary181 (tag:ι→Fin 3) (y:ι→Fin b→ℂ) (w:ι→ℂ) (h:∀j,w j≠0→tag j≠2):
    ∑ j,w j • y j = sub181 tag y w 0 + sub181 tag y w 1:=by
  unfold sub181
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _=>?_
  by_cases e:w j=0
  · simp [e]
  have hn:=h j e
  have cases:tag j=0 ∨ tag j=1:=by omega
  rcases cases with e|e <;>simp [e]

omit [DecidableEq ι] in
theorem special181 (tag:ι→Fin 3) (y:ι→Fin b→ℂ) (w:ι→ℂ) (u:ι) (s:tag u=2):
    star173 (level181 ∘ tag) y u w = sub181 tag y w 1 - sub181 tag y w 0:=by
  unfold sub181 star173
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _=>?_
  have t:tag j=0 ∨ tag j=1 ∨ tag j=2:=by omega
  rcases t with r|r|r <;>simp [level181,r,s,div_neg]

#print axioms special181
end
end RectangularH3.U2Jan
