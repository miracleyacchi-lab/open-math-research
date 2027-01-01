import U2Split194
import U2Defect91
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
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

section
variable {M:Type} [Fintype M]

def Free212 [DecidableEq M] (rows:M→Λ→ℂ):Prop:=
  ∀j,∃x:Λ→ℂ,∀i,(∑t,rows i t*x t)=if i=j then 1 else 0

omit [DecidableEq Λ] in
theorem Free212.assign [DecidableEq M] {rows:M→Λ→ℂ} (v:Free212 rows)
    (targets:M→Fin K→ℂ):
    ∃Y:Λ→Fin K→ℂ,∀i,expand194 Y (rows i)=targets i:=by
  choose x ev using v
  refine ⟨fun t=>∑j,x j t • targets j,fun i=>?_⟩
  change (∑t,rows i t • ∑j,x j t • targets j)=_
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [←Finset.sum_smul,ev]
  simp [ite_smul]
end

abbrev Index212 (n P Q s z:ℕ) (I:Type):=Fin n ⊕ Fin P ⊕ Fin Q ⊕ Extra91 s z ⊕ I

def view212 (D:ι→Λ→ℂ) (idt:Fin n↪Λ) (e:Fin P↪ι) (f:Fin Q↪ι)
    (G:Extra91 s z→Λ→ℂ) (free:I→ι):Index212 n P Q s z I→Λ→ℂ:=
  Sum.elim (fun i=>Pi.single (idt i) 1) (Sum.elim (D ∘ e) (Sum.elim (D ∘ f) (Sum.elim G (D ∘ free))))

omit [Fintype ι] [DecidableEq ι] in
theorem fit212 [Fintype I] [DecidableEq I]
    (V:Free212 (view212 D idt e f G free))
    (left:Fin P→Fin K→ℂ) (right:Fin Q→Fin K→ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (y:I→Fin K→ℂ):
    ∃Y:Λ→Fin K→ℂ,(∀i,Y (idt i)=0) ∧ (∀i,expand194 Y (D (e i))=left i) ∧
      (∀i,expand194 Y (D (f i))=right i) ∧ (∀i,expand194 Y (G i)=extra i) ∧
      (∀i,expand194 Y (D (free i))=y i):=by
  let values:Index212 n P Q s z I→Fin K→ℂ:=
    Sum.elim (fun _=>0) (Sum.elim left (Sum.elim right (Sum.elim extra y)))
  obtain ⟨Y,h⟩:=V.assign values
  refine ⟨Y,fun i=>?_,fun i=>h (.inr (.inl i)),fun i=>h (.inr (.inr (.inl i))),
    fun i=>h (.inr (.inr (.inr (.inl i)))),fun i=>h (.inr (.inr (.inr (.inr i))))⟩
  rw [←expand194_single Y (idt i)]
  exact h (.inl i)

#print axioms fit212
end
end RectangularH3.U2Jan
