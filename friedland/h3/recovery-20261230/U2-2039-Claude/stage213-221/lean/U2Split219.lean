import U2Split218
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

variable {F:ι→Slot218 Λ}

def Agree219 (v:Index212 n P Q s z I↪Λ) (x:Λ):Prop:=
  (∀i,v (.inr (.inl i))≠x) ∧ (∀i,v (.inr (.inr (.inl i)))≠x)

def Safe219 (v:Index212 n P Q s z I↪Λ) (slot:Slot218 Λ) (x:Λ):Prop:=
  slot=.base x ∨ ∃z,(slot=.left x z ∨ slot=.right x z) ∧ Agree219 v z

def Locate219 (idt:Fin n↪Λ) (F:ι→Slot218 Λ) (e:Fin P↪ι) (f:Fin Q↪ι)
    (extra:Extra91 s z→Λ) (free:I→ι) (v:Index212 n P Q s z I↪Λ):Prop:=
  (∀i,v (.inl i)=idt i) ∧
  (∀i,Safe219 v (F (e i)) (v (.inr (.inl i)))) ∧
  (∀i,Safe219 v (F (f i)) (v (.inr (.inr (.inl i))))) ∧
  (∀i,v (.inr (.inr (.inr (.inl i))))=extra i) ∧
  (∀i,F (free i)=.base (v (.inr (.inr (.inr (.inr i))))))

omit [Fintype Λ] in
theorem label219 (x:Λ):Label216 (atom215 x) x:=⟨1,one_ne_zero,(one_smul ℂ _).symm⟩

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem locate219 (v:Index212 n P Q s z I↪Λ) (extra:Extra91 s z→Λ)
    (ok:Locate219 idt F e f extra free v)
    (add:∀i,Label216 (G i) (extra i)):
    Friendly217 (view212 (Slot218.vec ∘ F) idt e f G free) v:=by
  obtain ⟨a,b,c,d,k⟩:=ok
  let rows:=view212 (Slot218.vec ∘ F) idt e f G free
  have base (i:Fin n):Label216 (rows (.inl i)) (v (.inl i)):=by rw [a];exact label219 _
  have star (i:Extra91 s z):Label216 (rows (.inr (.inr (.inr (.inl i))))) (v (.inr (.inr (.inr (.inl i))))) :=by
    rw [d]
    exact add i
  have plain (i:I):Label216 (rows (.inr (.inr (.inr (.inr i))))) (v (.inr (.inr (.inr (.inr i))))) :=by
    change Label216 ((F (free i)).vec) _
    rw [k]
    exact label219 _
  have live (j:Index212 n P Q s z I) (t:ι) (h:rows j=(F t).vec) (u:Safe219 v (F t) (v j)):
      Label216 (rows j) (v j) ∨
      ∃x,Mixed216 (rows j) (v j) x ∧ ∀i,v i=x→Label216 (rows i) (v i):=by
    rw [h]
    rcases u with e|⟨x,s,avoid⟩
    · rw [e]
      exact .inl (label219 _)
    refine .inr ⟨x,?_,?_⟩
    · rcases s with e|e
      · rw [e]
        exact .inl rfl
      rw [e]
      exact .inr rfl
    rintro (i|i|i|i|i) eq
    · exact base i
    · exact (avoid.1 i eq).elim
    · exact (avoid.2 i eq).elim
    · exact star i
    exact plain i
  rintro (i|i|i|i|i)
  · exact .inl (base i)
  · exact live _ _ rfl (b i)
  · exact live _ _ rfl (c i)
  · exact .inl (star i)
  exact .inl (plain i)

#print axioms locate219
end
end RectangularH3.U2Jan
