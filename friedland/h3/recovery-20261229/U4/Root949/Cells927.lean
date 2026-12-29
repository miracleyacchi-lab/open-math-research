import Count923
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
abbrev Space (s a:ℕ):= Option (Slot s) ⊕ Fin 3 ⊕ Fin (a-2*s-4)
abbrev Layout (s a:ℕ):=Space s a ≃ Fin a
def layout (h:2*s+4≤a):Layout s a:=
  Fintype.equivFinOfCardEq (by simp [Space,Slot];omega)
def pad (A:Layout s a):Pad s (Fin a):=⟨fun t=>A (.inl t),A.injective.comp Sum.inl_injective⟩
def extra (A:Layout s a) (i:Fin 3):Fin a:=A (.inr (.inl i))
def rest (A:Layout s a) (i:Fin (a-2*s-4)):Fin a:=A (.inr (.inr i))

def nF (h:Bool):ℕ:=if h then 4 else 5
def nS (h:Bool):ℕ:=if h then 2 else 3
def front (h:Bool) (t:Fin (nF h)):Fin 3×Fin 3:=
  if t.val=0 then (0,0) else if t.val=1 then (1,1) else if t.val=2 then (0,1)
  else if h then (1,0) else if t.val=3 then (2,2) else (2,1)
def back (h:Bool) (t:Fin (nS h)):Fin 3×Fin 3:=
  if t.val=0 then (0,0) else if t.val=1 then (1,1) else (2,2)
theorem inject (h:Bool): Function.Injective (front h) ∧ Function.Injective (back h) ∧
    ∀ i,back h i≠(0,1) ∧ back h i≠(2,1):=by
  cases h <;> unfold Function.Injective <;> decide +kernel

variable {T U:Type} (A:Layout s a) (B:Layout s b)
def place {m:ℕ} (f:T→ Fin (a-2*s-4)) (t:Fin m→ Fin 3) (l:Fin 2) :
    (T ⊕ Fin m ⊕ Fin s) → Fin a
  | .inl i=>rest A (f i)
  | .inr (.inl i)=>extra A (t i)
  | .inr (.inr i)=>pos (pad A) l i

theorem clearSpace {m:ℕ} {f:T→Fin (a-2*s-4)} {g:T→Fin (b-2*s-4)} {t:Fin m→Fin 3×Fin 3}
    (fg:Function.Injective (fun i=>(f i,g i))) (it:Function.Injective t) {l d:Fin 2} (ne:l≠d):
    FreeCells (fun _:Unit=>pad A none) (fun _:Unit=>pad B none)
      (Set.range (pos (pad A) d)) (Set.range (pos (pad B) d))
      (place A f (fun i=>(t i).1) l) (place B g (fun i=>(t i).2) l):=by
  constructor
  · rintro (i|i|i) (j|j|j) e <;>
      obtain ⟨x,y⟩:=Prod.mk.inj e <;>
      simp only [place,rest,extra,pos,pad,Function.Embedding.coeFn_mk,Equiv.apply_eq_iff_eq,
        Sum.inr.injEq,Sum.inl.injEq,Option.some.injEq,Prod.mk.injEq,true_and] at x y
    · rw [fg (show (f i,g i)=(f j,g j) from Prod.ext x y)]
    · cases x
    · cases x
    · cases x
    · rw [it (Prod.ext x y)]
    · cases x
    · cases x
    · cases x
    · rw [x]
  · rintro (i|i|i) ⟨j,e⟩ <;> simp [place,rest,extra,pos,pad,Ne.symm ne] at e
  · rintro (i|i|i) ⟨j,e⟩ <;> simp [place,rest,extra,pos,pad,Ne.symm ne] at e
  · rintro (i|i|i) u <;> simp [place,rest,extra,pos,pad]
  · rintro (i|i|i) u <;> simp [place,rest,extra,pos,pad]

theorem roomCells {G:Type} {Z:Board c s G} {x:G} (z:Fintype.card (Arc Z x)≤p)
    (ha:3*s+4≤a) (area:p≤(a-3*s-3)*((b-2*s-4)/s)):
    ∃ (f:Point Z x→Fin (a-2*s-4)) (g:Point Z x→Fin (b-2*s-4)),
      Function.Injective (fun i:Test Z x=>(f (u i),g (j i))):=by
  obtain ⟨pat⟩:=geometry z
  let X:Empty→Fin (a-2*s-4):=Empty.elim
  let Y:Empty→Fin (b-2*s-4):=Empty.elim
  have size {m:ℕ} (e:Empty→Fin m):Fintype.card (usable e (fun _=>False))=m:=by
    rw [usableCount _ _ (Function.injective_of_subsingleton _) (fun _=>id)]
    simp
  obtain ⟨f,g,k⟩:=Shared155.realize (x:=X) (y:=Y) (p:=fun _=>False) (q:=fun _=>False)
    pat (by omega:0<a-3*s-3) (by rw [size];omega)
    (by rw [size];exact Nat.div_mul_le_self _ _) area
  exact ⟨f,g,k.distinct⟩
#print axioms roomCells
end
end RectangularH3.Join914.Odd
