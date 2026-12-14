import MarkBridge

/-! Coordinates of one unscaled template. The finite checker can first
certify the three short factor tables, then form any desired entry using
two table lookups and one multiplication in the residue field. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {a q h k n:ℕ}

structure Values (a h k:ℕ) where
  x : Fin a ⊕ Fin k → Fin a → ℕ
  y : Fin a ⊕ Fin k → LA h → ℕ
  z : Fin a ⊕ Fin k → LA h → ℕ

def pointAt (b:Fin q) (t:Fin a ⊕ Fin k) : Point q a k :=
  Sum.elim (fun i => .inl (b,i)) Sum.inr t

def Fits (D:Data F a q h k) (b:Fin q) (A:Values a h k) : Prop :=
  (∀ t i,D.x (pointAt b t) i=(A.x t i:F)) ∧
  (∀ t j,Y D (pointAt b t) (axisAt b j)=(A.y t j:F)) ∧
  (∀ t j,Z D (pointAt b t) (axisAt b j)=(A.z t j:F))

def get (A:Values a h k) (v:LR a h) : LE a h k → ℕ
  | .inl (t,.inl i) =>
      if i=v.1 then A.y (.inl t) v.2.1*A.z (.inl t) v.2.2%1009 else 0
  | .inl (t,.inr (.inl j)) =>
      if j=v.2.1 then A.x (.inl t) v.1*A.z (.inl t) v.2.2%1009 else 0
  | .inl (t,.inr (.inr j)) =>
      if j=v.2.2 then A.x (.inl t) v.1*A.y (.inl t) v.2.1%1009 else 0
  | .inr (t,.inl j) =>
      if Sum.inl j=v.2.1 then A.x (.inr t) v.1*A.z (.inr t) v.2.2%1009 else 0
  | .inr (t,.inr j) =>
      if Sum.inl j=v.2.2 then A.x (.inr t) v.1*A.y (.inr t) v.2.1%1009 else 0

theorem get_entry (D:Data F a q h k) (b:Fin q) (A:Values a h k) (hf:Fits D b A)
    (v:LR a h) (e:LE a h k) :
    LiteralParameterGlue.entry D (v.1,axisAt b v.2.1,axisAt b v.2.2) (localEq b e) =
      (get A v e:F) := by
  obtain ⟨hx,hy,hz⟩:=hf
  have hi:=@axisAt_injective q h b
  have h0 (j:Fin 2) (l:LA h) :
      (Sum.inl (b,j):Axis q h)=axisAt b l ↔ Sum.inl j=l:=by
    change axisAt b (.inl j)=axisAt b l ↔ _
    exact hi.eq_iff
  have hp (j l:LA h) : axisAt b j=axisAt b l ↔ j=l:=hi.eq_iff
  rcases e with ⟨t,i|j|j⟩|⟨t,j|j⟩
  · simp only [get,localEq,LiteralParameterGlue.entry]
    rw [show Y D (.inl (b,t)) (axisAt b v.2.1)=_ from hy (.inl t) v.2.1,
      show Z D (.inl (b,t)) (axisAt b v.2.2)=_ from hz (.inl t) v.2.2]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,hp,X]
    rw [show D.x (.inl (b,t)) v.1=_ from hx (.inl t) v.1,
      show Z D (.inl (b,t)) (axisAt b v.2.2)=_ from hz (.inl t) v.2.2]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,hp,X]
    rw [show D.x (.inl (b,t)) v.1=_ from hx (.inl t) v.1,
      show Y D (.inl (b,t)) (axisAt b v.2.1)=_ from hy (.inl t) v.2.1]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,h0,X]
    rw [show D.x (.inr t) v.1=_ from hx (.inr t) v.1,
      show Z D (.inr t) (axisAt b v.2.2)=_ from hz (.inr t) v.2.2]
    split <;> simp [ZMod.natCast_mod]
  · simp only [get,localEq,LiteralParameterGlue.entry,h0,X]
    rw [show D.x (.inr t) v.1=_ from hx (.inr t) v.1,
      show Y D (.inr t) (axisAt b v.2.1)=_ from hy (.inr t) v.2.1]
    split <;> simp [ZMod.natCast_mod]

theorem local_entry (D:Data F a q h k) (b:Fin q) (A:Values a h k) (hf:Fits D b A)
    (v:LR a h) (e:LE a h k) :
    localMatrix D b (leCode e) (localCode.symm v)=(get A v e:F) := by
  unfold localMatrix localAt
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  exact get_entry D b A hf v e
#print axioms local_entry
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData
