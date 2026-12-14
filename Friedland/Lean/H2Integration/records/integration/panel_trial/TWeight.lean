import PanelBase
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix HeadCoreFiniteKernel
variable {a n t q r:ℕ}
def scaleInt (b : Fin q) (i : Fin a) : ℤ :=
  ((1+draw 173 (b.val*a+i.val)%1008 : ℕ) : ℤ)
def restricted (slotOf:Fin n→Fin a) (weights:Fin q→Fin a→F)
    (S:Fin t→Matrix (Fin r) (Fin n) F) (template:Fin q→Fin t)
    (bot:Fin n→Fin q × Fin r) : Matrix (Fin n) (Fin n) F :=
  fun i j => S (template (bot i).1) (bot i).2 j * weights (bot i).1 (slotOf j)

end ResearchVerification.Friedland.SquareH2.PivotWitness
/-! Check the last rescaling on all columns of one label simultaneously.
Masks are themselves checked against the abstract label map. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word _root_.Friedland.Word.Numeric _root_.Friedland.Word.Plane
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800
variable {a u n q r:ℕ}
def masksAgree (label:Fin u→Fin a) (M:Fin a→ℕ):Prop :=
  ∀ j:Fin u,digit (M (label j)) j.val=B-1

def multiplier (i:Fin q) (l:Fin a) := 1+Jump.fast 173 (i.val*a+l.val)%1008

def checkSlice (w raw out mask t:ℕ):Bool :=
  compareLane w (t*(raw &&& mask)) 0 (out &&& mask)

theorem checked_slice (raw out mask t:ℕ) (ht:t≤1008)
    (hr:Small u raw) (ho:Small u out)
    (h:checkSlice u raw out mask t=true) (j:Fin u)
    (hm:digit mask j.val=B-1) :
    (digit raw j.val:F)*(t:F)=(digit out j.val:F):=by
  have bound (x:ℕ) (hx:Small u x) : Small u (x &&& mask):=by
    intro l
    rw [digit_and]
    exact le_trans Nat.and_le_left (hx l)
  let z:=(((t*(raw &&& mask)+0-(out &&& mask))/1009) &&& lanes u 1023)
  have hz:Small u z:=lane_small _ _
  have he:t*(raw &&& mask)+0=(out &&& mask)+1009*z:=eq_of_beq h
  rw [Nat.add_zero] at he
  have h₁ (k:ℕ) (hk:k<u) : t*digit (raw &&& mask) k<B :=
    lt_of_le_of_lt (Nat.mul_le_mul ht (bound raw hr ⟨k,hk⟩)) (by decide)
  have h₂ (k:ℕ) (hk:k<u) : digit (out &&& mask) k+1009*digit z k<B :=
    lt_of_le_of_lt (Nat.add_le_add (bound out ho ⟨k,hk⟩)
      (Nat.mul_le_mul_left _ (hz ⟨k,hk⟩))) (by decide)
  have e:=congrArg (fun x=>digit x j.val) he
  rw [digit_mul _ _ _ h₁ _ j.isLt,digit_ax _ _ _ _ h₂ _ j.isLt,
      digit_and,digit_and,hm,Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt raw _),
      Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt out _)] at e
  have c:=congrArg (fun x:ℕ => (x:F)) e
  rw [mul_comm]
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using c

theorem multiplier_correct (h:q*a<2^20) (i:Fin q) (l:Fin a) :
    (multiplier i l:F)=(scaleInt i l:F):=by
  have h₀:=Nat.mul_le_mul_right a i.isLt
  rw [Nat.succ_mul] at h₀
  have hj:draw 173 (i.val*a+l.val)=Jump.fast 173 (i.val*a+l.val):=
    Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) 173 _ (by omega)
  rw [multiplier,scaleInt,Int.cast_natCast,hj]

def weightedRows (_label:Fin u→Fin a) (M:Fin a→ℕ)
    (R:Fin n→Array ℕ) (s:Fin q→Fin n) (bot:Fin u→Fin q × Fin r) (L:Array ℕ) : Prop :=
  ∀ i:Fin u, let p:=bot i
             let x:=targetBits ((R (s p.1))[p.2.val]?.getD 0) 0 u
             let y:=targetBits (L[i.val]?.getD 0) 0 u
             ∀ l:Fin a,checkSlice u x y (M l) (multiplier p.1 l)=true

theorem weighted_rows (label:Fin u→Fin a) (M:Fin a→ℕ)
    (R:Fin n→Array ℕ) (s:Fin q→Fin n) (bot:Fin u→Fin q × Fin r) (L:Array ℕ)
    (h:q*a<2^20) (hm:masksAgree label M) (hw:weightedRows label M R s bot L) :
    restricted label (fun i l=>(scaleInt i l:F)) (fun t=>rectangle r u (R t)) s bot=mat u L:=by
  ext i j
  let p:=bot i
  have ht:multiplier p.1 (label j)≤1008:=by unfold multiplier;omega
  have e:=checked_slice _ _ _ _ ht (target_small u _) (target_small u _)
    (hw i (label j)) j (hm j)
  rw [target_value,target_value,multiplier_correct h] at e
  exact e
#print axioms checked_slice
#print axioms multiplier_correct
#print axioms weighted_rows
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
variable {a u n q r:ℕ}
instance (label:Fin u→Fin a) (M:Fin a→ℕ) : Decidable (masksAgree label M) := by
  unfold masksAgree
  infer_instance

instance (label:Fin u→Fin a) (M:Fin a→ℕ)
    (R:Fin n→Array ℕ) (s:Fin q→Fin n) (bot:Fin u→Fin q × Fin r) (L:Array ℕ) :
    Decidable (weightedRows label M R s bot L) := by
  unfold weightedRows
  infer_instance
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
