import U2G151
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
namespace Raw
variable {D:Raw}

theorem bounded154 (o:D.OK) (l:Fin D.n):
    D.ui l.val<D.a ∧ D.uj l.val<D.b ∧
      (l.val+1<D.n→D.code l.val<D.code (l.val+1)):=by
  have h:=every_in o.bd l.isLt
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun u=>h.2.resolve_left (by omega)⟩

def pt (o:D.OK) (l:Fin D.n):Fin D.b × Fin D.a:=
  (⟨_,(bounded154 o l).2.1⟩,⟨_,(bounded154 o l).1⟩)

theorem inj154 (o:D.OK):Function.Injective (pt o):=by
  have mono:StrictMono (fun l:Fin D.n=>D.code l.val):=by
    intro i j lt
    change D.code i.val<D.code j.val
    have up (v:Nat) (hv:v<D.n) (hi:i.val<v):D.code i.val<D.code v:=by
      induction v with
      | zero=>omega
      | succ v ih=>
        have step:D.code v<D.code (v+1):=(bounded154 o ⟨v,by omega⟩).2.2 hv
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|u
        · rw [e];exact step
        exact Nat.lt_trans (ih (by omega) u) step
    exact up _ j.isLt lt
  intro i j e
  apply mono.injective
  have hu:D.ui i.val=D.ui j.val:=congrArg (fun p:Fin D.b × Fin D.a=>p.2.val) e
  have hv:D.uj i.val=D.uj j.val:=congrArg (fun p:Fin D.b × Fin D.a=>p.1.val) e
  simp only [code,hu,hv]

theorem atOne (f:Nat→Nat) (hi:i<n):
    (pack 1 f n).testBit i=(f i).testBit 0:=by
  simpa only [rc,Nat.mul_one,Nat.add_zero] using (pack_in f hi (show 0<1 by decide))

def ca (D:Raw) (s p i:Nat):Bool:=if p<D.T then (D.X p).testBit i
  else if p<D.T+D.a then decide (i=p-D.T) else (D.X s).testBit i
def cb (D:Raw) (s p j:Nat):Bool:=if p<D.T then (D.Y p).testBit j
  else if p<D.T+D.a then (D.Y s).testBit j else decide (j=p-(D.T+D.a))

theorem line154 (o:D.OK) (s:Fin D.T) {p:Nat} (hp:p<D.height) (l:Fin D.n):
    bit (rc D.n (D.A s.val) p l.val)=
      bit (D.cb s.val p (pt o l).1.val)*bit (D.ca s.val p (pt o l).2.val):=by
  rw [A,pack_in _ hp l.isLt,mul_comm,←and149]
  have v (P:Prop) [Decidable P]:(if P then 1 else 0:Nat).testBit 0=decide P:=by
    by_cases e:P <;>simp [e]
  unfold line ca cb pt
  by_cases h:p<D.T
  · simp only [if_pos h]
    simp only [xs,ys,Nat.testBit_and,atOne _ l.isLt,Nat.testBit_shiftRight,Nat.add_zero]
  simp only [if_neg h]
  by_cases e:p<D.T+D.a <;>simp only [e,↓reduceIte]
  all_goals simp only [xs,ys,ix,iy,Nat.testBit_and,atOne _ l.isLt,Nat.testBit_shiftRight,
    Nat.add_zero,v]

#print axioms inj154
#print axioms line154
end Raw
end RectangularH3.U2Jan.Binary
