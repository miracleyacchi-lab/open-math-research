import QRActualTerminalOverlapSumV5_2039
import SelectedActualFlexibleV4Core2039

/- SOURCE ONLY. Canonical original HighOff ordered-pair set, with the
   exact original Fintype instance and the finite peer-window sum.
   Literal mark embedding into the original r indices carries the
   raw terminal intersection condition; no change of physical labels. -/
namespace RectangularH3.PaperPencil
open Module Submodule
open scoped BigOperators
noncomputable local instance (K:Type) [Fintype K] [DecidableEq K] :
    Fintype (HighOff2227 K) := instFintypeHighOff2227OfDecidableEq_cycle703 K
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The genuine ordered off-diagonal pair, indexed by the owner and
    the owner's literal skip-self peer list. -/
def qrHighOffPair2039 {m:ℕ} (ij:Fin (m+1)×Fin m) :
    HighOff2227 (Fin (m+1)) :=
  ⟨(ij.1,ij.1.succAbove ij.2),(Fin.succAbove_ne ij.1 ij.2).symm⟩

/-- Every original off-diagonal element is represented exactly once.
    No independent ordered-pair choice or artificial count. -/
def qrHighOffPairEquiv2039 (m:ℕ) :
    (Fin (m+1)×Fin m) ≃ HighOff2227 (Fin (m+1)) :=
  Equiv.ofBijective qrHighOffPair2039 (by
    constructor
    · rintro ⟨i,j⟩ ⟨i',j'⟩ eq
      have a:i=i' := congrArg (fun o:HighOff2227 (Fin (m+1))=>o.val.1) eq
      subst i'
      have b:i.succAbove j=i.succAbove j' :=
        congrArg (fun o:HighOff2227 (Fin (m+1))=>o.val.2) eq
      have c:j=j' := i.succAboveEmb.injective b
      subst j'
      rfl
    · rintro ⟨⟨i,j⟩,hn⟩
      have ne:j≠i:=Ne.symm hn
      have found:∃ s:Fin m,i.succAbove s=j := by
        first
        | exact Fin.exists_succAbove_eq.mpr ne
        | exact (Fin.exists_succAbove_eq i j).mpr ne
        | exact Fin.exists_succAbove_eq ne
        | exact Fin.exists_succAbove_eq i j ne
        | exact Fin.exists_succAbove_eq i ne
      obtain ⟨s,hs⟩:=found
      refine ⟨(i,s),?_⟩
      apply Subtype.ext
      change (i,i.succAbove s)=(i,j)
      rw [hs])

/-- The sum over the exact physical HighOff roster is the sum over
    all original owners and their distinct peers, once each. -/
theorem qrHighOffSumReindex2039 {m:ℕ}
    (v:HighOff2227 (Fin (m+1))→ℕ) :
    (∑ o,v o)=(∑ i:Fin (m+1),∑ j:Fin m,v (qrHighOffPair2039 (i,j))) := by
  classical
  calc
    _=(∑ ij:Fin (m+1)×Fin m,v (qrHighOffPairEquiv2039 m ij)):=
      (Equiv.sum_comp (qrHighOffPairEquiv2039 m) v).symm
    _=(∑ i:Fin (m+1),∑ j:Fin m,v (qrHighOffPairEquiv2039 m (i,j))):=by
      rw [Fintype.sum_prod_type]
    _=(∑ i:Fin (m+1),∑ j:Fin m,v (qrHighOffPair2039 (i,j))):=rfl

/-- Restrict the real raw-label terminal property to one actual marked
    embedding. It is valid for every real choice of distinct peers,
    including arbitrary moving labels with the same raw terminal. -/
theorem qrMarkedTerminalOfRaw2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    {m d r:ℕ} (C:Fin r→Submodule ℂ V) (mark:Fin (m+1)↪Fin r)
    (terminal:∀s:Fin (d+1)↪Fin r,(⊤ ⊓ ⨅ j,C (s j))=⊥) :
    ∀s:Fin (d+1)↪Fin (m+1),(⊤ ⊓ ⨅ j,C (mark (s j)))=⊥ := by
  intro s
  exact terminal (s.trans mark)

/-- Actual HighOff cap using only singleton owner dimensions and the
    real t-fold terminal guarded intersection, on the SAME selected
    k-owner mark set. Put k=m+1 and t=d+1. Pair rank uniformity is not
    needed, and d=1 (zero overlap) is included. -/
theorem qrHighOffTerminalOverlapCap2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m d r g:ℕ}
    (hd:0<d) (dm:d≤m) (C:Fin r→Submodule ℂ V) (mark:Fin (m+1)↪Fin r)
    (dim:∀i,finrank ℂ ↥(C (mark i))=g)
    (terminal:∀s:Fin (d+1)↪Fin r,(⊤ ⊓ ⨅ j,C (s j))=⊥) :
    (∑ o:HighOff2227 (Fin (m+1)),
      finrank ℂ ↥(C (mark o.val.1)⊓C (mark o.val.2)))≤
      ((m+1)*m*g*(d-1))/d := by
  classical
  rw [qrHighOffSumReindex2039]
  exact FAHall2039.qrOrderedTerminalOverlapFloor2039 hd dm
    (fun i=>C (mark i)) dim (qrMarkedTerminalOfRaw2039 C mark terminal)

/-- Same exact cap with the literal k,t rather than predecessor variables.
    Convenient for the original V.24 QR scalar expression. -/
theorem qrHighOffTerminalOverlapCapKt2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {k t r g:ℕ}
    (ht:2≤t) (tk:t≤k) (C:Fin r→Submodule ℂ V) (mark:Fin k↪Fin r)
    (dim:∀i,finrank ℂ ↥(C (mark i))=g)
    (terminal:∀s:Fin t↪Fin r,(⊤ ⊓ ⨅ j,C (s j))=⊥) :
    (∑ o:HighOff2227 (Fin k),
      finrank ℂ ↥(C (mark o.val.1)⊓C (mark o.val.2)))≤
      k*(k-1)*g*(t-2)/(t-1) := by
  cases k with
  | zero => omega
  | succ m =>
    cases t with
    | zero => omega
    | succ d =>
      have hd:0<d:=by omega
      have dm:d≤m:=by omega
      have h:=qrHighOffTerminalOverlapCap2039 hd dm C mark dim terminal
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,show d+1-2=d-1 by omega] using h


#print axioms qrHighOffPairEquiv2039
#print axioms qrHighOffSumReindex2039
#print axioms qrMarkedTerminalOfRaw2039
#print axioms qrHighOffTerminalOverlapCap2039
#print axioms qrHighOffTerminalOverlapCapKt2039
end
end RectangularH3.PaperPencil
