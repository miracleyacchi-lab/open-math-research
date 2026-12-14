import TemplateRestriction
import MarkBridge
import RectSound

/-! The three computations used by a reused seed. The marked annihilation
is checked in dimension h², not a h². The bottom product is restricted
only once per template. The inverse at the end is a stored right inverse. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
open _root_.Friedland.Word.Sparse _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 8200
variable {a q h k n l b c r u s:ℕ}

theorem local_certificate (B:Matrix (Fin l) (Fin b) F) (W:Matrix (Fin l) (Fin c) F)
    (p:Fin b→Fin l) (j:Fin r→Fin l) (S:Matrix (Fin r) (Fin c) F)
    (A V H X X' Y Y':Array ℕ) (hb:b≤262144)
    (ha:B.submatrix p id=mat b A)
    (hx:decode b (fun i:Fin b => X[i.val]?.getD 0)=B.submatrix p id)
    (hx':decode c (fun i:Fin b => X'[i.val]?.getD 0)=W.submatrix p id)
    (hy:B.submatrix j id= -rectangle r b Y)
    (hy':W.submatrix j id-S= -rectangle r c Y')
    (hv:check b A V=true) (hu:productCheck r b b H X Y=true)
    (hw:productCheck r b c H X' Y'=true) : LocalProducts B W p j S := by
  refine ⟨?_,rectangle r b H,?_,?_⟩
  · rw [ha]
    exact ⟨_,_,cert_rows b A V hb hv⟩
  · rw [hy]
    exact ⟨_,_,hx,rectangular_rows r b b H X Y hb hu⟩
  · rw [hy']
    exact ⟨_,_,hx',rectangular_rows r b c H X' Y' hb hw⟩

theorem kernel_piece (seed:ℕ) (hn:0<n) (hk:k≤a) (hb:2*k*h<2^20)
    (K:Matrix (Fin (nc a h)) (Fin u) F) (e:Eqn a h k)
    (i:Fin a) (he:rowLabel e=i.val) (j:Fin u) :
    (LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk)*K) (ceCode e) j =
    ∑ x:Fin h × Fin h,(cell seed e (i,x):F)*K (crCode (i,x)) j := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (crCode (a:=a) (h:=h)),Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro v _
    rw [cell_entry seed hn hk hb]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro v _
    have ho:rowLabel e≠(t,v).1.val:=by
      rw [he]
      exact fun hh => ht (Fin.ext hh.symm)
    rw [cell_entry seed hn hk hb,entry_off seed e (t,v) ho,Nat.cast_zero,zero_mul]
  · simp

theorem compressed_core (seed:ℕ) (hn:0<n) (hk:k≤a) (hb:2*k*h<2^20)
    (m:Fin a→ℕ) (rows:∀ i,Fin (m i)→Eqn a h k) (cols:∀ i,Fin (m i)→Slot a h)
    (hr:∀ i t,rowLabel (rows i t)=i.val) (hc:∀ i t,(cols i t).1=i)
    (A X:Fin a→Array ℕ) (he:∀ i,agree seed (rows i) (cols i) (A i))
    (hm:∀ i,m i≤262144) (hu:∀ i,check (m i) (A i) (X i)=true)
    (K:Matrix (Fin (nc a h)) (Fin u) F)
    (hd:(∑ i,m i)+u=nc a h)
    (hK:∀ i t j,(∑ x:Fin h × Fin h,(cell seed (rows i t) (i,x):F)*K (crCode (i,x)) j)=0)
    (slotOf:Fin u→Fin a) (supp:∀ i j,(crCode.symm i).1≠slotOf j → K i j=0)
    (S:Fin n→Matrix (Fin r) (Fin (nc a h)) F)
    (R:Fin n→Matrix (Fin r) (Fin u) F) (bot:Fin u→Fin q × Fin r)
    (hR:∀ i,Product (S i) K (R i)) (L V:Array ℕ)
    (hw:restricted slotOf (fun i x => (scaleInt i x:F)) R (slot hn) bot=mat u L)
    (ht:u≤262144) (hv:check u L V=true) :
    CoreTest a (LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk))
      (fun i:Fin q => S (slot hn i) * weightMatrix a h (fun x => (scaleInt i x:F))) := by
  let C:=LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk)
  let B:=fun i => mat (m i) (A i)
  have hs:Nonempty ((Σ i,Fin (m i)) ⊕ Fin u ≃ Fin (nc a h)):=by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] using hd
  refine ⟨m,u,hs,_,_,bot,K,B,selected_diagonal seed hn hk hb m rows cols hr hc A he,?_,?_,?_⟩
  · intro i
    exact rows_unit ⟨_,_,cert_rows (m i) (A i) (X i) (hm i) (hu i)⟩
  · ext w j
    change (C*K) (ceCode (rows w.1 w.2)) j=0
    exact (kernel_piece seed hn hk hb K _ w.1 (hr w.1 w.2) j).trans (hK w.1 w.2 j)
  · have hi:InvertibleRows (restricted slotOf (fun i x => (scaleInt i x:F)) R
        (slot hn) bot):=by rw [hw];exact ⟨_,_,cert_rows u L V ht hv⟩
    exact rows_unit (via_templates (fun i => (crCode.symm i).1) slotOf K supp
      (fun i x => (scaleInt i x:F)) C S R (slot hn) bot hR hi)
#print axioms local_certificate
#print axioms kernel_piece
#print axioms compressed_core
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
