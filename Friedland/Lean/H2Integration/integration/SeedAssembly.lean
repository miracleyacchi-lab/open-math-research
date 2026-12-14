import TemplateRestriction
import MarkBridge
import KernelScatter

/-! The three computations used by a reused seed. The marked annihilation
is checked in dimension h², not a h². The bottom product is restricted
only once per template. The inverse at the end is a stored right inverse. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
open _root_.Friedland.Word.Sparse _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 8200
variable {a q h k n l b c r u s t:ℕ}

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

theorem restriction_by_product (label:Fin c→Fin a) (slotOf:Fin n→Fin a)
    (K:Matrix (Fin c) (Fin n) F)
    (supp:∀ i j,label i≠slotOf j → K i j=0)
    (weights:Fin q→Fin a→F) (C:Matrix (Fin s) (Fin c) F)
    (S:Fin t→Matrix (Fin r) (Fin c) F) (R:Fin t→Matrix (Fin r) (Fin n) F)
    (template:Fin q→Fin t) (bot:Fin n→Fin q × Fin r)
    (h:∀ i,S i*K=R i) :
    (reduced C (fun i => S (template i)*diagonal (weights i ∘ label))).submatrix
      (fun i => Sum.inr (bot i)) id * K = restricted slotOf weights R template bot := by
  ext i j
  change ((S (template (bot i).1)*diagonal (weights (bot i).1 ∘ label))*K) (bot i).2 j=_
  rw [Matrix.mul_assoc,commute_basis label slotOf K supp,← Matrix.mul_assoc,(h _),
    Matrix.mul_diagonal]
  rfl
#print axioms restriction_by_product

/-- One restriction certificate per template suffices for all scaled rows.
Neither the kernel columns nor the selected rows have to be reordered. -/
theorem via_products (label:Fin c→Fin a) (slotOf:Fin n→Fin a)
    (K:Matrix (Fin c) (Fin n) F)
    (supp:∀ i j,label i≠slotOf j → K i j=0)
    (weights:Fin q→Fin a→F) (C:Matrix (Fin s) (Fin c) F)
    (S:Fin t→Matrix (Fin r) (Fin c) F) (R:Fin t→Matrix (Fin r) (Fin n) F)
    (template:Fin q→Fin t) (bot:Fin n→Fin q × Fin r)
    (h:∀ i,S i*K=R i)
    (hu:InvertibleRows (restricted slotOf weights R template bot)) :
    InvertibleRows ((reduced C (fun i => S (template i)*diagonal (weights i ∘ label))).submatrix
      (fun i => Sum.inr (bot i)) id * K) := by
  rw [restriction_by_product label slotOf K supp weights C S R template bot h]
  exact hu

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
    (hR:∀ i,S i*K=R i) (L V:Array ℕ)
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
    exact rows_unit (via_products (fun i => (crCode.symm i).1) slotOf K supp
      (fun i x => (scaleInt i x:F)) C S R (slot hn) bot hR hi)
open Square61
def CompactSeed (a q h k n r seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q) : Prop :=
  let D:=input a q h k n seed hn hk
  let M:=fun j => localMatrix D (rep hnq j)
  let B:=fun j => border (b:=nb a h) (c:=nc a h) (M j)
  let W:=fun j => center (b:=nb a h) (c:=nc a h) (M j)
  ∃ (p:Fin n→Fin (nb a h)→Fin (nl a h k)) (j:Fin n→Fin r→Fin (nl a h k))
    (S:Fin n→Matrix (Fin r) (Fin (nc a h)) F),
    (∀ i,LocalProducts (B i) (W i) (p i) (j i) (S i)) ∧
    CoreTest a (coreMatrix D) (fun i:Fin q =>
      S (slot hn i) * weightMatrix a h (fun x => (scaleInt i x:F)))

theorem compact_seed (a q h k n r seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q)
    (hP:CompactSeed a q h k n r seed hn hk hnq) :
    Smaller a q h k n r seed hn hk hnq := by
  obtain ⟨p,j,S,hS,hB⟩:=hP
  refine ⟨p,j,fun i => (schur_products_eq (hS i)).1,?_⟩
  have hs:=fun i => (schur_products_eq (hS i)).2
  simp_rw [hs]
  exact hB

def compactCheck (i:Fin 61) : Prop :=
  let f:=spec i
  let p:=(dimensions i).2.2.2
  CompactSeed f.a f.q f.h f.k f.n f.r f.seed p.1 p.2.1 p.2.2

theorem square_from_compact (H:∀ i,compactCheck i) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 :=
  square_from_blocks fun i => compact_seed _ _ _ _ _ _ _ _ _ _ (H i)
#print axioms compact_seed
#print axioms square_from_compact
#print axioms local_certificate
#print axioms kernel_piece
#print axioms compressed_core
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

/-! A block-wise coordinate system for all columns. Reconstruct the
homogeneous solutions directly at their one group. Restriction of any
row needs only its pivot entries and one free entry. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
open _root_.Friedland.Word.Sparse _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8100
variable {a h k u r:ℕ}
variable (m f:Fin a→ℕ)
variable (v:∀ i,Fin (m i)→Slot a h) (b:∀ i,Fin (f i)→Fin h × Fin h)
variable (Z:Fin a→Array ℕ) (j:Fin u→Σ i,Fin (f i))

def expansion (i:Fin a) := decode (f i) (fun l:Fin (m i) => (Z i)[l.val]?.getD 0)

def assembled : Matrix (Fin (nc a h)) (Fin u) F := fun t l =>
  let z:=crCode.symm t
  let i:=(j l).1
  if z.1=i then scatter (fun p => (v i p).2) (b i) (expansion m f Z i) (j l).2 z.2 else 0

theorem assembled_support (t:Fin (nc a h)) (l:Fin u)
    (h₀:(crCode.symm t).1≠(j l).1) : assembled m f v b Z j t l=0 :=
  if_neg h₀

theorem assembled_zero (seed:ℕ) (rows:∀ i,Fin (m i)→Eqn a h k)
    (A Y:Fin a→Array ℕ) (hm:∀ i,m i≤262144)
    (hi:∀ i l,(v i l).1=i) (ha:∀ i,agree seed (rows i) (v i) (A i))
    (hy:∀ i l t,cell seed (rows i l) (i,b i t)=entry ((Y i)[l.val]?.getD 0) t.val)
    (hz:∀ i,productCheck (m i) (m i) (f i) (A i) (Z i) (Y i)=true)
    (i:Fin a) (l:Fin (m i)) (t:Fin u) :
    (∑ x:Fin h × Fin h,(cell seed (rows i l) (i,x):F)*assembled m f v b Z j (crCode (i,x)) t)=0 := by
  by_cases he:i=(j t).1
  · subst i
    simp only [assembled,Equiv.symm_apply_apply,ite_true]
    exact scatter_zero seed _ _ _ _ _ _ _ (hm _) (hi _) (ha _) (hy _) (hz _) l (j t).2
  · simp [assembled,he]

theorem assembled_product (S:Matrix (Fin r) (Fin (nc a h)) F) (p:Fin r) (t:Fin u) :
    let i:=(j t).1
    (S*assembled m f v b Z j) p t =
      (∑ l:Fin (m i),S p (crCode (i,(v i l).2))*expansion m f Z i l (j t).2)+
        S p (crCode (i,b i (j t).2)) := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (crCode (a:=a) (h:=h)),Fintype.sum_prod_type,
    Finset.sum_eq_single (j t).1]
  · simp only [assembled,Equiv.symm_apply_apply,ite_true]
    exact scatter_eval (fun x => S p (crCode ((j t).1,x))) _ _ (expansion m f Z (j t).1) (j t).2
  · intro i _ hi
    simp [assembled,hi]
  · simp

/-- The short rectangular certificate for each group suffices to compute the
whole restriction. No zero padding to the ambient number of columns. -/
theorem restriction_from_blocks (S:Matrix (Fin r) (Fin (nc a h)) F)
    (R:Matrix (Fin r) (Fin u) F) (A Y:Fin a→Array ℕ)
    (hm:∀ i,m i≤262144)
    (ha:∀ i p l,S p (crCode (i,(v i l).2))=rectangle r (m i) (A i) p l)
    (hr:∀ p t,let i:=(j t).1
      R p t= -rectangle r (f i) (Y i) p (j t).2 + S p (crCode (i,b i (j t).2)))
    (hz:∀ i,productCheck r (m i) (f i) (A i) (Z i) (Y i)=true) :
    S*assembled m f v b Z j=R := by
  ext p t
  rw [assembled_product,hr]
  have h:=congrArg (fun U:Matrix (Fin r) (Fin (f (j t).1)) F => U p (j t).2)
    (rectangular_product _ _ _ _ _ _ (hm (j t).1) (hz (j t).1))
  simp only [Matrix.mul_apply,Matrix.neg_apply] at h
  simp only [ha,expansion]
  exact congrArg (fun u => u+S p (crCode ((j t).1,b (j t).1 (j t).2))) h
#print axioms restriction_from_blocks
#print axioms assembled_zero
#print axioms assembled_product
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
