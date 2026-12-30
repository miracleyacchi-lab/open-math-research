import QRChartSelectedColumnFramesV11_2039
import QROverlapDepChartEvalV8_2039

/- SOURCE candidate. Full finite chart COVERAGE for actual moving
ambient owner intersections, with nonuniform d per physical shared
record row. Each step selects actual normalized graph frames, true
joined independent columns, true nonzero pivot, original λ coordinates.
Only these finite index choices are chart shape, no extra free variables. -/
namespace FAHall2039
open Matrix Module LinearMap Submodule MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 50000

/-- A column of the actual selected owner's frame is in the actual
submodule, used to prove the real physical row's constraint. -/
theorem qrActualColumnMem2039 {E H:Type}[Fintype E][Fintype H]
    (F:Matrix E H ℂ)(S:Submodule ℂ (E→ℂ))(h:range F.mulVecLin=S)(j:H):
    F.col j∈S := by
  rw [←h,Matrix.range_mulVecLin]
  exact subset_span ⟨j,rfl⟩

/-- Full rectangle+ordered shared-cell chart coverage from literal
physical incidence. No arbitrary projected row rank assumed. -/
theorem qrActualOverlapDependentCoverage2039 {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (A:Matrix (Fin N⊕Fin B) (Fin E) ℂ)
    (Z:Submodule ℂ (Fin E→ℂ)) (C:Fin k→Submodule ℂ (Fin E→ℂ))
    (F0:Matrix (Fin E) (Fin p) ℂ) (lam:Fin D→(Fin p→Fin E)→ℂ)
    (dimZ:finrank ℂ Z=p) (ran0:range F0.mulVecLin=Z)
    (inc:∀i,C i≤Z) (dimC:∀i,finrank ℂ ↥(C i)=g)
    (annP:∀r:Fin N,∀z∈C (own r),A.mulVec z (.inl r)=0)
    (annL:∀r:Fin B,∀z∈C (left r),A.mulVec z (.inr r)=0)
    (annR:∀r:Fin B,∀z∈C (right r),A.mulVec z (.inr r)=0)
    (lamAnn:∀d,∑s:Fin p→Fin E,lam d s*(F0.submatrix s _root_.id).det=0)
    (sumCap:∑r:Fin B,finrank ℂ ↥(C (left r)⊓C (right r))≤cap)
    (pg:g≤p) (pe:p≤E) (qcount:Fintype.card (Fin p→Fin E)=Q+1) :
    ∃shape:QROverlapDepShape2039 E p g k N B Q cap,
      ∃u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→ℂ,
      Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)=
        fun t=>MvPolynomial.eval u (qrOverlapDepChart2039 own left right shape t) := by
  classical
  obtain ⟨e,B0,ranF⟩:=qrSubmoduleGraph2039 (H:=Fin p) (Z:=Fin (E-p)) Z
    (by simp only [Fintype.card_fin];exact dimZ) (by simp only [Fintype.card_fin];omega)
  let F:Matrix (Fin E) (Fin p) ℂ:=qrGraphFrameRing2039 e B0
  have injF:Function.Injective F.mulVecLin:=by
    unfold F
    rw [qrGraphFrameRing_eq_original2039]
    exact RectangularH3.PaperPencil.paperGraphFrame_injective1442 e (fun z h=>B0 z h)
  have each (i:Fin k):∃f:Fin g⊕Fin (p-g)≃Fin p,∃Bx:Matrix (Fin (p-g)) (Fin g) ℂ,
      range (F*qrGraphFrameRing2039 f Bx).mulVecLin=C i :=
    qrOwnerSubspaceInsideFrame2039 F Z (C i) injF ranF (inc i)
      (by simp only [Fintype.card_fin];exact dimC i) (by simp only [Fintype.card_fin];omega)
  choose f Bx ranCi using each
  let Ci (i:Fin k):Matrix (Fin E) (Fin g) ℂ:=F*qrGraphFrameRing2039 (f i) (Bx i)
  have injCi (i:Fin k):Function.Injective (Ci i).mulVec := by
    have hj:Function.Injective (qrGraphFrameRing2039 (f i) (Bx i)).mulVec :=by
      rw [qrGraphFrameRing_eq_original2039]
      exact RectangularH3.PaperPencil.paperGraphFrame_injective1442 (f i) (fun z h=>Bx i z h)
    intro x y h
    apply hj
    apply injF
    change F.mulVec ((qrGraphFrameRing2039 (f i) (Bx i)).mulVec x)=
      F.mulVec ((qrGraphFrameRing2039 (f i) (Bx i)).mulVec y)
    change ((F*qrGraphFrameRing2039 (f i) (Bx i)).mulVec x)=
      ((F*qrGraphFrameRing2039 (f i) (Bx i)).mulVec y) at h
    simpa only [←Matrix.mulVec_mulVec] using h
  let d0 (r:Fin B):Fin (g+1):=⟨finrank ℂ ↥(C (left r)⊓C (right r)),by
    have h:=Submodule.finrank_mono (show C (left r)⊓C (right r)≤C (left r) from inf_le_left)
    rw [dimC] at h
    omega⟩
  have room (r:Fin B):2*g-(d0 r).val≤E:=by
    have h:=Submodule.finrank_sup_add_finrank_inf_eq (C (left r)) (C (right r))
    rw [dimC,dimC] at h
    have p0:=Submodule.finrank_le (C (left r)⊔C (right r))
    rw [Module.finrank_pi,Fintype.card_fin] at p0
    change 2*g-finrank ℂ ↥(C (left r)⊓C (right r))≤E
    omega
  let d:QROverlapDims2039 E g B cap:=⟨d0,room,sumCap⟩
  have sels (r:Fin B):∃sel:Fin (2*g-(d.val r).val)→(Fin g⊕Fin g),
      LinearIndependent ℂ ((Sum.elim (Ci (left r)).col (Ci (right r)).col)∘sel):=by
    have h:=qrJoinedIndependentColumns2039 (Ci (left r)) (Ci (right r))
      (C (left r)) (C (right r)) (ranCi (left r)) (ranCi (right r))
      (by simp only [Fintype.card_fin];exact dimC (left r))
      (by simp only [Fintype.card_fin];exact dimC (right r))
    have h' : ∃ sel:Fin (2*Fintype.card (Fin g)-finrank ℂ ↥(C (left r)⊓C (right r)))→(Fin g⊕Fin g),
        LinearIndependent ℂ ((Sum.elim (Ci (left r)).col (Ci (right r)).col)∘sel) := h
    rw [Fintype.card_fin] at h'
    change ∃sel:Fin (2*g-finrank ℂ ↥(C (left r)⊓C (right r)))→(Fin g⊕Fin g),
      LinearIndependent ℂ ((Sum.elim (Ci (left r)).col (Ci (right r)).col)∘sel)
    exact h'
  choose sel li using sels
  let J (r:Fin B):Matrix (Fin (2*g-(d.val r).val)) (Fin E) ℂ:=
    fun j i=>match sel r j with
      | .inl h=>Ci (left r) i h
      | .inr h=>Ci (right r) i h
  have jli (r:Fin B):LinearIndependent ℂ (J r).row:=by
    have he:(J r).row=(Sum.elim (Ci (left r)).col (Ci (right r)).col)∘sel r:=by
      funext j i
      change (match sel r j with
        | .inl a=>Ci (left r) i a
        | .inr b=>Ci (right r) i b)=
        (Sum.elim (fun a z=>Ci (left r) z a) (fun b z=>Ci (right r) z b) (sel r j)) i
      rcases h:sel r j with a|b <;> rfl
    rw [he]
    exact li r
  have priv (r:Fin N):((Ci (own r)).transpose).mulVec (A.row (.inl r))=0:=by
    funext j
    have col:=qrActualColumnMem2039 (Ci (own r)) (C (own r)) (ranCi (own r)) j
    have h:=annP r _ col
    change (∑i,A (.inl r) i*Ci (own r) i j)=0 at h
    change (∑i,Ci (own r) i j*A (.inl r) i)=0
    simpa only [mul_comm] using h
  have shared (r:Fin B):(J r).mulVec (A.row (.inr r))=0:=by
    funext j
    change (∑i:Fin E,(match sel r j with
      | .inl h=>Ci (left r) i h
      | .inr h=>Ci (right r) i h)*A (.inr r) i)=0
    rcases h:sel r j with a|b
    · have col:=qrActualColumnMem2039 (Ci (left r)) (C (left r)) (ranCi (left r)) a
      have hh:=annL r _ col
      change (∑i,A (.inr r) i*Ci (left r) i a)=0 at hh
      simpa only [mul_comm] using hh
    · have col:=qrActualColumnMem2039 (Ci (right r)) (C (right r)) (ranCi (right r)) b
      have hh:=annR r _ col
      change (∑i,A (.inr r) i*Ci (right r) i b)=0 at hh
      simpa only [mul_comm] using hh
  have pcharts (r:Fin N):∃ (ep:Fin g⊕Fin (E-g)≃Fin E)(Yp:Matrix (Fin (E-g)) Unit ℂ),
      ∀z,A (.inl r) z=splitRowChart2039 ep (Ci (own r)).transpose Yp z () :=
    qrActualRowChart2039 (Ci (own r)).transpose (A.row (.inl r))
      (by rw [Matrix.transpose_transpose];exact injCi (own r))
      (by simp only [Fintype.card_fin];omega) (priv r)
  choose ep Yp pcover using pcharts
  have scharts (r:Fin B):∃ (es:Fin (2*g-(d.val r).val)⊕Fin (E-(2*g-(d.val r).val))≃Fin E)
      (Ys:Matrix (Fin (E-(2*g-(d.val r).val))) Unit ℂ),
      ∀z,A (.inr r) z=splitRowChart2039 es (J r) Ys z () :=
    qrActualRowChart2039 (J r) (A.row (.inr r)) (qrActualRowsInjectiveTranspose2039 _ (jli r))
      (by simp only [Fintype.card_fin];have h:2*g-(d.val r).val≤E:=d.property.1 r;omega) (shared r)
  choose es Ys scover using scharts
  -- Lambda forms do not change under a true change of basis of Z.
  have lamGraph (d:Fin D):∑s:Fin p→Fin E,lam d s*(F.submatrix s _root_.id).det=0 :=
    RectangularH3.PaperPencil.paper_plucker_zero_change_frame1442 F0 F
      (by rw [ran0,ranF]) (lam d) (lamAnn d)
  let pivot:Fin p→Fin E:=e ∘ Sum.inl
  let le0:Unit⊕Fin Q≃(Fin p→Fin E):=Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,qcount,Nat.add_comm])
  let le:=le0.trans (Equiv.swap (le0 (.inl ())) pivot)
  have lep:le (.inl ())=pivot:=by simp [le]
  have lamRead (d:Fin D):RectangularH3.PaperPencil.paperLambdaChart1442 e (fun z h=>B0 z h) le
      (fun q=>lam d (le (.inr q)))=lam d:=by
    apply RectangularH3.PaperPencil.paperLambdaChart_read1442 e (fun z h=>B0 z h) le lep (lam d)
    have h:=lamGraph d
    rw [show F=RectangularH3.PaperPencil.paperGraphFrame1442 e (fun z h=>B0 z h) from qrGraphFrameRing_eq_original2039 e B0] at h
    exact h
  let shape:QROverlapDepShape2039 E p g k N B Q cap:=⟨d,e,f,ep,es,sel,le⟩
  let u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→ℂ:=fun t=>match t with
    | .inl (.inl (z,h))=>B0 z h
    | .inl (.inr (i,z,h))=>Bx i z h
    | .inr (.inl (.inl (r,j)))=>Yp r j ()
    | .inr (.inl (.inr ⟨r,j⟩))=>Ys r j ()
    | .inr (.inr (d,q))=>lam d (le (.inr q))
  refine ⟨shape,u,?_⟩
  funext t
  rw [qrOverlapDepChart_eval2039]
  rcases t with ⟨r,z⟩|⟨d0,s⟩
  · rcases r with r|r
    · change A (.inl r) z=splitRowChart2039 (ep r) (Ci (own r)).transpose (Yp r) z ()
      exact pcover r z
    · change A (.inr r) z=splitRowChart2039 (es r) (J r) (Ys r) z ()
      exact scover r z
  · change lam d0 s=RectangularH3.PaperPencil.paperLambdaChart1442 e (fun z h=>B0 z h) le
      (fun q=>lam d0 (le (.inr q))) s
    exact (congrFun (lamRead d0) s).symm

#print axioms qrActualColumnMem2039
#print axioms qrActualOverlapDependentCoverage2039
end
end FAHall2039
