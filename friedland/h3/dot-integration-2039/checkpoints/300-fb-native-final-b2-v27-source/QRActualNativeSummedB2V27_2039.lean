import QRActualNativeJointRowSupplyV10_2039
import QRActualDependentOverlapCoverageV15_2039
import QROverlapDepChartCountV8_2039
import QRActualHighOffTerminalReindexV5_2039

/- SOURCE ONLY. The true physical full-record+lambda incidence supplies
   dense actual points in the explicit dependent finite chart union.
   Exact reindex counts each shared physical row ONCE (both owners
   constrain the same row). All inputs remain original raw peak/offer. -/
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
noncomputable local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (HighOff2227 K) :=
  instFintypeHighOff2227OfDecidableEq_cycle703 K
noncomputable local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (HighRealRows2227 K R B) :=
  instFintypeHighRealRows2227OfDecidableEq_cycle703 K R B

theorem qrActualNativeSummedB2_2039
    {a b c r t k mu p0 w p:ℕ}
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r)
    (ht:2≤t) (tk:t≤k) (ta:t≤a) (tb:t≤b)
    (ka:k≤a) (kb:k≤b) (wL:w≤a+b-2)
    (mass:a*b-r≤t*(a+b-2-t+1)) (rL:t+2≤a+b)
    (room:a*b-r+(t+1)≤r) (E0:0<a*b-r) (bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ) (pc:p0≤c) (wp:w≤p) (pe:p≤a*b-r)
    (fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx j)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j)
    (mark:Fin k↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark) :
    1+r*w-c*p+k*(a+b-2-w)*(p-w)≤p*(a*b-r-p)+k*(k-1)*(p-w)*(t-2)/(t-1) := by
  classical
  let E:=a*b-r
  let L:=a+b-2
  let D:=1+r*w-c*p
  let g:=p-w
  let bound:=k*(k-1)*g*(t-2)/(t-1)
  let R:=Fin (a-k)
  let B:=Fin (b-k)
  let K:=Fin k
  let Pr:=(K×B)⊕(R×K)
  let Sh:=HighOff2227 K
  let N:=Fintype.card Pr
  let M:=Fintype.card Sh
  let eP:Fin N≃Pr:=(Fintype.equivFin Pr).symm
  let eS:Fin M≃Sh:=(Fintype.equivFin Sh).symm
  let re:Fin N⊕Fin M≃HighRealRows2227 K R B:=
    (eP.sumCongr eS).trans (Equiv.sumAssoc (K×B) (R×K) Sh)
  let own:Fin N→Fin k:=fun j=>match eP j with
    | .inl ib=>ib.1
    | .inr ai=>ai.2
  let left:Fin M→Fin k:=fun j=>(eS j).val.1
  let right:Fin M→Fin k:=fun j=>(eS j).val.2
  let cc:=Fintype.card (Fin p→Fin E)
  have cc0:0<cc:=Fintype.card_pos_iff.mpr ⟨fun _=>⟨0,E0⟩⟩
  let Q:=cc-1
  have qc:Fintype.card (Fin p→Fin E)=Q+1:=by dsimp only [Q,cc] at *;omega
  let U:=FAHall2039.QRCountOutput2039 E p D N M
  let S:Set (U→ℂ):={x|∃shape:FAHall2039.QROverlapDepShape2039 E p g k N M Q bound,
      ∃u:FAHall2039.QROverlapDepParam2039 E p g D k N M Q bound shape.1→ℂ,
        x=fun j=>eval u (FAHall2039.qrOverlapDepChart2039 own left right shape j)}
  have dense:∀q:MvPolynomial U ℂ,q≠0→∃x∈S,eval x q≠0:=by
    intro q hq
    let reOut:U≃QRFullJointOutput2039 E p D K R B:=
      (re.prodCongr (Equiv.refl (Fin E))).sumCongr (Equiv.refl (Fin D×(Fin p→Fin E)))
    let qFull:=rename reOut q
    have qne:qFull≠0:=fun h=>hq ((rename_eq_zero_iff_of_injective q reOut.injective).mp h)
    obtain ⟨A,Z,C,F,lam,dimZ,ran,inc,dimC,terminal,hP,hR,hL,hS,lamAnn,ev⟩:=
      qrActualNativeJointRowSupply2039 hr hab hcr (by omega:0<t) ta tb mass rL room bad
        mx pc wp pe fix cap peak ub att mark offer qFull qne
    let A':Matrix (Fin N⊕Fin M) (Fin E) ℂ:=A.submatrix re _root_.id
    let Cp (i:Fin k):Submodule ℂ (Fin E→ℂ):=C (mark i)
    have privAnn (r:Fin N)(z:Fin E→ℂ)(hz:z∈Cp (own r)):A'.mulVec z (.inl r)=0:=by
      rcases h:eP r with ib|ai
      · have hr':re (.inl r)=.inl ib:=by
          change (Equiv.sumAssoc (K×B) (R×K) Sh) (.inl (eP r))=_
          rw [h]
          rfl
        have hC:z∈C (mark ib.1):=by simpa [Cp,own,h] using hz
        change A.mulVec z (re (.inl r))=0
        rw [hr']
        exact hP ib.1 ib.2 z hC
      · have hr':re (.inl r)=.inr (.inl ai):=by
          change (Equiv.sumAssoc (K×B) (R×K) Sh) (.inl (eP r))=_
          rw [h]
          rfl
        have hC:z∈C (mark ai.2):=by simpa [Cp,own,h] using hz
        change A.mulVec z (re (.inl r))=0
        rw [hr']
        exact hR ai.2 ai.1 z hC
    have shL(r:Fin M)(z:Fin E→ℂ)(hz:z∈Cp (left r)):A'.mulVec z (.inr r)=0:=by
      change A.mulVec z (.inr (.inr (eS r)))=0
      exact hL (eS r) z hz
    have shR(r:Fin M)(z:Fin E→ℂ)(hz:z∈Cp (right r)):A'.mulVec z (.inr r)=0:=by
      change A.mulVec z (.inr (.inr (eS r)))=0
      exact hS (eS r) z hz
    have sb:∑r:Fin M,finrank ℂ ↥(Cp (left r)⊓Cp (right r))≤bound:=by
      have eq:=Fintype.sum_equiv eS
        (fun r:Fin M=>finrank ℂ ↥(Cp (left r)⊓Cp (right r)))
        (fun r:Sh=>finrank ℂ ↥(C (mark r.val.1)⊓C (mark r.val.2))) (fun _=>rfl)
      rw [eq]
      exact qrHighOffTerminalOverlapCapKt2039 ht tk C mark (fun i=>dimC (mark i)) terminal
    obtain ⟨shape,u,cover⟩:=FAHall2039.qrActualOverlapDependentCoverage2039 own left right
      A' Z Cp F lam dimZ ran (fun i=>inc (mark i)) (fun i=>dimC (mark i))
      privAnn shL shR lamAnn sb (Nat.sub_le _ _) pe qc
    let x:U→ℂ:=Sum.elim (fun t=>A' t.1 t.2) (fun t=>lam t.1 t.2)
    refine ⟨x,⟨shape,u,cover⟩,?_⟩
    have eq:x=(Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2))∘reOut:=by
      funext t;cases t <;> rfl
    change eval (Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)) (rename reOut q)≠0 at ev
    rw [eval_rename] at ev
    rw [eq]
    exact ev
  have H:=FAHall2039.qrOverlapDepCount2039 own left right S (fun _ h=>h) dense
    (Nat.sub_le _ _) pe qc
  have hn:N=k*(b-k)+(a-k)*k:=by
    simp only [N,Pr,K,R,B,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have hm:M=k*(k-1):=by
    unfold M Sh K
    erw [high_offdiag_card2227,Fintype.card_fin]
  have sum:(b-k)+(a-k)+2*(k-1)=L:=by unfold L;omega
  have rows:N+2*M=k*L:=by
    rw [hn,hm,←sum]
    ring
  have tests:D+N*g+M*(2*g)=D+k*L*g:=by rw [←rows];ring
  rw [tests] at H
  have pg:p-g=w:=by unfold g;omega
  rw [pg] at H
  have split:k*L*g=k*(L-w)*g+k*g*w:=by
    have hL:(L-w)+w=L:=Nat.sub_add_cancel (show w≤L from wL)
    calc
      k*L*g=k*((L-w)+w)*g:=congrArg (fun n:ℕ=>k*n*g) hL.symm
      _ = _ := by ring
  rw [split] at H
  change D+k*(L-w)*g≤p*(E-p)+bound
  omega

#print axioms qrActualNativeSummedB2_2039
end
end RectangularH3.PaperPencil
