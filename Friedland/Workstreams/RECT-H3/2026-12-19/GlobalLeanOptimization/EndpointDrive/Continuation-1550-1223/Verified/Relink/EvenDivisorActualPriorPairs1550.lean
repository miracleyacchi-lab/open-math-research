import EvenDivisorJointUnderfill1550
import FourPencilBaseActual1302
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Actual local rank-one pencil frame, the original lemma 6.11.
The source group is distinct from each prior receiver and the final
receiver, so these are physical quotient maps on their own groups. -/
def ActualPair1550 {B k:ℕ} (P:Matrix (Fin k) (Fin 2×Fin B) ℂ):Prop :=
  ∃ y:PencilRoster1302 B k→Fin B→ℂ,
    Function.Injective (pencilSlope1302 (b:=B) (k:=k)) ∧
    Function.Surjective P.mulVec ∧
    Function.Injective (pairMatrix1302 pencilSlope1302 y).mulVec ∧
    LinearMap.range (pairMatrix1302 pencilSlope1302 y).mulVecLin=LinearMap.ker P.mulVecLin

theorem generic_actual_pair1550 {B k:ℕ}(hb:k<B):
    Generic (fun z:PCoords1302 B k→ℂ=>ActualPair1550 (rawP1302 z)):=
  generic_pencil_real_pair_frame_roster1302 hb

theorem generic_prior_pairs1550 {B k q:ℕ}(hb:k<B):
    Generic (fun g:(Fin q×(Fin k×(Fin 2×Fin B)))→ℂ=>
      ∀ j:Fin q,ActualPair1550 (fun r hb=>g (j,r,hb))) := by
  apply generic_forall
  intro j
  let e:PCoords1302 B k↪Fin q×(Fin k×(Fin 2×Fin B)) :=
    ⟨fun v=>(j,v),by intro a b h;exact congrArg Prod.snd h⟩
  have h:=generic_rename_pull1442 e (generic_actual_pair1550 hb)
  exact h

/-- The actual joint nonaligned receiving proof is simultaneously
specialized to rank-one frames for the final receiver and *all*
prior receivers, while retaining the same literal source t,Y,w and
additional normal points. This supplies a physical local quotient
witness, not yet the all-plane polynomial open of §6.161. -/
theorem underfill_joint_actual_quotient1550 {l q v s R q₀ N:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hR:0<R)
    (hm:q*l+v=(s+2)+2*(R+q₀*s)) (hLen:(R+2)*(q*l+v)<(s+2)*l)
    (hN:l+(s+1)/2≤q*l+v+N) (hBudget:(s+2)*l≤(R+2)*(q*l+v)+2*N) :
    let k:=s+2
    let B:=k+R+q₀*s
    let m:=q*l+v
    ∃ (u:ℕ) (z:PCoords1302 B k→ℂ) (p:NormalRaw1442 m l B→ℂ)
      (t:Fin m→ℂ) (g:(Fin q₀ × (Fin k × (Fin 2×Fin B)))→ℂ)
      (w:Fin R→Fin m→PriorCols1550 m q₀→ℂ) (a:NormalRaw1442 N l B→ℂ),
      let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
      let ζ:=normalRawZ1442 p
      let G:=fun j:Fin q₀=>fun r hb=>g (j,r,hb)
      ActualPair1550 (rawP1302 z) ∧ (∀ j,ActualPair1550 (G j)) ∧ Function.Injective t ∧
      (∀ i,Function.Surjective (priorTest1550 t Y G i).mulVec) ∧
      (∀ j i,(priorTest1550 t Y G i).mulVec (w j i)=0) ∧
      prefixSolution1442 (markedResidual1520 (jointTests1550 t ζ Y w u (rawP1302 z)))
        (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
        (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
        (normalRawZ1442 a) (normalRawY1442 a) N=⊥ := by
  classical
  dsimp only
  let k:=s+2
  let B:=k+R+q₀*s
  have hb:k<B:=by unfold B;omega
  obtain ⟨u,h⟩:=underfill_joint_generic1550 hl hq hv hvl hR hm hLen hN hBudget
  obtain ⟨z,hz,hPair⟩:=(h.and (generic_actual_pair1550 hb)).nonempty
  obtain ⟨p,hp⟩:=hz.nonempty
  obtain ⟨t,ht⟩:=hp.nonempty
  obtain ⟨g,hg,hGPair⟩:=(ht.and (generic_prior_pairs1550 (q:=q₀) hb)).nonempty
  obtain ⟨ht0,hPrior,w,hw,hTail⟩:=hg
  obtain ⟨a,ha⟩:=hTail.nonempty
  exact ⟨u,z,p,t,g,w,a,hPair,hGPair,ht0,hPrior,hw,ha⟩
#print axioms generic_actual_pair1550
#print axioms generic_prior_pairs1550
#print axioms underfill_joint_actual_quotient1550
end
end RectangularH3.EvenDivisor
