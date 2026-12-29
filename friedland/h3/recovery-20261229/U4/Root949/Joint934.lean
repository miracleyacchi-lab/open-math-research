import Ready933
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
open Block
variable {D:Atlas s v w c r} {m:Fin v} {h:Bool} {S U V K:Fin r} {i:Fin s}
    {A:Layout s a} {B:Layout s b} {f:Point D.z (.inl m)→Fin (a-2*s-4)}
    {g:Point D.z (.inl m)→Fin (b-2*s-4)} {W:Fin n→Vec a b}
    {z:xyLabel a b r→ℂ} {F:Row a b (Sum.inl (β:=Fin w) m)→ℂ}
open MvPolynomial
def wire (a b:ℕ) (S U V K:Fin r) : xyLabel a b r→MvPolynomial (xyLabel a b r) ℂ:=
  fun (t,l)=>if t=S then Sum.elim (fun i=>X (U,.inl i)+X (K,.inl i))
    (fun j=>X (V,.inr j)) l else X (t,l)
theorem substWire (z:xyLabel a b r→ℂ) (S U V K:Fin r) (t:MvPolynomial (xyLabel a b r) ℂ):
    eval z (eval₂Hom C (wire a b S U V K) t)=eval (rewire z S U V K) t:=by
  induction t using MvPolynomial.induction_on with
  | C a=>simp
  | add x y f g=>simp only [map_add,f,g]
  | mul_X x l f=>
    rw [map_mul,map_mul,f,map_mul,eval₂Hom_X',eval_X]
    rcases l with ⟨t,l|j⟩ <;> by_cases e:t=S <;> simp [wire,rewire,e]

def primeCol (a b:ℕ) (m:Fin v) (U V:Fin r) (k:Row a b (Sum.inl (β:=Fin w) m)):
    MvPolynomial (xyLabel a b r) ℂ :=
  X (U,.inl k.2.1)*X (V,.inr k.2.2)*C (if (0:Fin 2)=k.1 then (1:ℂ) else 0)
def augmented (a b:ℕ) (D:Atlas s v w c r) (m:Fin v) (h:Bool) (S U V K:Fin r):
    Matrix (Row a b (Sum.inl (β:=Fin w) m)) (Option (J a b c r D.Edge)) (MvPolynomial (xyLabel a b r) ℂ):=
  fun k t=> eval₂Hom C (wire a b S U V K) (match t with
    | some j=>D.project.layer (.inl m) k j
    | none=>if h then primeCol a b m V U k else primeCol a b m U V k)

theorem primeEval (z:xyLabel a b r→ℂ) (F:Row a b (Sum.inl (β:=Fin w) m)→ℂ) (U V:Fin r):
    (∑ t,F t*eval z (primeCol a b m U V t))=seenAt z (slice F (0:Fin 2)) U V:=by
  change (∑ t:Fin 2×Fin a×Fin b,F t*eval z (primeCol a b m U V t))=_
  simp only [Fintype.sum_prod_type,primeCol,map_mul,eval_C,eval_X,mul_ite,mul_zero,mul_one,
    ←Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold seenAt readAt ev colX colY slice
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  exact mul_comm _ _
theorem augKill (D:Atlas s v w c r) (m:Fin v) (h:Bool) (S U V K:Fin r) (z:xyLabel a b r→ℂ)
    (F:Row a b (Sum.inl (β:=Fin w) m)→ℂ):
    (∀ j,∑ k,F k*((augmented a b D m h S U V K).map (eval z)) k j=0) ↔
    D.project.Kernel (rewire z S U V K) (.inl m) F ∧
      debt h (rewire z S U V K) (slice F (0:Fin 2)) U V=0:=by
  rw [Option.forall]
  simp only [augmented,Matrix.map_apply,substWire]
  cases h <;> simp only [Bool.false_eq_true,if_false,if_true,primeEval,debt,and_comm,Kernel,mat,Matrix.map_apply]

theorem zeroOfOnto {I Q:Type} [Fintype I] [Fintype Q] (M:Matrix I Q ℂ)
    (sur:Function.Surjective M.mulVec) (f:I→ℂ) (e:∀ j,∑ i,f i*M i j=0):f=0:=by
  have k:Matrix.vecMul f M=0:=funext e
  funext i
  obtain ⟨w,h⟩:=sur (Pi.single i 1)
  have t:=Matrix.dotProduct_mulVec f M w
  rw [h,k,zero_dotProduct,dotProduct_single,mul_one] at t
  exact t

theorem concurrent {l:Fin v} (low:Private D l false S U V K i)
    (high:Private D m true S U V K i) (fr:balance a b r s p)
    (tl:Atlas.nArc D.z (.inl l)=p) (th:Atlas.nArc D.z (.inl m)=p):
    ∃ z:xyLabel a b r→ℂ,Safe D l false U V (rewire z S U V K) ∧ Safe D m true U V (rewire z S U V K):=by
  let node:Bool→Fin v:=fun t=>if t then m else l
  let A:=fun t=>augmented a b D (node t) t S U V K
  have per (t:Bool):∃ z:xyLabel a b r→ℂ,Safe D (node t) t U V (rewire z S U V K):=by
    cases t
    · exact ready low fr tl
    exact ready high fr th
  have ok (t:Bool):∃ z,Function.Surjective ((A t).map (eval z)).mulVec:=by
    obtain ⟨z,w⟩:=per t
    refine ⟨z,Outside.dualSur _ ?_⟩
    intro f e
    exact (augKill D (node t) t S U V K z f).mp e |>.elim (w f)
  obtain ⟨z,all⟩:=joint_different_row_sizes A ok
  have back (t:Bool):Safe D (node t) t U V (rewire z S U V K):=by
    intro f k e
    exact zeroOfOnto _ (all t) f ((augKill D (node t) t S U V K z f).mpr ⟨k,e⟩)
  exact ⟨z,back false,back true⟩
#print axioms concurrent
end
end RectangularH3.Join914.Odd
