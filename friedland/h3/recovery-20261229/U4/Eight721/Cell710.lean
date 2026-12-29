import Seven709
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance

variable {a b r:ℕ} {O:Type} [Fintype O]
def cell710 (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ) (i j:Fin r) : Fin r→ℂ :=
  fun h => ∑t:Fin a×Fin b, paperRawX1716 u i t.1*paperRawY1716 u j t.2*F (h,t)

def total710 (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ) (i:Fin r) :=
  span ℂ (Set.range (fun j=>cell710 u F j i)) ⊔ span ℂ (Set.range (cell710 u F i))

theorem dim710 (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (kerF:((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0)
    (tx:span ℂ (Set.range (paperRawX1716 u))=⊤)(ty:span ℂ (Set.range (paperRawY1716 u))=⊤)
    (i:Fin r) : finrank ℂ (total710 u F i)=paperRawOwnerRank1716 u F i ∧ cell710 u F i i=0 := by
  obtain ⟨X,Y,rx,ry,kx,_,dim⟩:=high_origin_owner_span2227 u F kerF i
  have ex: X ∘ paperRawX1716 u = (fun j=>cell710 u F j i):=by funext j h; exact rx _ h
  have ey: Y ∘ paperRawY1716 u = cell710 u F i:=by funext j h; exact ry _ h
  refine ⟨?_,(congrFun ex i).symm.trans kx⟩
  unfold total710
  rw [←ex,←ey,Set.range_comp,Set.range_comp,←Submodule.map_span,←Submodule.map_span,tx,ty,Submodule.map_top,Submodule.map_top,dim]

omit [Fintype O] in
theorem kill710 (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (kerF:((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0)
    (i j:Fin r) : cell710 u F i j i=0 ∧ cell710 u F j i i=0 := by
  classical
  unfold paperRawKernelPoly1716 at kerF
  erw [paperLiteralGamma_map1550] at kerF
  have ann:=(paperLiteralGamma_mulVec1550 _ _ _ _).mp kerF
  have zeros:=ann.1 i
  have x : (fun i j => eval u (paperRawX1716 MvPolynomial.X i j))=paperRawX1716 u := by
    funext i j;unfold paperRawX1716;erw [eval_X]
  have y : (fun i j => eval u (paperRawY1716 MvPolynomial.X i j))=paperRawY1716 u := by
    funext i j;unfold paperRawY1716;erw [eval_X]
  erw [x,y] at zeros
  change (rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i *ᵥ fun t=>F (i,t))=0 at zeros
  let H:=rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i
  constructor
  · calc
      _ = ∑d:Fin b, paperRawY1716 u j d*(H *ᵥ fun t=>F (i,t)) (.inr (.inr d)):=by
        simp only [cell710,Matrix.mulVec,dotProduct,Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single t.2]
        · change _= _ *((if t.2=t.2 then paperRawX1716 u i t.1 else 0)*_)
          rw [if_pos rfl];ring
        · intro d _ hd
          change _ *((if t.2=d then paperRawX1716 u i t.1 else 0)*_)=_
          rw [if_neg (Ne.symm hd),zero_mul,mul_zero]
        · simp
      _ = 0:=by unfold H;rw [zeros];apply Finset.sum_eq_zero;intro t _; exact mul_zero _
  · calc
      _ = ∑d:Fin a, paperRawX1716 u j d*(H *ᵥ fun t=>F (i,t)) (.inr (.inl d)):=by
        simp only [cell710,Matrix.mulVec,dotProduct,Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single t.1]
        · change _= _ *((if t.1=t.1 then paperRawY1716 u i t.2 else 0)*_)
          rw [if_pos rfl];ring
        · intro d _ hd
          change _ *((if t.1=d then paperRawY1716 u i t.2 else 0)*_)=_
          rw [if_neg (Ne.symm hd),zero_mul,mul_zero]
        · simp
      _ = 0:=by unfold H;rw [zeros];apply Finset.sum_eq_zero;intro t _; exact mul_zero _
#print axioms kill710
end
end RectangularH3.PaperPencil
