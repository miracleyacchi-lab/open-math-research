import FourKernel
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
namespace Friedland.Binary.Four
open Matrix
noncomputable section

def eval (w : ℂ) (x y z : ℤ) : ℂ := ((x-y:ℤ):ℂ)+w*((z-x-2*y:ℤ):ℂ)
def factor (w : ℂ) (x y i : ℕ) : ℂ := (unit x i:ℂ)+w*(unit y i:ℂ)

theorem unit_join (x y z : ℕ) (hd : x &&& y=0) (he : z=x ||| y) (i : ℕ) :
    unit z i=unit x i+unit y i := by
  have h := congrArg (fun u : ℕ => u.testBit i) hd
  unfold unit
  rw [he,Nat.testBit_or]
  simp only [Nat.testBit_and] at h
  cases ex : x.testBit i <;> cases ey : y.testBit i <;> simp_all

theorem product_eval (w : ℂ) (hw : w^2+w+1=0)
    (x y z u v t i j : ℕ)
    (h : unit z i=unit x i+unit y i) (k : unit t j=unit u j+unit v j) :
    eval w (unit x i*unit u j) (unit y i*unit v j) (unit z i*unit t j) =
      factor w x y i * factor w u v j := by
  unfold eval factor
  rw [h,k]
  push_cast
  linear_combination -(unit y i:ℂ)*(unit v j:ℂ)*hw

theorem entries (a b c r : ℕ) (P : Table) (hp : joined P r=true)
    (w : ℂ) (hw : w^2+w+1=0) (t : Fin r) (d : Fin a ⊕ (Fin b ⊕ Fin c))
    (i : Fin a) (j : Fin b) (k : Fin c) :
    let p:=point P.a0 t.val
    let q:=point P.a1 t.val
    let N := index a b c r (t,d)
    let M := axis a b c (i,j,k)
    eval w (jac a b c r P.a0 N M) (jac a b c r P.a1 N M) (jac a b c r P.both N M) =
    match d with
    | .inl u => if u=i then factor w p.2.1 q.2.1 j.val*factor w p.2.2 q.2.2 k.val else 0
    | .inr (.inl u) => if u=j then factor w p.1 q.1 i.val*factor w p.2.2 q.2.2 k.val else 0
    | .inr (.inr u) => if u=k then factor w p.1 q.1 i.val*factor w p.2.1 q.2.1 j.val else 0 := by
  have h := of_decide_eq_true (List.all_eq_true.mp hp t.val (List.mem_range.mpr t.isLt))
  obtain ⟨h₀,h₁,h₂,e₀,e₁,e₂⟩ := h
  dsimp only
  rw [jac_entry,jac_entry,jac_entry]
  rcases d with u|u|u <;> simp only <;> split
  · exact product_eval w hw _ _ _ _ _ _ _ _ (unit_join _ _ _ h₁ e₁ _) (unit_join _ _ _ h₂ e₂ _)
  · simp [eval]
  · exact product_eval w hw _ _ _ _ _ _ _ _ (unit_join _ _ _ h₀ e₀ _) (unit_join _ _ _ h₂ e₂ _)
  · simp [eval]
  · exact product_eval w hw _ _ _ _ _ _ _ _ (unit_join _ _ _ h₀ e₀ _) (unit_join _ _ _ h₁ e₁ _)
  · simp [eval]

theorem unpack {m n : ℕ} (X Y Z : Matrix (Fin m) (Fin n) ℤ)
    (w : ℂ) (hw : w^2+w+1=0)
    (H : Function.Surjective ((double X Y Z).transpose.map (Int.castRingHom ℂ)).mulVec)
    (T : Fin n → ℂ) :
    ∃ u : Fin m → ℂ, ∀ j, T j=∑ i,u i*eval w (X i j) (Y i j) (Z i j) := by
  obtain ⟨v,hv⟩ := H (Sum.elim T (fun _ => 0))
  refine ⟨fun i => v (i,0)+w*v (i,1),fun j => ?_⟩
  have h0 := congrFun hv (Sum.inl j)
  have h1 := congrFun hv (Sum.inr j)
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.map_apply,Matrix.transpose_apply,double,re,im,Matrix.sub_apply,
    Matrix.smul_apply,Sum.elim_inl,Sum.elim_inr,ite_true,one_ne_zero,ite_false,
    Int.coe_castRingHom] at h0 h1
  conv_lhs => rw [← h0,← add_zero (∑ _ : Fin m,_)]
  rw [← mul_zero w,← h1,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold eval
  simp only [two_smul]
  push_cast
  linear_combination -v (i,1)*((Z i j:ℂ)-(X i j:ℂ)-2*(Y i j:ℂ))*hw
end
end Friedland.Binary.Four
