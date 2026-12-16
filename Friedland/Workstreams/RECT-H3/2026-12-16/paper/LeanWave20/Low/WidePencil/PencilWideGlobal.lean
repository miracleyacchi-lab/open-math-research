import PencilWideRank
import PacketTarget

namespace RectangularH3.ShortPencil.Wide
open MvPolynomial RectangularH3.Packet
noncomputable section
open scoped BigOperators

def subsetOwner {n s r : ℕ} (q : (Fin n × Head s) ↪ Fin r) (g : Fin n) : Head s ↪ Fin r :=
  ⟨fun j => q (g,j),fun _ _ h => (Prod.mk.inj (q.injective h)).2⟩

theorem grid {s d m k n r : ℕ} (hs : 0<s) (hmark : n*(2*s+1)≤r)
    (hext : need s d m k≤r-(2*s+1)) :
    GridSpan (2*s+1+d) (2*s+1+d+(2*m+k)) (2*n) r := by
  classical
  let a := 2*s+1+d
  let b := a+(2*m+k)
  obtain ⟨q⟩ : Nonempty ((Fin n × Head s) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Head] using hmark)
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective
    (I := fun _ : Fin n => Row s d m k) (J := fun _ => Col s d m k r)
    (fun g => localMatrix (subsetOwner q g)) (fun g => slice hs (subsetOwner q g) hext)
  let A : Axis s d ≃ Fin a := Fintype.equivFinOfCardEq (by simp [Axis,Head,a])
  let B : ColAxis s d m k ≃ Fin b := Fintype.equivFinOfCardEq
    (by simp [ColAxis,Axis,Head,Extra,b,a,Nat.mul_comm])
  let C : (Fin n × Bool) ≃ Fin (2*n) :=
    Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  let x : ListOf r a := fun t i => p (t,.inl (A.symm i))
  let y : ListOf r b := fun t j => p (t,.inr (B.symm j))
  let zz (u : Fin n × Head s) (l : Fin (2*n)) :=
    if (C.symm l).1=u.1 then pencil u.2 (C.symm l).2 else 0
  let z : ListOf r (2*n) := Function.extend q zz (fun _ _ => 0)
  let S := tangentRows x y z
  let transfer (g : Fin n) (F : Row s d m k → ℂ) : Ambient a b (2*n) :=
    fun w => if (C.symm w.2.2).1=g then F (A.symm w.1,B.symm w.2.1,(C.symm w.2.2).2) else 0
  have own_z (g : Fin n) (j : Head s) : z (subsetOwner q g j)=zz (g,j) :=
    q.injective.extend_apply _ _ _
  have column_real (g : Fin n) (j : Col s d m k r) :
      transfer g (((localMatrix (subsetOwner q g)).map (eval p)).col j) ∈ S := by
    rcases j with (⟨k,i|j⟩|⟨t,l⟩)
    · convert first_mem x y z (subsetOwner q g k) (e (A i)) using 1
      funext ⟨i',j',l⟩
      simp only [transfer,Matrix.col_apply,Matrix.map_apply,localMatrix,apply_ite,map_zero,
        map_mul,eval_X,eval_C,y,box,e,own_z,zz]
      have h : A.symm i'=i ↔ i'=A i := A.symm_apply_eq
      by_cases ha : (C.symm l).1=g <;> by_cases hb : i'=A i <;> simp [h,ha,hb]
    · convert middle_mem x y z (subsetOwner q g k) (e (B j)) using 1
      funext ⟨i,j',l⟩
      simp only [transfer,Matrix.col_apply,Matrix.map_apply,localMatrix,apply_ite,map_zero,
        map_mul,eval_X,eval_C,x,box,e,own_z,zz]
      have h : B.symm j'=j ↔ j'=B j := B.symm_apply_eq
      by_cases ha : (C.symm l).1=g <;> by_cases hb : j'=B j <;> simp [h,ha,hb]
    · convert last_mem x y z t (e (C (g,l))) using 1
      funext ⟨i,j,t'⟩
      simp only [transfer,Matrix.col_apply,Matrix.map_apply,localMatrix,apply_ite,map_zero,
        map_mul,eval_X,x,y,box,e]
      have h : t'=C (g,l) ↔ C.symm t'=(g,l) := C.symm_apply_eq.symm
      by_cases ha : (C.symm t').1=g <;> by_cases hb : (C.symm t').2=l <;>
        simp [h,Prod.ext_iff,ha,hb]
  have transfer_mem (g : Fin n) (F : Row s d m k → ℂ) : transfer g F ∈ S := by
    let M := (localMatrix (d:=d) (subsetOwner q g)).map (eval p)
    obtain ⟨v,rfl⟩ := hp g F
    have h : transfer g (M.mulVec v) = ∑ j, v j • transfer g (M.col j) := by
      funext w
      simp only [transfer,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_apply,
        dotProduct,Matrix.col_apply]
      split
      · apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]; rfl
      · simp
    rw [h]
    exact S.sum_mem fun j _ => S.smul_mem _ (column_real g j)
  have H : S=⊤ := by
    apply top_unique
    intro T _
    have h : T = ∑ g : Fin n, transfer g (fun (i,j,l) => T (A i,B j,C (g,l))) := by
      funext ⟨i,j,l⟩
      simp [transfer,Finset.sum_apply]
    rw [h]
    exact S.sum_mem fun g _ => transfer_mem g (fun (i,j,l) => T (A i,B j,C (g,l)))
  exact grid_of_complex (complex_of_top _ _ _ H)

#print axioms grid
end
end RectangularH3.ShortPencil.Wide
