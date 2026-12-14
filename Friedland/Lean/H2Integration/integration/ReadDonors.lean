import DonorSample

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments AlignedSingleProduct PoleRepairLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
variable {J : B → Type}

theorem prescribed_read (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hx : Function.Injective (nodes x z))
    (hu : ∀ b j,x b (idx b j)=u (.inr ⟨b,j⟩))
    [DecidablePred (donorAt (L:=L) idx)]
    (a : Params B L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hfit : ∀ M : Matrix (Out B L) (Slot J) ℂ, ∃ F : Reader B L, Fixed F ∧
      F*(V*sample (Sigma.fst : Slot J → B) (directions idx x z u ∘ key)
        (evaluation lengths 1 (nodes x z) (pin (donorAt idx) a)))=M)
    (p : L → ∀ b,Fin 2 ⊕ J b → ℂ) :
    ∃ F : Reader B L, Fixed F ∧
      readMix (nodes x z) (directions idx x z u) (pin (donorAt idx) a) V F=prescribed p := by
  classical
  let α := pin (donorAt idx) a
  let r := nodes x z
  let k := directions idx x z u
  let M : Matrix (Out B L) (Slot J) ℂ :=
    fun o t => Sum.elim (fun _ => 0) (fun l => p l t.1 t.2) o.1
  obtain ⟨F,hF,hm⟩ := hfit M
  have hit (b : B) (i : Fin 2 ⊕ J b) (l : L) :
      readMix r k α V F (key ⟨b,i⟩) l (highInput b)=p l b i := by
    have ee : (F*(V*sample (Sigma.fst : Slot J → B) (k ∘ key)
        (evaluation lengths 1 r α))) (lowRow l) ⟨b,i⟩ = M (lowRow l) ⟨b,i⟩ := by rw [hm]
    rw [← Matrix.mul_assoc,Matrix.mul_apply] at ee
    unfold readMix
    rw [Matrix.submatrix_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,mul_assoc]
    exact ee
  refine ⟨F,hF,?_⟩
  funext i
  ext l t
  rcases t with ⟨b|v,j⟩
  · have hj : j=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    rcases i with i|⟨c,j⟩
    · exact hit b (.inl i) l
    · by_cases e : c=b
      · subst c
        change readMix r k α V F (.inr ⟨b,j⟩) l (highInput b) = (if b=b then p l b (.inr j) else 0)
        rw [if_pos rfl]
        exact hit b (.inr j) l
      · change readMix r k α V F (.inr ⟨c,j⟩) l (highInput b) =
          (if c=b then p l c (.inr j) else 0)
        rw [if_neg e,readMix,Matrix.submatrix_apply,Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro n _
        rw [Matrix.mul_diagonal]
        by_cases en : n=highNode c (idx c j)
        · subst n
          have hpin : donorAt (L:=L) idx (highNode c (idx c j)) := ⟨c,j,rfl⟩
          have hz : α (highNode c (idx c j)) (.inl b)=0 := by
            rw [show α = pin (donorAt idx) a from rfl,pin,if_pos hpin]
            simp [highNode,e]
          change _ * (α (highNode c (idx c j)) (.inl b) * _ * _) = 0
          rw [hz,zero_mul,zero_mul,mul_zero]
        · rw [show k (.inr ⟨c,j⟩) n=0 by rw [show k = directions idx x z u from rfl,
                delta idx x z u hx hu,if_neg en],mul_zero,zero_mul]
  · exact Fin.elim0 j
#print axioms prescribed_read
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
