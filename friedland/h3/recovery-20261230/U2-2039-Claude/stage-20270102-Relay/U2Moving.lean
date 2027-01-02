import U2Raw
namespace RectangularH3.U2Jan.Interpolate
open Finset Module Submodule RectangularH3.DuetU2 MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {I K σ : Type} [Fintype I] [DecidableEq I] {a b c : ℕ}
    {blk : I → Fin a} {A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a} {u v : I → ℂ} {g : Fin a}

theorem moving_open (M : Matrix I I (MvPolynomial σ ℂ)) (D : Matrix I (Fin b) (MvPolynomial σ ℂ))
    (Z : I → Fin c → ℂ) (x : σ → ℂ)
    (ok : short191 blk tag A B u v pt p q toG g
      (move183 (change186 blk tag x M) (val x D)) Z (change186 blk tag x M)=⊤) :
    Holds177 (fun z => short191 blk tag A B u v pt p q toG g
      (move183 (change186 blk tag z M) (val z D)) Z (change186 blk tag z M)=⊤) := by
  let P := poly186 blk tag M D
  let W := fun k => pair184 blk tag (keep186 blk tag M) (p k) (q k)
  let N := fun z => change186 blk tag z M
  have lin (z : σ → ℂ) : (fun j => evV z (P j)) = move183 (N z) (val z D) := by
    exact mv186 blk tag M D z
  have vec (R : Fin b → MvPolynomial σ ℂ) (Q : Fin c → ℂ) (z : σ → ℂ) :
      V177 (curryE b c) z (tensP R (fun i => C (Q i)))=tens (evV z R) Q := by
    have e : evV z (fun i => C (Q i))=Q := by funext i;simp [evV]
    funext i j
    have m := eval_tensP z R (fun i => C (Q i)) (i,j)
    rw [e] at m
    exact m
  have single (t : I) (z : σ → ℂ) :
      V177 (curryE b c) z (tensP (P t) (fun i => C (Z t i)))=tens (move183 (N z) (val z D) t) (Z t) := by
    rw [vec _ (Z t),congrFun (lin z) t]
  have extra (k : K) (z : σ → ℂ) :
      V177 (curryE b c) z (tensP (RV179 (level181 ∘ tag) u v (out181 tag blk A B)
        (mark181 tag blk A B) P (pt k) (W k) g) (fun i => C (Z (pt k) i))) =
        tens (route174 (level181 ∘ tag) u v (out181 tag blk A B) (mark181 tag blk A B)
          (move183 (N z) (val z D)) (pt k) (pair184 blk tag (N z) (p k) (q k)) g) (Z (pt k)) := by
    have e : (fun j => eval z (W k j))=pair184 blk tag (N z) (p k) (q k) :=
      congrFun (pair186 blk tag M z p q) k
    rw [vec _ (Z (pt k)),rv179,lin,e]
  unfold short191 at ok ⊢
  refine top178 (curryE b c) _ x ok ?_
  rintro _ (⟨t,rfl⟩|⟨k,hk,rfl⟩)
  · exact ⟨_,single t x,fun z => subset_span (.inl ⟨t,single t z⟩)⟩
  exact ⟨_,extra k x,fun z => subset_span (.inr ⟨k,hk,extra k z⟩)⟩

#print axioms moving_open
end
end RectangularH3.U2Jan.Interpolate
