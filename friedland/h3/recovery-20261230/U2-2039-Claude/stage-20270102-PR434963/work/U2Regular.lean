import U2Concrete
namespace RectangularH3.U2Jan.Interpolate
open Finset Module Submodule RectangularH3.DuetU2 MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {I K σ : Type} [Fintype I] [DecidableEq I] {a b c : ℕ}
    {blk : I → Fin a} {A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a} {u v : I → ℂ} {g : Fin a}

theorem local_open (M : Matrix I I (MvPolynomial σ ℂ)) (Y : I → Fin b → ℂ)
    (Z : I → Fin c → ℂ) (x : σ → ℂ)
    (ok : short191 blk tag A B u v pt p q toG g
      (move183 (change186 blk tag x M) Y) Z (change186 blk tag x M)=⊤) :
    Holds177 (fun z => short191 blk tag A B u v pt p q toG g
      (move183 (change186 blk tag z M) Y) Z (change186 blk tag z M)=⊤) := by
  let D := fun t j => (C (Y t j) : MvPolynomial σ ℂ)
  let P := poly186 blk tag M D
  let W := fun k => pair184 blk tag (keep186 blk tag M) (p k) (q k)
  let N := fun z => change186 blk tag z M
  have lin (z : σ → ℂ) : (fun j => evV z (P j)) = move183 (N z) Y := by
    unfold P
    rw [mv186]
    have eq : (fun j => evV z (D j))=Y := by funext i j;simp [D,evV]
    rw [eq]
  have vec (R : Fin b → MvPolynomial σ ℂ) (Q : Fin c → ℂ) (z : σ → ℂ) :
      V177 (curryE b c) z (tensP R (fun i => C (Q i)))=tens (evV z R) Q := by
    have e : evV z (fun i => C (Q i))=Q := by funext i;simp [evV]
    funext i j
    have m := eval_tensP z R (fun i => C (Q i)) (i,j)
    rw [e] at m
    exact m
  have single (t : I) (z : σ → ℂ) :
      V177 (curryE b c) z (tensP (P t) (fun i => C (Z t i)))=tens (move183 (N z) Y t) (Z t) := by
    rw [vec _ (Z t),congrFun (lin z) t]
  have extra (k : K) (z : σ → ℂ) :
      V177 (curryE b c) z (tensP (RV179 (level181 ∘ tag) u v (out181 tag blk A B)
        (mark181 tag blk A B) P (pt k) (W k) g) (fun i => C (Z (pt k) i))) =
        tens (route174 (level181 ∘ tag) u v (out181 tag blk A B) (mark181 tag blk A B)
          (move183 (N z) Y) (pt k) (pair184 blk tag (N z) (p k) (q k)) g) (Z (pt k)) := by
    have e : (fun j => eval z (W k j))=pair184 blk tag (N z) (p k) (q k) :=
      congrFun (pair186 blk tag M z p q) k
    rw [vec _ (Z (pt k)),rv179,lin,e]
  unfold short191 at ok ⊢
  refine top178 (curryE b c) _ x ok ?_
  rintro _ (⟨t,rfl⟩|⟨k,hk,rfl⟩)
  · exact ⟨_,single t x,fun z => subset_span (.inl ⟨t,single t z⟩)⟩
  exact ⟨_,extra k x,fun z => subset_span (.inr ⟨k,hk,extra k z⟩)⟩

theorem regularize (Y : I → Fin b → ℂ) (Z : I → Fin c → ℂ) (T : Matrix I I ℂ)
    (sp : Sparse183 blk tag T)
    (ok : short191 blk tag A B u v pt p q toG g (move183 T Y) Z T=⊤) :
    ∃ N : Matrix I I ℂ, Sparse183 blk tag N ∧ N.det ≠ 0 ∧
      short191 blk tag A B u v pt p q toG g (move183 N Y) Z N=⊤ := by
  let R : Bool → Matrix I I ℂ := fun j => if j then T else 1
  let M := matrix188 R
  let N := fun z => change186 blk tag z M
  have h1 : N (Pi.single true 1)=T :=
    sparse188 blk tag R true (show Sparse183 blk tag T from sp)
  have h0 : N (Pi.single false 1)=1 := sparse188 blk tag R false (sparseId188 blk tag)
  have f : Holds177 (fun z => (N z).det≠0) := by
    have eq (z : Bool → ℂ) : (N z).det = eval z (keep186 blk tag M).det := by
      have e : (keep186 blk tag M).map (eval z)=N z := by
        ext i j
        simp [keep186,N,change186,apply_ite (eval z)]
      rw [←e,det_map_eval]
    refine ⟨(keep186 blk tag M).det,fun h => ?_,fun z h => by change (N z).det≠0;rw [eq];exact h⟩
    have e := eq (Pi.single false 1)
    rw [h0,Matrix.det_one,h,map_zero] at e
    exact one_ne_zero e
  have l := local_open (blk:=blk) (tag:=tag) (A:=A) (B:=B) (u:=u) (v:=v)
    (pt:=pt) (p:=p) (q:=q) (toG:=toG) (g:=g) M Y Z (Pi.single true 1)
    (by change short191 _ _ _ _ _ _ _ _ _ _ _ (move183 (N _) _) _ (N _)=⊤;rw [h1];exact ok)
  obtain ⟨z,nz,full⟩ := (f.and l).get
  exact ⟨N z,sparse186 _ _ _ _,nz,full⟩

#print axioms regularize
end
end RectangularH3.U2Jan.Interpolate
