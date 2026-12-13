import FitChart
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments MvPolynomial
open scoped BigOperators
noncomputable section
variable {B L I : Type} [Fintype B] [Fintype L] [Fintype I]
 [DecidableEq B] [DecidableEq L] [DecidableEq I]
abbrev FieldPoly (B L : Type) := MvPolynomial (Params B L) ℂ

def numerator (x : Nodes B L → ℂ) (lam : I → ℂ) :
    Matrix (Nodes B L) (B × I) (FieldPoly B L) :=
  (evalPoly x).adjugate * Matrix.of fun v t =>
    C ((x v-lam t.2)⁻¹) * evalPoly x v (highNode t.1 1)

omit [Fintype I] [DecidableEq I] in
theorem eval_num (x : Nodes B L → ℂ) (lam : I → ℂ)
    (α : Params B L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hv : V*(evalPoly x).map (eval α)=1) :
    (numerator x lam).map (eval α) =
      eval α (evalPoly x).det • (V*Wsample x lam ((evalPoly x).map (eval α))) := by
  let E := evalPoly x
  have hadj:E.adjugate.map (eval α)=eval α E.det • V := by
    have hEV:E.map (eval α)*V=1 := mul_eq_one_comm.mp hv
    have hm := (eval α).map_adjugate E
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm]
    have hd : eval α E.det=(E.map (eval α)).det := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hd]
    calc
      _ = (E.map (eval α)).adjugate*(E.map (eval α)*V) := by rw [hEV,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  unfold numerator
  rw [Matrix.map_mul,hadj,Matrix.smul_mul]
  congr 2
  ext i j
  simp [Wsample,Matrix.map_apply]

omit [Fintype I] [DecidableEq I] in
theorem read_low (a : Params B L → ℂ) (F : Reader B L)
    (W : Matrix (Nodes B L) I ℂ) (l : L) (i : I) :
    ((insertLow.transpose.map (eval a))*F*W) l i=(F*W) (lowRow l) i := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single (lowRow (B:=B) l)]
  · simp [insertLow]
  · intro o _ h
    simp [insertLow,h]
  · simp

set_option maxHeartbeats 1900000 in
theorem transfer
    (x : Nodes B L → ℂ) (lam : I → ℂ) (M : Matrix L (B × I) ℂ)
    (α : Params B L → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hv : V*(evalPoly x).map (eval α)=1)
    (H : Matrix (B × I) (Nodes B L) ℂ) (hc : KernelColumns H)
    (hp : H*(V*Wsample x lam ((evalPoly x).map (eval α)))=1)
    (F : Reader B L) (hf : Fixed F)
    (hm : ∀ t i,(F*(V*Wsample x lam ((evalPoly x).map (eval α)))) (lowRow t) i=M t i)
    (hr : (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=2*Fintype.card (Out B L)) :
    ∃ Q : FieldPoly B L, Q≠0 ∧ ∀ a,eval a Q≠0 →
      ∃ U : Matrix (Nodes B L) (Nodes B L) ℂ, ∃ S : Reader B L,
        U*(evalPoly x).map (eval a)=1 ∧ Fixed S ∧
        (FiniteDeformation.stack (S*U) (S*U*diagonal x)).rank=2*Fintype.card (Out B L) ∧
        ∀ t i,(S*(U*Wsample x lam ((evalPoly x).map (eval a)))) (lowRow t) i=M t i := by
  classical
  let E := evalPoly x
  let W := numerator x lam
  let J : Matrix (Out B L) L (FieldPoly B L) := insertLow
  let T := J.transpose
  let H' : Matrix (B × I) (Nodes B L) (FieldPoly B L) := H.map C
  let S' : Matrix (Out B L) (Nodes B L) (FieldPoly B L) := F.map C
  let M' : Matrix L (B × I) (FieldPoly B L) := M.map C
  have hH : H'.map (eval α)=H := by ext; simp [H']
  have hS : S'.map (eval α)=F := by ext; simp [S']
  have hM (a : Params B L → ℂ) : M'.map (eval a)=M := by ext; simp [M']
  have hd : eval α E.det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hv
  have hk : eval α (H'*W).det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hH,
      eval_num x lam α V hv,Matrix.mul_smul,hp,Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ hd
  have he : (T*S'*W).map (eval α)=eval α E.det • M'.map (eval α) := by
    rw [Matrix.map_mul,Matrix.map_mul,hS,eval_num x lam α V hv,Matrix.mul_smul,hM]
    have e : T.map (eval α)*F*(V*Wsample x lam (E.map (eval α)))=M := by
      ext l i
      exact (read_low _ _ _ l i).trans (hm l i)
    rw [e]
  obtain ⟨Q,hQ,hopen⟩ := LeftRankOpen.fitted_open E S' J T H' W M' low_insert_inverse
    x α V hv hk he (by rw [hS];exact hr)
  refine ⟨Q,hQ,?_⟩
  intro a ha
  obtain ⟨U,S,hU,hfit,heq,hrank⟩ := hopen a ha
  have fix (o n) (hz : ∀ j,H j n=0) : S o n=F o n := by
    have hh := heq o n (.inr (fun j => by simp [H',hz]))
    simpa [S'] using hh
  refine ⟨U,S,hU,⟨?_,?_,?_,?_⟩,hrank,?_⟩
  · exact fun o i => (fix o _ (fun j => hc.1 j i)).trans (hf.1 o i)
  · exact fun o i => (fix o _ (fun j => hc.2.1 j i)).trans (hf.2.1 o i)
  · exact fun o i => (fix o _ (fun j => hc.2.2.1 j i)).trans (hf.2.2.1 o i)
  · exact fun o i => (fix o _ (fun j => hc.2.2.2 j i)).trans (hf.2.2.2 o i)
  intro l i
  have hu : eval a E.det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hU
  rw [eval_num x lam a U hU,Matrix.mul_smul,hM] at hfit
  have hh := congrArg (fun Y : Matrix L (B × I) ℂ => Y l i) hfit
  simp only [Matrix.smul_apply,smul_eq_mul] at hh
  exact (read_low a S _ l i).symm.trans (mul_left_cancel₀ hu hh)
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
