import FourPairedDiag1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Actual paired §6.20 polynomial image. Repeated roots are confined to
one diagonal factor and allowed across coordinates. Only the central
degree-one cyclic factor B is treated by the existing simple-root
theorem. The two diagonal factors are divided coordinatewise, then
each other factor's genuine nonzero evaluation is cancelled at its
own original roots. -/
theorem paired_product_image1550 {l n:ℕ} {dL dR:Fin l→ℕ}
    (tL:∀j,Fin (dL j)→ℂ) (tR:∀j,Fin (dR j)→ℂ)
    (αL αR:Fin l→ℂ)
    (hL:∀j,Function.Injective (tL j)) (hR:∀j,Function.Injective (tR j))
    (hαL:∀j,αL j≠0) (hαR:∀j,αR j≠0)
    (B:Matrix (Fin l) (Fin l) ℂ[X])
    (t:Fin n→ℂ) (ht:Function.Injective t)
    (β:ℂ) (hβ:β≠0) (hdet:B.det=C β*(∏ i : Fin n, (X-C (t i))))
    (hLB:∀j i s,t s≠tL j i)
    (hLR:∀j i k u,tR k u≠tL j i)
    (hBR:∀j i s,tR j i≠t s)
    (f:Fin l→ℂ[X])
    (hEvalL:∀j i,∃u:Fin l→ℂ,
      ((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom (tL j i))).mulVec u=
        fun x=>(f x).eval (tL j i))
    (hEvalB:∀i,∃u:Fin l→ℂ,
      ((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom (t i))).mulVec u=
        fun x=>(f x).eval (t i))
    (hEvalR:∀j i,∃u:Fin l→ℂ,
      ((pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).map (evalRingHom (tR j i))).mulVec u=
        fun x=>(f x).eval (tR j i)) :
    ∃g:Fin l→ℂ[X],(pairedDiag1550 tL αL*B*pairedDiag1550 tR αR).mulVec g=f := by
  classical
  let L:=pairedDiag1550 tL αL
  let R:=pairedDiag1550 tR αR
  have hsplit (s:ℂ) (u:Fin l→ℂ):((L*B*R).map (evalRingHom s)).mulVec u=
      (L.map (evalRingHom s)).mulVec ((B.map (evalRingHom s)).mulVec ((R.map (evalRingHom s)).mulVec u)) := by
    rw [Matrix.map_mul,Matrix.map_mul]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hLf (j:Fin l) (i:Fin (dL j)): (f j).eval (tL j i)=0 := by
    obtain ⟨u,hu⟩:=hEvalL j i
    change ((L*B*R).map (evalRingHom (tL j i))).mulVec u = _ at hu
    rw [hsplit] at hu
    have hh:=congrFun hu j
    change ((pairedDiag1550 tL αL).map (evalRingHom (tL j i))).mulVec _ j = _ at hh
    rw [paired_diag_eval_action1550] at hh
    have hz : (∏ a:Fin (dL j), (tL j i-tL j a))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz,mul_zero,zero_mul] at hh
    exact hh.symm
  obtain ⟨g0,hg0⟩:=paired_diag_image1550 tL αL hL hαL f hLf
  have hLread (s:ℂ) : (L.map (evalRingHom s)).mulVec (fun j=>(g0 j).eval s)=fun j=>(f j).eval s := by
    funext j
    exact (RingHom.map_mulVec (evalRingHom s) L g0 j).symm.trans
      (congrArg (fun g:Fin l→ℂ[X]=>(g j).eval s) hg0)
  have hCancelL (s:ℂ) (u:Fin l→ℂ) (hn:∀j i,s≠tL j i)
      (hu:((L*B*R).map (evalRingHom s)).mulVec u=fun j=>(f j).eval s) :
      (B.map (evalRingHom s)).mulVec ((R.map (evalRingHom s)).mulVec u)=fun j=>(g0 j).eval s := by
    rw [hsplit] at hu
    exact (paired_diag_eval_injective1550 tL αL hαL s hn) (hu.trans (hLread s).symm)
  have hBg (i:Fin n):∃u:Fin l→ℂ,(B.map (evalRingHom (t i))).mulVec u=fun j=>(g0 j).eval (t i) := by
    obtain ⟨u,hu⟩:=hEvalB i
    exact ⟨(R.map (evalRingHom (t i))).mulVec u,hCancelL (t i) u (fun j h=>hLB j h i) hu⟩
  obtain ⟨g1,hg1⟩:=poly_matrix_image_of_simple_root_checks1338 B g0 t ht β hβ hdet hBg
  have hBRead (s:ℂ):(B.map (evalRingHom s)).mulVec (fun j=>(g1 j).eval s)=fun j=>(g0 j).eval s := by
    funext j
    exact (RingHom.map_mulVec (evalRingHom s) B g1 j).symm.trans
      (congrArg (fun g:Fin l→ℂ[X]=>(g j).eval s) hg1)
  have hRg (j:Fin l) (i:Fin (dR j)):(g1 j).eval (tR j i)=0 := by
    let s:=tR j i
    obtain ⟨u,hu⟩:=hEvalR j i
    have hB:=hCancelL s u (fun k a=>hLR k a j i) hu
    have hBdet:(B.map (evalRingHom s)).det≠0 := by
      have he : (B.map (evalRingHom s)).det = (evalRingHom s) B.det := (RingHom.map_det (evalRingHom s) B).symm
      rw [he,hdet,map_mul,map_prod]
      simpa using mul_ne_zero hβ (Finset.prod_ne_zero_iff.mpr fun a _=>sub_ne_zero.mpr (hBR j i a))
    have hBi:Function.Injective (B.map (evalRingHom s)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hBdet))
    have heq:=congrFun (hBi (hB.trans (hBRead s).symm)) j
    change ((pairedDiag1550 tR αR).map (evalRingHom s)).mulVec u j= _ at heq
    rw [paired_diag_eval_action1550] at heq
    have hz : (∏ a:Fin (dR j), (s-tR j a))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz,mul_zero,zero_mul] at heq
    exact heq.symm
  obtain ⟨g,hg⟩:=paired_diag_image1550 tR αR hR hαR g1 hRg
  refine ⟨g,?_⟩
  change (L*B*R).mulVec g=f
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hg,hg1,hg0]

#print axioms paired_product_image1550
end
end RectangularH3.Four.V24
