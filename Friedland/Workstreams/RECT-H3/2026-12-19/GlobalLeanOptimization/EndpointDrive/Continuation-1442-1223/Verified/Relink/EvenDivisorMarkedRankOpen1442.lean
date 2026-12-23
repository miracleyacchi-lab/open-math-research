import EvenDivisorPrefixRank1405
import ContactOpen
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

abbrev MarkRaw1442 (m l:ℕ):=Fin m⊕(Fin m×Fin l)
def markT1442 {m l:ℕ} (p:MarkRaw1442 m l→ℂ) (u:Fin m):ℂ:=p (.inl u)
def markZ1442 {m l:ℕ} (p:MarkRaw1442 m l→ℂ) (u:Fin m) (x:Fin l):ℂ:=p (.inr (u,x))

/-- Exact polynomial coefficient matrix of the already verified partial
receiver test. The finite coefficient basis here is the original
flat columns of all k*l entries. -/
def markPrefixPoly1442 (k l m J:ℕ) :
    Matrix (Fin J×Fin m) (Fin (k*l)) (MvPolynomial (MarkRaw1442 m l) ℂ) :=
  fun iu v=>∑ x:Fin l, X (.inr (iu.2,x)) *
    ∑ j:Fin (intervalWidth1338 l (iu.1.val*m) ((iu.1.val+1)*m)),
      C (flatColumns1405 k l (Pi.single v 1) ((iu.1.val*m)/l+j.val) x)*X (.inl iu.2)^j.val

theorem markPrefixPoly_read1442 {k l m J:ℕ} (p:MarkRaw1442 m l→ℂ)
    (iu:Fin J×Fin m) (v:Fin (k*l)) :
    (markPrefixPoly1442 k l m J).map (eval p) iu v=
      prefixTest1405 k l m J (markT1442 p) (markZ1442 p) (Pi.single v 1) iu := by
  change eval p (markPrefixPoly1442 k l m J iu v)=_
  simp only [markPrefixPoly1442,map_sum,map_mul,eval_X,map_pow,eval_C,
    prefixTest1405,LinearMap.coe_mk,AddHom.coe_mk,markT1442,markZ1442]

theorem markPrefixPoly_action1442 {k l m J:ℕ} (p:MarkRaw1442 m l→ℂ) :
    (markPrefixPoly1442 k l m J).map (eval p) =
      (prefixTest1405 k l m J (markT1442 p) (markZ1442 p)).toMatrix' := by
  ext i j
  rw [markPrefixPoly_read1442]
  rfl

/-- Original partial receiver interpolation is generically full row
rank on its actual marked variables. This condition may be intersected
with the ordinary-row guards only via a shared variable pullback. -/
theorem generic_mark_prefix_rank1442 {l q v k J:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hLen:J*(q*l+v)≤k*l) :
    Generic (fun p:MarkRaw1442 (q*l+v) l→ℂ=>
      Function.Surjective (prefixTest1405 k l (q*l+v) J (markT1442 p) (markZ1442 p))) := by
  obtain ⟨t,ζ,_,_,_,hS⟩:=partial_receiver_surj1405 hl hq hv hvl hJ hLen
  let p0:MarkRaw1442 (q*l+v) l→ℂ:=Sum.elim t (fun ix=>ζ ix.1 ix.2)
  have h0 : Function.Surjective ((markPrefixPoly1442 k l (q*l+v) J).map (eval p0)).mulVec := by
    intro y
    obtain ⟨x,hx⟩:=hS y
    refine ⟨x,?_⟩
    rw [markPrefixPoly_action1442,LinearMap.toMatrix'_mulVec]
    exact hx
  apply (Contact.generic_surjective (markPrefixPoly1442 k l (q*l+v) J) ⟨p0,h0⟩).mono
  intro p hp y
  obtain ⟨x,hx⟩:=hp y
  rw [markPrefixPoly_action1442,LinearMap.toMatrix'_mulVec] at hx
  exact ⟨x,hx⟩

theorem mark_prefix_dim_budget1442 {k l m J N:ℕ} (p:MarkRaw1442 m l→ℂ)
    (hS:Function.Surjective (prefixTest1405 k l m J (markT1442 p) (markZ1442 p)))
    (hBudget:k*l≤J*m+2*N) :
    Module.finrank ℂ (LinearMap.ker (prefixTest1405 k l m J (markT1442 p) (markZ1442 p)))≤2*N := by
  have hr := (prefixTest1405 k l m J (markT1442 p) (markZ1442 p)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hS,finrank_top] at hr
  simp [Fintype.card_prod] at hr
  omega

#print axioms generic_mark_prefix_rank1442
#print axioms mark_prefix_dim_budget1442
end
end RectangularH3.EvenDivisor
