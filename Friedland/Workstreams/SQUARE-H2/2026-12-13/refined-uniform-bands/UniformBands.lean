import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact rational inequalities for thirteen unbounded bands.
These inequalities do not themselves assert geometric rank.
The fixed allocation and its connection to the retained pair/head
gates are described in PROOF.md. Staged source candidate. -/
namespace ResearchVerification.Friedland.SquareH2.RefinedUniformBands

def QuadOK (A q l z : ℚ) : Prop :=
  0 ≤ q ∧ 0 ≤ 2*q*A+l ∧ 0 ≤ q*A^2+l*A+z

instance (A q l z : ℚ) : Decidable (QuadOK A q l z) := by
  unfold QuadOK
  infer_instance

theorem quad_nonneg (A q l z a : ℚ) (h : QuadOK A q l z)
    (ha : A ≤ a) : 0 ≤ q*a^2+l*a+z := by
  obtain ⟨hq,hl,hz⟩ := h
  have h1 := mul_nonneg hq (sq_nonneg (a-A))
  have h2 := mul_nonneg hl (sub_nonneg.mpr ha)
  calc
    0 ≤ q*(a-A)^2+(2*q*A+l)*(a-A)+(q*A^2+l*A+z) :=
      add_nonneg (add_nonneg h1 h2) hz
    _ = _ := by ring

def AffineOK (A c lam mu nu xi z : ℚ) : Prop :=
  0 ≤ lam ∧ 0 ≤ lam*A+mu ∧ QuadOK A (lam*c+nu) (mu*c+xi) z

instance (A c lam mu nu xi z : ℚ) :
    Decidable (AffineOK A c lam mu nu xi z) := by
  unfold AffineOK
  infer_instance

theorem affine_nonneg (A c lam mu nu xi z a m : ℚ)
    (h : AffineOK A c lam mu nu xi z)
    (ha : A ≤ a) (hm : c*a ≤ m) :
    0 ≤ (lam*a+mu)*m+nu*a^2+xi*a+z := by
  obtain ⟨hl,hA,hq⟩ := h
  have hcoef : 0 ≤ lam*a+mu := by
    have hp := mul_nonneg hl (sub_nonneg.mpr ha)
    nlinarith only [hp,hA]
  have hp := mul_nonneg hcoef (sub_nonneg.mpr hm)
  have hq' := quad_nonneg A (lam*c+nu) (mu*c+xi) z a hq ha
  nlinarith only [hp,hq']

structure Band where
  A : ℚ
  c : ℚ
  alpha : ℚ
  beta : ℚ
  eta : ℚ
  G : ℚ
  b : ℚ
  C : ℚ
  H : ℚ
  J : ℚ

def Band.Valid (w : Band) : Prop :=
  0 ≤ w.c ∧ 0 ≤ w.alpha ∧ 1 ≤ w.G ∧ 1 ≤ w.H ∧
  0 ≤ 2*w.alpha-w.b ∧
  0 ≤ (2*w.alpha-w.b)*w.c*w.A-1-w.C ∧
  w.H+2*w.G-1 ≤ 2*w.alpha*w.c*w.A-1 ∧
  w.H/2-1 ≤ w.alpha*(w.A-2)-3 ∧
  w.J+3 ≤ w.c*w.A ∧
  AffineOK w.A w.c w.alpha (-(w.b+1)) (-w.beta^2)
    (2*w.alpha^2-2*w.beta*w.eta-(2*w.G-1)*w.beta)
    (-w.C-w.eta^2-(2*w.G-1)*w.eta-w.G^2+w.G) ∧
  AffineOK w.A w.c w.alpha (-(w.b+w.H+1)) 0
    (2*w.alpha^2-(w.H-1)*w.beta)
    (-w.C-(w.H-1)*w.eta+3*w.H^2/4) ∧
  AffineOK w.A w.c (3*w.alpha) (-(3*w.b+3+2*w.J+2)) 0
    (6*w.alpha^2) (w.J^2+2*w.J+2-3*w.C) ∧
  AffineOK w.A w.c w.alpha (-(w.b+4)) 0 (2*w.alpha^2) (4-w.C)

instance (w : Band) : Decidable w.Valid := by
  unfold Band.Valid
  infer_instance

/-- Every rational estimate is uniform in a and m.
The lower bound for u is strict; integer rounding is done
in the actual allocation, not in this rational lemma. -/
theorem gate_bounds (w : Band) (hw : w.Valid)
    (a m r k u B : ℚ)
    (ha : w.A ≤ a) (hm : w.c*a ≤ m)
    (hr : w.alpha*a*m+2*w.alpha^2*a ≤ r)
    (hk : 2*w.alpha*m-1 < k)
    (hu : w.alpha*(a-2)-3 < u)
    (hu0 : 0 ≤ u) (hub : u ≤ w.beta*a+w.eta)
    (hB : B ≤ w.b*m+w.C) (hku : k+u=m) :
    B ≤ k ∧ w.H+2*w.G-1 ≤ k ∧ w.H/2-1 < u ∧ w.J+3 ≤ m ∧
    (u+w.G)^2-w.G ≤ r-B-k ∧
    w.H*(m+u)-3*w.H^2/4 ≤ r-B-k ∧
    4*m-4 ≤ r-B ∧
    (2*w.J+2)*m-w.J^2-2*w.J-2 ≤ 3*(r-B-m) := by
  obtain ⟨hc,halpha,hG,hH,hfitcoef,hfit,hkmin,humin,hmmin,hs,hp,ht,h0⟩ := hw
  have hm0 : w.c*w.A ≤ m := (mul_le_mul_of_nonneg_left ha hc).trans hm
  have hfitprod := mul_nonneg hfitcoef (sub_nonneg.mpr hm0)
  have hkprod := mul_nonneg (show 0 ≤ 2*w.alpha by linarith only [halpha])
    (sub_nonneg.mpr hm0)
  have huprod := mul_nonneg halpha (sub_nonneg.mpr ha)
  have hs' := affine_nonneg _ _ _ _ _ _ _ a m hs ha hm
  have hp' := affine_nonneg _ _ _ _ _ _ _ a m hp ha hm
  have ht' := affine_nonneg _ _ _ _ _ _ _ a m ht ha hm
  have h0' := affine_nonneg _ _ _ _ _ _ _ a m h0 ha hm
  have hsq := mul_nonneg (sub_nonneg.mpr hub)
    (show 0 ≤ w.beta*a+w.eta+u+2*w.G-1 by linarith only [hub,hu0,hG])
  have hlin := mul_nonneg (sub_nonneg.mpr hub)
    (show 0 ≤ w.H-1 by linarith only [hH])
  refine ⟨?_,?_,?_,hmmin.trans hm0,?_,?_,?_,?_⟩
  · nlinarith only [hfitprod,hfit,hk,hB]
  · nlinarith only [hkprod,hkmin,hk]
  · nlinarith only [huprod,humin,hu]
  · nlinarith only [hs',hsq,hr,hB,hku]
  · nlinarith only [hp',hlin,hr,hB,hku]
  · nlinarith only [h0',hr,hB]
  · nlinarith only [ht',hr,hB]

def band0 : Band := ⟨23,17/10,17/44,2/5,1,4,2/3,3,6,8⟩
theorem valid0 : band0.Valid := by decide +kernel

def band1 : Band := ⟨29,13/10,13/36,17/44,1,5,1/2,4,8,10⟩
theorem valid1 : band1.Valid := by decide +kernel

def band2 : Band := ⟨19,27/10,27/64,1/2,0,4,2/3,3,6,8⟩
theorem valid2 : band2.Valid := by decide +kernel

def band3 : Band := ⟨21,7/4,7/18,2/5,1,4,2/3,3,6,8⟩
theorem valid3 : band3.Valid := by decide +kernel

def band4 : Band := ⟨17,11/2,11/24,1/2,0,4,2/3,3,6,8⟩
theorem valid4 : band4.Valid := by decide +kernel

def band5 : Band := ⟨30,23/20,23/66,13/36,1,5,1/2,4,8,10⟩
theorem valid5 : band5.Valid := by decide +kernel

def band6 : Band := ⟨28,7/5,7/19,17/44,1,5,1/2,4,8,10⟩
theorem valid6 : band6.Valid := by decide +kernel

def band7 : Band := ⟨27,31/20,31/82,17/44,1,5,1/2,4,8,10⟩
theorem valid7 : band7.Valid := by decide +kernel

def band8 : Band := ⟨20,11/5,11/27,1/2,0,4,2/3,3,6,8⟩
theorem valid8 : band8.Valid := by decide +kernel

def band9 : Band := ⟨18,71/20,71/162,1/2,0,4,2/3,3,6,8⟩
theorem valid9 : band9.Valid := by decide +kernel

def band10 : Band := ⟨31,21/20,21/62,23/66,1,5,1/2,4,8,10⟩
theorem valid10 : band10.Valid := by decide +kernel

def band11 : Band := ⟨25,33/20,33/86,17/44,1,4,2/3,3,6,8⟩
theorem valid11 : band11.Valid := by decide +kernel

def band12 : Band := ⟨29,5/4,5/14,13/36,1,5,1/2,4,8,10⟩
theorem valid12 : band12.Valid := by decide +kernel

#print axioms gate_bounds
#print axioms valid0
#print axioms valid1
#print axioms valid2
#print axioms valid3
#print axioms valid4
#print axioms valid5
#print axioms valid6
#print axioms valid7
#print axioms valid8
#print axioms valid9
#print axioms valid10
#print axioms valid11
#print axioms valid12
end ResearchVerification.Friedland.SquareH2.RefinedUniformBands
