import ShearPooledLocal34
import ShearCompletePrice33
import ShearSharp34

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
open MvPolynomial

theorem local_data {a b r q : ℕ} (ha : a<q) (hb : q≤b) (hm : 2*q≤3*a)
    (hs : 4≤2*a-q) (hcost : 3*(a*b)≤3*r+q*L a b) : TripleData a b r q := by
  let s := 2*a-q
  let d := q-a
  have hq : q=s+2*d := by unfold s d;omega
  have hA : a=s+d := by unfold s d;omega
  refine ⟨Owner s d,inferInstance,dir,?_,?_⟩
  · rw [card_owner,←hq]
  exact pooled_local (s:=s) (d:=d) (f:=b-q) hs (by unfold d s;omega : d≤s)
    hA (by rw [←hq];omega) (by rwa [←hq])

theorem pair_grid {a b c r q : ℕ} (hab : a≤b) (hc : c≠1) (hq : 5≤q)
    (hmax : 2*q≤3*a) (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hR : Ready29 a b c q r) (H : TripleData a b r q) : GridSpan a b c r := by
  classical
  obtain ⟨p,hp,hpa,hpair,hM⟩ := pair_price hc hq hmax hcost hm hR
  obtain ⟨Q,fQ,qmark,hQ,hG⟩ := H
  let : Fintype Q := fQ
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local hp hpa hab hpair
  let : Fintype P := fp
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  have hN : u*Fintype.card P+v*Fintype.card Q≤r := by rw [hP,hQ];exact hM
  have G := Hetero.join_mix hN mark qmark hF hG
  rw [hcv]
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using G

def Fits (a b c q r : ℕ) : Prop :=
  q≤a ∨ q%3=0 ∨ (4≤2*a-q ∧ (Ready29 a b c q r ∨
    (3*a≠2*q+5 ∧ 3*a≠2*q+8) ∨ tailCost a b q≤r))
instance (a b c q r : ℕ) : Decidable (Fits a b c q r) := by unfold Fits;infer_instance

theorem budget_grid {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 3≤q)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) (fit : Fits a b c q r) :
    GridSpan a b c (expected a b c) := by
  by_cases h : q≤a ∨ q%3=0
  · exact (long_all32 ha hab hc hr hq h hcost hm).2
  have hqa : a<q := Nat.lt_of_not_ge (fun f => h (.inl f))
  obtain ⟨hb,hmax,_⟩ := long_limits ha hab hc hr hm
  unfold Fits at fit
  obtain ⟨hs,hR⟩ := (fit.resolve_left (fun f => h (.inl f))).resolve_left (fun f => h (.inr f))
  have H := local_data hqa hb hmax.le hs hcost
  rw [←hr]
  by_cases hready : Ready29 a b c q r
  · exact pair_grid hab (by unfold L at hc;omega) (by omega) hmax.le hcost hm hready H
  exact sharp_price ha hab hc hr hqa hmax hcost hready (hR.resolve_left hready) H

end RectangularH3.ShortPencil.Steiner.Directed.Shear

namespace RectangularH3.ShortPencil.Steiner.Directed

def best34 (a b c r : ℕ) : ℕ :=
  let q := 3*r/c
  if Shear.Fits a b c q r then q else q-1

def Wide34 (a b c : ℕ) : Prop :=
  let r := expected a b c
  let q := best34 a b c r
  4≤a ∧ a≤b ∧ L a b<c ∧ 3≤q ∧ 3*(a*b)≤3*r+q*L a b

instance (a b c : ℕ) : Decidable (Wide34 a b c) := by unfold Wide34;infer_instance

theorem wide34_iff {a b c r : ℕ} (hr : r=expected a b c) :
    Wide34 a b c ↔ 4≤a ∧ a≤b ∧ L a b<c ∧
      ∃ q, 3≤q ∧ 3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r ∧ Shear.Fits a b c q r := by
  subst r
  let r := expected a b c
  let q := 3*r/c
  constructor
  · rintro ⟨ha,hab,hc,hq,hco⟩
    have hm : c*q≤3*r := by unfold q;have := Nat.mod_add_div (3*r) c;omega
    have hx := (Shear.long_limits ha hab hc rfl hm).2.1
    have h : best34 a b c r≤q ∧ Shear.Fits a b c (best34 a b c r) r := by
      unfold best34
      change (if Shear.Fits a b c q r then q else q-1)≤q ∧
        Shear.Fits a b c (if Shear.Fits a b c q r then q else q-1) r
      split
      · exact ⟨le_rfl,by assumption⟩
      rename_i h
      unfold Shear.Fits Ready29 at h ⊢
      omega
    exact ⟨ha,hab,hc,_,hq,hco,(Nat.mul_le_mul_left c h.1).trans hm,h.2⟩
  rintro ⟨ha,hab,hc,p,hp,hco,hm,hF⟩
  have h : p≤q := (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
  have hQ : p≤best34 a b c r := by
    change p ≤ (if Shear.Fits a b c q r then q else q-1)
    split
    · exact h
    rename_i hn
    have hne : p≠q := fun e => hn (e ▸ hF)
    omega
  exact ⟨ha,hab,hc,hp.trans hQ,hco.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right (L a b) hQ) _)⟩

def Certified34 (a b c : ℕ) : Prop := Certified33 a b c ∨ Wide34 a b c
instance (a b c : ℕ) : Decidable (Certified34 a b c) := by unfold Certified34;infer_instance

theorem certified_grid34 {a b c : ℕ} (h : Certified34 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h
  · exact certified_grid33 h
  obtain ⟨ha,hab,hc,q,hq,hco,hm,hF⟩ := (wide34_iff rfl).mp h
  exact Shear.budget_grid ha hab hc rfl hq hco hm hF

theorem long_all34 {a b c r q : ℕ} (ha : 6≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 3≤q)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hfit : Ready29 a b c q r ∨ (3*a≠2*q+5 ∧ 3*a≠2*q+8) ∨ tailCost a b q≤r) :
    Certified34 a b c ∧ GridSpan a b c (expected a b c) := by
  have hmax := (Shear.long_limits (by omega) hab hc hr hm).2.1
  subst r
  have H : Certified34 a b c := by
    right
    exact (wide34_iff rfl).mpr ⟨by omega,hab,hc,q,hq,hcost,hm,.inr (.inr ⟨by omega,hfit⟩)⟩
  exact ⟨H,certified_grid34 H⟩

#print axioms Shear.local_data
#print axioms Shear.pair_grid
#print axioms wide34_iff
#print axioms certified_grid34
#print axioms long_all34
end RectangularH3.ShortPencil.Steiner.Directed
