import ResearchVerification.Friedland.SquareH2.ScheduleLabelRealization
import ResearchVerification.Friedland.SquareH2.PairLocalRealization
import ResearchVerification.Friedland.SquareH2.PairScheduleLocal

/-! Direct even-square submission interface. The only hypotheses
beyond the original dimension constraints are the explicit group
schedule counts and scalar gate inequalities. Construct actual
point labels, receiver slopes, sender scales and coordinate maps,
then apply the literal local witness realization and common
global assembly. No unspecified local rank premise remains.

The existence of the group schedule in all admissible formats
is NOT proved by this module. -/

namespace ResearchVerification.Friedland.SquareH2.EvenScheduleRealization

open MvPolynomial Matrix PairOwnConormal
open ScheduleLabelRealization GroupedPolynomialAssembly
open scoped BigOperators Classical

variable {G : Type} [Fintype G] {s : ℕ}

def block (i : Fin (2*s)) : ℕ := i.val/2

def first (b : Fin s) : Fin 2 ≃ {i : Fin (2*s) // block i=b.val} where
  toFun l := ⟨⟨2*b.val+l.val,by have hb := b.isLt; have hl := l.isLt; omega⟩,
    by unfold block; have hl := l.isLt; omega⟩
  invFun i := ⟨i.val.val%2,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (2*b.val+i.val)%2=i.val
    have h := i.isLt
    omega
  right_inv := by
    intro i
    apply Subtype.ext
    apply Fin.ext
    have h := i.property
    unfold block at h
    change 2*b.val+i.val.val%2=i.val.val
    omega

noncomputable def k (b g : G → ℕ) (i : ℕ) : ℕ := Nat.card (Own b g i)
noncomputable def B (b g : G → ℕ) (i : ℕ) : ℕ := Nat.card (Out b g i)
noncomputable def Sin (b g : G → ℕ) (i : ℕ) : ℕ :=
  ∑ j : OwnGroup b i,g j.val*(g j.val-1)
noncomputable def Sout (b g : G → ℕ) (i : ℕ) : ℕ :=
  ∑ j : OutGroup b g i,g j.val*(g j.val-1)

/-- Arithmetic data for the fixed actual grouping. All cardinalities
in these hypotheses refer to the same group identifiers. -/
structure Gate (b g : G → ℕ) (a m i : ℕ) : Prop where
  own_le : k b g i ≤ m
  out_le : B b g i ≤ m
  witness : ∃ Gin Gout H : ℕ,
    (∀ j : OwnGroup b i,g j.val ≤ Gin) ∧
    (∀ j : OutGroup b g i,g j.val ≤ Gout) ∧
    (m-k b g i+Gin)^2-Gin ≤ SquareWidthAnchors.expected a m-B b g i-k b g i ∧
    2*(m*m-SquareWidthAnchors.expected a m)+Sin b g i ≤
      k b g i*(2*m-2)+Sout b g i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ SquareWidthAnchors.expected a m-B b g i ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ k b g i →
        (Gin=1 → c=0) →
        x ≤ k b g i-c → x ≤ m-k b g i →
        y ≤ k b g i-c → y ≤ m-k b g i →
        z ≤ m-k b g i-x → z ≤ m-k b g i-y →
        StructuredMinrankCover.cost (k b g i) (m-k b g i) Gin c x y z ≤
          SquareWidthAnchors.expected a m-B b g i-k b g i)

set_option maxHeartbeats 2500000 in
/-- The local two-plane construction is independent of the parity of
the full first dimension. Only the actual two-element fiber matters.
This is the former even local proof with its fiber equivalence explicit. -/
theorem pair_local_witness (b g : G → ℕ) (a m i : ℕ)
    (block' : Fin a → ℕ) (first' : Fin 2 ≃ {j : Fin a // block' j=i})
    (ha : 8 ≤ a) (hm : a ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected a m)
    (hg : Gate b g a m i) :
    ∃ v : P (Fin a) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block' (owner b g) Sigma.fst (code (Points g)) i).map (eval v)).mulVec := by
  classical
  let n := k b g i
  let q := B b g i
  let e := SquareWidthAnchors.expected a m-q-n
  let OwnT := Own b g i
  let ExtT := Rest b g i
  let O := OutGroup b g i
  let L (j : O) := Fin (g j.val)
  have hk : Fintype.card OwnT=n := Nat.card_eq_fintype_card.symm
  have hq : Fintype.card (Σ j : O,L j)=q := Nat.card_eq_fintype_card.symm
  have he : Fintype.card ExtT=e := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ExtT=_
    have h := Nat.card_congr (partition b g i)
    rw [Nat.card_sum,Nat.card_sum,hr] at h
    change n+(Nat.card ExtT+q)=SquareWidthAnchors.expected a m at h
    dsimp [e]
    omega
  let ek : Fin n ≃ OwnT := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  let ee : Fin e ≃ ExtT := Fintype.equivOfCardEq (by rw [Fintype.card_fin,he])
  let label : PairLocalRealization.Labels (Fin n) (Fin e) L ≃ Points g :=
    (ek.sumCongr (ee.sumCongr (Equiv.refl (Σ j : O,L j)))).trans
      (partition b g i)
  let axis : Axis (Fin n) (Fin (m-n)) ≃ Fin m :=
    Fintype.equivOfCardEq (by
      simp only [Axis,Fintype.card_sum,Fintype.card_fin]
      have H := hg.own_le
      change n ≤ m at H
      omega)
  let t0 : OwnT → ℂ := slopes (fun j : OwnGroup b i => g j.val)
  let t : Fin n → ℂ := t0 ∘ ek
  obtain ⟨Gin,Gout,H,hin,hout,hcarrier,hcarry,hH,hHm,hneed,hgate⟩ := hg.witness
  have hfib (j : Option (Fin n)) : Nat.card (PairSupportCardinality.Group t j) ≤ Gin := by
    rw [Nat.card_congr (groupReindex ek t0 j)]
    exact fiber_bound _ Gin hin (j.map ek)
  have hsame : Nat.card (Same t)=Sin b g i := by
    rw [Nat.card_congr (sameReindex ek t0)]
    exact same_card _
  have hB : GroupedScheduleCapacity.outgoingCount (fun j : O => Fintype.card (L j))=q := by
    rw [← hq,Fintype.card_sigma]
    rfl
  have hS : GroupedScheduleCapacity.carry (fun j : O => Fintype.card (L j))=
      Sout b g i := by
    simp only [GroupedScheduleCapacity.carry,L,Fintype.card_fin,Sout,O]
  have hdet := PairScheduleLocal.grouped_detector (O:=O) a m n Gin Gout q
    (Sin b g i) (Sout b g i) ha hm hg.own_le hg.out_le t L
    (fun _ => PairLocalRealization.dir 0) (fun _ => PairLocalRealization.dir 1)
    (fun _ => PairLocalRealization.dir_zero_nonzero)
    (fun _ mu => PairLocalRealization.dir_pencil mu)
    (fun j => by simpa only [L,Fintype.card_fin] using j.property.2)
    (fun j => by simpa only [L,Fintype.card_fin] using hout j)
    hB hS hfib hsame hcarrier hcarry H hH hHm hneed hgate
  apply PairLocalRealization.realize block' (owner b g) Sigma.fst (code (Points g))
    i first' axis label t
  · intro j
    exact own_owner b g i (ek j)
  · intro j l
    exact out_owner b g i ⟨j,l⟩
  · intro j l l'
    rfl
  · exact code_injective _
  · intro j j' h
    apply (slope_eq _ _ _).mpr
    apply Subtype.ext
    exact h
  · exact hdet

/-- The original even endpoint is preserved. -/
theorem local_witness (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s) m)
    (i : Fin s) (hg : Gate b g (2*s) m i.val) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block (owner b g) Sigma.fst (code (Points g)) i.val).map (eval v)).mulVec :=
  pair_local_witness b g (2*s) m i.val block (first i) ha hm hr hg

/-- All-even geometric closure: a single actual group schedule
satisfying the literal arithmetic conditions proves the original
bounded integer factors, chosen before the arbitrary target tensor. -/
theorem bounded_of_schedule (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s) m)
    (hgate : ∀ i : Fin s,Gate b g (2*s) m i.val) :
    SquareWidthAnchors.BoundedSquare (2*s) m := by
  classical
  have hb (i : Fin (2*s)) : block i<s := by
    unfold block
    have hi := i.isLt
    omega
  have H := GroupedPolynomialAssembly.assemble s block (owner b g) Sigma.fst
    (code (Points g)) hb (fun i => local_witness b g m ha hm hr i (hgate i))
  let er : Fin (SquareWidthAnchors.expected (2*s) m) ≃ Points g :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hr])
  apply GenericSquareGrowth.bounded_of_spans
  exact GenericSquareGrowth.reindex (Equiv.refl _) (Equiv.refl _) er H

#print axioms first
#print axioms pair_local_witness
#print axioms local_witness
#print axioms bounded_of_schedule

end ResearchVerification.Friedland.SquareH2.EvenScheduleRealization
