import WidthPairFin1405
import WidthPairPhysicalExit1405
import WidthCommonOpen1140
import WidthEvenRay1225
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- The actual exception of V24 §5.5–7: use its complete finite graph
and polynomial pair tests, then choose one common original raw and
consume the physical first-order exit. -/
theorem width_exception_grid1405 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c<a+b-2)
    (hbad : a-2 < b+c-2*(2*expected a b c/a))
    (old : GridSpan a b c (expected a b c)) :
    GridSpan a (b+2) (c+2) (expected a b c+a) := by
  classical
  let r:=expected a b c
  let k:=2*r/a
  let h:=2*r%a
  let l:=a-h
  have hh := width_exception_inputs1302 ha hab hbc hc hbad
  change b+c-2*k=a-1 ∧ k+1≤b ∧ b+1≤2*k ∧ 2≤k ∧ 1≤l ∧ 2*l<a ∧
    2*r=a*k+h ∧
    ((2≤l→2*k-1≤r-l∧k+1≤r-l) ∧ (l=1→5≤a∧2*k≤r-1∧k+1≤r-1)) at hh
  obtain ⟨hSum,hkB,hSpan,hk,hl,hla,hR,hCap1,hCap2⟩:=hh
  have hH : h<a := Nat.mod_lt _ (by omega)
  have hR' : 2*r=a*k+(a-l) := by
    have h := show a-l=h by dsimp[l];omega
    rwa [h]
  obtain ⟨f,g,H,L,sec,hHL,hfg,hDegree,hNo,hSec,hOther⟩:=
    width_native_schedule1338 ha hl hla hk hR' hCap1 hCap2
  let inc:=edgeInc1405 f g
  let s : Fin a→ℂ := fun i=>i.val
  have hs : Function.Injective s := fun i j h=>Fin.ext (Nat.cast_injective h)
  have hdL (j : Fin l) : Fintype.card {e // inc (L j) e}=k := by
    have h:=hDegree (L j)
    change Fintype.card {e // inc (L j) e}=if ∃ x,L j=L x then k else k+1 at h
    rw [if_pos ⟨j,rfl⟩] at h
    exact h
  have hdH (i : Fin a) (hi:∀ j,i≠L j) : Fintype.card {e // inc i e}=k+1 := by
    have h:=hDegree i
    change Fintype.card {e // inc i e}=if ∃ x,i=L x then k else k+1 at h
    rw [if_neg (by rintro ⟨x,hx⟩; exact hi x hx)] at h
    exact h
  have hHigh (i : Fin a) (hi : ∀ j,i≠L j) :
      ∃ v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
      Function.Surjective ((activeRowMatrix1338 inc s i).map (eval v)).mulVec := by
    have hCap : Fintype.card (Fin b)-Fintype.card {e // inc i e}+
        (Fintype.card (Fin c)-Fintype.card {e // inc i e})+1≤Fintype.card (Fin a)-1 := by
      rw [hdH i hi]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨v,hv⟩:=row_surj_of_card1140 hs i hCap
    exact ⟨v,active_row_surj1338 inc s i v hv⟩
  have hPair (j : Fin l) :
      ∃ v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
        Function.Surjective ((secPairBlock1405 f g s (H j) (L j) (sec j)).map (eval v)).mulVec := by
    exact pair_block_witness_fin1405 f g hfg s hs (H j) (L j) (sec j)
      (hSec j).1 (hSec j).2 (hNo j) hbc hkB hSpan hSum (hdH _ (hHL j)) (hdL j)
  let T := {i : Fin a // ∀ j : Fin l,i≠L j}⊕Fin l
  let I : T→Type := fun t=>match t with
    | .inl _=>RowIndex (Fin b) (Fin c)
    | .inr _=>RowIndex (Fin b) (Fin c)⊕RowIndex (Fin b) (Fin c)
  let J : T→Type := fun t=>match t with
    | .inl i=>ActiveRowCol1338 inc i.val
    | .inr j=>ActiveRowCol1338 inc (H j)⊕ActiveRowCol1338 inc (L j)
  let (t:T):Fintype (I t):=by cases t <;> dsimp[I] <;> infer_instance
  let (t:T):Fintype (J t):=by cases t <;> dsimp[J] <;> infer_instance
  let M (t:T) : Matrix (I t) (J t) (MvPolynomial (WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)) ℂ) :=
    match t with
    | .inl i=>activeRowMatrix1338 inc s i.val
    | .inr j=>secPairBlock1405 f g s (H j) (L j) (sec j)
  have hM (t:T) : ∃ v,Function.Surjective ((M t).map (eval v)).mulVec := by
    cases t with
    | inl i=>exact hHigh i.val i.property
    | inr j=>exact hPair j
  obtain ⟨v,hv⟩:=common_surjective1140 M hM
  exact grid_step_of_pair_blocks1405 old f g hfg H L sec (fun j=>(hSec j).1) hOther s hs v
    (fun i hi=>hv (.inl ⟨i,hi⟩)) (fun j=>hv (.inr j))

/-- The unconditional width implication for c<L, including the true
one-direction exception. -/
theorem width_short_strict_step1405 {a b c : ℕ} (ha:4≤a)(hab:a≤b)(hbc:b≤c)(hc:c<a+b-2)
    (old : GridSpan a b c (expected a b c)) :
    GridSpan a (b+2) (c+2) (expected a b c+a) := by
  by_cases h : b+c-2*(2*expected a b c/a)≤a-2
  · exact width_step_margin1140 ha hbc (by omega) h old
  · exact width_exception_grid1405 ha hab hbc hc (by omega) old

/-- All parity rays now reduce precisely to the true V24 rank-jump
bases, no parity restriction on a+d. -/
theorem width_short_of_jump_bases1405 {a d : ℕ} (ha:4≤a)(hd:d<a-2)
    (base : ∀ b,a≤b→(b<a+2∨expected a b (b+d)≠expected a (b-2) (b-2+d)+a)→
      GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ b,a≤b→GridSpan a b (b+d) (expected a b (b+d)) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    by_cases hBase : b<a+2∨expected a b (b+d)≠expected a (b-2) (b-2+d)+a
    · exact base b hb hBase
    · have hOld := ih (b-2) (by omega) (by omega)
      have hStep := width_short_strict_step1405 ha (by omega : a≤b-2)
        (by omega : b-2≤b-2+d) (by omega : b-2+d<a+(b-2)-2) hOld
      have hR : expected a b (b+d)=expected a (b-2) (b-2+d)+a := by tauto
      rw [←hR] at hStep
      simpa only [show b-2+2=b by omega,show b-2+d+2=b+d by omega] using hStep

theorem width_short_of_bounded_bases1405 {a d : ℕ} (ha:4≤a)(hd:d<a-2)
    (base : ∀ b,a≤b→(b<a+2∨a*((a-2)^2-d^2)≥a+(b-2)+(b-2+d)-2)→
       GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ b,a≤b→GridSpan a b (b+d) (expected a b (b+d)) := by
  apply width_short_of_jump_bases1405 ha hd
  intro b hb hJump
  rcases hJump with hfirst|hJump
  · exact base b hb (Or.inl hfirst)
  · by_cases hfirst : b<a+2
    · exact base b hb (Or.inl hfirst)
    · apply base b hb
      right
      by_contra! hSmall
      have he := width_stable_increment1225 (b:=b-2) ha (by omega) (by omega : d≤a-2) hSmall
      exact hJump (by simpa only [show b-2+2=b by omega,show b-2+d+2=b+d by omega] using he)

#print axioms width_exception_grid1405
#print axioms width_short_strict_step1405
#print axioms width_short_of_jump_bases1405
#print axioms width_short_of_bounded_bases1405
end RectangularH3.WidthStep
