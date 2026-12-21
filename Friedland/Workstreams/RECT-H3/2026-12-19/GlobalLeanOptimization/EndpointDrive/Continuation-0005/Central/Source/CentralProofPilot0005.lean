import CentralCorner0005
import FifthResidueBox2342
import V21CyclicAvoid2320
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.V21Windows

def centralM0005 (a b t : ℕ) := centralRank a b t / a
def centralD0005 (a b t : ℕ) := 2*centralM0005 a b t-b

def coeff0005 (A Q Z : ℕ) (i : Fin 3) : ℤ :=
  if i=0 then A else if i=1 then Q else Z

def centralZ0005 (a b t : ℕ) : ℕ :=
  centralM0005 a b t+t+a-(2*centralD0005 a b t+3)

def centralCoeffs0005 (a b t : ℕ) : Fin 3 → ℤ :=
  coeff0005 (centralM0005 a b t+centralD0005 a b t) (b-1) (centralZ0005 a b t)

def minM0005 (a : ℕ) (R : Rect) := centralM0005 a R.b₀ R.t₀
def maxM0005 (a : ℕ) (R : Rect) := centralM0005 a R.b₁ R.t₁
def minD0005 (a : ℕ) (R : Rect) := 2*minM0005 a R-R.b₁
def maxD0005 (a : ℕ) (R : Rect) := 2*maxM0005 a R-R.b₀

def minCoeff0005 (a : ℕ) (R : Rect) : Fin 3 → ℤ :=
  coeff0005 (minM0005 a R+minD0005 a R) (R.b₀-1)
    (minM0005 a R+R.t₀+a-(2*maxD0005 a R+3))

def maxCoeff0005 (a : ℕ) (R : Rect) : Fin 3 → ℤ :=
  coeff0005 (maxM0005 a R+maxD0005 a R) (R.b₁-1)
    (maxM0005 a R+R.t₁+a-(2*minD0005 a R+3))

private theorem coeff_le0005 {A Q Z A' Q' Z' : ℕ}
    (hA : A≤A') (hQ : Q≤Q') (hZ : Z≤Z') (i : Fin 3) :
    coeff0005 A Q Z i ≤ coeff0005 A' Q' Z' i := by
  unfold coeff0005
  split
  · exact_mod_cast hA
  · split
    · exact_mod_cast hQ
    · exact_mod_cast hZ

private theorem nat_sub_mono0005 {x y l u : ℕ} (h : x≤y) (h' : l≤u) : x-u≤y-l := by omega

private theorem coefficient_box0005 {a b t : ℕ} {R : Rect}
    (ha : 4≤a) (h : OnRect a R b t) :
    minD0005 a R≤centralD0005 a b t ∧ centralD0005 a b t≤maxD0005 a R ∧
      (∀ j, minCoeff0005 a R j≤centralCoeffs0005 a b t j) ∧
      (∀ j, centralCoeffs0005 a b t j≤maxCoeff0005 a R j) ∧
      minM0005 a R≤centralM0005 a b t := by
  have hR := central_rank_box0005 ha h
  have hm₀ : minM0005 a R≤centralM0005 a b t := Nat.div_le_div_right hR.1
  have hm₁ : centralM0005 a b t≤maxM0005 a R := Nat.div_le_div_right hR.2
  have hd₀ : minD0005 a R≤centralD0005 a b t :=
    nat_sub_mono0005 (Nat.mul_le_mul_left 2 hm₀) h.2.1
  have hd₁ : centralD0005 a b t≤maxD0005 a R :=
    nat_sub_mono0005 (Nat.mul_le_mul_left 2 hm₁) h.1
  have hz₀ : minM0005 a R+R.t₀+a-(2*maxD0005 a R+3)≤centralZ0005 a b t :=
    nat_sub_mono0005 (Nat.add_le_add_right (Nat.add_le_add hm₀ h.2.2.1) a)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd₁) 3)
  have hz₁ : centralZ0005 a b t≤maxM0005 a R+R.t₁+a-(2*minD0005 a R+3) :=
    nat_sub_mono0005 (Nat.add_le_add_right (Nat.add_le_add hm₁ h.2.2.2.1) a)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd₀) 3)
  refine ⟨hd₀,hd₁,?_,?_,hm₀⟩
  · exact coeff_le0005 (Nat.add_le_add hm₀ hd₀) (Nat.sub_le_sub_right h.1 1) hz₀
  · exact coeff_le0005 (Nat.add_le_add hm₁ hd₁) (Nat.sub_le_sub_right h.2.1 1) hz₁

/-- A cell test with no supplied truth bits: only an actual residue value
and interval coordinates. All coefficient bounds are derived from corner
ceilings. The signed Z formula is checked nonnegative before using Nat Z. -/
def fifthCellCheck0005 (a : ℕ) (R : Rect) (h : ℕ) : Bool :=
  decide (25≤a ∧ a≤minD0005 a R ∧
    2*maxD0005 a R+3≤minM0005 a R+R.t₀+a ∧
    ∀ j : Fin 3, residueScoreUpper a h (wrapPred a (j.val*h))
      (minCoeff0005 a R) (maxCoeff0005 a R)+8*(a:ℤ) <
      2*(minD0005 a R:ℤ)*((minD0005 a R:ℤ)-a))

def actualH0005 (a b t : ℕ) := centralRank a b t % a

/-- This is the actual signed residue envelope, not the entire V.6
fifth test and emphatically not GridSpan. -/
def FifthResidueArithmetic0005 (a b t : ℕ) : Prop :=
  let D := centralD0005 a b t
  let h := actualH0005 a b t
  a≤D ∧
  (centralZ0005 a b t:ℤ)=(centralM0005 a b t:ℤ)+t+a-(2*(D:ℤ)+3) ∧
  ∀ u : Fin a, residueScore a h u.val (centralCoeffs0005 a b t)+8*(a:ℤ) <
    2*(D:ℤ)*((D:ℤ)-a)

theorem fifth_cell_check_sound0005 {a b t : ℕ} {R : Rect}
    (hR : OnRect a R b t) (hh : fifthCellCheck0005 a R (actualH0005 a b t)=true) :
    FifthResidueArithmetic0005 a b t := by
  unfold fifthCellCheck0005 at hh
  have hs := of_decide_eq_true hh
  rcases hs with ⟨ha,hD,hz,hbox⟩
  obtain ⟨hloD,hhiD,hlo,hhi,hm⟩ := coefficient_box0005 (by omega : 4≤a) hR
  have hsign : 2*centralD0005 a b t+3≤centralM0005 a b t+t+a :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hhiD) 3).trans
      (hz.trans (Nat.add_le_add_right (Nat.add_le_add hm hR.2.2.1) a))
  refine ⟨hD.trans hloD,?_,?_⟩
  · unfold centralZ0005
    rw [Nat.cast_sub hsign]
    push_cast
    rfl
  · intro u
    exact fifth_fixed_remainder_box2342
      (A:=centralM0005 a b t+centralD0005 a b t) (Q:=b-1) (Z:=centralZ0005 a b t) u.isLt hD hloD
      (centralCoeffs0005 a b t) (minCoeff0005 a R) (maxCoeff0005 a R)
      (by simp [centralCoeffs0005,coeff0005])
      (by simp [centralCoeffs0005,coeff0005])
      (by simp [centralCoeffs0005,coeff0005])
      hlo hhi hbox

open scoped BigOperators

theorem doubled_spread_bound0005 {a : ℕ} (ha : 0<a) (C W : Fin a → ℤ)
    (p : Fin a) (Q : ℤ)
    (hspread : ∀ i, (a:ℤ)*C i ≤ W p-W i+4*(a:ℤ))
    (hmean : 2*(∑ i, W i) = (a:ℤ)*Q) :
    2*(∑ i, C i) ≤ 2*W p-Q+8*(a:ℤ) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin a))) => hspread i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have h' : (a:ℤ)*(2*(∑ i, C i)) ≤ (a:ℤ)*(2*W p-Q+8*(a:ℤ)) := by
    calc
      _ = 2*((a:ℤ)*(∑ i, C i)) := by ring
      _ ≤ 2*((a:ℤ)*W p-(∑ i, W i)+4*((a:ℤ)*(a:ℤ))) :=
        by
          have hh := mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤2)
          simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
      _ = (a:ℤ)*(2*W p)-2*(∑ i, W i)+(a:ℤ)*(8*(a:ℤ)) := by ring
      _ = _ := by rw [hmean]; ring
  by_contra! hn
  exact (not_lt_of_ge h') (mul_lt_mul_of_pos_left hn (by exact_mod_cast ha))


def centralWeight0005 (a b t u : ℕ) : ℤ :=
  (tripleWeight a (actualH0005 a b t)
    (centralM0005 a b t+centralD0005 a b t) (b-1) (centralZ0005 a b t) u : ℤ)

def centralWeightMean0005 (a b t : ℕ) : ℤ :=
  ((centralM0005 a b t:ℤ)+centralD0005 a b t+((b-1:ℕ):ℤ)+centralZ0005 a b t)*
    ((a:ℤ)-(Nat.gcd a (actualH0005 a b t):ℤ))

private theorem actual_score_eq0005 (a b t u : ℕ) :
    residueScore a (actualH0005 a b t) u (centralCoeffs0005 a b t) =
      2*centralWeight0005 a b t u-centralWeightMean0005 a b t := by
  unfold residueScore centralCoeffs0005 centralWeight0005 centralWeightMean0005
    tripleWeight
  simp [coeff0005]
  ring

/-- The verified envelope supplies the numerical part of the original
avoidance test. The original per-owner C-record, signed bound (81), orbit
mean, and actual widths/offsets are still explicit incoming premises. -/
theorem reflected_fifth_avoids0005 {a b t : ℕ}
    (hF : FifthResidueArithmetic0005 a b t)
    (C : Fin a → ℤ) (raw : Fin a → Fin a) (p : Fin a)
    (hc : ∀ i, 0≤C i) (K : Fin a → ℤ) (f g : Equiv.Perm (Fin a))
    (hd : ∀ i, -1≤K (f i)-K (g i))
    (offset width : Fin a → ℕ) (hw : ∀ i, centralD0005 a b t≤width i)
    (hspread : ∀ i, (a:ℤ)*C i ≤
      centralWeight0005 a b t (raw p).val - centralWeight0005 a b t (raw i).val + 4*(a:ℤ))
    (hmean : 2*(∑ i : Fin a, centralWeight0005 a b t (raw i).val) =
      (a:ℤ)*centralWeightMean0005 a b t) :
    ∃ l : Fin (centralD0005 a b t), ∀ i, ¬
      (1≤((offset i+l.val)%width i : ℤ) ∧
       ((offset i+l.val)%width i : ℤ)≤
        (C i+(centralD0005 a b t:ℤ)-1)/(centralD0005 a b t:ℤ)+K (f i)-K (g i)) := by
  have ha : 0<a := Nat.zero_lt_of_lt p.isLt
  have hpos : 0<centralD0005 a b t := ha.trans_le hF.1
  have hs := doubled_spread_bound0005 ha C
      (fun i => centralWeight0005 a b t (raw i).val) p (centralWeightMean0005 a b t) hspread hmean
  have hbound := hF.2.2 (raw p)
  rw [actual_score_eq0005] at hbound
  exact avoid_from_residue_envelope2320 hpos C K f g offset width hw hc hd _ hs hbound

#print axioms doubled_spread_bound0005
#print axioms fifth_cell_check_sound0005
#print axioms reflected_fifth_avoids0005

end RectangularH3.V21Windows


namespace RectangularH3.V21Windows

def firstCheck0005 (a : ℕ) (R : Rect) : Bool :=
  decide (25≤a ∧ 0<R.b₀ ∧ 4≤centralS a R.b₀ R.t₁ ∧
    sideL a R.b₁≤centralS a R.b₀ R.t₁*(centralS a R.b₀ R.t₁+1))

def FirstArithmetic0005 (a b t : ℕ) : Prop :=
  4≤centralS a b t ∧
    (centralS a b t+1)*sideL a b-centralS a b t*(centralS a b t+1)≤centralE a b t

/-- A leaf contains an index, not a bit of unchecked truth. Every residue
listed for a fifth leaf is checked through the physical rank's coefficient
corners. Unlisted residues remain outside this explicitly restricted goal. -/
def centralLeaf0005 (allowFirst : Bool) (H : List ℕ) (a : ℕ) (R : Rect) (g : ℕ) : Bool :=
  if g=1 then allowFirst && firstCheck0005 a R
  else if g=5 then H.all (fifthCellCheck0005 a R)
  else false

theorem central_tree_reflect0005 (allowFirst : Bool) (H : List ℕ)
    (a : ℕ) (R : Rect) (tree : CentralCert)
    (h : checkCentral (centralLeaf0005 allowFirst H) a R tree=true) :
    ∀ b t, OnRect a R b t → actualH0005 a b t∈H →
      (allowFirst=true ∧ FirstArithmetic0005 a b t) ∨ FifthResidueArithmetic0005 a b t := by
  refine checkCentral_sound2320 (centralLeaf0005 allowFirst H)
    (fun a b t => actualH0005 a b t∈H)
    (fun a b t => (allowFirst=true ∧ FirstArithmetic0005 a b t) ∨ FifthResidueArithmetic0005 a b t)
    ?_ a tree R h
  intro a R g hg b t hb hh
  by_cases h₁ : g=1
  · have hg' := Bool.and_eq_true_iff.mp (show (allowFirst && firstCheck0005 a R) = true by
      simpa [centralLeaf0005,h₁] using hg)
    have hf : 25≤a ∧ 0<R.b₀ ∧ 4≤centralS a R.b₀ R.t₁ ∧
        sideL a R.b₁≤centralS a R.b₀ R.t₁*(centralS a R.b₀ R.t₁+1) := of_decide_eq_true hg'.2
    exact Or.inl ⟨hg'.1,central_first_rect2320 a R hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hb⟩
  · by_cases h₅ : g=5
    · have hc : H.all (fifthCellCheck0005 a R)=true := by
        simpa [centralLeaf0005,h₁,h₅] using hg
      exact Or.inr (fifth_cell_check_sound0005 hb (List.all_eq_true.mp hc _ hh))
    · simp [centralLeaf0005,h₁,h₅] at hg

def fifthSmokeBox0005 : Rect := ⟨216,219,226,229⟩
def fifthSmokeTree0005 : CentralCert :=
  .byB 217 (.byT 225 .empty (.leaf 5)) (.leaf 5)

theorem fifth_smoke_unsplit_rejects0005 :
    checkCentral (centralLeaf0005 false [17]) 25 fifthSmokeBox0005 (.leaf 5)=false := by
  decide +kernel

theorem fifth_smoke_split_accepts0005 :
    checkCentral (centralLeaf0005 false [17]) 25 fifthSmokeBox0005 fifthSmokeTree0005=true := by
  decide +kernel

theorem fifth_smoke_box_sound0005 :
    ∀ b t, OnRect 25 fifthSmokeBox0005 b t → actualH0005 25 b t=17 →
      FifthResidueArithmetic0005 25 b t := by
  intro b t hR hh
  have hn : actualH0005 25 b t ∈ [17] := by simp [hh]
  rcases central_tree_reflect0005 false [17] 25 fifthSmokeBox0005 fifthSmokeTree0005
      fifth_smoke_split_accepts0005 b t hR hn with hc|hc
  · cases hc.1
  · exact hc

theorem fifth_smoke_points0005 :
    FifthResidueArithmetic0005 25 216 226 ∧ FifthResidueArithmetic0005 25 219 229 := by
  constructor
  · exact fifth_smoke_box_sound0005 216 226 (by unfold OnRect fifthSmokeBox0005; decide +kernel)
      (by decide +kernel)
  · exact fifth_smoke_box_sound0005 219 229 (by unfold OnRect fifthSmokeBox0005; decide +kernel)
      (by decide +kernel)

def firstSmokeBox0005 : Rect := ⟨84,89,5,9⟩
def firstSmokeTree0005 : CentralCert := .byT 7 (.leaf 1) (.leaf 1)

def firstOnly0005 (a : ℕ) (R : Rect) (g : ℕ) : Bool :=
  if g=1 then firstCheck0005 a R else false

theorem first_smoke_accepts0005 :
    checkCentral firstOnly0005 40 firstSmokeBox0005 firstSmokeTree0005=true := by
  decide +kernel

theorem first_smoke_sound0005 :
    ∀ b t, OnRect 40 firstSmokeBox0005 b t → FirstArithmetic0005 40 b t := by
  intro b t h
  refine checkCentral_sound2320 firstOnly0005 (fun _ _ _ => True)
    FirstArithmetic0005 ?_ 40 firstSmokeTree0005 firstSmokeBox0005 first_smoke_accepts0005 b t h trivial
  intro a R g hg b t hb _
  by_cases he : g=1
  · have hg' : firstCheck0005 a R=true := by simpa [firstOnly0005,he] using hg
    have hf : 25≤a ∧ 0<R.b₀ ∧ 4≤centralS a R.b₀ R.t₁ ∧
        sideL a R.b₁≤centralS a R.b₀ R.t₁*(centralS a R.b₀ R.t₁+1) := of_decide_eq_true hg'
    exact central_first_rect2320 a R hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hb
  · simp [firstOnly0005,he] at hg

#print axioms central_tree_reflect0005
#print axioms fifth_smoke_unsplit_rejects0005
#print axioms fifth_smoke_points0005
#print axioms first_smoke_sound0005

end RectangularH3.V21Windows
