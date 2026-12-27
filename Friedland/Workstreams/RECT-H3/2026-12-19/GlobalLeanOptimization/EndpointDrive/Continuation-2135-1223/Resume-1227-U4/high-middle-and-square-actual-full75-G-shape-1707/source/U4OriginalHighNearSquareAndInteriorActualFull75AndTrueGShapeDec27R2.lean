import U4OriginalHighNearSquareCentralCostAndCertDec27
import ActualLiteral679FA47TrueNineUpperAndShortFiveDegreeFourteenDec26
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 2200000
/-- The square-root threshold absorbs all parities in the lower central region. -/
theorem upTo135 {a b c : ℕ} (ha : 480≤a) (ab : a≤b) (thin : b≤2*a)
    (sq : 102*b≤(c-L a b-9)^2) (rt : c+135≤2*L a b) :
    ∃ t m D sig A S g w v, Cert a b c (expected a b c) t m D sig A S g w v := by
  by_cases y : 2*(c-L a b)≤b
  · exact squareCert ha ab thin y sq
  exact interiorCert (by omega) ab (by omega) (by omega) rt

theorem nearSquare {a b c : ℕ} (ha : 480≤a) (ab : a≤b) (thin : b≤2*a)
    (sq : 102*b≤(c-L a b-9)^2) (rt : c+135≤2*L a b) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := upTo135 ha ab thin sq rt
  exact grid rfl q


/-- Consume the actual verified original physical ledger directly. This
is stronger than only returning GridSpan and suitable for a true old G no-hit. -/
theorem original_high_middle_pays_the_native_full75_actual_genuine_hit_dec27
 {a b c:ℕ}(ha:220≤a)(ab:a≤b)(hb:480≤b)
 (lt:b≤2*(c-L a b))(rt:c+135≤2*L a b) :
 rosterFull75ActualHit1353 a b c :=by
 obtain ⟨_,_,_,_,_,_,_,_,_,q⟩:=interiorCert ha ab hb lt rt
 exact supply rfl q
theorem original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27
 {a b c:ℕ}(ha:480≤a)(ab:a≤b)(thin:b≤2*a)
 (sq:102*b≤(c-L a b-9)^2)(rt:c+135≤2*L a b) :
 rosterFull75ActualHit1353 a b c := by
 obtain ⟨_,_,_,_,_,_,_,_,_,q⟩:=upTo135 ha ab thin sq rt
 exact supply rfl q
#check @upTo135
#print axioms upTo135
#check @nearSquare
#print axioms nearSquare
#print axioms original_high_middle_pays_the_native_full75_actual_genuine_hit_dec27
#print axioms original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27
end RectangularH3.V24Central

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd

/-- Actual old Full75 native hit is included in the actual G roster
through the original six-axis DP disjunction, not a synthetic fresh hit. -/
theorem original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
 {a b c:ℕ}(hit:rosterFull75ActualHit1353 a b c):
 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 a b c := by
 have dp:actualOriginalFull75RollingDPDec25 a b c=true :=
   (genuine_full75_at_every_dimension_iff_true_rolling_DP_Dec25 a b c).mp hit
 -- The exact disjunction is the original canonical base verified by U5,
 -- generalized here from a DP29 many witness to any genuine native Full75 hit.
 have base:CanonicalThreeNativeEdgeSuppliesDec25 a b c := Or.inl (Or.inr dp)
 repeat' first | exact base | apply Or.inl

/-- The original high middle and near-square arithmetic certificates
already hit the live G roster, so their genuine complement follows from
the actual original retained root scope. This is not a new mathematical cut. -/
theorem original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
 {a b c:ℕ}(s:Strict a b c)
 (remain:RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c):
 (220≤a→480≤b→c+135≤2*L a b→2*(c-L a b)<b) ∧
 (480≤a→b≤2*a→c+135≤2*L a b→(c-L a b-9)^2<102*b) :=by
 constructor
 · intro ha hb rt
   by_contra! z
   have h := V24Central.original_high_middle_pays_the_native_full75_actual_genuine_hit_dec27 ha s.ordered₁ hb z rt
   exact remain.2 (original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27 h)
 · intro ha thin rt
   by_contra! z
   have h := V24Central.original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27 ha s.ordered₁ thin z rt
   exact remain.2 (original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27 h)
#check @original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
#print axioms original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
#check @original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
#print axioms original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
end RectangularH3.Backwards107.YearEnd
