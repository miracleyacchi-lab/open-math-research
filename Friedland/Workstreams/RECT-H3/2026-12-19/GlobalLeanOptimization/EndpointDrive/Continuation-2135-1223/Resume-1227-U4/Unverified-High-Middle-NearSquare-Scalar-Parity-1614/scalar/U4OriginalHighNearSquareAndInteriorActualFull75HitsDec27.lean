import U4OriginalHighNearSquareCentralCostAndCertDec27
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
