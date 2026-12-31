import FBV3NativeBankOfferV6_2039
import QRActualNativeGridOfOrbitV7_2039
import SelectedActualFBV3NativeBank2039

/- SOURCE ONLY. Keep the exact original V.3 mark/column supply
   disjunction check101/check103, but do not demand original scanV.
   This theorem pays with the accepted new same-peak arithmetic scanner,
   not a fabricated assertion that an already-excluded scanV is new. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.PaperPencil FAHall2039
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem grid_of_v3NativeBankChecks2039 {a b c t j:ℕ}
    (ha:7≤a)(ab:a≤b)
    (hr:0<expected a b c)(rb:expected a b c≤a*b)
    (cr:c≤expected a b c)(ar:a≤expected a b c)(br:b≤expected a b c)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(tr:t≤expected a b c)(tg:2*(t-1)≤a-1)
    (hj:2≤j)(ka:j+1<a)(tk:t≤j+1)(len:2*(j+1)-3+j≤L a b)
    (width:L a b≤deficit a b c)(mass:deficit a b c≤t*(L a b-t+1))
    (_bankMass:deficit a b c≤(j+1)*(L a b-(j+1)+1))
    (minimal:∀i,0<i→i<t→i*(L a b-i+1)<deficit a b c)
    (rL:t+2≤a+b)(room:deficit a b c+(j+2)≤expected a b c)
    (Er:deficit a b c≤expected a b c)
    (budget:c*deficit a b c≤expected a b c*L a b)
    (E0:0<deficit a b c)(edge:L a b+5≤c)
    (marks:Bank29.check101 a b (deficit a b c) j=true ∨
      Upper.Move.check103 a b (deficit a b c) j=true)
    (scan:qrNativeCycleSummedScan2039 b (L a b) (deficit a b c) c
      (expected a b c) t (j+1)=true) :
    GridSpan a b c (expected a b c) := by
  let r:=expected a b c
  let mark:Fin (j+1)↪Fin r := Fin.castLEEmb (by omega)
  have bank:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) (Fin (j+1))
      (Fin (a-(j+1))) (Fin (b-(j+1))) mark := by
    rcases marks with one|two
    · exact Bank29.real89 (by omega) ka ab rb (Bank29.use101 one) mark _
    · obtain ⟨q,eq,pos,fit⟩:=Upper.Move.use103 (by omega) (by omega) ka two
      exact Bank29.offer91 (by omega) ka ab rb q eq pos fit mark _
  exact grid_of_qr_native_orbit2039 ha ab hr rb cr ar br ht ta tb tr tg
    tk ka.le (ka.le.trans ab) len width mass minimal rL (by omega) Er budget E0 edge scan
    mark (qrOriginalOrbitSeed_of_nativeBank2039 mark bank)

#print axioms grid_of_v3NativeBankChecks2039
end RectangularH3.DotFiniteNarrow2039
