import QConvexAdapter2039
import FinitePortNarrow2039

/-! Source-only final interface to independently accepted qReuseReject2039 /
    qActualFallback2039. The actual geometric producer of the SAME positive
    w,g,D and both signed constraints at a FIXED k,t is still required.
    A weak local B2 bound alone does not imply these inputs. No claim for
    w=0 or g=0, which need independent geometric handling. -/
open RectangularH3
namespace RectangularH3.DotFiniteNarrow2039

/-- Preserve the exact signed (49), exact natural (50), and cost/arm bounds
    from the accepted arithmetic consumer. This is an output interface for
    real geometry, NOT a redefinition of an official scope or guard. -/
def QRRecord985High2039 (b l E c r t k : ℕ) : Prop :=
  ∃ w g D : ℕ,
    0<w ∧ w<l ∧ 0<g ∧ w+g≤E ∧ 1+r*w≤D+c*(w+g) ∧
    g≤E-l ∧ g≤(t-1)*w ∧
    ((D:ℤ)+g*((l:ℤ)-w-RectangularH3.AppendixV.deltaV b (l-w) w t)≤
      w*((E:ℤ)-(w+g))) ∧
    D+k*(l-w)*g≤(w+g)*(E-(w+g))+
      min (RectangularH3.AppendixV.B1 k w g)
        (min (RectangularH3.AppendixV.B2 k l E t g)
          (RectangularH3.AppendixV.B3 b k (l-w) w g))

/-- The existing more restrictive convex scan OR the exact fallback
    scan rules out that very same original record with the very same k,t. -/
theorem reject_qr_record2039 {b l E c r t k : ℕ}
    (test :
      (l<c ∧ 2≤t ∧ RectangularH3.AppendixV.scanV b l E c r t k (l-1)=true) ∨
      (t≤b ∧ FAHall2039.qExactScan b l E c r t k=true))
    (record : QRRecord985High2039 b l E c r t k) : False := by
  obtain ⟨w,g,D,hw,wL,hg,pe,cost,dim,arm,h49,h50⟩ := record
  rcases test with ⟨lc,ht,ok⟩|⟨tb,ok⟩
  · exact FAHall2039.qReuseReject2039 lc ht hw wL hg pe cost dim arm h49 h50 ok
  · exact FAHall2039.qActualFallback2039 tb hw wL hg pe cost dim arm h49 h50 ok

/-- Exact GridSpan consumer, not a whole high Q/R proof: the true bad→record
    map must be separately verified on the stated original data. -/
theorem grid_of_qr_scalar2039 {a b c t k : ℕ}
    (test :
      (L a b<c ∧ 2≤t ∧ RectangularH3.AppendixV.scanV b (L a b)
        (deficit a b c) c (expected a b c) t k (L a b-1)=true) ∨
      (t≤b ∧ FAHall2039.qExactScan b (L a b) (deficit a b c)
        c (expected a b c) t k=true))
    (geometry : ¬GridSpan a b c (expected a b c) →
       QRRecord985High2039 b (L a b) (deficit a b c) c (expected a b c) t k) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  exact reject_qr_record2039 test (geometry bad)

#print axioms reject_qr_record2039
#print axioms grid_of_qr_scalar2039
end RectangularH3.DotFiniteNarrow2039
