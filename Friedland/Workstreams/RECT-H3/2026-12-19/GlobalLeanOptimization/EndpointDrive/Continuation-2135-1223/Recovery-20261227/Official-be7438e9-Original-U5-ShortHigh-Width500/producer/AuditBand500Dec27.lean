import U5ExactHighDegreeBand500OriginalPhysicalGridDec27
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.H3Split28
example {a b c : ℕ} (ha:13≤a) (ua:a≤24) (wb:500≤b) (gap:L a b+5≤c)
 (E:3*b<deficit a b c) (t:100*(c-L a b)≤37*b) (high:14≤2*(expected a b c/a)-b) :
 GridSpan a b c (expected a b c) := lower500 ha ua wb gap E t high
#print axioms at500
#print axioms lower500
end RectangularH3.H3Split28
