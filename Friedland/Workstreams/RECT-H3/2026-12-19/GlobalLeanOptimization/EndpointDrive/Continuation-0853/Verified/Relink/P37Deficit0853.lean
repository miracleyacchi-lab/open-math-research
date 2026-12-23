import Five1014CutP360812
import P36DeficitBudget0812
namespace RectangularH3.Backwards107

theorem p37_no_second_excess0853 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterFive10140812 a b c) : deficit a b c ≠ L a b+2 :=
  p36_no_second_excess0812 hs hp.1

theorem p37_case3a_half_excess_bound0853 {a b c s : ℕ}
    (hp : scopeAfterFive10140812 a b c) (ha : 13≤a)
    (he : deficit a b c = L a b+s) (hw : 2*(a-2+s)≤b) : s<10 :=
  p36_case3a_half_excess_bound0812 hp.1 ha he hw

theorem p37_higher_sqrt_excess_bound0853 {a b c s : ℕ}
    (hp : scopeAfterFive10140812 a b c) (hb : 350≤b)
    (he : deficit a b c = L a b+s) (h2 : 2*b<deficit a b c)
    (h4 : 4*s<L a b) : s^2≤L a b+2*s :=
  p36_higher_sqrt_excess_bound0812 hp.1 hb he h2 h4

#print axioms p37_no_second_excess0853
#print axioms p37_case3a_half_excess_bound0853
#print axioms p37_higher_sqrt_excess_bound0853
end RectangularH3.Backwards107
