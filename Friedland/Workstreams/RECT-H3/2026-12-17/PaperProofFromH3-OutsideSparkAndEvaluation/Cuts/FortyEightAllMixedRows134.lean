import FortyEightMixedRows00134
import FortyEightMixedRows01134
import FortyEightMixedRows02134
import FortyEightMixedRows03134
namespace RectangularH3.FortyEight

def allMixedRows134 : List MixedRow134 := mixedRows00134 ++ mixedRows01134 ++ mixedRows02134 ++ mixedRows03134

theorem allMixedRows134_checked : allMixedRows134.all MixedRow134.check = true := by
  simp [allMixedRows134, List.all_append, mixedRows00134_checked, mixedRows01134_checked, mixedRows02134_checked, mixedRows03134_checked]
theorem allMixedRows134_length : allMixedRows134.length = 938 := by
  simp [allMixedRows134, List.length_append, mixedRows00134_length, mixedRows01134_length, mixedRows02134_length, mixedRows03134_length]
theorem allMixedRows134_sound (c : MixedRow134) (hc : c ∈ allMixedRows134) : c.OK :=
  mixedRow_all_sound134 allMixedRows134_checked c hc
theorem allMixedRows134_excludes (c : MixedRow134) (hc : c ∈ allMixedRows134)
    {scale rho pi T cost right : ℝ} (hs : 0 < scale)
    (hrho : rho ≤ c.rho.val*scale) (hpi : c.pi.val ≤ pi)
    (hT : c.T.val*scale ≤ T) (hcost : cost ≤ c.cost.val*scale) (hright : right ≤ c.right.val) :
    ¬ MixedNecessary134 c.n rho pi T cost right :=
  mixedRow_excludes134 (allMixedRows134_sound c hc) hs hrho hpi hT hcost hright
#print axioms allMixedRows134_excludes
end RectangularH3.FortyEight
