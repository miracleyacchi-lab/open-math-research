import FBV4SingletonDistinctCoreV21_2039
namespace RectangularH3.FBOriginalV24
noncomputable section
-- Actual 7 distinct singleton-source pair shapes with positive d (no
-- rank scans). Exact dimension/T gates only. Pair6 d=0 separate below.
theorem v4_local_pair3_distinct:V4LocalWitness 3 :=v4_singleton_distinct_local 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 7
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair12_distinct:V4LocalWitness 12 :=v4_singleton_distinct_local 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 8
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair14_distinct:V4LocalWitness 14 :=v4_singleton_distinct_local 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair15_distinct:V4LocalWitness 15 :=v4_singleton_distinct_local 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 4
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair16_distinct:V4LocalWitness 16 :=v4_singleton_distinct_local 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 8
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair17_distinct:V4LocalWitness 17 :=v4_singleton_distinct_local 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms v4_local_pair3_distinct
#print axioms v4_local_pair12_distinct
#print axioms v4_local_pair14_distinct
#print axioms v4_local_pair15_distinct
#print axioms v4_local_pair16_distinct
#print axioms v4_local_pair17_distinct
end
end RectangularH3.FBOriginalV24
