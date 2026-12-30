import ClaudeR1315
open RectangularH3
example : Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112
          (Reduction980.tail1098 U2Sector40.bounds1086
            U2Sector40.region1086 U2Sector40.further1094))) ↔
    Reduction980.secondPort1113
      (Reduction980.after1315
        (U2Sector40.trim1112
          (Reduction980.tail1098 U2Sector40.bounds1086
            U2Sector40.region1086 U2Sector40.further1094))) := ClaudeU2.r1315
example (g01 : GridSpan 5 18 30 53) : Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112
          (Reduction980.tail1098 U2Sector40.bounds1086
            U2Sector40.region1086 U2Sector40.further1094))) ↔
    Reduction980.secondPort1113
      (ClaudeU2.after1324
        (U2Sector40.trim1112
          (Reduction980.tail1098 U2Sector40.bounds1086
            U2Sector40.region1086 U2Sector40.further1094))) := ClaudeU2.r1324 g01
#print axioms ClaudeU2.r1315
#print axioms ClaudeU2.r1324
