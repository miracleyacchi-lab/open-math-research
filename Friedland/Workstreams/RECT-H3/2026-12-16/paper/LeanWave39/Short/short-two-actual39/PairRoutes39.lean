import NineSplitRoute25
namespace RectangularH3.Split26.Pair39
open SplitRoute25
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
private theorem cell0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem cell1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc cell0) (Route.ab (Route.bc cell0)))
private theorem cell2 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc cell0) cell1)
private theorem cell3 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab cell2)) (Route.bc (Route.ab cell2))))
private theorem cell4 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab cell2)) (Route.bc cell3))
private theorem cell5 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc cell2) (Route.bc cell2)))
private theorem cell6 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc cell2) (Route.bc cell5))
private theorem cell7 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc cell4) (Route.bc cell6))
private theorem cell8 : Route 1 3 12 0 18 6 0 :=
  (Route.split 1 3 6 6 0 0 9 9 3 3 0 cell7 cell7)
theorem route120_0 : Route 12 1 3 0 0 18 6 := (Route.ab (Route.bc cell8))
#print axioms route120_0
private theorem cell9 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc cell0) (Route.bc cell0))
private theorem cell10 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc cell0) cell9)
private theorem cell11 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc cell10) (Route.bc cell10)))
private theorem cell12 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc cell10) (Route.bc cell11))
private theorem cell13 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab cell12)) (Route.bc (Route.ab (Route.bc cell12))))))
private theorem cell14 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab cell4)) (Route.bc (Route.ab cell4)))))
private theorem cell15 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab cell4)) (Route.bc (Route.ab cell14)))
private theorem cell16 : Route 3 3 5 0 6 9 0 :=
  (Route.split 3 3 2 3 0 0 3 3 3 6 0 (Route.bc (Route.ab cell13)) (Route.bc (Route.ab cell15)))
private theorem cell17 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc cell1) (Route.bc cell1))
private theorem cell18 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc cell1) cell17)
private theorem cell19 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem cell20 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 cell0 cell19)
private theorem cell21 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 cell0 cell20)
private theorem cell22 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab cell2)) (Route.bc cell21)))
private theorem cell23 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab cell18)) (Route.bc (Route.ab cell22))))
private theorem cell24 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem cell25 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab cell18)) (Route.bc cell24))
private theorem cell26 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 1 0 2 3 1 3 0 (Route.bc (Route.ab cell23)) (Route.bc cell25))
private theorem cell27 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc cell18) (Route.bc cell6))
private theorem cell28 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab cell27)) (Route.bc (Route.ab cell27)))))
private theorem cell29 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab cell26)) (Route.bc (Route.ab cell28))))
private theorem cell30 : Route 3 5 7 1 19 0 5 :=
  (Route.split 3 5 3 4 0 1 9 10 0 0 5 (Route.bc (Route.ab cell16)) (Route.bc cell29))
private theorem cell31 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc cell18) (Route.bc cell18))
private theorem cell32 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc cell6) cell31)
private theorem cell33 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 cell1 cell1)
private theorem cell34 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 cell2 cell33)
private theorem cell35 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc cell34) (Route.bc cell34)))
private theorem cell36 : Route 1 4 7 0 12 4 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 6 6 0 0 4 (Route.bc cell35) (Route.bc cell35)))
private theorem cell37 : Route 1 7 7 0 21 0 4 :=
  (Route.split 1 7 3 4 0 0 9 12 0 0 4 (Route.bc cell32) (Route.bc cell36))
private theorem cell38 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc cell24) (Route.bc cell24))
private theorem cell39 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 cell25 cell38)
private theorem cell40 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab cell18)) (Route.bc (Route.ab cell18))))
private theorem cell41 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab cell17)) (Route.bc (Route.ab cell17)))
private theorem cell42 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab cell17)) (Route.bc (Route.ab (Route.bc cell17))))
private theorem cell43 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 cell41 cell42)
private theorem cell44 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 cell40 cell43)
private theorem cell45 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab cell44)) (Route.bc (Route.ab cell44))))
private theorem cell46 : Route 2 7 7 0 21 1 7 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 12 3 4 1 (Route.bc cell39) (Route.bc cell45)))
private theorem cell47 : Route 3 7 7 0 21 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 1 2 0 0 0 1 4 7 21 (Route.bc (Route.ab cell37)) (Route.bc (Route.ab cell46)))))
private theorem cell48 : Route 3 7 12 1 40 16 0 :=
  (Route.split 3 7 5 7 1 0 19 21 5 11 0 (Route.bc cell30) (Route.bc cell47))
private theorem cell49 : Route 3 12 14 2 80 0 15 :=
  (Route.split 3 12 7 7 1 1 40 40 0 0 15 (Route.bc cell48) (Route.bc cell48))
private theorem cell50 : Route 3 12 28 4 160 0 13 :=
  (Route.split 3 12 14 14 2 2 80 80 0 0 13 cell49 cell49)
private theorem cell51 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 cell2 (Route.ab cell2))
private theorem cell52 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc cell51) (Route.bc cell51)))
private theorem cell53 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc cell52) (Route.bc cell7)))
private theorem cell54 : Route 1 6 10 0 30 0 3 :=
  (Route.split 1 6 5 5 0 0 15 15 0 0 3 (Route.bc cell53) (Route.bc cell53))
private theorem cell55 : Route 1 10 12 0 60 6 0 :=
  (Route.split 1 10 6 6 0 0 30 30 3 3 0 (Route.bc cell54) (Route.bc cell54))
private theorem cell56 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab cell53)) (Route.bc (Route.ab cell53)))))
private theorem cell57 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab cell22)) (Route.bc cell24))
private theorem cell58 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc cell24) cell57)
private theorem cell59 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc cell24) cell25)
private theorem cell60 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 1 0 6 6 2 3 0 (Route.bc cell58) (Route.bc cell59))
private theorem cell61 : Route 2 6 10 1 27 0 5 :=
  (Route.split 2 6 5 5 0 1 15 12 0 0 5 (Route.bc cell56) (Route.bc cell60))
private theorem cell62 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab cell3)) (Route.bc (Route.ab cell3))))
private theorem cell63 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 2 3 4 3 0 cell62 cell24)
private theorem cell64 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab cell63)) (Route.bc (Route.ab cell63))))
private theorem cell65 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab cell17)) cell42)
private theorem cell66 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 cell65 cell40)
private theorem cell67 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc cell9) (Route.bc cell9))
private theorem cell68 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab cell67)) cell24)
private theorem cell69 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc cell42) (Route.ab (Route.bc cell42)))
private theorem cell70 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 5 3 0 1 3 (Route.bc (Route.ab cell68)) (Route.bc cell69))
private theorem cell71 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab cell68)) cell70)
private theorem cell72 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab cell66)) (Route.bc cell71)))
private theorem cell73 : Route 2 6 10 0 32 1 5 :=
  (Route.split 2 6 4 6 0 0 14 18 0 1 5 (Route.bc cell64) cell72)
private theorem cell74 : Route 2 10 12 1 59 10 0 :=
  (Route.split 2 10 6 6 1 0 27 32 5 5 0 (Route.bc cell61) (Route.bc cell73))
private theorem cell75 : Route 3 10 12 1 59 16 0 :=
  (Route.ab (Route.bc (Route.split 10 12 1 2 0 1 6 10 0 0 59 (Route.bc (Route.ab cell55)) (Route.bc (Route.ab cell74)))))
private theorem cell76 : Route 3 12 17 2 99 0 15 :=
  (Route.split 3 12 7 10 1 1 40 59 0 0 15 (Route.bc cell48) (Route.bc cell75))
private theorem cell77 : Route 3 12 31 4 179 0 13 :=
  (Route.split 3 12 14 17 2 2 80 99 0 0 13 cell49 cell76)
private theorem cell78 : Route 3 12 59 8 339 0 9 :=
  (Route.split 3 12 28 31 4 4 160 179 0 0 9 cell50 cell77)
private theorem cell79 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc cell52) (Route.bc cell52)))
private theorem cell80 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc cell20) (Route.bc cell1))
private theorem cell81 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab cell80)) (Route.bc (Route.ab cell17)))
private theorem cell82 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab cell81)) (Route.bc cell42))
private theorem cell83 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 2 2 1 3 0 (Route.ab (Route.bc cell42)) cell82)
private theorem cell84 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab cell63)) (Route.bc cell83)))
private theorem cell85 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab cell79)) (Route.bc (Route.ab cell84)))))
private theorem cell86 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab cell6)) (Route.bc (Route.ab cell6)))))
private theorem cell87 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab cell86)) (Route.bc (Route.ab cell25)))
private theorem cell88 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab cell4)) (Route.bc (Route.ab (Route.bc cell4))))))
private theorem cell89 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab cell14)) (Route.bc (Route.ab cell88)))
private theorem cell90 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab cell87)) (Route.bc (Route.ab cell89)))
private theorem cell91 : Route 3 4 12 1 21 16 0 :=
  (Route.split 3 4 6 6 1 0 11 10 7 9 0 cell85 cell90)
private theorem cell92 : Route 3 11 12 2 61 15 0 :=
  (Route.bc (Route.split 3 12 4 7 1 1 21 40 0 0 15 (Route.bc cell91) (Route.bc cell48)))
private theorem cell93 : Route 3 12 18 3 101 0 14 :=
  (Route.split 3 12 7 11 1 2 40 61 0 0 14 (Route.bc cell48) (Route.bc cell92))
private theorem cell94 : Route 3 12 32 5 181 0 12 :=
  (Route.split 3 12 14 18 2 3 80 101 0 0 12 cell49 cell93)
private theorem cell95 : Route 3 12 60 9 341 0 8 :=
  (Route.split 3 12 28 32 4 5 160 181 0 0 8 cell50 cell94)
private theorem cell96 : Route 3 12 119 17 680 0 0 :=
  (Route.split 3 12 59 60 8 9 339 341 0 0 0 cell78 cell95)
theorem route120_1 : Route 12 119 3 17 0 0 680 := (Route.bc (Route.ab cell96))
#print axioms route120_1
private theorem cell97 : Route 1 1 5 0 0 5 0 :=
  (Route.split 1 1 2 3 0 0 0 0 2 3 0 cell9 cell10)
private theorem cell98 : Route 1 1 10 0 0 10 0 :=
  (Route.split 1 1 5 5 0 0 0 0 5 5 0 cell97 cell97)
private theorem cell99 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 cell10 cell2)
private theorem cell100 : Route 1 1 11 0 1 10 0 :=
  (Route.split 1 1 5 6 0 0 0 1 5 5 0 cell97 cell99)
private theorem cell101 : Route 1 1 21 0 1 20 0 :=
  (Route.split 1 1 10 11 0 0 0 1 10 10 0 cell98 cell100)
private theorem cell102 : Route 1 2 21 0 2 20 0 :=
  (Route.bc (Route.split 1 21 1 1 0 0 1 1 0 0 20 (Route.bc cell101) (Route.bc cell101)))
private theorem cell103 : Route 1 3 21 0 3 20 0 :=
  (Route.bc (Route.split 1 21 1 2 0 0 1 2 0 0 20 (Route.bc cell101) (Route.bc cell102)))
private theorem cell104 : Route 1 4 21 0 4 20 0 :=
  (Route.bc (Route.split 1 21 2 2 0 0 2 2 0 0 20 (Route.bc cell102) (Route.bc cell102)))
private theorem cell105 : Route 1 7 21 0 7 20 0 :=
  (Route.bc (Route.split 1 21 3 4 0 0 3 4 0 0 20 (Route.bc cell103) (Route.bc cell104)))
private theorem cell106 : Route 1 8 21 0 8 20 0 :=
  (Route.bc (Route.split 1 21 4 4 0 0 4 4 0 0 20 (Route.bc cell104) (Route.bc cell104)))
private theorem cell107 : Route 1 15 21 0 15 20 0 :=
  (Route.bc (Route.split 1 21 7 8 0 0 7 8 0 0 20 (Route.bc cell105) (Route.bc cell106)))
private theorem cell108 : Route 1 21 30 0 30 0 20 :=
  (Route.split 1 21 15 15 0 0 15 15 0 0 20 (Route.bc cell107) (Route.bc cell107))
private theorem cell109 : Route 1 21 60 0 60 0 20 :=
  (Route.split 1 21 30 30 0 0 30 30 0 0 20 cell108 cell108)
theorem route120_2 : Route 1 60 21 0 60 20 0 := (Route.bc cell109)
#print axioms route120_2
private theorem cell110 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 cell57 cell38)
private theorem cell111 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab cell44)) (Route.bc cell110)))
private theorem cell112 : Route 2 3 6 0 12 4 0 :=
  (Route.split 2 3 3 3 0 0 6 6 2 2 0 (Route.bc cell14) (Route.bc cell14))
private theorem cell113 : Route 2 2 6 0 4 8 0 :=
  (Route.split 2 2 3 3 0 0 2 2 4 4 0 cell62 cell62)
private theorem cell114 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc cell42) cell69)
private theorem cell115 : Route 2 4 6 0 13 4 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 8 5 0 1 4 (Route.bc (Route.ab cell113)) (Route.bc (Route.ab cell114))))
private theorem cell116 : Route 2 6 7 0 25 1 4 :=
  (Route.split 2 6 3 4 0 0 12 13 0 1 4 (Route.bc cell112) (Route.bc cell115))
private theorem cell117 : Route 2 7 11 1 40 8 0 :=
  (Route.split 2 7 5 6 1 0 15 25 4 4 0 (Route.bc cell111) (Route.bc cell116))
private theorem cell118 : Route 4 7 11 2 39 16 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 1 1 8 8 0 0 39 (Route.bc (Route.ab cell117)) (Route.bc (Route.ab cell117)))))
private theorem cell119 : Route 6 7 11 3 38 24 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 4 1 2 8 16 0 0 38 (Route.bc (Route.ab cell117)) (Route.bc (Route.ab cell118)))))
private theorem cell120 : Route 7 10 11 5 40 36 0 :=
  (Route.bc (Route.split 7 11 4 6 2 3 16 24 0 0 36 (Route.bc (Route.ab cell118)) (Route.bc (Route.ab cell119))))
private theorem cell121 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc cell18) (Route.bc cell4))
private theorem cell122 : Route 1 3 11 0 18 5 0 :=
  (Route.split 1 3 5 6 0 0 9 9 2 3 0 cell121 cell7)
private theorem cell123 : Route 2 3 11 0 18 10 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 5 5 0 0 18 (Route.bc (Route.ab cell122)) (Route.bc (Route.ab cell122)))))
private theorem cell124 : Route 3 4 11 0 20 18 0 :=
  (Route.bc (Route.split 3 11 2 2 0 0 10 10 0 0 18 (Route.bc (Route.ab cell123)) (Route.bc (Route.ab cell123))))
private theorem cell125 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab cell121)) (Route.bc (Route.ab cell121)))))
private theorem cell126 : Route 3 5 5 0 10 0 9 :=
  (Route.split 3 5 2 3 0 0 4 6 0 0 9 (Route.bc (Route.ab cell125)) (Route.bc cell16))
private theorem cell127 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab cell7)) (Route.bc (Route.ab cell7)))))
private theorem cell128 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab cell15)) (Route.bc (Route.ab (Route.bc cell15))))
private theorem cell129 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab cell127)) (Route.bc cell128)))
private theorem cell130 : Route 3 5 11 0 25 18 0 :=
  (Route.split 3 5 5 6 0 0 10 15 9 9 0 (Route.bc cell126) cell129)
private theorem cell131 : Route 3 9 11 0 45 18 0 :=
  (Route.bc (Route.split 3 11 4 5 0 0 20 25 0 0 18 (Route.bc cell124) (Route.bc cell130)))
private theorem cell132 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 cell1 cell2)
private theorem cell133 : Route 1 1 11 0 5 6 0 :=
  (Route.split 1 1 5 6 0 0 2 3 3 3 0 cell132 cell51)
private theorem cell134 : Route 1 2 11 0 10 6 0 :=
  (Route.bc (Route.split 1 11 1 1 0 0 5 5 0 0 6 (Route.bc cell133) (Route.bc cell133)))
private theorem cell135 : Route 1 4 11 0 20 6 0 :=
  (Route.bc (Route.split 1 11 2 2 0 0 10 10 0 0 6 (Route.bc cell134) (Route.bc cell134)))
private theorem cell136 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc cell132) (Route.bc cell132)))
private theorem cell137 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc cell136) (Route.bc cell27))
private theorem cell138 : Route 1 5 11 0 25 6 0 :=
  (Route.split 1 5 5 6 0 0 10 15 3 3 0 (Route.bc cell137) cell53)
private theorem cell139 : Route 1 9 11 0 45 6 0 :=
  (Route.bc (Route.split 1 11 4 5 0 0 20 25 0 0 6 (Route.bc cell135) (Route.bc cell138)))
private theorem cell140 : Route 2 9 11 0 45 12 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 1 0 0 6 6 0 0 45 (Route.bc (Route.ab cell139)) (Route.bc (Route.ab cell139)))))
private theorem cell141 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 cell17 cell18)
private theorem cell142 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab cell141)) (Route.bc (Route.ab cell141))))
private theorem cell143 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 1 0 3 5 2 cell43 cell142)
private theorem cell144 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 cell38 cell59)
private theorem cell145 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab cell143)) (Route.bc cell144)))
private theorem cell146 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 cell38 cell58)
private theorem cell147 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 0 1 12 12 3 2 0 (Route.bc cell144) (Route.bc cell146)))
private theorem cell148 : Route 2 9 11 1 44 10 0 :=
  (Route.split 2 9 5 6 0 1 20 24 5 5 0 (Route.bc cell145) (Route.bc cell147))
private theorem cell149 : Route 4 9 11 1 44 22 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 0 1 12 10 0 0 44 (Route.bc (Route.ab cell140)) (Route.bc (Route.ab cell148)))))
private theorem cell150 : Route 7 9 11 1 44 40 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 0 1 18 22 0 0 44 (Route.bc (Route.ab cell131)) (Route.bc (Route.ab cell149)))))
private theorem cell151 : Route 7 11 11 2 52 0 39 :=
  (Route.split 7 11 2 9 1 1 8 44 0 0 39 (Route.bc (Route.ab cell117)) (Route.bc cell150))
private theorem cell152 : Route 7 11 21 7 92 0 34 :=
  (Route.split 7 11 10 11 5 2 40 52 0 0 34 (Route.bc cell120) cell151)
private theorem cell153 : Route 11 14 21 14 0 85 68 :=
  (Route.bc (Route.split 11 21 7 7 7 7 0 0 34 34 85 (Route.bc (Route.ab cell152)) (Route.bc (Route.ab cell152))))
private theorem cell154 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab cell137)) (Route.bc (Route.ab cell137)))))
private theorem cell155 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 cell41 cell65)
private theorem cell156 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab cell155)) (Route.bc cell59)))
private theorem cell157 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab cell154)) (Route.bc (Route.ab cell156)))))
private theorem cell158 : Route 2 4 6 0 12 6 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 1 0 0 3 3 0 0 12 (Route.bc (Route.ab cell79)) (Route.bc (Route.ab cell79)))))
private theorem cell159 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab cell158)) (Route.bc (Route.ab cell85))))
private theorem cell160 : Route 4 5 11 1 23 22 0 :=
  (Route.split 4 5 5 6 0 1 10 13 11 11 0 (Route.bc cell157) cell159)
private theorem cell161 : Route 4 10 11 2 46 21 0 :=
  (Route.bc (Route.split 4 11 5 5 1 1 23 23 0 0 21 (Route.bc cell160) (Route.bc cell160)))
private theorem cell162 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc cell66) (Route.bc cell66)))
private theorem cell163 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab cell17)) (Route.ab cell81))
private theorem cell164 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab cell62)) (Route.bc cell163))
private theorem cell165 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab cell38)) (Route.bc (Route.ab cell164)))
private theorem cell166 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab cell38)) cell165)
private theorem cell167 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab cell162)) (Route.bc (Route.ab cell166))))
private theorem cell168 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc cell87) (Route.bc cell87))
private theorem cell169 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 3 3 0 1 6 7 7 5 1 (Route.bc (Route.ab cell168)) (Route.bc (Route.ab cell166))))
private theorem cell170 : Route 4 6 11 2 25 21 0 :=
  (Route.split 4 6 5 6 1 1 12 13 9 12 0 (Route.bc cell167) (Route.bc cell169))
private theorem cell171 : Route 4 11 11 3 48 0 20 :=
  (Route.split 4 11 5 6 1 2 23 25 0 0 20 (Route.bc cell160) (Route.bc cell170))
private theorem cell172 : Route 4 11 21 5 94 0 18 :=
  (Route.split 4 11 10 11 2 3 46 48 0 0 18 (Route.bc cell161) cell171)
private theorem cell173 : Route 8 11 21 10 89 0 36 :=
  (Route.ab (Route.bc (Route.split 11 21 4 4 5 5 0 0 18 18 89 (Route.bc (Route.ab cell172)) (Route.bc (Route.ab cell172)))))
private theorem cell174 : Route 11 15 21 17 0 82 70 :=
  (Route.bc (Route.split 11 21 7 8 7 10 0 0 34 36 82 (Route.bc (Route.ab cell152)) (Route.bc (Route.ab cell173))))
private theorem cell175 : Route 11 21 29 31 0 138 68 :=
  (Route.split 11 21 14 15 14 17 0 0 68 70 68 (Route.bc cell153) (Route.bc cell174))
private theorem cell176 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab cell41)) cell24)
private theorem cell177 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc cell176) (Route.bc cell176)))
private theorem cell178 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 cell40 cell40)
private theorem cell179 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc cell24) cell38)
private theorem cell180 : Route 2 5 6 0 15 0 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 6 9 2 3 0 (Route.bc (Route.ab cell178)) (Route.bc cell179)))
private theorem cell181 : Route 2 5 10 0 25 0 5 :=
  (Route.split 2 5 4 6 0 0 10 15 0 0 5 (Route.bc cell177) cell180)
private theorem cell182 : Route 4 5 10 0 25 0 10 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 0 5 5 25 (Route.bc (Route.ab cell181)) (Route.bc (Route.ab cell181)))))
private theorem cell183 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 cell155 cell155)
private theorem cell184 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab cell6)) (Route.bc (Route.ab (Route.bc cell6))))))
private theorem cell185 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab cell62)) cell184)
private theorem cell186 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc cell3) cell4)
private theorem cell187 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab cell186)) (Route.bc (Route.ab cell186)))))
private theorem cell188 : Route 2 3 10 0 17 2 2 :=
  (Route.split 2 3 5 5 0 0 7 10 2 0 2 cell185 cell187)
private theorem cell189 : Route 2 5 10 0 25 2 4 :=
  (Route.bc (Route.split 2 10 2 3 0 0 8 17 2 2 2 (Route.bc (Route.ab cell183)) (Route.bc cell188)))
private theorem cell190 : Route 4 5 10 0 25 2 9 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 2 5 4 25 (Route.bc (Route.ab cell181)) (Route.bc (Route.ab cell189)))))
private theorem cell191 : Route 5 6 10 0 2 25 14 :=
  (Route.bc (Route.split 5 10 2 4 0 0 0 2 5 9 25 (Route.bc (Route.ab cell181)) (Route.bc (Route.ab cell190))))
private theorem cell192 : Route 5 10 10 0 2 24 25 :=
  (Route.split 5 10 4 6 0 0 0 2 10 14 25 (Route.bc (Route.ab cell182)) (Route.bc cell191))
private theorem cell193 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 cell142 cell66)
private theorem cell194 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 cell41 cell23)
private theorem cell195 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 5 6 1 0 0 1 4 5 1 cell194 cell66)
private theorem cell196 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 1 1 2 1 9 (Route.bc cell193) (Route.bc cell195)))
private theorem cell197 : Route 2 6 11 1 3 9 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 1 2 2 3 9 (Route.bc cell193) (Route.bc cell196)))
private theorem cell198 : Route 2 10 11 2 5 8 8 :=
  (Route.bc (Route.split 2 11 4 6 1 1 2 3 3 5 8 (Route.bc cell196) (Route.bc cell197)))
private theorem cell199 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 cell59 cell179)
private theorem cell200 : Route 3 4 11 0 2 15 6 :=
  (Route.bc (Route.split 3 11 2 2 0 0 1 1 3 3 15 (Route.bc (Route.ab cell199)) (Route.bc (Route.ab cell199))))
private theorem cell201 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab cell58)) (Route.bc (Route.ab cell58))))
private theorem cell202 : Route 3 4 11 3 1 12 3 :=
  (Route.split 3 4 5 6 2 1 0 1 5 7 3 cell201 cell166)
private theorem cell203 : Route 3 6 11 3 2 12 6 :=
  (Route.bc (Route.split 3 11 2 4 0 3 1 1 3 3 12 (Route.bc (Route.ab cell199)) (Route.bc cell202)))
private theorem cell204 : Route 3 10 11 3 4 12 12 :=
  (Route.bc (Route.split 3 11 4 6 0 3 2 2 6 6 12 (Route.bc cell200) (Route.bc cell203)))
private theorem cell205 : Route 5 10 11 5 2 20 20 :=
  (Route.ab (Route.bc (Route.split 10 11 2 3 2 3 8 12 8 12 2 (Route.bc (Route.ab cell198)) (Route.bc (Route.ab cell204)))))
private theorem cell206 : Route 5 10 21 5 4 44 20 :=
  (Route.split 5 10 10 11 0 5 2 2 24 20 20 cell192 cell205)
private theorem cell207 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab cell38)) (Route.bc (Route.ab cell38)))
private theorem cell208 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 cell207 cell166)
private theorem cell209 : Route 3 4 6 0 0 9 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 0 3 3 9 (Route.bc (Route.ab cell179)) (Route.bc (Route.ab cell179))))
private theorem cell210 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 cell184 cell14)
private theorem cell211 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 0 2 3 9 (Route.bc (Route.ab cell210)) (Route.bc (Route.ab cell179))))
private theorem cell212 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab cell179)) (Route.bc cell211))
private theorem cell213 : Route 3 6 10 0 2 14 9 :=
  (Route.split 3 6 4 6 0 0 0 2 6 8 9 (Route.bc cell209) cell212)
private theorem cell214 : Route 3 10 10 1 3 13 14 :=
  (Route.bc (Route.split 3 10 4 6 1 0 1 2 5 9 13 (Route.bc cell208) (Route.bc cell213)))
private theorem cell215 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab cell6)) (Route.bc (Route.ab cell25))))
private theorem cell216 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab cell86)) (Route.bc cell215))
private theorem cell217 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab cell86)) (Route.bc cell15))
private theorem cell218 : Route 3 3 10 0 1 19 3 :=
  (Route.split 3 3 5 5 0 0 1 0 9 10 3 cell216 cell217)
private theorem cell219 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab cell14)) (Route.bc (Route.ab cell14)))
private theorem cell220 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc cell24) (Route.bc cell23))
private theorem cell221 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc cell62) (Route.bc cell62))
private theorem cell222 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab cell220)) (Route.bc (Route.ab cell221))))
private theorem cell223 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc cell219) (Route.bc cell222))
private theorem cell224 : Route 3 4 10 1 1 18 3 :=
  (Route.split 3 4 3 7 0 1 0 1 6 12 3 (Route.bc cell219) cell223)
private theorem cell225 : Route 3 7 10 1 2 18 6 :=
  (Route.bc (Route.split 3 10 3 4 0 1 1 1 3 3 18 (Route.bc cell218) (Route.bc cell224)))
private theorem cell226 : Route 3 10 10 1 3 9 18 :=
  (Route.split 3 10 3 7 0 1 1 2 3 6 18 (Route.bc cell218) (Route.bc cell225))
private theorem cell227 : Route 6 10 10 2 2 22 32 :=
  (Route.ab (Route.bc (Route.split 10 10 3 3 1 1 13 9 14 18 2 (Route.bc (Route.ab cell214)) (Route.bc (Route.ab cell226)))))
private theorem cell228 : Route 3 10 11 2 3 9 17 :=
  (Route.split 3 10 4 7 1 1 1 2 3 6 17 (Route.bc cell224) (Route.bc cell225))
private theorem cell229 : Route 3 6 11 0 3 15 9 :=
  (Route.bc (Route.split 3 11 2 4 0 0 1 2 3 6 15 (Route.bc (Route.ab cell199)) (Route.bc cell200)))
private theorem cell230 : Route 3 10 11 0 5 15 15 :=
  (Route.bc (Route.split 3 11 4 6 0 0 2 3 6 9 15 (Route.bc cell200) (Route.bc cell229)))
private theorem cell231 : Route 6 10 11 2 3 24 32 :=
  (Route.ab (Route.bc (Route.split 10 11 3 3 2 0 9 15 17 15 3 (Route.bc (Route.ab cell228)) (Route.bc (Route.ab cell230)))))
private theorem cell232 : Route 6 10 21 4 5 46 30 :=
  (Route.split 6 10 10 11 2 2 2 3 22 24 30 cell227 cell231)
private theorem cell233 : Route 10 11 21 9 90 0 50 :=
  (Route.bc (Route.split 10 21 5 6 5 4 44 46 20 30 0 (Route.bc (Route.ab cell206)) (Route.bc (Route.ab cell232))))
private theorem cell234 : Route 11 17 21 16 0 83 84 :=
  (Route.bc (Route.split 11 21 7 10 7 9 0 0 34 50 83 (Route.bc (Route.ab cell152)) (Route.bc (Route.ab cell233))))
private theorem cell235 : Route 11 21 31 30 0 152 69 :=
  (Route.split 11 21 14 17 14 16 0 0 68 84 69 (Route.bc cell153) (Route.bc cell234))
private theorem cell236 : Route 11 21 60 61 0 290 38 :=
  (Route.split 11 21 29 31 31 30 0 0 138 152 38 cell175 cell235)
theorem route120_3 : Route 11 60 21 61 0 38 290 := (Route.bc cell236)
#print axioms route120_3
private theorem cell237 : Route 2 3 6 0 0 6 3 :=
  (Route.split 2 3 3 3 0 0 0 0 3 3 3 cell13 cell13)
private theorem cell238 : Route 2 3 12 0 0 12 3 :=
  (Route.split 2 3 6 6 0 0 0 0 6 6 3 cell237 cell237)
private theorem cell239 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc cell40) (Route.bc cell24))
private theorem cell240 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 cell13 cell239)
private theorem cell241 : Route 2 3 13 0 3 11 3 :=
  (Route.split 2 3 6 7 0 0 0 3 6 5 3 cell237 cell240)
private theorem cell242 : Route 2 3 25 0 3 23 3 :=
  (Route.split 2 3 12 13 0 0 0 3 12 11 3 cell238 cell241)
private theorem cell243 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 6 6 0 0 1 0 5 6 2 cell66 cell178)
private theorem cell244 : Route 2 4 12 0 2 11 4 :=
  (Route.bc (Route.split 2 12 2 2 0 0 1 1 2 2 11 (Route.bc cell243) (Route.bc cell243)))
private theorem cell245 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 cell41 cell81)
private theorem cell246 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 cell40 cell245)
private theorem cell247 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 1 0 5 6 1 cell66 cell246)
private theorem cell248 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 cell17 cell17)
private theorem cell249 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 cell18 cell248)
private theorem cell250 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab cell249)) (Route.bc (Route.ab cell249))))
private theorem cell251 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 1 0 5 7 2 cell66 cell250)
private theorem cell252 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 1 0 1 1 1 2 11 (Route.bc cell247) (Route.bc cell251)))
private theorem cell253 : Route 2 4 25 1 4 22 3 :=
  (Route.split 2 4 12 13 0 1 2 2 11 11 3 cell244 cell252)
private theorem cell254 : Route 2 7 25 1 7 22 6 :=
  (Route.bc (Route.split 2 25 3 4 0 1 3 4 3 3 22 (Route.bc cell242) (Route.bc cell253)))
private theorem cell255 : Route 4 7 25 2 6 44 12 :=
  (Route.ab (Route.bc (Route.split 7 25 2 2 1 1 22 22 6 6 6 (Route.bc (Route.ab cell254)) (Route.bc (Route.ab cell254)))))
private theorem cell256 : Route 6 7 25 3 5 66 18 :=
  (Route.ab (Route.bc (Route.split 7 25 2 4 1 2 22 44 6 12 5 (Route.bc (Route.ab cell254)) (Route.bc (Route.ab cell255)))))
private theorem cell257 : Route 2 2 25 0 2 23 2 :=
  (Route.split 2 2 12 13 0 0 1 1 11 12 2 cell243 cell251)
private theorem cell258 : Route 2 4 25 0 4 23 4 :=
  (Route.bc (Route.split 2 25 2 2 0 0 2 2 2 2 23 (Route.bc cell257) (Route.bc cell257)))
private theorem cell259 : Route 2 8 25 1 8 22 7 :=
  (Route.bc (Route.split 2 25 4 4 1 0 4 4 3 4 22 (Route.bc cell253) (Route.bc cell258)))
private theorem cell260 : Route 4 8 25 2 7 44 14 :=
  (Route.ab (Route.bc (Route.split 8 25 2 2 1 1 22 22 7 7 7 (Route.bc (Route.ab cell259)) (Route.bc (Route.ab cell259)))))
private theorem cell261 : Route 6 8 25 3 6 66 21 :=
  (Route.ab (Route.bc (Route.split 8 25 2 4 1 2 22 44 7 14 6 (Route.bc (Route.ab cell259)) (Route.bc (Route.ab cell260)))))
private theorem cell262 : Route 6 15 25 6 11 63 39 :=
  (Route.bc (Route.split 6 25 7 8 3 3 5 6 18 21 63 (Route.bc cell256) (Route.bc cell261)))
private theorem cell263 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab cell56)) (Route.bc (Route.ab cell56)))))
private theorem cell264 : Route 5 6 7 0 21 0 15 :=
  (Route.split 5 6 3 4 0 0 9 12 0 0 15 (Route.bc (Route.ab cell129)) (Route.bc (Route.ab cell263)))
private theorem cell265 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab cell59)) (Route.bc (Route.ab cell59))))
private theorem cell266 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc cell5) (Route.bc cell5))
private theorem cell267 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab cell266)) (Route.bc (Route.ab cell220))))
private theorem cell268 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab cell221)) (Route.bc cell267))
private theorem cell269 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 0 1 6 8 6 3 1 (Route.bc (Route.ab cell265)) (Route.bc (Route.ab cell268)))
private theorem cell270 : Route 5 6 8 1 21 1 14 :=
  (Route.split 5 6 4 4 1 0 9 12 1 0 14 (Route.bc (Route.ab cell269)) (Route.bc (Route.ab cell263)))
private theorem cell271 : Route 5 6 15 1 42 1 14 :=
  (Route.split 5 6 7 8 0 1 21 21 0 1 14 cell264 cell270)
private theorem cell272 : Route 1 6 7 0 21 0 3 :=
  (Route.split 1 6 3 4 0 0 9 12 0 0 3 (Route.bc cell7) (Route.bc cell79))
private theorem cell273 : Route 2 6 7 0 21 0 6 :=
  (Route.ab (Route.bc (Route.split 6 7 1 1 0 0 0 0 3 3 21 (Route.bc (Route.ab cell272)) (Route.bc (Route.ab cell272)))))
private theorem cell274 : Route 4 6 7 0 21 0 12 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 0 0 0 0 6 6 21 (Route.bc (Route.ab cell273)) (Route.bc (Route.ab cell273)))))
private theorem cell275 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab cell127)) (Route.bc (Route.ab cell127))))
private theorem cell276 : Route 3 6 7 0 21 0 9 :=
  (Route.split 3 6 3 4 0 0 9 12 0 0 9 (Route.bc cell128) (Route.bc cell275))
private theorem cell277 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc cell25) (Route.bc cell57))
private theorem cell278 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab cell5)) (Route.bc cell163))
private theorem cell279 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab cell62)) cell278)
private theorem cell280 : Route 2 5 6 1 14 3 1 :=
  (Route.split 2 5 3 3 1 0 7 7 1 2 1 (Route.bc cell279) (Route.bc cell185))
private theorem cell281 : Route 3 5 6 1 14 6 1 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 1 3 3 0 1 14 (Route.bc (Route.ab cell53)) (Route.bc (Route.ab cell280)))))
private theorem cell282 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab cell277)) (Route.bc cell281))
private theorem cell283 : Route 6 6 7 2 1 19 14 :=
  (Route.bc (Route.split 6 7 3 3 0 2 0 1 9 5 19 (Route.bc (Route.ab cell276)) (Route.bc (Route.ab cell282))))
private theorem cell284 : Route 6 7 10 2 1 26 19 :=
  (Route.split 6 7 4 6 0 2 0 1 12 14 19 (Route.bc (Route.ab cell274)) (Route.bc cell283))
private theorem cell285 : Route 6 7 15 2 1 41 19 :=
  (Route.split 6 7 5 10 0 2 0 1 15 26 19 (Route.bc (Route.ab cell264)) cell284)
private theorem cell286 : Route 6 12 15 3 2 40 33 :=
  (Route.bc (Route.split 6 15 5 7 1 2 1 1 14 19 40 (Route.bc (Route.ab cell271)) (Route.bc cell285)))
private theorem cell287 : Route 3 3 5 0 0 5 6 :=
  (Route.split 3 3 2 3 0 0 0 0 2 3 6 (Route.bc (Route.ab cell14)) cell15)
private theorem cell288 : Route 3 5 6 0 0 12 5 :=
  (Route.split 3 5 3 3 0 0 0 0 6 6 5 (Route.bc cell287) (Route.bc cell287))
private theorem cell289 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc cell5) cell6)
private theorem cell290 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab cell289)) (Route.bc (Route.ab cell289)))))
private theorem cell291 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc cell23) cell57)
private theorem cell292 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab cell290)) (Route.bc (Route.ab cell291))))
private theorem cell293 : Route 3 5 6 2 1 9 3 :=
  (Route.split 3 5 2 4 0 2 0 1 4 5 3 (Route.bc (Route.ab cell290)) (Route.bc cell292))
private theorem cell294 : Route 3 5 9 2 1 15 3 :=
  (Route.split 3 5 3 6 0 2 0 1 6 9 3 (Route.bc cell287) cell293)
private theorem cell295 : Route 3 5 15 2 1 27 3 :=
  (Route.split 3 5 6 9 0 2 0 1 12 15 3 cell288 cell294)
private theorem cell296 : Route 1 3 4 0 8 0 1 :=
  (Route.split 1 3 2 2 0 0 4 4 0 0 1 (Route.bc cell3) (Route.bc cell3))
private theorem cell297 : Route 1 3 7 0 14 0 1 :=
  (Route.split 1 3 3 4 0 0 6 8 0 0 1 cell4 cell296)
private theorem cell298 : Route 2 3 7 0 14 0 2 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 0 0 1 1 14 (Route.bc (Route.ab cell297)) (Route.bc (Route.ab cell297)))))
private theorem cell299 : Route 3 4 7 0 0 14 4 :=
  (Route.bc (Route.split 3 7 2 2 0 0 0 0 2 2 14 (Route.bc (Route.ab cell298)) (Route.bc (Route.ab cell298))))
private theorem cell300 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab cell221)) (Route.bc (Route.ab cell221))))
private theorem cell301 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc cell300) (Route.bc cell222))
private theorem cell302 : Route 3 4 15 1 1 28 3 :=
  (Route.split 3 4 7 8 0 1 0 1 14 14 3 cell299 cell301)
private theorem cell303 : Route 3 4 6 0 2 12 3 :=
  (Route.split 3 4 3 3 0 0 1 1 6 6 3 (Route.bc cell89) (Route.bc cell89))
private theorem cell304 : Route 1 2 6 0 2 5 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 1 1 0 0 5 (Route.bc cell99) (Route.bc cell99)))
private theorem cell305 : Route 1 4 6 0 4 5 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 2 2 0 0 5 (Route.bc cell304) (Route.bc cell304)))
private theorem cell306 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 cell42 cell81)
private theorem cell307 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc cell306) (Route.bc cell43)))
private theorem cell308 : Route 2 4 6 1 3 5 2 :=
  (Route.split 2 4 2 4 0 1 1 2 2 3 2 (Route.bc cell43) (Route.bc cell307))
private theorem cell309 : Route 3 4 6 1 3 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 5 5 0 2 3 (Route.bc (Route.ab cell305)) (Route.bc (Route.ab cell308)))))
private theorem cell310 : Route 3 4 9 1 4 16 2 :=
  (Route.split 3 4 3 6 0 1 1 3 6 10 2 (Route.bc cell89) cell309)
private theorem cell311 : Route 3 4 15 1 6 28 2 :=
  (Route.split 3 4 6 9 0 1 2 4 12 16 2 cell303 cell310)
private theorem cell312 : Route 3 8 15 2 7 27 5 :=
  (Route.bc (Route.split 3 15 4 4 1 1 1 6 3 2 27 (Route.bc cell302) (Route.bc cell311)))
private theorem cell313 : Route 3 13 15 4 8 25 8 :=
  (Route.bc (Route.split 3 15 5 8 2 2 1 7 3 5 25 (Route.bc cell295) (Route.bc cell312)))
private theorem cell314 : Route 3 3 7 0 1 6 6 :=
  (Route.split 3 3 3 4 0 0 0 1 3 3 6 cell15 cell89)
private theorem cell315 : Route 3 6 7 0 2 6 12 :=
  (Route.bc (Route.split 3 7 3 3 0 0 1 1 6 6 6 (Route.bc cell314) (Route.bc cell314)))
private theorem cell316 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab cell4)) (Route.bc (Route.ab cell88)))
private theorem cell317 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 cell9 cell1)
private theorem cell318 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc cell317) (Route.bc cell317)))
private theorem cell319 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc cell317) (Route.bc cell318)))
private theorem cell320 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc cell65) (Route.bc cell163))
private theorem cell321 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab cell319)) (Route.bc (Route.ab cell320)))))
private theorem cell322 : Route 3 3 7 1 3 12 1 :=
  (Route.split 3 3 3 4 0 1 1 2 6 6 1 (Route.bc cell316) cell321)
private theorem cell323 : Route 3 7 7 2 4 4 11 :=
  (Route.split 3 7 3 4 1 1 3 1 1 3 11 (Route.bc cell322) (Route.bc cell223))
private theorem cell324 : Route 3 7 13 2 6 23 4 :=
  (Route.split 3 7 6 7 0 2 2 4 12 11 4 (Route.bc cell315) (Route.bc cell323))
private theorem cell325 : Route 3 4 6 0 0 12 4 :=
  (Route.split 3 4 3 3 0 0 0 0 6 6 4 (Route.bc cell219) (Route.bc cell219))
private theorem cell326 : Route 3 4 13 1 1 24 3 :=
  (Route.split 3 4 6 7 0 1 0 1 12 12 3 cell325 cell223)
private theorem cell327 : Route 3 8 13 2 2 23 6 :=
  (Route.bc (Route.split 3 13 4 4 1 1 1 1 3 3 23 (Route.bc cell326) (Route.bc cell326)))
private theorem cell328 : Route 3 13 15 4 8 10 21 :=
  (Route.split 3 13 7 8 2 2 6 2 4 6 21 (Route.bc cell324) (Route.bc cell327))
private theorem cell329 : Route 6 13 15 8 4 35 29 :=
  (Route.ab (Route.bc (Route.split 13 15 3 3 4 4 25 10 8 21 4 (Route.bc (Route.ab cell313)) (Route.bc (Route.ab cell328)))))
private theorem cell330 : Route 6 15 25 11 6 62 32 :=
  (Route.split 6 15 12 13 3 8 2 4 33 29 32 (Route.bc cell286) (Route.bc cell329))
private theorem cell331 : Route 12 15 25 17 0 125 71 :=
  (Route.ab (Route.bc (Route.split 15 25 6 6 6 11 63 62 39 32 0 (Route.bc (Route.ab cell262)) (Route.bc (Route.ab cell330)))))
private theorem cell332 : Route 12 15 50 34 0 250 54 :=
  (Route.split 12 15 25 25 17 17 0 0 125 125 54 cell331 cell331)
private theorem cell333 : Route 12 30 50 68 0 216 108 :=
  (Route.bc (Route.split 12 50 15 15 34 34 0 0 54 54 216 (Route.bc cell332) (Route.bc cell332)))
private theorem cell334 : Route 4 4 25 2 3 44 6 :=
  (Route.ab (Route.bc (Route.split 4 25 2 2 1 1 22 22 3 3 3 (Route.bc (Route.ab cell253)) (Route.bc (Route.ab cell253)))))
private theorem cell335 : Route 4 6 25 3 66 2 9 :=
  (Route.bc (Route.split 4 25 2 4 1 2 22 44 3 6 2 (Route.bc (Route.ab cell253)) (Route.bc (Route.ab cell334))))
private theorem cell336 : Route 6 8 25 6 4 63 18 :=
  (Route.bc (Route.split 6 25 4 4 3 3 2 2 9 9 63 (Route.bc (Route.ab cell335)) (Route.bc (Route.ab cell335))))
private theorem cell337 : Route 6 15 25 9 9 60 36 :=
  (Route.bc (Route.split 6 25 7 8 3 6 5 4 18 18 60 (Route.bc cell256) (Route.bc cell336)))
private theorem cell338 : Route 2 2 15 0 1 14 2 :=
  (Route.split 2 2 6 9 0 0 0 1 6 8 2 cell178 cell143)
private theorem cell339 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 1 0 3 4 1 cell43 cell194)
private theorem cell340 : Route 2 2 15 1 1 13 1 :=
  (Route.split 2 2 6 9 0 1 0 1 6 7 1 cell178 cell339)
private theorem cell341 : Route 2 4 15 1 2 13 3 :=
  (Route.bc (Route.split 2 15 2 2 1 0 1 1 1 2 13 (Route.bc cell340) (Route.bc cell338)))
private theorem cell342 : Route 2 6 15 1 3 13 5 :=
  (Route.bc (Route.split 2 15 2 4 0 1 1 2 2 3 13 (Route.bc cell338) (Route.bc cell341)))
private theorem cell343 : Route 2 4 15 0 2 14 4 :=
  (Route.bc (Route.split 2 15 2 2 0 0 1 1 2 2 14 (Route.bc cell338) (Route.bc cell338)))
private theorem cell344 : Route 2 6 15 0 3 14 6 :=
  (Route.bc (Route.split 2 15 2 4 0 0 1 2 2 4 14 (Route.bc cell338) (Route.bc cell343)))
private theorem cell345 : Route 2 12 15 1 6 13 11 :=
  (Route.bc (Route.split 2 15 6 6 1 0 3 3 5 6 13 (Route.bc cell342) (Route.bc cell344)))
private theorem cell346 : Route 4 12 15 2 5 26 22 :=
  (Route.ab (Route.bc (Route.split 12 15 2 2 1 1 13 13 11 11 5 (Route.bc (Route.ab cell345)) (Route.bc (Route.ab cell345)))))
private theorem cell347 : Route 6 12 15 3 4 39 33 :=
  (Route.ab (Route.bc (Route.split 12 15 2 4 1 2 13 26 11 22 4 (Route.bc (Route.ab cell345)) (Route.bc (Route.ab cell346)))))
private theorem cell348 : Route 3 6 6 0 18 0 9 :=
  (Route.split 3 6 3 3 0 0 9 9 0 0 9 (Route.bc cell128) (Route.bc cell128))
private theorem cell349 : Route 2 6 6 0 18 0 6 :=
  (Route.split 2 6 3 3 0 0 9 9 0 0 6 (Route.bc cell127) (Route.bc cell127))
private theorem cell350 : Route 4 6 6 0 18 1 11 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 1 0 5 6 18 (Route.bc (Route.ab cell72)) (Route.bc (Route.ab cell349)))))
private theorem cell351 : Route 6 6 7 0 1 20 18 :=
  (Route.split 6 6 3 4 0 0 0 1 9 11 18 (Route.bc (Route.ab cell348)) (Route.bc (Route.ab cell350)))
private theorem cell352 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc cell15) cell87)
private theorem cell353 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc cell352) (Route.bc cell223))
private theorem cell354 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 12 6 6 12 1 (Route.bc (Route.ab (Route.bc cell353))) (Route.bc (Route.ab cell353)))))
private theorem cell355 : Route 6 7 13 2 2 36 18 :=
  (Route.split 6 7 6 7 0 2 1 1 18 18 18 (Route.bc cell351) cell354)
private theorem cell356 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 7 5 5 1 (Route.bc (Route.ab cell211)) (Route.bc (Route.ab cell166))))
private theorem cell357 : Route 6 6 8 2 2 20 15 :=
  (Route.split 6 6 4 4 1 1 1 1 10 10 15 (Route.bc (Route.ab cell356)) (Route.bc (Route.ab cell356)))
private theorem cell358 : Route 2 2 6 0 6 6 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab cell52)) (Route.bc (Route.ab cell52))))
private theorem cell359 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc cell42) cell82)
private theorem cell360 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc cell358) (Route.bc cell359)))
private theorem cell361 : Route 2 6 8 1 21 0 5 :=
  (Route.split 2 6 4 4 1 0 9 12 0 0 5 (Route.bc cell360) (Route.bc cell158))
private theorem cell362 : Route 6 7 8 2 1 20 19 :=
  (Route.bc (Route.split 6 8 2 5 1 1 0 1 5 14 20 (Route.bc (Route.ab cell361)) (Route.bc (Route.ab cell270))))
private theorem cell363 : Route 6 8 13 4 3 34 18 :=
  (Route.split 6 8 6 7 2 2 2 1 15 19 18 (Route.bc cell357) (Route.bc cell362))
private theorem cell364 : Route 6 13 15 6 5 36 32 :=
  (Route.split 6 13 7 8 2 4 2 3 18 18 32 (Route.bc cell355) (Route.bc cell363))
private theorem cell365 : Route 6 15 25 9 9 65 33 :=
  (Route.split 6 15 12 13 3 6 4 5 33 32 33 (Route.bc cell347) (Route.bc cell364))
private theorem cell366 : Route 12 15 25 18 0 125 69 :=
  (Route.ab (Route.bc (Route.split 15 25 6 6 9 9 60 65 36 33 0 (Route.bc (Route.ab cell337)) (Route.bc (Route.ab cell365)))))
private theorem cell367 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc cell215))) (Route.bc (Route.ab cell215)))
private theorem cell368 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc cell367) (Route.bc cell85))
private theorem cell369 : Route 6 6 7 2 2 18 14 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 1 7 7 18 (Route.bc (Route.ab cell368)) (Route.bc (Route.ab cell368))))
private theorem cell370 : Route 6 7 12 2 3 32 18 :=
  (Route.split 6 7 6 6 2 0 2 1 14 18 18 (Route.bc cell369) (Route.bc cell351))
private theorem cell371 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab cell316)) (Route.bc (Route.ab (Route.bc cell215))))
private theorem cell372 : Route 3 6 6 0 16 1 9 :=
  (Route.split 3 6 3 3 0 0 9 7 0 1 9 (Route.bc cell128) (Route.bc cell371))
private theorem cell373 : Route 3 6 12 0 34 1 9 :=
  (Route.split 3 6 6 6 0 0 16 18 1 0 9 cell372 cell348)
private theorem cell374 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc cell7) (Route.bc cell7))
private theorem cell375 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab cell374)) (Route.bc (Route.ab cell72)))))
private theorem cell376 : Route 5 6 6 0 18 1 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 0 1 6 8 18 (Route.bc (Route.ab cell349)) (Route.bc (Route.ab cell375)))))
private theorem cell377 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc cell155) (Route.bc cell155)))
private theorem cell378 : Route 2 5 6 0 3 6 4 :=
  (Route.split 2 5 2 4 0 0 1 2 2 4 4 (Route.bc cell155) (Route.bc cell377))
private theorem cell379 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab cell66)) (Route.bc (Route.ab cell66))))
private theorem cell380 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab cell13)) (Route.bc (Route.ab cell13)))
private theorem cell381 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab cell31)) (Route.bc (Route.ab cell164))))
private theorem cell382 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc cell380) (Route.bc cell381))
private theorem cell383 : Route 4 5 6 1 2 9 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 1 4 5 9 (Route.bc (Route.ab cell379)) (Route.bc (Route.ab cell382))))
private theorem cell384 : Route 5 6 6 1 15 2 13 :=
  (Route.bc (Route.split 5 6 2 4 0 1 6 9 4 9 2 (Route.bc (Route.ab cell378)) (Route.bc (Route.ab cell383))))
private theorem cell385 : Route 5 6 12 1 33 3 13 :=
  (Route.split 5 6 6 6 0 1 18 15 1 2 13 cell376 cell384)
private theorem cell386 : Route 6 8 12 1 4 33 22 :=
  (Route.bc (Route.split 6 12 3 5 0 1 1 3 9 13 33 (Route.bc (Route.ab cell373)) (Route.bc (Route.ab cell385))))
private theorem cell387 : Route 6 12 15 3 7 40 31 :=
  (Route.split 6 12 7 8 2 1 3 4 18 22 31 (Route.bc cell370) (Route.bc cell386))
private theorem cell388 : Route 6 7 13 2 1 35 19 :=
  (Route.split 6 7 5 8 0 2 0 1 15 20 19 (Route.bc (Route.ab cell264)) cell362)
private theorem cell389 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab cell86)) (Route.bc (Route.ab cell86)))
private theorem cell390 : Route 3 3 8 0 1 15 3 :=
  (Route.split 3 3 4 4 0 0 1 0 7 8 3 cell87 cell389)
private theorem cell391 : Route 3 3 8 0 1 7 6 :=
  (Route.split 3 3 4 4 0 0 0 1 4 3 6 cell219 cell89)
private theorem cell392 : Route 3 6 8 0 22 1 9 :=
  (Route.bc (Route.split 3 8 3 3 0 0 15 7 3 6 1 (Route.bc (Route.ab cell390)) (Route.bc (Route.ab cell391))))
private theorem cell393 : Route 2 4 6 0 11 5 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 4 0 1 5 (Route.bc (Route.ab cell63)) (Route.bc cell114)))
private theorem cell394 : Route 2 6 8 0 22 2 5 :=
  (Route.split 2 6 4 4 0 0 11 11 1 1 5 (Route.bc cell393) (Route.bc cell393))
private theorem cell395 : Route 4 6 8 1 21 2 10 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 0 0 2 5 5 21 (Route.bc (Route.ab cell361)) (Route.bc (Route.ab cell394)))))
private theorem cell396 : Route 6 7 8 1 3 21 19 :=
  (Route.bc (Route.split 6 8 3 4 0 1 1 2 9 10 21 (Route.bc (Route.ab cell392)) (Route.bc (Route.ab cell395))))
private theorem cell397 : Route 6 8 13 3 5 34 19 :=
  (Route.split 6 8 6 7 2 1 2 3 15 19 19 (Route.bc cell357) (Route.bc cell396))
private theorem cell398 : Route 6 13 15 5 6 38 32 :=
  (Route.split 6 13 7 8 2 3 1 5 19 19 32 (Route.bc cell388) (Route.bc cell397))
private theorem cell399 : Route 6 15 25 8 13 63 35 :=
  (Route.split 6 15 12 13 3 5 7 6 31 32 35 (Route.bc cell387) (Route.bc cell398))
private theorem cell400 : Route 6 6 7 0 0 21 18 :=
  (Route.bc (Route.split 6 7 3 3 0 0 0 0 9 9 21 (Route.bc (Route.ab cell276)) (Route.bc (Route.ab cell276))))
private theorem cell401 : Route 6 7 12 2 1 32 19 :=
  (Route.split 6 7 6 6 0 2 0 1 18 14 19 (Route.bc cell400) (Route.bc cell283))
private theorem cell402 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 1 0 7 9 0 0 11 (Route.bc (Route.ab cell85)) (Route.bc (Route.ab cell275)))
private theorem cell403 : Route 6 6 8 2 1 21 15 :=
  (Route.split 6 6 4 4 1 1 0 1 11 10 15 (Route.bc (Route.ab cell402)) (Route.bc (Route.ab cell356)))
private theorem cell404 : Route 6 8 12 4 2 30 19 :=
  (Route.split 6 8 6 6 2 2 1 1 15 15 19 (Route.bc cell403) (Route.bc cell403))
private theorem cell405 : Route 6 12 15 6 3 38 28 :=
  (Route.split 6 12 7 8 2 4 1 2 19 19 28 (Route.bc cell401) (Route.bc cell404))
private theorem cell406 : Route 6 7 13 4 3 32 16 :=
  (Route.split 6 7 6 7 2 2 2 1 14 18 16 (Route.bc cell369) cell354)
private theorem cell407 : Route 2 4 13 0 2 12 4 :=
  (Route.bc (Route.split 2 13 2 2 0 0 1 1 2 2 12 (Route.bc cell251) (Route.bc cell251)))
private theorem cell408 : Route 2 8 13 1 4 11 7 :=
  (Route.bc (Route.split 2 13 4 4 0 1 2 2 4 3 11 (Route.bc cell407) (Route.bc cell252)))
private theorem cell409 : Route 4 8 13 2 3 22 14 :=
  (Route.ab (Route.bc (Route.split 8 13 2 2 1 1 11 11 7 7 3 (Route.bc (Route.ab cell408)) (Route.bc (Route.ab cell408)))))
private theorem cell410 : Route 6 8 13 3 2 33 21 :=
  (Route.ab (Route.bc (Route.split 8 13 2 4 1 2 11 22 7 14 2 (Route.bc (Route.ab cell408)) (Route.bc (Route.ab cell409)))))
private theorem cell411 : Route 6 13 15 7 5 37 29 :=
  (Route.split 6 13 7 8 4 3 3 2 16 21 29 (Route.bc cell406) (Route.bc cell410))
private theorem cell412 : Route 6 15 25 13 8 57 31 :=
  (Route.split 6 15 12 13 6 7 3 5 28 29 31 (Route.bc cell405) (Route.bc cell411))
private theorem cell413 : Route 12 15 25 21 0 120 66 :=
  (Route.ab (Route.bc (Route.split 15 25 6 6 8 13 63 57 35 31 0 (Route.bc (Route.ab cell399)) (Route.bc (Route.ab cell412)))))
private theorem cell414 : Route 12 15 50 39 0 245 48 :=
  (Route.split 12 15 25 25 18 21 0 0 125 120 48 cell366 cell413)
private theorem cell415 : Route 12 30 50 73 0 211 102 :=
  (Route.bc (Route.split 12 50 15 15 34 39 0 0 54 48 211 (Route.bc cell332) (Route.bc cell414)))
private theorem cell416 : Route 12 50 60 141 0 210 143 :=
  (Route.split 12 50 30 30 68 73 0 0 108 102 143 (Route.bc cell333) (Route.bc cell415))
private theorem cell417 : Route 6 15 50 19 19 125 24 :=
  (Route.split 6 15 25 25 8 11 13 6 63 62 24 cell399 cell330)
private theorem cell418 : Route 6 30 50 38 38 106 48 :=
  (Route.bc (Route.split 6 50 15 15 19 19 19 19 24 24 106 (Route.bc cell417) (Route.bc cell417)))
private theorem cell419 : Route 2 6 6 0 0 6 6 :=
  (Route.split 2 6 3 3 0 0 0 0 3 3 6 (Route.bc cell237) (Route.bc cell237))
private theorem cell420 : Route 2 6 6 0 3 5 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 1 2 2 4 5 (Route.bc cell66) (Route.bc cell162)))
private theorem cell421 : Route 2 6 12 0 3 11 6 :=
  (Route.split 2 6 6 6 0 0 0 3 6 5 6 cell419 cell420)
private theorem cell422 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 cell65 cell23)
private theorem cell423 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 0 1 0 1 6 4 1 cell178 cell422)
private theorem cell424 : Route 2 4 12 1 2 10 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 1 1 2 1 10 (Route.bc cell243) (Route.bc cell423)))
private theorem cell425 : Route 2 8 12 1 4 10 7 :=
  (Route.bc (Route.split 2 12 4 4 1 0 2 2 3 4 10 (Route.bc cell424) (Route.bc cell244)))
private theorem cell426 : Route 2 12 14 1 7 13 10 :=
  (Route.split 2 12 6 8 0 1 3 4 6 7 10 (Route.bc cell421) (Route.bc cell425))
private theorem cell427 : Route 4 12 14 2 6 26 20 :=
  (Route.ab (Route.bc (Route.split 12 14 2 2 1 1 13 13 10 10 6 (Route.bc (Route.ab cell426)) (Route.bc (Route.ab cell426)))))
private theorem cell428 : Route 6 12 14 3 5 39 30 :=
  (Route.ab (Route.bc (Route.split 12 14 2 4 1 2 13 26 10 20 5 (Route.bc (Route.ab cell426)) (Route.bc (Route.ab cell427)))))
private theorem cell429 : Route 3 6 8 0 0 12 9 :=
  (Route.split 3 6 4 4 0 0 0 0 6 6 9 (Route.bc cell209) (Route.bc cell209))
private theorem cell430 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 cell38 cell38)
private theorem cell431 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc cell65) (Route.bc (Route.ab cell62)))
private theorem cell432 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab cell431)) (Route.bc (Route.ab cell431)))
private theorem cell433 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 1 0 1 4 6 5 3 (Route.bc cell222) (Route.bc cell432))
private theorem cell434 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab cell430)) (Route.bc cell433)))
private theorem cell435 : Route 3 8 12 1 5 15 11 :=
  (Route.split 3 8 6 6 0 1 0 5 9 6 11 (Route.bc cell429) (Route.bc cell434))
private theorem cell436 : Route 3 12 16 2 10 22 14 :=
  (Route.split 3 12 8 8 1 1 5 5 11 11 14 (Route.bc cell435) (Route.bc cell435))
private theorem cell437 : Route 3 4 12 1 1 16 5 :=
  (Route.split 3 4 6 6 0 1 0 1 9 7 5 cell209 cell166)
private theorem cell438 : Route 3 8 12 2 2 15 10 :=
  (Route.bc (Route.split 3 12 4 4 1 1 1 1 5 5 15 (Route.bc cell437) (Route.bc cell437)))
private theorem cell439 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab cell431)) (Route.bc cell165))
private theorem cell440 : Route 3 4 12 1 5 16 4 :=
  (Route.split 3 4 6 6 0 1 2 3 9 7 4 cell211 cell439)
private theorem cell441 : Route 3 8 12 2 6 15 9 :=
  (Route.bc (Route.split 3 12 4 4 1 1 1 5 5 4 15 (Route.bc cell437) (Route.bc cell440)))
private theorem cell442 : Route 3 12 16 4 8 19 13 :=
  (Route.split 3 12 8 8 2 2 2 6 10 9 13 (Route.bc cell438) (Route.bc cell441))
private theorem cell443 : Route 6 12 16 6 6 41 27 :=
  (Route.ab (Route.bc (Route.split 12 16 3 3 2 4 22 19 14 13 6 (Route.bc (Route.ab cell436)) (Route.bc (Route.ab cell442)))))
private theorem cell444 : Route 6 12 30 9 11 80 24 :=
  (Route.split 6 12 14 16 3 6 5 6 39 41 24 cell428 cell443)
private theorem cell445 : Route 5 6 6 0 18 0 15 :=
  (Route.split 5 6 3 3 0 0 9 9 0 0 15 (Route.bc (Route.ab cell129)) (Route.bc (Route.ab cell129)))
private theorem cell446 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 3 3 0 1 9 6 0 1 14 (Route.bc (Route.ab cell129)) (Route.bc (Route.ab cell281)))
private theorem cell447 : Route 5 6 12 1 33 1 14 :=
  (Route.split 5 6 6 6 0 1 18 15 0 1 14 cell445 cell446)
private theorem cell448 : Route 6 8 12 1 2 33 23 :=
  (Route.bc (Route.split 6 12 3 5 0 1 1 1 9 14 33 (Route.bc (Route.ab cell373)) (Route.bc (Route.ab cell447))))
private theorem cell449 : Route 6 12 15 3 3 42 31 :=
  (Route.split 6 12 7 8 2 1 1 2 19 23 31 (Route.bc cell401) (Route.bc cell448))
private theorem cell450 : Route 6 12 30 9 6 80 25 :=
  (Route.split 6 12 15 15 3 6 3 3 42 38 25 cell449 cell405)
private theorem cell451 : Route 6 24 30 18 17 71 49 :=
  (Route.bc (Route.split 6 30 12 12 9 9 11 6 24 25 71 (Route.bc cell444) (Route.bc cell450)))
private theorem cell452 : Route 6 6 6 0 1 17 18 :=
  (Route.split 6 6 3 3 0 0 0 1 9 8 18 (Route.bc (Route.ab cell348)) (Route.bc (Route.ab cell375)))
private theorem cell453 : Route 6 6 14 2 2 39 15 :=
  (Route.split 6 6 6 8 0 2 1 1 18 21 15 (Route.bc cell452) cell403)
private theorem cell454 : Route 6 8 14 3 4 38 19 :=
  (Route.split 6 8 7 7 2 1 1 3 19 19 19 (Route.bc cell362) (Route.bc cell396))
private theorem cell455 : Route 6 14 14 5 6 34 36 :=
  (Route.split 6 14 6 8 2 3 2 4 15 19 36 (Route.bc cell453) (Route.bc cell454))
private theorem cell456 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 1 0 6 6 1 cell44 cell246)
private theorem cell457 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 1 0 6 7 2 cell44 cell250)
private theorem cell458 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 1 0 1 1 1 2 12 (Route.bc cell456) (Route.bc cell457)))
private theorem cell459 : Route 2 4 14 0 2 13 4 :=
  (Route.bc (Route.split 2 14 2 2 0 0 1 1 2 2 13 (Route.bc cell457) (Route.bc cell457)))
private theorem cell460 : Route 2 8 14 1 4 12 7 :=
  (Route.bc (Route.split 2 14 4 4 1 0 2 2 3 4 12 (Route.bc cell458) (Route.bc cell459)))
private theorem cell461 : Route 4 8 14 2 3 24 14 :=
  (Route.ab (Route.bc (Route.split 8 14 2 2 1 1 12 12 7 7 3 (Route.bc (Route.ab cell460)) (Route.bc (Route.ab cell460)))))
private theorem cell462 : Route 6 8 14 3 2 36 21 :=
  (Route.ab (Route.bc (Route.split 8 14 2 4 1 2 12 24 7 14 2 (Route.bc (Route.ab cell460)) (Route.bc (Route.ab cell461)))))
private theorem cell463 : Route 6 14 16 6 4 42 33 :=
  (Route.split 6 14 8 8 3 3 2 2 21 21 33 (Route.bc cell462) (Route.bc cell462))
private theorem cell464 : Route 6 14 30 11 10 78 28 :=
  (Route.split 6 14 14 16 5 6 6 4 36 42 28 (Route.bc cell455) cell463)
private theorem cell465 : Route 6 26 30 20 21 69 52 :=
  (Route.bc (Route.split 6 30 12 14 9 11 11 10 24 28 69 (Route.bc cell444) (Route.bc cell464)))
private theorem cell466 : Route 6 30 50 38 38 101 51 :=
  (Route.split 6 30 24 26 18 20 17 21 49 52 51 (Route.bc cell451) (Route.bc cell465))
private theorem cell467 : Route 12 30 50 76 0 207 99 :=
  (Route.ab (Route.bc (Route.split 30 50 6 6 38 38 106 101 48 51 0 (Route.bc (Route.ab cell418)) (Route.bc (Route.ab cell466)))))
private theorem cell468 : Route 2 5 6 0 20 4 0 :=
  (Route.split 2 5 3 3 0 0 10 10 2 2 0 (Route.bc cell187) (Route.bc cell187))
private theorem cell469 : Route 1 5 6 0 20 2 0 :=
  (Route.split 1 5 3 3 0 0 10 10 1 1 0 (Route.bc cell186) (Route.bc cell186))
private theorem cell470 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 cell9 cell2)
private theorem cell471 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab cell470)) (Route.bc (Route.ab cell470))))
private theorem cell472 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab cell470)) (Route.bc cell471)))
private theorem cell473 : Route 2 3 5 0 12 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 1 1 0 0 12 (Route.bc (Route.ab cell472)) (Route.bc (Route.ab cell472)))))
private theorem cell474 : Route 2 5 6 1 19 1 1 :=
  (Route.split 2 5 3 3 0 1 12 7 0 1 1 (Route.bc cell473) (Route.bc cell279))
private theorem cell475 : Route 3 5 6 1 19 3 1 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 1 2 1 0 1 19 (Route.bc (Route.ab cell469)) (Route.bc (Route.ab cell474)))))
private theorem cell476 : Route 5 5 6 1 7 19 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 4 3 0 1 19 (Route.bc (Route.ab cell468)) (Route.bc (Route.ab cell475))))
private theorem cell477 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab cell2)) (Route.bc cell22))
private theorem cell478 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc cell3) cell477)
private theorem cell479 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 1 0 8 12 0 0 0 (Route.bc cell478) (Route.bc cell472))
private theorem cell480 : Route 2 2 3 0 0 6 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 3 3 0 0 0 (Route.bc (Route.ab cell11)) (Route.bc (Route.ab cell11)))))
private theorem cell481 : Route 2 2 6 0 3 9 0 :=
  (Route.split 2 2 3 3 0 0 0 3 6 3 0 cell480 cell24)
private theorem cell482 : Route 2 4 6 0 6 9 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 3 0 0 9 (Route.bc cell481) (Route.bc cell481)))
private theorem cell483 : Route 3 4 6 0 6 12 1 :=
  (Route.split 3 4 3 3 0 0 3 3 6 6 1 (Route.bc (Route.ab cell89)) (Route.bc (Route.ab cell89)))
private theorem cell484 : Route 4 5 6 0 21 6 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 9 12 0 1 6 (Route.bc (Route.ab cell482)) (Route.bc (Route.ab cell483))))
private theorem cell485 : Route 5 5 6 1 6 20 1 :=
  (Route.bc (Route.split 5 6 1 4 1 0 0 6 0 1 20 (Route.bc (Route.ab cell479)) (Route.bc (Route.ab cell484))))
private theorem cell486 : Route 5 5 12 2 25 27 0 :=
  (Route.split 5 5 6 6 1 1 19 6 7 20 0 (Route.ab cell476) cell485)
private theorem cell487 : Route 3 6 10 1 29 1 7 :=
  (Route.split 3 6 4 6 1 0 11 18 0 1 7 (Route.bc cell85) cell375)
private theorem cell488 : Route 3 10 12 2 58 14 0 :=
  (Route.split 3 10 6 6 1 1 29 29 7 7 0 (Route.bc cell487) (Route.bc cell487))
private theorem cell489 : Route 5 10 12 3 57 24 0 :=
  (Route.ab (Route.bc (Route.split 10 12 2 3 1 2 10 14 0 0 57 (Route.bc (Route.ab cell74)) (Route.bc (Route.ab cell488)))))
private theorem cell490 : Route 5 12 15 5 84 0 22 :=
  (Route.split 5 12 5 10 2 3 27 57 0 0 22 (Route.bc (Route.ab cell486)) (Route.bc cell489))
private theorem cell491 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab cell137)) (Route.bc (Route.ab cell156)))))
private theorem cell492 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab cell154)) (Route.bc (Route.ab cell491))))
private theorem cell493 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc cell35) (Route.bc cell32)))
private theorem cell494 : Route 2 5 7 0 15 8 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 4 4 0 0 15 (Route.bc (Route.ab cell493)) (Route.bc (Route.ab cell493)))))
private theorem cell495 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab cell194)) (Route.bc (Route.ab cell155))))
private theorem cell496 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc cell59) (Route.bc cell495))
private theorem cell497 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab cell493)) (Route.bc (Route.ab cell496)))))
private theorem cell498 : Route 5 5 7 1 14 18 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 0 1 8 10 0 0 14 (Route.bc (Route.ab cell494)) (Route.bc (Route.ab cell497)))))
private theorem cell499 : Route 5 5 12 1 28 28 0 :=
  (Route.split 5 5 5 7 0 1 14 14 10 18 0 (Route.bc (Route.ab (Route.bc cell492))) cell498)
private theorem cell500 : Route 2 10 12 0 60 12 0 :=
  (Route.ab (Route.bc (Route.split 10 12 1 1 0 0 6 6 0 0 60 (Route.bc (Route.ab cell55)) (Route.bc (Route.ab cell55)))))
private theorem cell501 : Route 5 10 12 1 59 28 0 :=
  (Route.ab (Route.bc (Route.split 10 12 2 3 0 1 12 16 0 0 59 (Route.bc (Route.ab cell500)) (Route.bc (Route.ab cell75)))))
private theorem cell502 : Route 5 12 15 2 87 0 27 :=
  (Route.split 5 12 5 10 1 1 28 59 0 0 27 (Route.bc cell499) (Route.bc cell501))
private theorem cell503 : Route 10 12 15 7 82 0 49 :=
  (Route.ab (Route.bc (Route.split 12 15 5 5 5 2 0 0 22 27 82 (Route.bc (Route.ab cell490)) (Route.bc (Route.ab cell502)))))
private theorem cell504 : Route 6 7 12 2 39 32 0 :=
  (Route.ab (Route.bc (Route.split 7 12 3 3 1 1 16 16 0 0 39 (Route.bc (Route.ab cell48)) (Route.bc (Route.ab cell48)))))
private theorem cell505 : Route 7 9 12 3 48 38 0 :=
  (Route.bc (Route.split 7 12 3 6 1 2 16 32 0 0 38 (Route.bc (Route.ab cell48)) (Route.bc (Route.ab cell504))))
private theorem cell506 : Route 7 12 15 5 80 0 36 :=
  (Route.split 7 12 6 9 2 3 32 48 0 0 36 (Route.bc (Route.ab cell504)) (Route.bc cell505))
private theorem cell507 : Route 2 6 15 1 42 0 5 :=
  (Route.split 2 6 7 8 0 1 21 21 0 0 5 cell273 cell361)
private theorem cell508 : Route 2 3 15 0 21 1 3 :=
  (Route.split 2 3 6 9 0 0 9 12 0 1 3 cell179 cell144)
private theorem cell509 : Route 2 6 15 0 42 1 6 :=
  (Route.bc (Route.split 2 15 3 3 0 0 21 21 3 3 1 (Route.bc cell508) (Route.bc cell508)))
private theorem cell510 : Route 2 12 15 1 84 0 11 :=
  (Route.bc (Route.split 2 15 6 6 1 0 42 42 5 6 0 (Route.bc cell507) (Route.bc cell509)))
private theorem cell511 : Route 4 12 15 2 83 0 22 :=
  (Route.ab (Route.bc (Route.split 12 15 2 2 1 1 0 0 11 11 83 (Route.bc (Route.ab cell510)) (Route.bc (Route.ab cell510)))))
private theorem cell512 : Route 8 12 15 4 81 0 44 :=
  (Route.ab (Route.bc (Route.split 12 15 4 4 2 2 0 0 22 22 81 (Route.bc (Route.ab cell511)) (Route.bc (Route.ab cell511)))))
private theorem cell513 : Route 12 15 15 9 0 76 80 :=
  (Route.bc (Route.split 12 15 7 8 5 4 0 0 36 44 76 (Route.bc (Route.ab cell506)) (Route.bc (Route.ab cell512))))
private theorem cell514 : Route 12 15 25 16 0 125 73 :=
  (Route.split 12 15 10 15 7 9 0 0 49 76 73 (Route.bc (Route.ab cell503)) cell513)
private theorem cell515 : Route 12 25 30 37 0 139 104 :=
  (Route.split 12 25 15 15 16 21 0 0 73 66 104 (Route.bc cell514) (Route.bc cell413))
private theorem cell516 : Route 12 25 30 34 0 142 108 :=
  (Route.split 12 25 15 15 17 17 0 0 71 71 108 (Route.bc cell331) (Route.bc cell331))
private theorem cell517 : Route 12 30 50 71 0 212 105 :=
  (Route.split 12 30 25 25 37 34 0 0 104 108 105 (Route.bc cell515) (Route.bc cell516))
private theorem cell518 : Route 12 50 60 147 0 204 136 :=
  (Route.split 12 50 30 30 76 71 0 0 99 105 136 (Route.bc cell467) (Route.bc cell517))
private theorem cell519 : Route 12 60 100 288 0 279 63 :=
  (Route.split 12 60 50 50 141 147 0 0 143 136 63 (Route.bc cell416) (Route.bc cell518))
theorem route120_4 : Route 12 60 100 288 0 279 63 := cell519
#print axioms route120_4
private theorem cell520 : Route 1 1 4 0 0 4 0 :=
  (Route.split 1 1 2 2 0 0 0 0 2 2 0 cell9 cell9)
private theorem cell521 : Route 1 1 7 0 0 7 0 :=
  (Route.split 1 1 3 4 0 0 0 0 3 4 0 cell10 cell520)
private theorem cell522 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 0 1 4 4 0 cell520 cell470)
private theorem cell523 : Route 1 1 16 0 1 15 0 :=
  (Route.split 1 1 7 9 0 0 0 1 7 8 0 cell521 cell522)
private theorem cell524 : Route 1 2 16 0 2 15 0 :=
  (Route.bc (Route.split 1 16 1 1 0 0 1 1 0 0 15 (Route.bc cell523) (Route.bc cell523)))
private theorem cell525 : Route 1 3 16 0 3 15 0 :=
  (Route.bc (Route.split 1 16 1 2 0 0 1 2 0 0 15 (Route.bc cell523) (Route.bc cell524)))
private theorem cell526 : Route 1 4 16 0 4 15 0 :=
  (Route.bc (Route.split 1 16 2 2 0 0 2 2 0 0 15 (Route.bc cell524) (Route.bc cell524)))
private theorem cell527 : Route 1 7 16 0 7 15 0 :=
  (Route.bc (Route.split 1 16 3 4 0 0 3 4 0 0 15 (Route.bc cell525) (Route.bc cell526)))
private theorem cell528 : Route 1 8 16 0 8 15 0 :=
  (Route.bc (Route.split 1 16 4 4 0 0 4 4 0 0 15 (Route.bc cell526) (Route.bc cell526)))
private theorem cell529 : Route 1 15 16 0 15 15 0 :=
  (Route.bc (Route.split 1 16 7 8 0 0 7 8 0 0 15 (Route.bc cell527) (Route.bc cell528)))
private theorem cell530 : Route 1 16 30 0 30 0 15 :=
  (Route.split 1 16 15 15 0 0 15 15 0 0 15 (Route.bc cell529) (Route.bc cell529))
private theorem cell531 : Route 1 16 60 0 60 0 15 :=
  (Route.split 1 16 30 30 0 0 30 30 0 0 15 cell530 cell530)
theorem route120_5 : Route 1 60 16 0 60 15 0 := (Route.bc cell531)
#print axioms route120_5
private theorem cell532 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab cell132)) (Route.bc (Route.ab cell132))))
private theorem cell533 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc cell532) (Route.bc cell121))
private theorem cell534 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab cell533)) (Route.bc (Route.ab cell533)))))
private theorem cell535 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab cell67)) (Route.bc (Route.ab cell67))))
private theorem cell536 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc cell535) cell24)
private theorem cell537 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab cell65)) cell88)
private theorem cell538 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab cell536)) (Route.bc cell537))
private theorem cell539 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab cell534)) (Route.bc (Route.ab cell538)))))
private theorem cell540 : Route 4 5 5 0 15 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 4 4 15 (Route.bc (Route.ab cell534)) (Route.bc (Route.ab cell534)))))
private theorem cell541 : Route 5 5 8 0 1 15 15 :=
  (Route.split 5 5 4 4 0 0 1 0 7 8 15 (Route.bc (Route.ab cell539)) (Route.bc (Route.ab cell540)))
private theorem cell542 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem cell543 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 cell19 cell542)
private theorem cell544 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 cell0 cell543)
private theorem cell545 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc cell544) (Route.bc cell2)))
private theorem cell546 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab cell5)) (Route.bc (Route.ab cell545)))))
private theorem cell547 : Route 2 2 5 1 2 5 0 :=
  (Route.split 2 2 2 3 0 1 1 1 2 3 0 (Route.bc cell42) cell546)
private theorem cell548 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab cell532)) (Route.bc (Route.ab cell532))))
private theorem cell549 : Route 2 4 5 1 6 5 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 2 4 0 0 5 (Route.bc cell547) (Route.bc cell548)))
private theorem cell550 : Route 2 3 5 1 8 2 0 :=
  (Route.split 2 3 2 3 1 0 2 6 1 1 0 (Route.bc (Route.ab cell23)) cell88)
private theorem cell551 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab cell550)) (Route.bc (Route.ab cell125))))
private theorem cell552 : Route 4 5 5 2 13 0 5 :=
  (Route.split 4 5 2 3 1 1 5 8 0 0 5 (Route.bc (Route.ab cell549)) (Route.bc (Route.ab cell551)))
private theorem cell553 : Route 5 5 8 2 1 12 13 :=
  (Route.split 5 5 4 4 0 2 1 0 7 5 13 (Route.bc (Route.ab cell539)) (Route.bc (Route.ab cell552)))
private theorem cell554 : Route 5 5 16 2 2 27 13 :=
  (Route.split 5 5 8 8 0 2 1 1 15 12 13 cell541 cell553)
private theorem cell555 : Route 5 6 16 2 42 2 13 :=
  (Route.split 5 6 8 8 1 1 21 21 1 1 13 cell270 cell270)
private theorem cell556 : Route 5 11 16 4 69 0 26 :=
  (Route.bc (Route.split 5 16 5 6 2 2 27 42 13 13 0 (Route.bc (Route.ab cell554)) (Route.bc cell555)))
private theorem cell557 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab cell248)) (Route.bc (Route.ab cell248))))
private theorem cell558 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 cell557 cell43)
private theorem cell559 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc cell558) (Route.bc cell558)))
private theorem cell560 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 cell207 cell165)
private theorem cell561 : Route 4 5 8 1 17 1 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 10 4 5 1 (Route.bc (Route.ab cell559)) (Route.bc (Route.ab cell560))))
private theorem cell562 : Route 4 5 16 2 34 2 8 :=
  (Route.split 4 5 8 8 1 1 17 17 1 1 8 cell561 cell561)
private theorem cell563 : Route 5 8 16 4 4 32 16 :=
  (Route.bc (Route.split 5 16 4 4 2 2 2 2 8 8 32 (Route.bc (Route.ab cell562)) (Route.bc (Route.ab cell562))))
private theorem cell564 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 cell43 cell245)
private theorem cell565 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 0 1 1 1 2 1 6 (Route.bc cell558) (Route.bc cell564)))
private theorem cell566 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 1 0 2 2 3 4 6 (Route.bc cell565) (Route.bc cell559)))
private theorem cell567 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc cell68) (Route.bc cell68))
private theorem cell568 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab cell43)) (Route.bc (Route.ab cell43))))
private theorem cell569 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab cell567)) (Route.bc (Route.ab cell568))))
private theorem cell570 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab cell68)) (Route.bc (Route.ab cell82)))
private theorem cell571 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab cell318)) (Route.bc (Route.ab cell318)))))
private theorem cell572 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab cell571)) (Route.bc (Route.ab cell306)))
private theorem cell573 : Route 4 4 4 2 1 3 7 :=
  (Route.split 4 4 2 2 1 1 0 1 2 1 7 (Route.bc (Route.ab cell570)) (Route.bc (Route.ab cell572)))
private theorem cell574 : Route 4 4 8 2 2 9 7 :=
  (Route.split 4 4 4 4 0 2 1 1 6 3 7 cell569 cell573)
private theorem cell575 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab cell68)) (Route.bc (Route.ab cell68)))
private theorem cell576 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab cell575)) (Route.bc (Route.ab cell575)))
private theorem cell577 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc cell42) (Route.bc cell42))
private theorem cell578 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab cell577)) (Route.bc (Route.ab cell571)))
private theorem cell579 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab cell575)) (Route.bc (Route.ab cell578)))
private theorem cell580 : Route 4 4 8 0 1 11 10 :=
  (Route.split 4 4 4 4 0 0 0 1 6 5 10 cell576 cell579)
private theorem cell581 : Route 4 8 8 2 3 9 17 :=
  (Route.bc (Route.split 4 8 4 4 2 0 2 1 7 10 9 (Route.bc cell574) (Route.bc cell580)))
private theorem cell582 : Route 6 8 8 3 2 15 24 :=
  (Route.ab (Route.bc (Route.split 8 8 2 4 1 2 6 9 7 17 2 (Route.bc (Route.ab cell566)) (Route.bc (Route.ab cell581)))))
private theorem cell583 : Route 4 4 8 0 2 12 9 :=
  (Route.split 4 4 4 4 0 0 1 1 6 6 9 cell569 cell569)
private theorem cell584 : Route 4 6 8 0 19 2 13 :=
  (Route.bc (Route.split 4 8 2 4 0 0 7 12 4 9 2 (Route.bc (Route.ab cell559)) (Route.bc (Route.ab cell583))))
private theorem cell585 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc cell63) (Route.bc cell63)))
private theorem cell586 : Route 4 4 6 0 10 14 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 0 7 7 0 0 10 (Route.bc (Route.ab cell585)) (Route.bc (Route.ab cell585)))))
private theorem cell587 : Route 2 4 6 1 13 3 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 5 8 0 0 3 (Route.bc (Route.ab cell359)) (Route.bc (Route.ab cell113))))
private theorem cell588 : Route 4 4 6 1 8 13 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 3 5 0 0 13 (Route.bc (Route.ab cell587)) (Route.bc (Route.ab cell64))))
private theorem cell589 : Route 4 6 8 1 18 0 13 :=
  (Route.split 4 6 4 4 0 1 10 8 0 0 13 (Route.bc cell586) (Route.bc cell588))
private theorem cell590 : Route 6 8 8 1 2 18 26 :=
  (Route.bc (Route.split 6 8 4 4 0 1 2 0 13 13 18 (Route.bc (Route.ab cell584)) (Route.bc (Route.ab cell589))))
private theorem cell591 : Route 6 8 16 4 4 33 23 :=
  (Route.split 6 8 8 8 3 1 2 2 15 18 23 cell582 cell590)
private theorem cell592 : Route 8 11 16 8 65 0 39 :=
  (Route.bc (Route.split 8 16 5 6 4 4 32 33 16 23 0 (Route.bc (Route.ab cell563)) (Route.bc (Route.ab cell591))))
private theorem cell593 : Route 11 13 16 12 0 61 65 :=
  (Route.bc (Route.split 11 16 5 8 4 8 0 0 26 39 61 (Route.bc (Route.ab cell556)) (Route.bc (Route.ab cell592))))
private theorem cell594 : Route 11 16 16 16 0 57 78 :=
  (Route.bc (Route.split 11 16 8 8 8 8 0 0 39 39 57 (Route.bc (Route.ab cell592)) (Route.bc (Route.ab cell592))))
private theorem cell595 : Route 11 16 29 28 0 143 45 :=
  (Route.split 11 16 13 16 12 16 0 0 65 78 45 (Route.bc cell593) (Route.bc cell594))
private theorem cell596 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 cell215 cell267)
private theorem cell597 : Route 3 5 7 1 11 2 7 :=
  (Route.bc (Route.split 3 7 2 3 0 1 5 6 3 4 2 (Route.bc (Route.ab cell240)) (Route.bc (Route.ab cell596))))
private theorem cell598 : Route 3 4 5 0 12 6 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 6 0 0 6 (Route.bc (Route.ab cell28)) (Route.bc (Route.ab cell28))))
private theorem cell599 : Route 2 4 5 0 6 7 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 0 0 7 (Route.bc cell536) (Route.bc cell536)))
private theorem cell600 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 cell42 cell42)
private theorem cell601 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc cell600) (Route.bc cell220))
private theorem cell602 : Route 4 4 5 1 5 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 7 4 0 1 5 (Route.bc (Route.ab cell599)) (Route.bc (Route.ab cell601)))))
private theorem cell603 : Route 4 5 7 1 11 1 11 :=
  (Route.split 4 5 3 4 0 1 6 5 0 1 11 (Route.bc (Route.ab cell598)) (Route.bc cell602))
private theorem cell604 : Route 5 7 7 2 3 10 18 :=
  (Route.bc (Route.split 5 7 3 4 1 1 2 1 7 11 10 (Route.bc (Route.ab cell597)) (Route.bc (Route.ab cell603))))
private theorem cell605 : Route 3 5 9 1 16 0 8 :=
  (Route.split 3 5 4 5 1 0 6 10 0 0 8 (Route.bc cell551) cell126)
private theorem cell606 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc cell43) (Route.bc cell43)))
private theorem cell607 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab cell606)) (Route.bc (Route.ab cell222)))
private theorem cell608 : Route 4 5 9 1 16 2 10 :=
  (Route.split 4 5 4 5 1 0 6 10 1 1 10 (Route.bc cell607) cell157)
private theorem cell609 : Route 5 7 9 2 2 15 18 :=
  (Route.bc (Route.split 5 9 3 4 1 1 0 2 8 10 15 (Route.bc (Route.ab cell605)) (Route.bc (Route.ab cell608))))
private theorem cell610 : Route 5 7 16 4 5 25 16 :=
  (Route.split 5 7 7 9 2 2 3 2 10 15 16 cell604 cell609)
private theorem cell611 : Route 6 7 9 3 3 21 17 :=
  (Route.split 6 7 3 6 1 2 1 2 7 14 17 (Route.bc (Route.ab cell368)) (Route.bc cell369))
private theorem cell612 : Route 6 7 16 5 4 39 15 :=
  (Route.split 6 7 7 9 2 3 1 3 18 21 15 cell354 cell611)
private theorem cell613 : Route 7 11 16 9 64 0 31 :=
  (Route.bc (Route.split 7 16 5 6 4 5 25 39 16 15 0 (Route.bc (Route.ab cell610)) (Route.bc (Route.ab cell612))))
private theorem cell614 : Route 11 15 16 17 0 56 70 :=
  (Route.bc (Route.split 11 16 7 8 9 8 0 0 31 39 56 (Route.bc (Route.ab cell613)) (Route.bc (Route.ab cell592))))
private theorem cell615 : Route 11 16 31 33 0 148 40 :=
  (Route.split 11 16 15 16 17 16 0 0 70 78 40 (Route.bc cell614) (Route.bc cell594))
private theorem cell616 : Route 11 16 60 61 0 291 12 :=
  (Route.split 11 16 29 31 28 33 0 0 143 148 12 cell595 cell615)
theorem route120_6 : Route 11 60 16 61 0 12 291 := (Route.bc cell616)
#print axioms route120_6
private theorem cell617 : Route 3 4 6 0 12 0 6 :=
  (Route.split 3 4 3 3 0 0 6 6 0 0 6 (Route.bc cell380) (Route.bc cell380))
private theorem cell618 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab cell577)) (Route.bc (Route.ab cell306))))
private theorem cell619 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab cell68)) cell618)
private theorem cell620 : Route 2 4 6 0 12 0 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 2 2 0 (Route.bc (Route.ab cell178)) (Route.bc (Route.ab cell178))))
private theorem cell621 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab cell619)) (Route.bc (Route.ab cell620))))
private theorem cell622 : Route 4 6 7 1 1 12 11 :=
  (Route.split 4 6 3 4 0 1 0 1 6 6 11 (Route.bc (Route.ab cell617)) (Route.bc cell621))
private theorem cell623 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc cell40) (Route.bc cell40))
private theorem cell624 : Route 2 3 8 0 0 8 3 :=
  (Route.split 2 3 4 4 0 0 0 0 4 4 3 cell623 cell623)
private theorem cell625 : Route 2 6 8 0 0 8 6 :=
  (Route.bc (Route.split 2 8 3 3 0 0 0 0 3 3 8 (Route.bc cell624) (Route.bc cell624)))
private theorem cell626 : Route 4 6 8 0 0 16 12 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 0 0 8 8 6 6 0 (Route.bc (Route.ab cell625)) (Route.bc (Route.ab cell625)))))
private theorem cell627 : Route 4 6 15 1 1 28 11 :=
  (Route.split 4 6 7 8 1 0 1 0 12 16 11 cell622 cell626)
private theorem cell628 : Route 4 4 6 0 0 12 8 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 4 4 12 (Route.bc (Route.ab cell620)) (Route.bc (Route.ab cell620))))
private theorem cell629 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab cell65)) (Route.bc (Route.ab cell23)))
private theorem cell630 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc cell248) (Route.bc cell248)))
private theorem cell631 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab cell630)) (Route.bc (Route.ab cell70)))))
private theorem cell632 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab cell629)) cell631)
private theorem cell633 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab cell620)) (Route.bc (Route.ab cell632))))
private theorem cell634 : Route 4 6 9 1 1 16 11 :=
  (Route.split 4 6 4 5 0 1 0 1 8 8 11 (Route.bc cell628) (Route.bc cell633))
private theorem cell635 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab cell557)) (Route.bc (Route.ab cell557))))
private theorem cell636 : Route 4 4 4 0 0 8 8 :=
  (Route.split 4 4 2 2 0 0 0 0 4 4 8 (Route.bc (Route.ab cell635)) (Route.bc (Route.ab cell635)))
private theorem cell637 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab cell635)) (Route.bc (Route.ab cell631)))
private theorem cell638 : Route 4 4 9 0 1 17 8 :=
  (Route.split 4 4 4 5 0 0 0 1 8 9 8 cell636 cell637)
private theorem cell639 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 cell557 cell194)
private theorem cell640 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab cell143)) (Route.bc (Route.ab cell639))))
private theorem cell641 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc cell522) (Route.bc cell522)))
private theorem cell642 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc cell522) (Route.bc cell641)))
private theorem cell643 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 cell215 cell215)
private theorem cell644 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 cell215 cell643)
private theorem cell645 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab cell642)) (Route.bc (Route.ab cell644))))
private theorem cell646 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab cell640)) (Route.bc (Route.ab cell645))))
private theorem cell647 : Route 4 9 9 1 4 16 16 :=
  (Route.split 4 9 4 5 0 1 1 3 8 8 16 (Route.bc cell638) (Route.bc cell646))
private theorem cell648 : Route 4 9 15 2 5 27 15 :=
  (Route.split 4 9 6 9 1 1 1 4 11 16 15 (Route.bc cell634) cell647)
private theorem cell649 : Route 4 15 15 3 6 26 26 :=
  (Route.split 4 15 6 9 1 2 1 5 11 15 26 (Route.bc cell627) (Route.bc cell648))
private theorem cell650 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 cell0 cell0)
private theorem cell651 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 cell0 cell650)
private theorem cell652 : Route 1 2 3 0 0 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 1 1 0 (Route.bc cell651) (Route.bc cell651)))
private theorem cell653 : Route 1 3 4 0 0 4 0 :=
  (Route.split 1 3 2 2 0 0 0 0 2 2 0 (Route.bc cell652) (Route.bc cell652))
private theorem cell654 : Route 1 3 7 0 0 7 0 :=
  (Route.split 1 3 3 4 0 0 0 0 3 4 0 (Route.bc cell12) cell653)
private theorem cell655 : Route 1 2 7 0 0 7 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 0 0 0 0 7 (Route.bc cell521) (Route.bc cell521)))
private theorem cell656 : Route 1 4 7 0 0 7 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 0 0 0 0 7 (Route.bc cell655) (Route.bc cell655)))
private theorem cell657 : Route 1 7 7 0 0 0 7 :=
  (Route.split 1 7 3 4 0 0 0 0 0 0 7 (Route.bc cell654) (Route.bc cell656))
private theorem cell658 : Route 2 7 7 0 0 7 7 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 7 7 0 0 (Route.bc (Route.ab cell657)) (Route.bc (Route.ab (Route.bc cell657))))))
private theorem cell659 : Route 4 7 7 0 0 14 14 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 0 0 7 7 7 7 0 (Route.bc (Route.ab cell658)) (Route.bc (Route.ab cell658)))))
private theorem cell660 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab cell40)) (Route.bc (Route.ab cell40)))
private theorem cell661 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab cell660)) (Route.bc (Route.ab cell660)))
private theorem cell662 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab cell660)) (Route.bc (Route.ab cell164)))
private theorem cell663 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 cell661 cell662)
private theorem cell664 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab cell558)) (Route.bc (Route.ab cell558))))
private theorem cell665 : Route 4 4 8 0 2 14 8 :=
  (Route.bc (Route.split 4 8 2 2 0 0 1 1 4 4 14 (Route.bc (Route.ab cell664)) (Route.bc (Route.ab cell664))))
private theorem cell666 : Route 4 7 8 1 3 13 13 :=
  (Route.bc (Route.split 4 8 3 4 1 0 1 2 5 8 13 (Route.bc (Route.ab cell663)) (Route.bc cell665)))
private theorem cell667 : Route 4 7 15 1 3 27 13 :=
  (Route.split 4 7 7 8 0 1 0 3 14 13 13 cell659 cell666)
private theorem cell668 : Route 2 8 15 1 4 13 7 :=
  (Route.bc (Route.split 2 15 4 4 1 0 2 2 3 4 13 (Route.bc cell341) (Route.bc cell343)))
private theorem cell669 : Route 4 8 15 2 3 26 14 :=
  (Route.ab (Route.bc (Route.split 8 15 2 2 1 1 13 13 7 7 3 (Route.bc (Route.ab cell668)) (Route.bc (Route.ab cell668)))))
private theorem cell670 : Route 4 15 15 3 6 25 27 :=
  (Route.bc (Route.split 4 15 7 8 1 2 3 3 13 14 25 (Route.bc cell667) (Route.bc cell669)))
private theorem cell671 : Route 8 15 15 6 3 51 53 :=
  (Route.ab (Route.bc (Route.split 15 15 4 4 3 3 25 26 27 26 3 (Route.bc (Route.ab cell670)) (Route.bc (Route.ab cell649)))))
private theorem cell672 : Route 12 15 15 9 0 77 79 :=
  (Route.ab (Route.bc (Route.split 15 15 4 8 3 6 26 51 26 53 0 (Route.bc (Route.ab cell649)) (Route.bc (Route.ab cell671)))))
private theorem cell673 : Route 12 15 30 18 0 154 70 :=
  (Route.split 12 15 15 15 9 9 0 0 77 77 70 cell672 cell672)
private theorem cell674 : Route 12 15 55 35 0 279 53 :=
  (Route.split 12 15 25 30 17 18 0 0 125 154 53 cell331 cell673)
private theorem cell675 : Route 12 15 105 69 0 529 19 :=
  (Route.split 12 15 50 55 34 35 0 0 250 279 19 cell332 cell674)
private theorem cell676 : Route 12 30 105 138 0 460 38 :=
  (Route.bc (Route.split 12 105 15 15 69 69 0 0 19 19 460 (Route.bc cell675) (Route.bc cell675)))
private theorem cell677 : Route 12 60 105 276 0 322 76 :=
  (Route.bc (Route.split 12 105 30 30 138 138 0 0 38 38 322 (Route.bc cell676) (Route.bc cell676)))
theorem route120_7 : Route 12 60 105 276 0 322 76 := cell677
#print axioms route120_7
private theorem cell678 : Route 1 4 12 0 24 6 0 :=
  (Route.split 1 4 6 6 0 0 12 12 3 3 0 cell79 cell79)
theorem route139_0 : Route 12 1 4 0 0 24 6 := (Route.ab (Route.bc cell678))
#print axioms route139_0
private theorem cell679 : Route 2 6 7 0 18 1 6 :=
  (Route.bc (Route.split 2 7 3 3 0 0 9 9 3 3 1 (Route.bc cell39) (Route.bc cell39)))
private theorem cell680 : Route 4 6 7 0 18 2 12 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 0 0 1 1 6 6 18 (Route.bc (Route.ab cell679)) (Route.bc (Route.ab cell679)))))
private theorem cell681 : Route 4 4 6 0 12 12 0 :=
  (Route.bc (Route.split 4 6 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab cell158)) (Route.bc (Route.ab cell158))))
private theorem cell682 : Route 4 6 7 1 19 0 11 :=
  (Route.split 4 6 3 4 1 0 7 12 0 0 11 (Route.bc (Route.ab cell85)) (Route.bc cell681))
private theorem cell683 : Route 4 6 14 1 37 2 11 :=
  (Route.split 4 6 7 7 0 1 18 19 2 0 11 cell680 cell682)
private theorem cell684 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 4 6 0 0 11 (Route.bc (Route.ab cell84)) (Route.bc (Route.ab cell158))))
private theorem cell685 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 cell58 cell59)
private theorem cell686 : Route 2 6 10 1 29 1 4 :=
  (Route.bc (Route.split 2 10 3 3 0 1 17 12 2 2 1 (Route.bc cell188) (Route.bc cell685)))
private theorem cell687 : Route 2 3 10 0 15 0 3 :=
  (Route.split 2 3 4 6 0 0 6 9 0 0 3 cell38 cell179)
private theorem cell688 : Route 2 6 10 0 30 0 6 :=
  (Route.bc (Route.split 2 10 3 3 0 0 15 15 3 3 0 (Route.bc cell687) (Route.bc cell687)))
private theorem cell689 : Route 4 6 10 1 29 1 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 0 1 0 4 6 29 (Route.bc (Route.ab cell686)) (Route.bc (Route.ab cell688)))))
private theorem cell690 : Route 4 6 14 2 40 1 9 :=
  (Route.split 4 6 4 10 1 1 11 29 0 1 9 (Route.bc (Route.ab cell684)) cell689)
private theorem cell691 : Route 4 12 14 3 77 0 20 :=
  (Route.bc (Route.split 4 14 6 6 1 2 37 40 11 9 0 (Route.bc cell683) (Route.bc cell690)))
private theorem cell692 : Route 4 6 12 1 34 22 0 :=
  (Route.split 4 6 6 6 0 1 18 16 11 11 0 (Route.bc cell350) (Route.bc cell402))
private theorem cell693 : Route 4 10 12 1 59 22 0 :=
  (Route.ab (Route.bc (Route.split 10 12 2 2 0 1 12 10 0 0 59 (Route.bc (Route.ab cell500)) (Route.bc (Route.ab cell74)))))
private theorem cell694 : Route 4 12 16 2 93 0 21 :=
  (Route.split 4 12 6 10 1 1 34 59 0 0 21 (Route.bc cell692) (Route.bc cell693))
private theorem cell695 : Route 4 12 30 5 170 0 18 :=
  (Route.split 4 12 14 16 3 2 77 93 0 0 18 cell691 cell694)
private theorem cell696 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab cell635)) (Route.bc (Route.ab cell70)))
private theorem cell697 : Route 4 4 8 0 2 16 7 :=
  (Route.split 4 4 4 4 0 0 1 1 8 8 7 (Route.bc cell696) (Route.bc cell696))
private theorem cell698 : Route 4 7 8 1 26 1 12 :=
  (Route.bc (Route.split 4 8 3 4 1 0 10 16 5 7 1 (Route.bc (Route.ab cell560)) (Route.bc (Route.ab cell697))))
private theorem cell699 : Route 4 8 12 2 43 21 0 :=
  (Route.split 4 8 5 7 1 1 17 26 9 12 0 (Route.bc cell561) (Route.bc cell698))
private theorem cell700 : Route 4 12 18 3 102 0 20 :=
  (Route.split 4 12 8 10 2 1 43 59 0 0 20 (Route.bc cell699) (Route.bc cell693))
private theorem cell701 : Route 4 12 36 6 204 0 17 :=
  (Route.split 4 12 18 18 3 3 102 102 0 0 17 cell700 cell700)
private theorem cell702 : Route 4 12 66 11 374 0 12 :=
  (Route.split 4 12 30 36 5 6 170 204 0 0 12 cell695 cell701)
private theorem cell703 : Route 4 12 72 12 408 0 11 :=
  (Route.split 4 12 36 36 6 6 204 204 0 0 11 cell701 cell701)
private theorem cell704 : Route 4 12 138 23 782 0 0 :=
  (Route.split 4 12 66 72 11 12 374 408 0 0 0 cell702 cell703)
theorem route139_1 : Route 12 138 4 23 0 0 782 := (Route.bc (Route.ab cell704))
#print axioms route139_1
private theorem cell705 : Route 1 1 8 0 0 8 0 :=
  (Route.split 1 1 4 4 0 0 0 0 4 4 0 cell520 cell520)
private theorem cell706 : Route 1 1 9 0 0 9 0 :=
  (Route.split 1 1 4 5 0 0 0 0 4 5 0 cell520 cell97)
private theorem cell707 : Route 1 1 17 0 0 17 0 :=
  (Route.split 1 1 8 9 0 0 0 0 8 9 0 cell705 cell706)
private theorem cell708 : Route 1 1 10 0 1 9 0 :=
  (Route.split 1 1 5 5 0 0 0 1 5 4 0 cell97 cell470)
private theorem cell709 : Route 1 1 20 0 1 19 0 :=
  (Route.split 1 1 10 10 0 0 1 0 9 10 0 cell708 cell98)
private theorem cell710 : Route 1 1 37 0 1 36 0 :=
  (Route.split 1 1 17 20 0 0 0 1 17 19 0 cell707 cell709)
private theorem cell711 : Route 1 2 37 0 2 36 0 :=
  (Route.bc (Route.split 1 37 1 1 0 0 1 1 0 0 36 (Route.bc cell710) (Route.bc cell710)))
private theorem cell712 : Route 1 4 37 0 4 36 0 :=
  (Route.bc (Route.split 1 37 2 2 0 0 2 2 0 0 36 (Route.bc cell711) (Route.bc cell711)))
private theorem cell713 : Route 1 8 37 0 8 36 0 :=
  (Route.bc (Route.split 1 37 4 4 0 0 4 4 0 0 36 (Route.bc cell712) (Route.bc cell712)))
private theorem cell714 : Route 1 3 37 0 3 36 0 :=
  (Route.bc (Route.split 1 37 1 2 0 0 1 2 0 0 36 (Route.bc cell710) (Route.bc cell711)))
private theorem cell715 : Route 1 5 37 0 5 36 0 :=
  (Route.bc (Route.split 1 37 2 3 0 0 2 3 0 0 36 (Route.bc cell711) (Route.bc cell714)))
private theorem cell716 : Route 1 9 37 0 9 36 0 :=
  (Route.bc (Route.split 1 37 4 5 0 0 4 5 0 0 36 (Route.bc cell712) (Route.bc cell715)))
private theorem cell717 : Route 1 17 37 0 17 36 0 :=
  (Route.bc (Route.split 1 37 8 9 0 0 8 9 0 0 36 (Route.bc cell713) (Route.bc cell716)))
private theorem cell718 : Route 1 1 18 0 1 17 0 :=
  (Route.split 1 1 9 9 0 0 1 0 8 9 0 cell522 cell706)
private theorem cell719 : Route 1 1 20 0 0 20 0 :=
  (Route.split 1 1 10 10 0 0 0 0 10 10 0 cell98 cell98)
private theorem cell720 : Route 1 1 38 0 1 37 0 :=
  (Route.split 1 1 18 20 0 0 1 0 17 20 0 cell718 cell719)
private theorem cell721 : Route 1 2 38 0 2 37 0 :=
  (Route.bc (Route.split 1 38 1 1 0 0 1 1 0 0 37 (Route.bc cell720) (Route.bc cell720)))
private theorem cell722 : Route 1 4 38 0 4 37 0 :=
  (Route.bc (Route.split 1 38 2 2 0 0 2 2 0 0 37 (Route.bc cell721) (Route.bc cell721)))
private theorem cell723 : Route 1 8 38 0 8 37 0 :=
  (Route.bc (Route.split 1 38 4 4 0 0 4 4 0 0 37 (Route.bc cell722) (Route.bc cell722)))
private theorem cell724 : Route 1 3 38 0 3 37 0 :=
  (Route.bc (Route.split 1 38 1 2 0 0 1 2 0 0 37 (Route.bc cell720) (Route.bc cell721)))
private theorem cell725 : Route 1 5 38 0 5 37 0 :=
  (Route.bc (Route.split 1 38 2 3 0 0 2 3 0 0 37 (Route.bc cell721) (Route.bc cell724)))
private theorem cell726 : Route 1 9 38 0 9 37 0 :=
  (Route.bc (Route.split 1 38 4 5 0 0 4 5 0 0 37 (Route.bc cell722) (Route.bc cell725)))
private theorem cell727 : Route 1 17 38 0 17 37 0 :=
  (Route.bc (Route.split 1 38 8 9 0 0 8 9 0 0 37 (Route.bc cell723) (Route.bc cell726)))
private theorem cell728 : Route 1 17 75 0 34 73 0 :=
  (Route.split 1 17 37 38 0 0 17 17 36 37 0 cell717 cell727)
private theorem cell729 : Route 1 34 75 0 68 73 0 :=
  (Route.bc (Route.split 1 75 17 17 0 0 34 34 0 0 73 (Route.bc cell728) (Route.bc cell728)))
private theorem cell730 : Route 1 68 75 0 136 73 0 :=
  (Route.bc (Route.split 1 75 34 34 0 0 68 68 0 0 73 (Route.bc cell729) (Route.bc cell729)))
theorem route139_2 : Route 1 68 75 0 136 73 0 := cell730
#print axioms route139_2
private theorem cell731 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc cell177) (Route.bc cell177))
private theorem cell732 : Route 4 5 8 0 20 0 10 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 0 0 0 5 5 20 (Route.bc (Route.ab cell731)) (Route.bc (Route.ab cell731)))))
private theorem cell733 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab cell62)) (Route.bc (Route.ab cell62)))
private theorem cell734 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 cell733 cell431)
private theorem cell735 : Route 2 5 8 1 19 1 3 :=
  (Route.bc (Route.split 2 8 2 3 1 0 6 13 1 2 1 (Route.bc (Route.ab cell564)) (Route.bc cell734)))
private theorem cell736 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab cell731)) (Route.bc (Route.ab cell735)))))
private theorem cell737 : Route 5 8 8 1 1 18 19 :=
  (Route.split 5 8 4 4 0 1 0 1 10 8 19 (Route.bc (Route.ab cell732)) (Route.bc (Route.ab cell736)))
private theorem cell738 : Route 5 8 16 2 2 38 17 :=
  (Route.split 5 8 8 8 1 1 1 1 19 19 17 (Route.bc cell737) (Route.bc cell737))
private theorem cell739 : Route 5 8 32 4 4 76 15 :=
  (Route.split 5 8 16 16 2 2 2 2 38 38 15 cell738 cell738)
private theorem cell740 : Route 1 3 8 0 16 0 1 :=
  (Route.split 1 3 4 4 0 0 8 8 0 0 1 cell296 cell296)
private theorem cell741 : Route 2 3 8 0 16 0 2 :=
  (Route.ab (Route.bc (Route.split 3 8 1 1 0 0 0 0 1 1 16 (Route.bc (Route.ab cell740)) (Route.bc (Route.ab cell740)))))
private theorem cell742 : Route 2 3 16 0 32 0 2 :=
  (Route.split 2 3 8 8 0 0 16 16 0 0 2 cell741 cell741)
private theorem cell743 : Route 2 3 16 0 29 2 2 :=
  (Route.split 2 3 8 8 0 0 16 13 0 2 2 cell741 cell734)
private theorem cell744 : Route 2 3 32 0 61 2 2 :=
  (Route.split 2 3 16 16 0 0 32 29 0 2 2 cell742 cell743)
private theorem cell745 : Route 2 3 15 1 21 0 2 :=
  (Route.split 2 3 7 8 1 0 9 12 0 0 2 cell110 cell430)
private theorem cell746 : Route 2 3 17 0 24 1 3 :=
  (Route.split 2 3 8 9 0 0 12 12 0 1 3 cell430 cell144)
private theorem cell747 : Route 2 3 32 1 45 1 2 :=
  (Route.split 2 3 15 17 1 0 21 24 0 1 2 cell745 cell746)
private theorem cell748 : Route 2 6 32 1 106 1 4 :=
  (Route.bc (Route.split 2 32 3 3 0 1 61 45 2 2 1 (Route.bc cell744) (Route.bc cell747)))
private theorem cell749 : Route 4 6 32 2 105 2 8 :=
  (Route.ab (Route.bc (Route.split 6 32 2 2 1 1 1 1 4 4 105 (Route.bc (Route.ab cell748)) (Route.bc (Route.ab cell748)))))
private theorem cell750 : Route 6 8 32 4 4 103 16 :=
  (Route.bc (Route.split 6 32 4 4 2 2 2 2 8 8 103 (Route.bc (Route.ab cell749)) (Route.bc (Route.ab cell749))))
private theorem cell751 : Route 8 11 32 8 179 0 31 :=
  (Route.bc (Route.split 8 32 5 6 4 4 76 103 15 16 0 (Route.bc (Route.ab cell739)) (Route.bc (Route.ab cell750))))
private theorem cell752 : Route 4 9 11 0 45 24 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 0 0 12 12 0 0 45 (Route.bc (Route.ab cell140)) (Route.bc (Route.ab cell140)))))
private theorem cell753 : Route 8 9 11 1 44 46 0 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 0 1 24 22 0 0 44 (Route.bc (Route.ab cell752)) (Route.bc (Route.ab cell149)))))
private theorem cell754 : Route 9 11 16 2 92 0 43 :=
  (Route.split 9 11 8 8 1 1 46 46 0 0 43 (Route.bc (Route.ab cell753)) (Route.bc (Route.ab cell753)))
private theorem cell755 : Route 8 9 11 2 43 44 0 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 1 1 22 22 0 0 43 (Route.bc (Route.ab cell149)) (Route.bc (Route.ab cell149)))))
private theorem cell756 : Route 9 11 16 3 90 0 42 :=
  (Route.split 9 11 8 8 2 1 44 46 0 0 42 (Route.bc (Route.ab cell755)) (Route.bc (Route.ab cell753)))
private theorem cell757 : Route 9 11 32 5 182 0 40 :=
  (Route.split 9 11 16 16 2 3 92 90 0 0 40 cell754 cell756)
private theorem cell758 : Route 11 17 32 13 0 174 71 :=
  (Route.bc (Route.split 11 32 8 9 8 5 0 0 31 40 174 (Route.bc (Route.ab cell751)) (Route.bc (Route.ab cell757))))
private theorem cell759 : Route 11 32 34 26 0 142 161 :=
  (Route.split 11 32 17 17 13 13 0 0 71 71 161 (Route.bc cell758) (Route.bc cell758))
private theorem cell760 : Route 5 5 7 0 1 20 10 :=
  (Route.split 5 5 3 4 0 0 0 1 9 11 10 (Route.bc (Route.ab cell126)) (Route.bc (Route.ab cell157)))
private theorem cell761 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab cell125)) (Route.bc (Route.ab cell125))))
private theorem cell762 : Route 3 5 8 0 16 0 9 :=
  (Route.split 3 5 4 4 0 0 8 8 0 0 9 (Route.bc cell761) (Route.bc cell761))
private theorem cell763 : Route 4 5 8 1 15 1 10 :=
  (Route.split 4 5 3 5 1 0 5 10 0 1 10 (Route.bc (Route.ab cell29)) cell157)
private theorem cell764 : Route 5 7 8 1 1 15 19 :=
  (Route.bc (Route.split 5 8 3 4 0 1 0 1 9 10 15 (Route.bc (Route.ab cell762)) (Route.bc (Route.ab cell763))))
private theorem cell765 : Route 5 7 13 1 2 25 19 :=
  (Route.split 5 7 5 8 0 1 1 1 10 15 19 (Route.bc cell760) cell764)
private theorem cell766 : Route 7 11 13 3 60 0 38 :=
  (Route.bc (Route.split 7 13 5 6 1 2 25 35 19 19 0 (Route.bc (Route.ab cell765)) (Route.bc (Route.ab cell388))))
private theorem cell767 : Route 7 11 24 5 112 0 36 :=
  (Route.split 7 11 11 13 2 3 52 60 0 0 36 cell151 cell766)
private theorem cell768 : Route 4 11 14 2 67 0 21 :=
  (Route.split 4 11 5 9 1 1 23 44 0 0 21 (Route.bc cell160) (Route.bc cell149))
private theorem cell769 : Route 4 11 24 4 113 0 19 :=
  (Route.split 4 11 10 14 2 2 46 67 0 0 19 (Route.bc cell161) cell768)
private theorem cell770 : Route 8 11 24 8 109 0 38 :=
  (Route.ab (Route.bc (Route.split 11 24 4 4 4 4 0 0 19 19 109 (Route.bc (Route.ab cell769)) (Route.bc (Route.ab cell769)))))
private theorem cell771 : Route 11 15 24 13 0 104 74 :=
  (Route.bc (Route.split 11 24 7 8 5 8 0 0 36 38 104 (Route.bc (Route.ab cell767)) (Route.bc (Route.ab cell770))))
private theorem cell772 : Route 5 8 10 1 1 28 15 :=
  (Route.split 5 8 3 7 0 1 0 1 9 19 15 (Route.bc (Route.ab cell762)) (Route.bc cell764))
private theorem cell773 : Route 5 10 16 2 2 30 27 :=
  (Route.split 5 10 8 8 1 1 1 1 15 15 27 (Route.bc cell772) (Route.bc cell772))
private theorem cell774 : Route 5 10 24 3 3 45 26 :=
  (Route.split 5 10 8 16 1 2 1 2 15 30 26 (Route.bc cell772) cell773)
private theorem cell775 : Route 6 10 12 2 2 32 28 :=
  (Route.bc (Route.split 6 12 5 5 1 1 1 1 14 14 32 (Route.bc (Route.ab cell447)) (Route.bc (Route.ab cell447))))
private theorem cell776 : Route 6 6 10 0 0 30 18 :=
  (Route.split 6 6 5 5 0 0 0 0 15 15 18 (Route.bc (Route.ab cell445)) (Route.bc (Route.ab cell445)))
private theorem cell777 : Route 3 6 10 0 30 0 9 :=
  (Route.split 3 6 5 5 0 0 15 15 0 0 9 (Route.bc cell129) (Route.bc cell129))
private theorem cell778 : Route 6 6 10 1 1 29 16 :=
  (Route.bc (Route.split 6 10 3 3 1 0 1 0 7 9 29 (Route.bc (Route.ab cell487)) (Route.bc (Route.ab cell777))))
private theorem cell779 : Route 6 10 12 1 1 34 29 :=
  (Route.split 6 10 6 6 0 1 0 1 18 16 29 (Route.bc cell776) (Route.bc cell778))
private theorem cell780 : Route 6 10 24 3 3 66 27 :=
  (Route.split 6 10 12 12 2 1 2 1 32 34 27 cell775 cell779)
private theorem cell781 : Route 10 11 24 6 111 0 53 :=
  (Route.bc (Route.split 10 24 5 6 3 3 45 66 26 27 0 (Route.bc (Route.ab cell774)) (Route.bc (Route.ab cell780))))
private theorem cell782 : Route 11 17 24 11 0 106 89 :=
  (Route.bc (Route.split 11 24 7 10 5 6 0 0 36 53 106 (Route.bc (Route.ab cell767)) (Route.bc (Route.ab cell781))))
private theorem cell783 : Route 11 24 32 24 0 163 93 :=
  (Route.split 11 24 15 17 13 11 0 0 74 89 93 (Route.bc cell771) (Route.bc cell782))
private theorem cell784 : Route 11 32 41 37 0 164 150 :=
  (Route.split 11 32 17 24 13 24 0 0 71 93 150 (Route.bc cell758) (Route.bc cell783))
private theorem cell785 : Route 11 32 75 63 0 306 124 :=
  (Route.split 11 32 34 41 26 37 0 0 142 164 124 cell759 cell784)
private theorem cell786 : Route 1 2 11 0 12 5 0 :=
  (Route.bc (Route.split 1 11 1 1 0 0 6 6 0 0 5 (Route.bc (Route.ab cell133)) (Route.bc (Route.ab cell133))))
private theorem cell787 : Route 1 4 11 0 24 5 0 :=
  (Route.bc (Route.split 1 11 2 2 0 0 12 12 0 0 5 (Route.bc cell786) (Route.bc cell786)))
private theorem cell788 : Route 1 5 11 0 30 5 0 :=
  (Route.split 1 5 5 6 0 0 15 15 2 3 0 (Route.bc cell533) cell53)
private theorem cell789 : Route 1 9 11 0 54 5 0 :=
  (Route.bc (Route.split 1 11 4 5 0 0 24 30 0 0 5 (Route.bc cell787) (Route.bc cell788)))
private theorem cell790 : Route 2 9 11 0 54 10 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 1 0 0 5 5 0 0 54 (Route.bc (Route.ab cell789)) (Route.bc (Route.ab cell789)))))
private theorem cell791 : Route 4 9 11 0 54 20 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 0 0 10 10 0 0 54 (Route.bc (Route.ab cell790)) (Route.bc (Route.ab cell790)))))
private theorem cell792 : Route 2 2 11 0 9 13 0 :=
  (Route.split 2 2 5 6 0 0 4 5 6 7 0 cell548 cell63)
private theorem cell793 : Route 2 4 11 0 26 9 0 :=
  (Route.bc (Route.split 2 11 2 2 0 0 13 13 0 0 9 (Route.bc (Route.ab cell792)) (Route.bc (Route.ab cell792))))
private theorem cell794 : Route 2 3 11 1 14 8 0 :=
  (Route.split 2 3 5 6 0 1 8 6 3 5 0 cell537 cell277)
private theorem cell795 : Route 2 5 11 1 27 8 0 :=
  (Route.bc (Route.split 2 11 2 3 0 1 13 14 0 0 8 (Route.bc (Route.ab cell792)) (Route.bc cell794)))
private theorem cell796 : Route 2 9 11 1 53 8 0 :=
  (Route.bc (Route.split 2 11 4 5 0 1 26 27 0 0 8 (Route.bc cell793) (Route.bc cell795)))
private theorem cell797 : Route 3 9 11 1 53 13 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 2 0 1 5 8 0 0 53 (Route.bc (Route.ab cell789)) (Route.bc (Route.ab cell796)))))
private theorem cell798 : Route 5 9 11 1 53 23 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 0 1 10 13 0 0 53 (Route.bc (Route.ab cell790)) (Route.bc (Route.ab cell797)))))
private theorem cell799 : Route 9 9 11 1 43 53 0 :=
  (Route.bc (Route.split 9 11 4 5 0 1 20 23 0 0 53 (Route.bc (Route.ab cell791)) (Route.bc (Route.ab cell798))))
private theorem cell800 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc cell143) (Route.bc cell143)))
private theorem cell801 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc cell300) cell268)
private theorem cell802 : Route 4 5 9 1 24 1 7 :=
  (Route.bc (Route.split 4 9 2 3 0 1 8 16 4 3 1 (Route.bc (Route.ab cell800)) (Route.bc (Route.ab cell801))))
private theorem cell803 : Route 5 5 9 0 2 25 10 :=
  (Route.split 5 5 4 5 0 0 1 1 11 14 10 (Route.bc (Route.ab cell157)) (Route.bc cell492))
private theorem cell804 : Route 5 9 9 1 3 17 24 :=
  (Route.split 5 9 4 5 1 0 1 2 7 10 24 (Route.bc (Route.ab cell802)) (Route.bc cell803))
private theorem cell805 : Route 4 6 9 1 25 0 11 :=
  (Route.split 4 6 4 5 0 1 12 13 0 0 11 (Route.bc cell681) (Route.bc cell159))
private theorem cell806 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc cell216) (Route.bc cell216))
private theorem cell807 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc cell216) cell806)
private theorem cell808 : Route 5 6 9 2 24 1 12 :=
  (Route.bc (Route.split 5 9 3 3 0 2 9 15 9 3 1 (Route.bc (Route.ab cell807)) (Route.bc (Route.ab cell294))))
private theorem cell809 : Route 6 9 9 3 1 23 23 :=
  (Route.split 6 9 4 5 1 2 0 1 11 12 23 (Route.bc (Route.ab cell805)) (Route.bc (Route.ab cell808)))
private theorem cell810 : Route 9 9 11 4 40 47 0 :=
  (Route.split 9 9 5 6 1 3 17 23 24 23 0 (Route.bc (Route.ab cell804)) (Route.bc (Route.ab cell809)))
private theorem cell811 : Route 9 11 18 5 100 0 39 :=
  (Route.split 9 11 9 9 1 4 53 47 0 0 39 (Route.bc (Route.ab cell799)) (Route.bc (Route.ab cell810)))
private theorem cell812 : Route 11 18 18 10 0 78 95 :=
  (Route.split 11 18 9 9 5 5 0 0 39 39 95 (Route.bc (Route.ab cell811)) (Route.bc (Route.ab cell811)))
private theorem cell813 : Route 3 9 11 1 44 16 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 2 0 1 6 10 0 0 44 (Route.bc (Route.ab cell139)) (Route.bc (Route.ab cell148)))))
private theorem cell814 : Route 5 9 11 1 44 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 0 1 12 16 0 0 44 (Route.bc (Route.ab cell140)) (Route.bc (Route.ab cell813)))))
private theorem cell815 : Route 9 10 11 2 56 43 0 :=
  (Route.bc (Route.split 9 11 5 5 1 1 28 28 0 0 43 (Route.bc (Route.ab cell814)) (Route.bc (Route.ab cell814))))
private theorem cell816 : Route 9 11 18 3 102 0 42 :=
  (Route.split 9 11 8 10 1 2 46 56 0 0 42 (Route.bc (Route.ab cell753)) (Route.bc cell815))
private theorem cell817 : Route 11 18 18 8 0 81 97 :=
  (Route.split 11 18 9 9 5 3 0 0 39 42 97 (Route.bc (Route.ab cell811)) (Route.bc (Route.ab cell816)))
private theorem cell818 : Route 11 18 36 18 0 159 87 :=
  (Route.split 11 18 18 18 10 8 0 0 78 81 87 cell812 cell817)
private theorem cell819 : Route 1 3 11 0 15 6 0 :=
  (Route.split 1 3 5 6 0 0 6 9 3 3 0 cell27 cell7)
private theorem cell820 : Route 2 3 11 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 6 6 0 0 15 (Route.bc (Route.ab cell819)) (Route.bc (Route.ab cell819)))))
private theorem cell821 : Route 3 4 11 0 24 15 0 :=
  (Route.bc (Route.split 3 11 2 2 0 0 12 12 0 0 15 (Route.bc (Route.ab cell820)) (Route.bc (Route.ab cell820))))
private theorem cell822 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab cell28)) (Route.bc (Route.ab cell16)))
private theorem cell823 : Route 3 5 11 0 30 15 0 :=
  (Route.split 3 5 5 6 0 0 15 15 6 9 0 (Route.bc cell822) cell129)
private theorem cell824 : Route 3 9 11 0 54 15 0 :=
  (Route.bc (Route.split 3 11 4 5 0 0 24 30 0 0 15 (Route.bc cell821) (Route.bc cell823)))
private theorem cell825 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab cell27)) (Route.bc (Route.ab cell26)))))
private theorem cell826 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab cell28)) (Route.bc (Route.ab cell825)))
private theorem cell827 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab cell14)) cell316)
private theorem cell828 : Route 3 5 6 0 13 9 1 :=
  (Route.split 3 5 3 3 0 0 9 4 3 6 1 (Route.bc (Route.ab cell216)) (Route.bc (Route.ab cell827)))
private theorem cell829 : Route 3 5 11 1 26 14 0 :=
  (Route.split 3 5 5 6 1 0 13 13 5 9 0 (Route.bc cell826) cell828)
private theorem cell830 : Route 3 9 11 1 50 14 0 :=
  (Route.bc (Route.split 3 11 4 5 0 1 24 26 0 0 14 (Route.bc cell821) (Route.bc cell829)))
private theorem cell831 : Route 3 11 18 1 104 0 14 :=
  (Route.split 3 11 9 9 0 1 54 50 0 0 14 (Route.bc cell824) (Route.bc cell830))
private theorem cell832 : Route 6 11 18 2 103 0 28 :=
  (Route.ab (Route.bc (Route.split 11 18 3 3 1 1 0 0 14 14 103 (Route.bc (Route.ab cell831)) (Route.bc (Route.ab cell831)))))
private theorem cell833 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab cell660)) (Route.bc cell381))
private theorem cell834 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 4 5 0 1 8 7 0 1 5 cell661 cell833)
private theorem cell835 : Route 3 4 7 0 15 8 1 :=
  (Route.split 3 4 3 4 0 0 7 8 3 5 1 (Route.bc (Route.ab cell87)) (Route.bc cell631))
private theorem cell836 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab cell34)) (Route.bc (Route.ab cell34))))
private theorem cell837 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc cell4) cell31)
private theorem cell838 : Route 1 5 7 0 20 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 8 12 0 0 3 (Route.bc cell836) (Route.bc cell837)))
private theorem cell839 : Route 2 2 7 0 5 9 0 :=
  (Route.split 2 2 3 4 0 0 2 3 4 5 0 cell62 cell68)
private theorem cell840 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab cell318)) (Route.bc (Route.ab cell577))))
private theorem cell841 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 1 0 3 7 2 2 0 (Route.bc cell57) cell840)
private theorem cell842 : Route 2 5 7 1 19 4 0 :=
  (Route.bc (Route.split 2 7 2 3 0 1 9 10 0 0 4 (Route.bc (Route.ab cell839)) (Route.bc cell841)))
private theorem cell843 : Route 3 5 7 1 19 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 3 4 0 0 19 (Route.bc (Route.ab cell838)) (Route.bc (Route.ab cell842)))))
private theorem cell844 : Route 3 7 9 1 34 1 7 :=
  (Route.split 3 7 4 5 0 1 15 19 1 0 7 (Route.bc cell835) (Route.bc cell843))
private theorem cell845 : Route 3 9 11 2 49 12 0 :=
  (Route.split 3 9 4 7 1 1 15 34 5 7 0 (Route.bc cell834) (Route.bc cell844))
private theorem cell846 : Route 3 11 18 3 102 0 11 :=
  (Route.split 3 11 9 9 1 2 53 49 0 0 11 (Route.bc cell797) (Route.bc cell845))
private theorem cell847 : Route 6 11 18 4 101 0 25 :=
  (Route.ab (Route.bc (Route.split 11 18 3 3 1 3 0 0 14 11 101 (Route.bc (Route.ab cell831)) (Route.bc (Route.ab cell846)))))
private theorem cell848 : Route 11 12 18 6 0 99 53 :=
  (Route.bc (Route.split 11 18 6 6 2 4 0 0 28 25 99 (Route.bc (Route.ab cell832)) (Route.bc (Route.ab cell847))))
private theorem cell849 : Route 11 18 21 11 0 92 94 :=
  (Route.split 11 18 9 12 5 6 0 0 39 53 94 (Route.bc (Route.ab cell811)) (Route.bc cell848))
private theorem cell850 : Route 11 18 39 19 0 173 86 :=
  (Route.split 11 18 18 21 8 11 0 0 81 92 86 cell817 cell849)
private theorem cell851 : Route 11 18 75 37 0 332 68 :=
  (Route.split 11 18 36 39 18 19 0 0 159 173 68 cell818 cell850)
private theorem cell852 : Route 11 36 75 74 0 295 136 :=
  (Route.bc (Route.split 11 75 18 18 37 37 0 0 68 68 295 (Route.bc cell851) (Route.bc cell851)))
private theorem cell853 : Route 11 68 75 137 0 232 260 :=
  (Route.bc (Route.split 11 75 32 36 63 74 0 0 124 136 232 (Route.bc cell785) (Route.bc cell852)))
theorem route139_3 : Route 11 68 75 137 0 232 260 := cell853
#print axioms route139_3
private theorem cell854 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 cell623 cell239)
private theorem cell855 : Route 2 3 16 0 3 14 3 :=
  (Route.split 2 3 8 8 0 0 0 3 8 6 3 cell624 cell854)
private theorem cell856 : Route 2 4 16 1 4 13 3 :=
  (Route.split 2 4 8 8 0 1 2 2 7 6 3 cell559 cell565)
private theorem cell857 : Route 2 7 16 1 7 13 6 :=
  (Route.bc (Route.split 2 16 3 4 0 1 3 4 3 3 13 (Route.bc cell855) (Route.bc cell856)))
private theorem cell858 : Route 4 7 16 2 6 26 12 :=
  (Route.ab (Route.bc (Route.split 7 16 2 2 1 1 13 13 6 6 6 (Route.bc (Route.ab cell857)) (Route.bc (Route.ab cell857)))))
private theorem cell859 : Route 6 7 16 3 5 39 18 :=
  (Route.ab (Route.bc (Route.split 7 16 2 4 1 2 13 26 6 12 5 (Route.bc (Route.ab cell857)) (Route.bc (Route.ab cell858)))))
private theorem cell860 : Route 6 7 29 5 6 74 16 :=
  (Route.split 6 7 13 16 2 3 1 5 35 39 16 cell388 cell859)
private theorem cell861 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab cell129)) (Route.bc (Route.ab cell269)))
private theorem cell862 : Route 5 6 14 2 36 2 13 :=
  (Route.split 5 6 7 7 1 1 18 18 1 1 13 cell861 cell861)
private theorem cell863 : Route 6 9 14 3 4 35 24 :=
  (Route.bc (Route.split 6 14 4 5 1 2 2 2 11 13 35 (Route.bc (Route.ab cell683)) (Route.bc (Route.ab cell862))))
private theorem cell864 : Route 2 6 8 0 21 1 6 :=
  (Route.bc (Route.split 2 8 2 4 0 0 7 14 2 4 1 (Route.bc (Route.ab cell558)) (Route.bc cell664)))
private theorem cell865 : Route 4 6 8 0 21 2 12 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 0 0 1 1 6 6 21 (Route.bc (Route.ab cell864)) (Route.bc (Route.ab cell864)))))
private theorem cell866 : Route 4 6 15 1 40 2 11 :=
  (Route.split 4 6 7 8 1 0 19 21 0 2 11 cell682 cell865)
private theorem cell867 : Route 5 6 15 2 39 2 13 :=
  (Route.split 5 6 7 8 1 1 18 21 1 1 13 cell861 cell270)
private theorem cell868 : Route 6 9 15 3 4 38 24 :=
  (Route.bc (Route.split 6 15 4 5 1 2 2 2 11 13 38 (Route.bc (Route.ab cell866)) (Route.bc (Route.ab cell867))))
private theorem cell869 : Route 6 9 29 6 8 73 21 :=
  (Route.split 6 9 14 15 3 3 4 4 35 38 21 cell863 cell868)
private theorem cell870 : Route 6 16 29 11 14 68 37 :=
  (Route.bc (Route.split 6 29 7 9 5 6 6 8 16 21 68 (Route.bc cell860) (Route.bc cell869)))
private theorem cell871 : Route 3 7 8 1 2 14 6 :=
  (Route.bc (Route.split 3 8 3 4 0 1 1 1 3 3 14 (Route.bc cell390) (Route.bc cell301)))
private theorem cell872 : Route 3 7 16 2 4 28 5 :=
  (Route.split 3 7 8 8 1 1 2 2 14 14 5 cell871 cell871)
private theorem cell873 : Route 3 6 7 0 2 13 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 1 1 3 3 13 (Route.bc cell352) (Route.bc cell352)))
private theorem cell874 : Route 3 7 9 0 3 9 13 :=
  (Route.split 3 7 3 6 0 0 1 2 3 6 13 (Route.bc cell352) (Route.bc cell873))
private theorem cell875 : Route 3 7 16 1 5 15 12 :=
  (Route.split 3 7 7 9 1 0 2 3 6 9 12 cell353 cell874)
private theorem cell876 : Route 6 7 16 3 3 43 17 :=
  (Route.ab (Route.bc (Route.split 7 16 3 3 2 1 28 15 5 12 3 (Route.bc (Route.ab cell872)) (Route.bc (Route.ab cell875)))))
private theorem cell877 : Route 6 14 16 6 6 40 34 :=
  (Route.bc (Route.split 6 16 7 7 3 3 3 3 17 17 40 (Route.bc cell876) (Route.bc cell876)))
private theorem cell878 : Route 3 8 10 2 2 12 10 :=
  (Route.bc (Route.split 3 10 4 4 1 1 1 1 5 5 12 (Route.bc cell208) (Route.bc cell208)))
private theorem cell879 : Route 3 6 8 0 2 11 9 :=
  (Route.split 3 6 4 4 0 0 0 2 6 5 9 (Route.bc cell209) (Route.bc cell211))
private theorem cell880 : Route 3 8 10 1 3 14 10 :=
  (Route.split 3 8 4 6 1 0 1 2 5 9 10 (Route.bc cell560) (Route.bc cell879))
private theorem cell881 : Route 6 8 10 3 1 26 20 :=
  (Route.ab (Route.bc (Route.split 8 10 3 3 2 1 12 14 10 10 1 (Route.bc (Route.ab cell878)) (Route.bc (Route.ab cell880)))))
private theorem cell882 : Route 6 8 16 5 2 41 18 :=
  (Route.split 6 8 6 10 2 3 1 1 15 26 18 (Route.bc cell403) cell881)
private theorem cell883 : Route 6 15 16 8 5 38 35 :=
  (Route.bc (Route.split 6 16 7 8 3 5 3 2 17 18 38 (Route.bc cell876) (Route.bc cell882)))
private theorem cell884 : Route 6 16 29 14 11 69 32 :=
  (Route.split 6 16 14 15 6 8 6 5 34 35 32 (Route.bc cell877) (Route.bc cell883))
private theorem cell885 : Route 12 16 29 25 0 137 69 :=
  (Route.ab (Route.bc (Route.split 16 29 6 6 11 14 68 69 37 32 0 (Route.bc (Route.ab cell870)) (Route.bc (Route.ab cell884)))))
private theorem cell886 : Route 3 4 8 0 0 12 6 :=
  (Route.bc (Route.split 3 8 2 2 0 0 0 0 3 3 12 (Route.bc (Route.ab cell430)) (Route.bc (Route.ab cell430))))
private theorem cell887 : Route 3 8 10 1 5 12 11 :=
  (Route.split 3 8 4 6 0 1 0 5 6 6 11 (Route.bc cell886) (Route.bc cell434))
private theorem cell888 : Route 3 8 14 1 5 18 11 :=
  (Route.split 3 8 4 10 0 1 0 5 6 12 11 (Route.bc cell886) cell887)
private theorem cell889 : Route 3 8 8 2 2 9 10 :=
  (Route.bc (Route.split 3 8 4 4 1 1 1 1 5 5 9 (Route.bc cell560) (Route.bc cell560)))
private theorem cell890 : Route 3 8 14 2 4 19 9 :=
  (Route.split 3 8 6 8 0 2 2 2 9 10 9 (Route.bc cell879) (Route.bc cell889))
private theorem cell891 : Route 6 8 14 3 3 37 20 :=
  (Route.ab (Route.bc (Route.split 8 14 3 3 1 2 18 19 11 9 3 (Route.bc (Route.ab cell888)) (Route.bc (Route.ab cell890)))))
private theorem cell892 : Route 6 9 14 5 2 35 21 :=
  (Route.split 6 9 5 9 2 3 1 1 12 23 21 (Route.bc (Route.ab cell808)) cell809)
private theorem cell893 : Route 6 14 17 8 5 41 32 :=
  (Route.split 6 14 8 9 3 5 3 2 20 21 32 (Route.bc cell891) (Route.bc cell892))
private theorem cell894 : Route 3 6 7 0 19 1 9 :=
  (Route.bc (Route.split 3 7 3 3 0 0 6 13 6 3 1 (Route.bc (Route.ab cell314)) (Route.bc (Route.ab cell352))))
private theorem cell895 : Route 6 7 8 1 2 23 18 :=
  (Route.split 6 7 3 5 0 1 1 1 9 14 18 (Route.bc (Route.ab cell894)) (Route.bc (Route.ab cell861)))
private theorem cell896 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 0 1 6 5 3 (Route.bc cell15) (Route.bc cell215))
private theorem cell897 : Route 3 6 7 1 4 5 10 :=
  (Route.split 3 6 3 4 0 1 1 3 3 2 10 (Route.bc cell896) (Route.bc cell309))
private theorem cell898 : Route 3 7 9 1 5 16 5 :=
  (Route.split 3 7 3 6 0 1 1 4 6 10 5 (Route.bc cell314) (Route.bc cell897))
private theorem cell899 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab cell840)) (Route.bc cell87))
private theorem cell900 : Route 3 5 7 0 4 13 4 :=
  (Route.split 3 5 3 4 0 0 1 3 6 7 4 (Route.bc cell827) (Route.bc cell899))
private theorem cell901 : Route 3 7 9 1 5 7 12 :=
  (Route.split 3 7 4 5 1 0 1 4 3 4 12 (Route.bc cell223) (Route.bc cell900))
private theorem cell902 : Route 6 7 9 2 4 23 17 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 16 7 5 12 4 (Route.bc (Route.ab cell898)) (Route.bc (Route.ab cell901)))))
private theorem cell903 : Route 6 7 17 3 6 46 16 :=
  (Route.split 6 7 8 9 1 2 2 4 23 23 16 cell895 cell902)
private theorem cell904 : Route 4 6 8 2 20 0 10 :=
  (Route.bc (Route.split 4 8 3 3 1 1 10 10 5 5 0 (Route.bc (Route.ab cell560)) (Route.bc (Route.ab cell560))))
private theorem cell905 : Route 6 8 8 3 2 19 20 :=
  (Route.bc (Route.split 6 8 4 4 2 1 0 2 10 10 19 (Route.bc (Route.ab cell904)) (Route.bc (Route.ab cell395))))
private theorem cell906 : Route 6 8 9 2 3 24 20 :=
  (Route.split 6 8 4 5 1 1 2 1 10 14 20 (Route.bc (Route.ab cell395)) (Route.bc (Route.ab cell270)))
private theorem cell907 : Route 6 8 17 5 5 44 17 :=
  (Route.split 6 8 8 9 3 2 2 3 20 24 17 (Route.bc cell905) cell906)
private theorem cell908 : Route 6 15 17 8 11 41 33 :=
  (Route.bc (Route.split 6 17 7 8 3 5 6 5 16 17 41 (Route.bc cell903) (Route.bc cell907)))
private theorem cell909 : Route 6 17 29 16 16 65 33 :=
  (Route.split 6 17 14 15 8 8 5 11 32 33 33 (Route.bc cell893) (Route.bc cell908))
private theorem cell910 : Route 12 17 29 32 0 130 66 :=
  (Route.ab (Route.bc (Route.split 17 29 6 6 16 16 65 65 33 33 0 (Route.bc (Route.ab cell909)) (Route.bc (Route.ab cell909)))))
private theorem cell911 : Route 12 29 33 57 0 135 105 :=
  (Route.split 12 29 16 17 25 32 0 0 69 66 105 (Route.bc cell885) (Route.bc cell910))
private theorem cell912 : Route 6 7 20 4 3 54 16 :=
  (Route.split 6 7 7 13 2 2 1 2 18 36 16 cell354 cell355)
private theorem cell913 : Route 6 8 11 3 3 29 19 :=
  (Route.split 6 8 5 6 1 2 1 2 14 15 19 (Route.bc (Route.ab cell270)) (Route.bc cell357))
private theorem cell914 : Route 6 8 20 5 6 53 17 :=
  (Route.split 6 8 9 11 2 3 3 3 24 29 17 cell906 cell913)
private theorem cell915 : Route 6 15 20 9 9 49 33 :=
  (Route.bc (Route.split 6 20 7 8 4 5 3 6 16 17 49 (Route.bc cell912) (Route.bc cell914)))
private theorem cell916 : Route 6 15 33 15 14 81 27 :=
  (Route.split 6 15 13 20 6 9 5 9 32 49 27 (Route.bc cell364) cell915)
private theorem cell917 : Route 2 3 18 1 24 1 2 :=
  (Route.split 2 3 9 9 1 0 12 12 0 1 2 cell146 cell144)
private theorem cell918 : Route 3 4 18 2 2 23 4 :=
  (Route.bc (Route.split 3 18 2 2 1 1 1 1 2 2 23 (Route.bc (Route.ab cell917)) (Route.bc (Route.ab cell917))))
private theorem cell919 : Route 3 8 18 4 4 21 8 :=
  (Route.bc (Route.split 3 18 4 4 2 2 2 2 4 4 21 (Route.bc cell918) (Route.bc cell918)))
private theorem cell920 : Route 3 8 18 1 5 24 11 :=
  (Route.split 3 8 6 12 0 1 0 5 9 15 11 (Route.bc cell429) cell435)
private theorem cell921 : Route 3 16 18 5 9 20 19 :=
  (Route.bc (Route.split 3 18 8 8 4 1 4 5 8 11 20 (Route.bc cell919) (Route.bc cell920)))
private theorem cell922 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab cell39)) (Route.bc (Route.ab cell39))))
private theorem cell923 : Route 2 3 7 1 8 3 1 :=
  (Route.split 2 3 3 4 1 0 3 5 1 2 1 cell278 cell431)
private theorem cell924 : Route 3 4 7 1 4 8 4 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 3 3 1 8 (Route.bc (Route.ab cell39)) (Route.bc (Route.ab cell923))))
private theorem cell925 : Route 3 7 8 1 6 10 8 :=
  (Route.split 3 7 4 4 0 1 2 4 6 4 8 (Route.bc cell922) (Route.bc cell924))
private theorem cell926 : Route 3 8 17 2 9 22 9 :=
  (Route.split 3 8 7 10 1 1 6 3 8 14 9 (Route.bc cell925) cell880)
private theorem cell927 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab cell6)) (Route.bc (Route.ab cell184))))
private theorem cell928 : Route 3 3 6 0 4 8 3 :=
  (Route.split 3 3 3 3 0 0 2 2 4 4 3 (Route.bc cell927) (Route.bc cell927))
private theorem cell929 : Route 3 6 7 1 5 8 7 :=
  (Route.split 3 6 3 4 0 1 4 1 3 5 7 (Route.bc cell928) (Route.bc cell166))
private theorem cell930 : Route 3 7 10 1 7 13 8 :=
  (Route.split 3 7 4 6 0 1 2 5 6 7 8 (Route.bc cell922) (Route.bc cell929))
private theorem cell931 : Route 3 10 17 2 10 22 12 :=
  (Route.split 3 10 7 10 1 1 7 3 8 14 12 (Route.bc cell930) (Route.bc cell214))
private theorem cell932 : Route 3 17 18 4 19 21 20 :=
  (Route.split 3 17 8 10 2 2 9 10 9 12 20 (Route.bc cell926) (Route.bc cell931))
private theorem cell933 : Route 3 18 33 9 28 39 16 :=
  (Route.split 3 18 16 17 5 4 9 19 19 20 16 (Route.bc cell921) (Route.bc cell932))
private theorem cell934 : Route 6 18 33 18 19 78 32 :=
  (Route.ab (Route.bc (Route.split 18 33 3 3 9 9 39 39 16 16 19 (Route.bc (Route.ab cell933)) (Route.bc (Route.ab cell933)))))
private theorem cell935 : Route 6 33 33 33 33 59 63 :=
  (Route.split 6 33 15 18 15 18 14 19 27 32 63 (Route.bc cell916) (Route.bc cell934))
private theorem cell936 : Route 12 33 33 66 0 118 126 :=
  (Route.ab (Route.bc (Route.split 33 33 6 6 33 33 59 59 63 63 0 (Route.bc (Route.ab cell935)) (Route.bc (Route.ab cell935)))))
private theorem cell937 : Route 12 33 62 123 0 223 69 :=
  (Route.split 12 33 29 33 57 66 0 0 105 118 69 (Route.bc cell911) cell936)
private theorem cell938 : Route 3 3 9 0 1 17 3 :=
  (Route.split 3 3 4 5 0 0 0 1 8 9 3 cell389 cell216)
private theorem cell939 : Route 3 7 9 1 2 16 6 :=
  (Route.bc (Route.split 3 9 3 4 0 1 1 1 3 3 16 (Route.bc cell938) (Route.bc cell801)))
private theorem cell940 : Route 6 7 9 1 2 25 19 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 0 16 9 6 13 2 (Route.bc (Route.ab cell939)) (Route.bc (Route.ab cell874)))))
private theorem cell941 : Route 6 7 10 3 2 25 17 :=
  (Route.split 6 7 4 6 1 2 0 2 11 14 17 (Route.bc (Route.ab cell682)) (Route.bc cell369))
private theorem cell942 : Route 6 7 19 4 4 50 16 :=
  (Route.split 6 7 9 10 1 3 2 2 25 25 16 cell940 cell941)
private theorem cell943 : Route 6 7 35 7 7 93 13 :=
  (Route.split 6 7 16 19 3 4 3 4 43 50 13 cell876 cell942)
private theorem cell944 : Route 2 6 7 1 18 0 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 9 9 3 2 0 (Route.bc cell39) (Route.bc cell110)))
private theorem cell945 : Route 6 7 7 2 1 17 19 :=
  (Route.bc (Route.split 6 7 2 5 1 1 0 1 5 14 17 (Route.bc (Route.ab cell944)) (Route.bc (Route.ab cell861))))
private theorem cell946 : Route 6 7 15 3 3 42 16 :=
  (Route.split 6 7 7 8 2 1 1 2 19 23 16 (Route.bc cell945) cell895)
private theorem cell947 : Route 6 7 10 2 2 28 17 :=
  (Route.split 6 7 5 5 1 1 1 1 14 14 17 (Route.bc (Route.ab cell861)) (Route.bc (Route.ab cell861)))
private theorem cell948 : Route 6 7 20 4 4 56 15 :=
  (Route.split 6 7 10 10 2 2 2 2 28 28 15 cell947 cell947)
private theorem cell949 : Route 6 7 35 7 7 98 12 :=
  (Route.split 6 7 15 20 3 4 3 4 42 56 12 cell946 cell948)
private theorem cell950 : Route 7 12 35 14 191 0 25 :=
  (Route.bc (Route.split 7 35 6 6 7 7 93 98 13 12 0 (Route.bc (Route.ab cell943)) (Route.bc (Route.ab cell949))))
private theorem cell951 : Route 2 6 8 0 25 1 5 :=
  (Route.split 2 6 4 4 0 0 11 14 1 0 5 (Route.bc cell393) (Route.bc cell64))
private theorem cell952 : Route 2 8 12 1 46 10 0 :=
  (Route.split 2 8 6 6 1 0 21 25 5 5 0 (Route.bc cell361) (Route.bc cell951))
private theorem cell953 : Route 4 8 12 2 45 20 0 :=
  (Route.ab (Route.bc (Route.split 8 12 2 2 1 1 10 10 0 0 45 (Route.bc (Route.ab cell952)) (Route.bc (Route.ab cell952)))))
private theorem cell954 : Route 4 12 16 4 90 0 18 :=
  (Route.split 4 12 8 8 2 2 45 45 0 0 18 (Route.bc cell953) (Route.bc cell953))
private theorem cell955 : Route 2 6 6 0 15 1 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 10 2 4 1 (Route.bc (Route.ab cell66)) (Route.bc cell379)))
private theorem cell956 : Route 4 6 6 0 15 2 12 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 1 1 6 6 15 (Route.bc (Route.ab cell955)) (Route.bc (Route.ab cell955)))))
private theorem cell957 : Route 4 6 11 1 28 2 11 :=
  (Route.split 4 6 5 6 1 0 13 15 0 2 11 (Route.bc cell159) cell956)
private theorem cell958 : Route 4 4 6 1 9 12 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 0 5 7 0 0 9 (Route.bc (Route.ab cell360)) (Route.bc (Route.ab cell585)))))
private theorem cell959 : Route 4 6 6 1 19 0 9 :=
  (Route.split 4 6 2 4 0 1 7 12 0 0 9 (Route.bc (Route.ab cell585)) (Route.bc (Route.ab cell958)))
private theorem cell960 : Route 4 6 11 2 33 1 8 :=
  (Route.split 4 6 5 6 1 1 14 19 1 0 8 (Route.bc cell269) cell959)
private theorem cell961 : Route 4 11 12 3 61 19 0 :=
  (Route.split 4 11 6 6 1 2 28 33 11 8 0 (Route.bc cell957) (Route.bc cell960))
private theorem cell962 : Route 4 12 19 5 106 0 17 :=
  (Route.split 4 12 8 11 2 3 45 61 0 0 17 (Route.bc cell953) (Route.bc cell961))
private theorem cell963 : Route 4 12 35 9 196 0 13 :=
  (Route.split 4 12 16 19 4 5 90 106 0 0 13 cell954 cell962)
private theorem cell964 : Route 8 12 35 18 187 0 26 :=
  (Route.ab (Route.bc (Route.split 12 35 4 4 9 9 0 0 13 13 187 (Route.bc (Route.ab cell963)) (Route.bc (Route.ab cell963)))))
private theorem cell965 : Route 12 15 35 32 0 173 51 :=
  (Route.bc (Route.split 12 35 7 8 14 18 0 0 25 26 173 (Route.bc (Route.ab cell950)) (Route.bc (Route.ab cell964))))
private theorem cell966 : Route 8 8 12 4 41 42 0 :=
  (Route.ab (Route.bc (Route.split 8 12 4 4 2 2 21 21 0 0 41 (Route.bc (Route.ab cell699)) (Route.bc (Route.ab cell699)))))
private theorem cell967 : Route 8 12 16 8 82 0 38 :=
  (Route.split 8 12 8 8 4 4 41 41 0 0 38 (Route.bc cell966) (Route.bc cell966))
private theorem cell968 : Route 2 5 6 0 12 6 1 :=
  (Route.split 2 5 3 3 0 0 6 6 3 3 1 (Route.bc cell59) (Route.bc cell59))
private theorem cell969 : Route 4 5 6 0 12 12 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 1 1 12 (Route.bc (Route.ab cell968)) (Route.bc (Route.ab cell968)))))
private theorem cell970 : Route 4 6 9 1 22 2 11 :=
  (Route.split 4 6 4 5 1 0 10 12 0 2 11 (Route.bc cell684) (Route.bc cell969))
private theorem cell971 : Route 4 6 16 1 43 2 11 :=
  (Route.split 4 6 7 9 0 1 21 22 0 2 11 cell274 cell970)
private theorem cell972 : Route 6 9 16 3 4 41 24 :=
  (Route.bc (Route.split 6 16 4 5 1 2 2 2 11 13 41 (Route.bc (Route.ab cell971)) (Route.bc (Route.ab cell555))))
private theorem cell973 : Route 6 9 16 4 3 42 22 :=
  (Route.split 6 9 7 9 1 3 2 1 19 23 22 (Route.bc cell940) cell809)
private theorem cell974 : Route 9 12 16 7 83 0 46 :=
  (Route.bc (Route.split 9 16 6 6 3 4 41 42 24 22 0 (Route.bc (Route.ab cell972)) (Route.bc (Route.ab cell973))))
private theorem cell975 : Route 12 16 17 15 0 84 75 :=
  (Route.split 12 16 8 9 8 7 0 0 38 46 75 (Route.bc (Route.ab cell967)) (Route.bc (Route.ab cell974)))
private theorem cell976 : Route 12 16 18 14 0 92 76 :=
  (Route.split 12 16 9 9 7 7 0 0 46 46 76 (Route.bc (Route.ab cell974)) (Route.bc (Route.ab cell974)))
private theorem cell977 : Route 12 16 35 29 0 176 61 :=
  (Route.split 12 16 17 18 15 14 0 0 84 92 61 cell975 cell976)
private theorem cell978 : Route 12 31 35 61 0 144 112 :=
  (Route.bc (Route.split 12 35 15 16 32 29 0 0 51 61 144 (Route.bc cell965) (Route.bc cell977)))
private theorem cell979 : Route 12 35 62 122 0 224 83 :=
  (Route.split 12 35 31 31 61 61 0 0 112 112 83 (Route.bc cell978) (Route.bc cell978))
private theorem cell980 : Route 12 62 68 245 0 152 101 :=
  (Route.split 12 62 33 35 123 122 0 0 69 83 101 (Route.bc cell937) (Route.bc cell979))
theorem route139_4 : Route 12 68 62 245 0 101 152 := (Route.bc cell980)
#print axioms route139_4
private theorem cell981 : Route 1 18 37 0 18 36 0 :=
  (Route.bc (Route.split 1 37 9 9 0 0 9 9 0 0 36 (Route.bc cell716) (Route.bc cell716)))
private theorem cell982 : Route 1 35 37 0 35 36 0 :=
  (Route.bc (Route.split 1 37 17 18 0 0 17 18 0 0 36 (Route.bc cell717) (Route.bc cell981)))
private theorem cell983 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 cell0 cell542)
private theorem cell984 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 cell0 cell983)
private theorem cell985 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc cell651) (Route.bc (Route.ab cell984))))
private theorem cell986 : Route 1 3 4 0 1 4 0 :=
  (Route.split 1 3 2 2 0 0 0 1 2 2 0 (Route.bc cell652) (Route.bc cell985))
private theorem cell987 : Route 1 3 8 0 1 8 0 :=
  (Route.split 1 3 4 4 0 0 0 1 4 4 0 cell653 cell986)
private theorem cell988 : Route 1 3 8 0 0 8 0 :=
  (Route.split 1 3 4 4 0 0 0 0 4 4 0 cell653 cell653)
private theorem cell989 : Route 1 3 16 0 1 16 0 :=
  (Route.split 1 3 8 8 0 0 1 0 8 8 0 cell987 cell988)
private theorem cell990 : Route 1 3 37 0 4 36 0 :=
  (Route.split 1 3 16 21 0 0 1 3 16 20 0 cell989 cell103)
private theorem cell991 : Route 1 5 37 0 6 36 0 :=
  (Route.bc (Route.split 1 37 2 3 0 0 2 4 0 0 36 (Route.bc cell711) (Route.bc cell990)))
private theorem cell992 : Route 1 9 37 0 10 36 0 :=
  (Route.bc (Route.split 1 37 4 5 0 0 4 6 0 0 36 (Route.bc cell712) (Route.bc cell991)))
private theorem cell993 : Route 1 18 37 0 19 36 0 :=
  (Route.bc (Route.split 1 37 9 9 0 0 9 10 0 0 36 (Route.bc cell716) (Route.bc cell992)))
private theorem cell994 : Route 1 36 37 0 37 36 0 :=
  (Route.bc (Route.split 1 37 18 18 0 0 18 19 0 0 36 (Route.bc cell981) (Route.bc cell993)))
private theorem cell995 : Route 1 37 71 0 72 0 36 :=
  (Route.split 1 37 35 36 0 0 35 37 0 0 36 (Route.bc cell982) (Route.bc cell994))
theorem route139_5 : Route 1 71 37 0 72 36 0 := (Route.bc cell995)
#print axioms route139_5
private theorem cell996 : Route 9 11 17 3 96 0 42 :=
  (Route.split 9 11 7 10 1 2 40 56 0 0 42 (Route.bc (Route.ab cell150)) (Route.bc cell815))
private theorem cell997 : Route 11 17 18 6 0 84 93 :=
  (Route.split 11 17 9 9 3 3 0 0 42 42 93 (Route.bc (Route.ab cell996)) (Route.bc (Route.ab cell996)))
private theorem cell998 : Route 4 5 5 0 10 0 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 6 6 10 (Route.bc (Route.ab cell154)) (Route.bc (Route.ab cell154)))))
private theorem cell999 : Route 5 5 8 0 1 23 10 :=
  (Route.split 5 5 4 4 0 0 1 0 11 12 10 (Route.bc (Route.ab cell157)) (Route.bc (Route.ab cell998)))
private theorem cell1000 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab cell537)) (Route.bc cell825))
private theorem cell1001 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab cell533)) (Route.bc (Route.ab cell538)))))
private theorem cell1002 : Route 5 5 5 0 1 9 15 :=
  (Route.split 5 5 2 3 0 0 0 1 4 5 15 (Route.bc (Route.ab cell534)) (Route.bc (Route.ab cell1001)))
private theorem cell1003 : Route 5 5 8 1 2 22 8 :=
  (Route.split 5 5 3 5 1 0 1 1 7 15 8 (Route.bc (Route.ab cell1000)) (Route.bc cell1002))
private theorem cell1004 : Route 5 8 10 1 3 18 22 :=
  (Route.split 5 8 5 5 0 1 1 2 10 8 22 (Route.bc cell999) (Route.bc cell1003))
private theorem cell1005 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab cell121)) (Route.bc (Route.ab cell550))))
private theorem cell1006 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab cell125)) (Route.bc cell1005))
private theorem cell1007 : Route 5 5 6 2 1 15 7 :=
  (Route.split 5 5 3 3 1 1 0 1 8 7 7 (Route.bc (Route.ab cell1006)) (Route.bc (Route.ab cell1000)))
private theorem cell1008 : Route 5 5 9 3 1 23 6 :=
  (Route.split 5 5 3 6 1 2 0 1 8 15 6 (Route.bc (Route.ab cell1006)) cell1007)
private theorem cell1009 : Route 5 5 9 0 1 26 10 :=
  (Route.split 5 5 4 5 0 0 0 1 12 14 10 (Route.bc (Route.ab cell998)) (Route.bc cell492))
private theorem cell1010 : Route 5 9 10 3 2 16 23 :=
  (Route.split 5 9 5 5 3 0 1 1 6 10 23 (Route.bc cell1008) (Route.bc cell1009))
private theorem cell1011 : Route 5 10 17 4 5 45 15 :=
  (Route.split 5 10 8 9 1 3 3 2 22 23 15 (Route.bc cell1004) (Route.bc cell1010))
private theorem cell1012 : Route 2 3 10 1 17 1 1 :=
  (Route.split 2 3 5 5 1 0 7 10 1 0 1 cell279 cell187)
private theorem cell1013 : Route 3 3 10 0 2 18 3 :=
  (Route.split 3 3 5 5 0 0 1 1 9 9 3 cell216 cell216)
private theorem cell1014 : Route 3 5 10 1 3 17 4 :=
  (Route.bc (Route.split 3 10 2 3 1 0 1 2 1 3 17 (Route.bc (Route.ab cell1012)) (Route.bc cell1013)))
private theorem cell1015 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 4 6 1 0 1 2 3 6 8 (Route.bc cell268) cell806)
private theorem cell1016 : Route 5 6 10 2 26 2 12 :=
  (Route.bc (Route.split 5 10 3 3 1 1 17 9 4 8 2 (Route.bc (Route.ab cell1014)) (Route.bc (Route.ab cell1015))))
private theorem cell1017 : Route 5 6 10 1 27 1 14 :=
  (Route.split 5 6 4 6 0 1 12 15 0 1 14 (Route.bc (Route.ab cell263)) cell446)
private theorem cell1018 : Route 6 10 10 3 3 25 26 :=
  (Route.bc (Route.split 6 10 5 5 2 1 2 1 12 14 25 (Route.bc (Route.ab cell1016)) (Route.bc (Route.ab cell1017))))
private theorem cell1019 : Route 6 10 17 5 4 45 23 :=
  (Route.split 6 10 7 10 2 3 1 3 19 26 23 (Route.bc cell284) (Route.bc cell1018))
private theorem cell1020 : Route 10 11 17 9 90 0 38 :=
  (Route.bc (Route.split 10 17 5 6 4 5 45 45 15 23 0 (Route.bc (Route.ab cell1011)) (Route.bc (Route.ab cell1019))))
private theorem cell1021 : Route 11 17 19 12 0 80 87 :=
  (Route.split 11 17 9 10 3 9 0 0 42 38 87 (Route.bc (Route.ab cell996)) (Route.bc (Route.ab cell1020)))
private theorem cell1022 : Route 11 17 37 18 0 164 81 :=
  (Route.split 11 17 18 19 6 12 0 0 84 80 81 cell997 cell1021)
private theorem cell1023 : Route 11 34 37 36 0 146 162 :=
  (Route.bc (Route.split 11 37 17 17 18 18 0 0 81 81 146 (Route.bc cell1022) (Route.bc cell1022)))
private theorem cell1024 : Route 5 9 11 0 45 30 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 0 0 12 18 0 0 45 (Route.bc (Route.ab cell140)) (Route.bc (Route.ab cell131)))))
private theorem cell1025 : Route 9 10 11 1 58 44 0 :=
  (Route.bc (Route.split 9 11 5 5 1 0 28 30 0 0 44 (Route.bc (Route.ab cell814)) (Route.bc (Route.ab cell1024))))
private theorem cell1026 : Route 9 11 20 3 114 0 42 :=
  (Route.split 9 11 10 10 2 1 56 58 0 0 42 (Route.bc cell815) (Route.bc cell1025))
private theorem cell1027 : Route 11 18 20 6 0 111 84 :=
  (Route.bc (Route.split 11 20 9 9 3 3 0 0 42 42 111 (Route.bc (Route.ab cell1026)) (Route.bc (Route.ab cell1026))))
private theorem cell1028 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 0 1 5 4 2 cell142 cell155)
private theorem cell1029 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc cell1028) (Route.bc cell1028)))
private theorem cell1030 : Route 4 5 10 1 22 1 9 :=
  (Route.bc (Route.split 4 10 2 3 0 1 9 13 4 5 1 (Route.bc (Route.ab cell1029)) (Route.bc (Route.ab cell208))))
private theorem cell1031 : Route 5 8 10 2 2 21 18 :=
  (Route.bc (Route.split 5 10 4 4 1 1 1 1 9 9 21 (Route.bc (Route.ab cell1030)) (Route.bc (Route.ab cell1030))))
private theorem cell1032 : Route 5 10 12 3 3 27 20 :=
  (Route.split 5 10 4 8 1 2 1 2 9 18 20 (Route.bc (Route.ab cell1030)) (Route.bc cell1031))
private theorem cell1033 : Route 5 10 20 5 5 45 18 :=
  (Route.split 5 10 8 12 2 3 2 3 18 27 18 (Route.bc cell1031) cell1032)
private theorem cell1034 : Route 4 6 10 2 22 1 11 :=
  (Route.split 4 6 4 6 1 1 9 13 0 1 11 (Route.bc cell958) cell169)
private theorem cell1035 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc cell219) (Route.bc cell267))
private theorem cell1036 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 1 0 10 9 3 5 1 (Route.bc (Route.ab cell1035)) (Route.bc (Route.ab cell211))))
private theorem cell1037 : Route 2 3 6 0 6 0 4 :=
  (Route.split 2 3 3 3 0 0 3 3 0 0 4 cell86 cell86)
private theorem cell1038 : Route 2 6 6 0 15 0 7 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 6 3 4 0 (Route.bc cell179) (Route.bc cell1037)))
private theorem cell1039 : Route 4 6 6 0 15 1 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 1 7 6 15 (Route.bc (Route.ab cell1038)) (Route.bc (Route.ab cell955)))))
private theorem cell1040 : Route 6 6 6 0 1 15 20 :=
  (Route.bc (Route.split 6 6 2 4 0 0 0 1 7 13 15 (Route.bc (Route.ab cell1038)) (Route.bc (Route.ab cell1039))))
private theorem cell1041 : Route 6 6 10 1 2 23 19 :=
  (Route.split 6 6 4 6 1 0 1 1 8 15 19 (Route.bc (Route.ab cell1036)) cell1040)
private theorem cell1042 : Route 6 10 10 3 3 21 30 :=
  (Route.bc (Route.split 6 10 4 6 2 1 1 2 11 19 21 (Route.bc (Route.ab cell1034)) (Route.bc cell1041)))
private theorem cell1043 : Route 6 10 20 5 5 62 19 :=
  (Route.split 6 10 10 10 3 2 3 2 30 32 19 (Route.bc cell1042) (Route.bc cell227))
private theorem cell1044 : Route 10 11 20 10 107 0 37 :=
  (Route.bc (Route.split 10 20 5 6 5 5 45 62 18 19 0 (Route.bc (Route.ab cell1033)) (Route.bc (Route.ab cell1043))))
private theorem cell1045 : Route 11 19 20 13 0 104 79 :=
  (Route.bc (Route.split 11 20 9 10 3 10 0 0 42 37 104 (Route.bc (Route.ab cell1026)) (Route.bc (Route.ab cell1044))))
private theorem cell1046 : Route 11 20 37 19 0 163 98 :=
  (Route.split 11 20 18 19 6 13 0 0 84 79 98 (Route.bc cell1027) (Route.bc cell1045))
private theorem cell1047 : Route 11 37 37 37 0 145 179 :=
  (Route.bc (Route.split 11 37 17 20 18 19 0 0 81 98 145 (Route.bc cell1022) (Route.bc cell1046)))
private theorem cell1048 : Route 11 37 71 73 0 341 109 :=
  (Route.split 11 37 34 37 36 37 0 0 162 179 109 (Route.bc cell1023) (Route.bc cell1047))
theorem route139_6 : Route 11 71 37 73 0 109 341 := (Route.bc cell1048)
#print axioms route139_6
private theorem cell1049 : Route 3 4 15 0 2 21 6 :=
  (Route.bc (Route.split 3 15 2 2 0 0 1 1 3 3 21 (Route.bc (Route.ab cell508)) (Route.bc (Route.ab cell508))))
private theorem cell1050 : Route 3 6 15 0 3 21 9 :=
  (Route.bc (Route.split 3 15 2 4 0 0 1 2 3 6 21 (Route.bc (Route.ab cell508)) (Route.bc cell1049)))
private theorem cell1051 : Route 3 12 15 0 6 21 18 :=
  (Route.bc (Route.split 3 15 6 6 0 0 3 3 9 9 21 (Route.bc cell1050) (Route.bc cell1050)))
private theorem cell1052 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab cell57)) cell927)
private theorem cell1053 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab cell57)) cell1052)
private theorem cell1054 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab cell39)) (Route.bc cell1053)))
private theorem cell1055 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab cell39)) (Route.bc cell1054)))
private theorem cell1056 : Route 3 7 15 3 10 18 6 :=
  (Route.split 3 7 7 8 2 1 4 6 8 10 6 (Route.bc cell1055) cell925)
private theorem cell1057 : Route 3 13 15 3 13 18 15 :=
  (Route.bc (Route.split 3 15 6 7 0 3 3 10 9 6 18 (Route.bc cell1050) (Route.bc cell1056)))
private theorem cell1058 : Route 3 15 25 3 19 33 18 :=
  (Route.split 3 15 12 13 0 3 6 13 18 15 18 (Route.bc cell1051) (Route.bc cell1057))
private theorem cell1059 : Route 2 3 12 0 18 0 3 :=
  (Route.split 2 3 6 6 0 0 9 9 0 0 3 cell179 cell179)
private theorem cell1060 : Route 2 3 13 0 18 1 3 :=
  (Route.split 2 3 6 7 0 0 9 9 0 1 3 cell179 cell39)
private theorem cell1061 : Route 2 3 25 0 36 1 3 :=
  (Route.split 2 3 12 13 0 0 18 18 0 1 3 cell1059 cell1060)
private theorem cell1062 : Route 3 4 25 0 2 36 6 :=
  (Route.bc (Route.split 3 25 2 2 0 0 1 1 3 3 36 (Route.bc (Route.ab cell1061)) (Route.bc (Route.ab cell1061))))
private theorem cell1063 : Route 3 6 6 0 0 9 9 :=
  (Route.split 3 6 2 4 0 0 0 0 3 6 9 (Route.bc (Route.ab cell179)) (Route.bc cell209))
private theorem cell1064 : Route 3 6 12 0 2 17 9 :=
  (Route.split 3 6 6 6 0 0 0 2 9 8 9 cell1063 cell212)
private theorem cell1065 : Route 2 3 13 1 18 0 2 :=
  (Route.split 2 3 6 7 0 1 9 9 0 0 2 cell179 cell110)
private theorem cell1066 : Route 3 4 13 2 0 17 4 :=
  (Route.bc (Route.split 3 13 2 2 1 1 0 0 2 2 17 (Route.bc (Route.ab cell1065)) (Route.bc (Route.ab cell1065))))
private theorem cell1067 : Route 3 6 13 3 0 16 6 :=
  (Route.bc (Route.split 3 13 2 4 1 2 0 0 2 4 16 (Route.bc (Route.ab cell1065)) (Route.bc cell1066)))
private theorem cell1068 : Route 3 6 25 3 2 33 6 :=
  (Route.split 3 6 12 13 0 3 2 0 17 16 6 cell1064 cell1067)
private theorem cell1069 : Route 3 10 25 3 4 33 12 :=
  (Route.bc (Route.split 3 25 4 6 0 3 2 2 6 6 33 (Route.bc cell1062) (Route.bc cell1068)))
private theorem cell1070 : Route 3 20 25 6 8 30 24 :=
  (Route.bc (Route.split 3 25 10 10 3 3 4 4 12 12 30 (Route.bc cell1069) (Route.bc cell1069)))
private theorem cell1071 : Route 3 25 35 9 27 42 27 :=
  (Route.split 3 25 15 20 3 6 19 8 18 24 27 (Route.bc cell1058) (Route.bc cell1070))
private theorem cell1072 : Route 6 25 35 18 18 84 54 :=
  (Route.ab (Route.bc (Route.split 25 35 3 3 9 9 42 42 27 27 18 (Route.bc (Route.ab cell1071)) (Route.bc (Route.ab cell1071)))))
private theorem cell1073 : Route 12 25 35 36 0 168 108 :=
  (Route.ab (Route.bc (Route.split 25 35 6 6 18 18 84 84 54 54 0 (Route.bc (Route.ab cell1072)) (Route.bc (Route.ab cell1072)))))
private theorem cell1074 : Route 5 6 10 1 29 1 13 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 0 1 0 1 6 7 29 (Route.bc (Route.ab cell688)) (Route.bc (Route.ab cell487)))))
private theorem cell1075 : Route 5 6 20 3 55 3 11 :=
  (Route.split 5 6 10 10 2 1 26 29 2 1 11 cell1016 cell1074)
private theorem cell1076 : Route 6 12 20 7 6 51 27 :=
  (Route.bc (Route.split 6 20 5 7 3 4 3 3 11 16 51 (Route.bc (Route.ab cell1075)) (Route.bc cell912)))
private theorem cell1077 : Route 6 6 10 1 2 28 16 :=
  (Route.split 6 6 4 6 1 0 1 1 10 18 16 (Route.bc (Route.ab cell356)) (Route.bc cell452))
private theorem cell1078 : Route 6 6 20 2 4 56 15 :=
  (Route.split 6 6 10 10 1 1 2 2 28 28 15 cell1077 cell1077)
private theorem cell1079 : Route 6 13 20 6 7 52 31 :=
  (Route.bc (Route.split 6 20 6 7 2 4 4 3 15 16 52 (Route.bc cell1078) (Route.bc cell912)))
private theorem cell1080 : Route 6 20 25 13 13 58 45 :=
  (Route.split 6 20 12 13 7 6 6 7 27 31 45 (Route.bc cell1076) (Route.bc cell1079))
private theorem cell1081 : Route 12 20 25 26 0 116 90 :=
  (Route.ab (Route.bc (Route.split 20 25 6 6 13 13 58 58 45 45 0 (Route.bc (Route.ab cell1080)) (Route.bc (Route.ab cell1080)))))
private theorem cell1082 : Route 12 25 35 43 0 161 99 :=
  (Route.split 12 25 15 20 17 26 0 0 71 90 99 (Route.bc cell331) (Route.bc cell1081))
private theorem cell1083 : Route 12 35 50 79 0 207 125 :=
  (Route.split 12 35 25 25 36 43 0 0 108 99 125 (Route.bc cell1073) (Route.bc cell1082))
private theorem cell1084 : Route 12 35 50 86 0 198 118 :=
  (Route.split 12 35 25 25 43 43 0 0 99 99 118 (Route.bc cell1082) (Route.bc cell1082))
private theorem cell1085 : Route 12 35 100 165 0 405 39 :=
  (Route.split 12 35 50 50 79 86 0 0 207 198 39 cell1083 cell1084)
private theorem cell1086 : Route 6 6 18 3 3 49 14 :=
  (Route.split 6 6 8 10 2 1 1 2 21 28 14 cell403 cell1077)
private theorem cell1087 : Route 6 12 18 6 6 46 28 :=
  (Route.bc (Route.split 6 18 6 6 3 3 3 3 14 14 46 (Route.bc cell1086) (Route.bc cell1086)))
private theorem cell1088 : Route 3 3 11 0 1 21 3 :=
  (Route.split 3 3 5 6 0 0 0 1 10 11 3 cell217 cell896)
private theorem cell1089 : Route 3 6 11 0 2 21 6 :=
  (Route.bc (Route.split 3 11 3 3 0 0 1 1 3 3 21 (Route.bc cell1088) (Route.bc cell1088)))
private theorem cell1090 : Route 3 4 5 0 0 10 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 2 2 10 (Route.bc (Route.ab cell187)) (Route.bc (Route.ab cell187))))
private theorem cell1091 : Route 3 4 11 1 1 20 3 :=
  (Route.split 3 4 5 6 0 1 0 1 10 10 3 cell1090 cell1035)
private theorem cell1092 : Route 3 7 11 1 2 20 6 :=
  (Route.bc (Route.split 3 11 3 4 0 1 1 1 3 3 20 (Route.bc cell1088) (Route.bc cell1091)))
private theorem cell1093 : Route 3 11 13 1 4 12 20 :=
  (Route.split 3 11 6 7 0 1 2 2 6 6 20 (Route.bc cell1089) (Route.bc cell1092))
private theorem cell1094 : Route 3 3 6 0 0 12 3 :=
  (Route.split 3 3 3 3 0 0 0 0 6 6 3 (Route.bc cell15) (Route.bc cell15))
private theorem cell1095 : Route 3 3 13 0 1 25 3 :=
  (Route.split 3 3 6 7 0 0 0 1 12 13 3 cell1094 cell352)
private theorem cell1096 : Route 3 7 13 1 2 24 6 :=
  (Route.bc (Route.split 3 13 3 4 0 1 1 1 3 3 24 (Route.bc cell1095) (Route.bc cell326)))
private theorem cell1097 : Route 3 11 13 2 3 23 9 :=
  (Route.bc (Route.split 3 13 4 7 1 1 1 2 3 6 23 (Route.bc cell326) (Route.bc cell1096)))
private theorem cell1098 : Route 6 11 13 3 2 35 29 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 1 2 12 23 20 9 2 (Route.bc (Route.ab cell1093)) (Route.bc (Route.ab cell1097)))))
private theorem cell1099 : Route 6 13 18 5 4 47 33 :=
  (Route.split 6 13 7 11 2 3 2 2 18 29 33 (Route.bc cell355) (Route.bc cell1098))
private theorem cell1100 : Route 6 18 25 11 10 61 41 :=
  (Route.split 6 18 12 13 6 5 6 4 28 33 41 (Route.bc cell1087) (Route.bc cell1099))
private theorem cell1101 : Route 6 18 50 22 20 122 30 :=
  (Route.split 6 18 25 25 11 11 10 10 61 61 30 cell1100 cell1100)
private theorem cell1102 : Route 2 3 24 0 33 2 3 :=
  (Route.split 2 3 11 13 0 0 15 18 1 1 3 cell199 cell1060)
private theorem cell1103 : Route 3 4 24 0 4 33 6 :=
  (Route.bc (Route.split 3 24 2 2 0 0 2 2 3 3 33 (Route.bc (Route.ab cell1102)) (Route.bc (Route.ab cell1102))))
private theorem cell1104 : Route 3 8 24 0 8 33 12 :=
  (Route.bc (Route.split 3 24 4 4 0 0 4 4 6 6 33 (Route.bc cell1103) (Route.bc cell1103)))
private theorem cell1105 : Route 3 6 10 1 3 14 7 :=
  (Route.split 3 6 4 6 1 0 1 2 5 9 7 (Route.bc cell166) (Route.bc cell212))
private theorem cell1106 : Route 3 10 12 2 6 14 13 :=
  (Route.split 3 10 6 6 1 1 3 3 7 7 13 (Route.bc cell1105) (Route.bc cell1105))
private theorem cell1107 : Route 3 10 12 1 3 16 14 :=
  (Route.bc (Route.split 3 12 4 6 1 0 1 2 5 9 16 (Route.bc cell437) (Route.bc cell1064)))
private theorem cell1108 : Route 3 10 24 3 9 30 12 :=
  (Route.split 3 10 12 12 2 1 6 3 14 16 12 cell1106 cell1107)
private theorem cell1109 : Route 3 18 24 3 17 30 24 :=
  (Route.bc (Route.split 3 24 8 10 0 3 8 9 12 12 30 (Route.bc cell1104) (Route.bc cell1108)))
private theorem cell1110 : Route 3 4 13 0 2 18 6 :=
  (Route.bc (Route.split 3 13 2 2 0 0 1 1 3 3 18 (Route.bc (Route.ab cell1060)) (Route.bc (Route.ab cell1060))))
private theorem cell1111 : Route 3 8 13 0 4 18 12 :=
  (Route.bc (Route.split 3 13 4 4 0 0 2 2 6 6 18 (Route.bc cell1110) (Route.bc cell1110)))
private theorem cell1112 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab cell110)) (Route.bc (Route.ab cell110))))
private theorem cell1113 : Route 3 4 13 3 1 15 3 :=
  (Route.split 3 4 6 7 1 2 1 0 7 8 3 cell166 cell1112)
private theorem cell1114 : Route 3 6 13 3 2 15 6 :=
  (Route.bc (Route.split 3 13 2 4 0 3 1 1 3 3 15 (Route.bc (Route.ab cell1060)) (Route.bc cell1113)))
private theorem cell1115 : Route 3 10 13 3 4 15 12 :=
  (Route.bc (Route.split 3 13 4 6 0 3 2 2 6 6 15 (Route.bc cell1110) (Route.bc cell1114)))
private theorem cell1116 : Route 3 13 18 3 8 24 15 :=
  (Route.split 3 13 8 10 0 3 4 4 12 12 15 (Route.bc cell1111) (Route.bc cell1115))
private theorem cell1117 : Route 3 18 26 6 16 30 21 :=
  (Route.split 3 18 13 13 3 3 8 8 15 15 21 (Route.bc cell1116) (Route.bc cell1116))
private theorem cell1118 : Route 3 18 50 9 33 60 18 :=
  (Route.split 3 18 24 26 3 6 17 16 30 30 18 cell1109 cell1117)
private theorem cell1119 : Route 3 8 11 0 4 15 12 :=
  (Route.bc (Route.split 3 11 4 4 0 0 2 2 6 6 15 (Route.bc cell200) (Route.bc cell200)))
private theorem cell1120 : Route 3 10 11 2 8 13 12 :=
  (Route.split 3 10 4 7 1 1 1 7 5 8 12 (Route.bc cell208) (Route.bc cell930))
private theorem cell1121 : Route 3 11 18 2 12 24 13 :=
  (Route.split 3 11 8 10 0 2 4 8 12 12 13 (Route.bc cell1119) (Route.bc cell1120))
private theorem cell1122 : Route 3 4 18 1 1 25 5 :=
  (Route.split 3 4 8 10 0 1 0 1 12 13 5 cell886 cell208)
private theorem cell1123 : Route 3 8 18 2 2 24 10 :=
  (Route.bc (Route.split 3 18 4 4 1 1 1 1 5 5 24 (Route.bc cell1122) (Route.bc cell1122)))
private theorem cell1124 : Route 3 12 18 3 3 23 15 :=
  (Route.bc (Route.split 3 18 4 8 1 2 1 2 5 10 23 (Route.bc cell1122) (Route.bc cell1123)))
private theorem cell1125 : Route 3 18 23 5 15 28 21 :=
  (Route.split 3 18 11 12 2 3 12 3 13 15 21 (Route.bc cell1121) (Route.bc cell1124))
private theorem cell1126 : Route 3 7 8 0 4 12 9 :=
  (Route.split 3 7 4 4 0 0 2 2 6 6 9 (Route.bc cell922) (Route.bc cell922))
private theorem cell1127 : Route 3 7 18 1 11 25 8 :=
  (Route.split 3 7 8 10 0 1 4 7 12 13 8 cell1126 cell930)
private theorem cell1128 : Route 3 15 18 3 13 23 18 :=
  (Route.bc (Route.split 3 18 7 8 1 2 11 2 8 10 23 (Route.bc cell1127) (Route.bc cell1123)))
private theorem cell1129 : Route 3 18 27 6 16 33 20 :=
  (Route.split 3 18 12 15 3 3 3 13 15 18 20 (Route.bc cell1124) (Route.bc cell1128))
private theorem cell1130 : Route 3 18 50 11 31 61 15 :=
  (Route.split 3 18 23 27 5 6 15 16 28 33 15 cell1125 cell1129)
private theorem cell1131 : Route 6 18 50 20 22 121 33 :=
  (Route.ab (Route.bc (Route.split 18 50 3 3 9 11 60 61 18 15 22 (Route.bc (Route.ab cell1118)) (Route.bc (Route.ab cell1130)))))
private theorem cell1132 : Route 12 18 50 42 0 243 63 :=
  (Route.ab (Route.bc (Route.split 18 50 6 6 22 20 122 121 30 33 0 (Route.bc (Route.ab cell1101)) (Route.bc (Route.ab cell1131)))))
private theorem cell1133 : Route 12 36 50 84 0 201 126 :=
  (Route.bc (Route.split 12 50 18 18 42 42 0 0 63 63 201 (Route.bc cell1132) (Route.bc cell1132)))
private theorem cell1134 : Route 12 36 100 168 0 402 42 :=
  (Route.split 12 36 50 50 84 84 0 0 201 201 42 cell1133 cell1133)
private theorem cell1135 : Route 12 71 100 333 0 237 81 :=
  (Route.bc (Route.split 12 100 35 36 165 168 0 0 39 42 237 (Route.bc cell1085) (Route.bc cell1134)))
theorem route139_7 : Route 12 71 100 333 0 237 81 := cell1135
#print axioms route139_7
end RectangularH3.Split26.Pair39
