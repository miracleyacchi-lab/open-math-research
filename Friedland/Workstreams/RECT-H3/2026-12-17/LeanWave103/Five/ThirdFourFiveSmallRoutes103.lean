import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part3 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part4 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part3) (Route.bc part3)))
private theorem part5 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part3) (Route.bc part4)))
private theorem part6 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))))
private theorem part7 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part8 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part7)) (Route.bc (Route.ab (Route.bc part7))))
private theorem part9 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part7)) part8)
private theorem part10 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part11 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part10)
private theorem part12 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part11)
private theorem part13 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part12)))
private theorem part14 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part15 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part13)) (Route.bc part14))
private theorem part16 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part9)) (Route.bc part15))
private theorem part17 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part16)))))
private theorem part18 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part17)))
private theorem part19 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part17)))
private theorem part20 : Route 3 5 10 3 24 0 3 :=
  (Route.split 3 5 5 5 1 2 13 11 0 0 3 part18 part19)
private theorem part21 : Route 5 6 10 6 0 21 6 :=
  (Route.bc (Route.split 5 10 3 3 3 3 0 0 3 3 21 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part23 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part22)
private theorem part24 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 0 1 0 0 1 0 0 part22 part10)
private theorem part25 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part22 (Route.ab part24))
private theorem part26 : Route 1 1 5 1 1 2 0 :=
  (Route.split 1 1 2 3 0 1 0 1 1 1 0 part23 part25)
private theorem part27 : Route 1 2 5 1 3 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 2 1 0 0 2 (Route.bc part3) (Route.bc part26)))
private theorem part28 : Route 1 3 5 1 5 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 2 3 0 0 2 (Route.bc part3) (Route.bc part27)))
private theorem part29 : Route 2 3 5 1 5 5 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 2 3 0 0 5 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part5)))))
private theorem part30 : Route 3 5 5 2 12 0 4 :=
  (Route.split 3 5 2 3 1 1 5 7 0 0 4 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part17)))
private theorem part31 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part32 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part33 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 1 0 0 part23 part12)
private theorem part34 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 3 0 0 0 1 (Route.bc (Route.ab part3)) (Route.bc part33)))
private theorem part35 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 1 0 1 3 0 0 3 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part4)))))
private theorem part36 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part35))))
private theorem part37 : Route 2 5 5 1 13 0 3 :=
  (Route.split 2 5 2 3 0 1 6 7 0 0 3 (Route.bc (Route.ab part32)) (Route.bc part36))
private theorem part38 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))
private theorem part39 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part38)) part14)
private theorem part40 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part7)
private theorem part41 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part42 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part41))
private theorem part43 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part40) (Route.bc part42))
private theorem part44 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part22 (Route.ab part22))
private theorem part45 : Route 1 1 5 1 2 2 0 :=
  (Route.split 1 1 2 3 0 1 1 1 1 1 0 part44 part25)
private theorem part46 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part22)))
private theorem part47 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part22)) part1)
private theorem part48 : Route 1 1 5 0 3 4 0 :=
  (Route.split 1 1 2 3 0 0 1 2 2 2 0 part46 part47)
private theorem part49 : Route 1 2 5 1 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 2 4 0 0 2 (Route.bc part45) (Route.bc (Route.ab part48))))
private theorem part50 : Route 1 3 5 1 8 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 2 6 0 0 2 (Route.bc part3) (Route.bc part49)))
private theorem part51 : Route 2 3 5 1 8 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 2 0 0 8 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part50)))))
private theorem part52 : Route 2 5 5 1 13 0 4 :=
  (Route.split 2 5 2 3 0 1 5 8 0 0 4 (Route.bc part39) (Route.bc part51))
private theorem part53 : Route 4 5 5 2 12 0 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 3 4 12 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part52)))))
private theorem part54 : Route 5 5 7 4 0 11 10 :=
  (Route.split 5 5 3 4 2 2 0 0 4 7 10 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part53)))
private theorem part55 : Route 2 4 5 1 8 4 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 5 0 0 4 (Route.bc part35) (Route.bc part39)))
private theorem part56 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part40))))
private theorem part57 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part47) (Route.bc part2)))
private theorem part58 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part57)) (Route.bc part14))
private theorem part59 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part56)) (Route.bc part58))
private theorem part60 : Route 3 4 5 1 8 7 0 :=
  (Route.bc (Route.split 3 5 2 2 0 1 5 3 0 0 7 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part36))))
private theorem part61 : Route 4 5 5 2 11 0 7 :=
  (Route.split 4 5 2 3 1 1 4 7 0 0 7 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part60)))
private theorem part62 : Route 5 5 7 4 0 11 9 :=
  (Route.split 5 5 3 4 2 2 0 0 4 7 9 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part61)))
private theorem part63 : Route 5 7 10 8 0 19 7 :=
  (Route.split 5 7 5 5 4 4 0 0 10 9 7 (Route.bc part54) (Route.bc part62))
private theorem part64 : Route 5 10 13 14 0 13 13 :=
  (Route.split 5 10 6 7 6 8 0 0 6 7 13 (Route.bc part21) (Route.bc part63))
private theorem part65 : Route 5 5 7 3 0 12 11 :=
  (Route.split 5 5 3 4 1 2 0 0 5 7 11 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part53)))
private theorem part66 : Route 5 7 10 7 0 20 8 :=
  (Route.split 5 7 5 5 4 3 0 0 9 11 8 (Route.bc part62) (Route.bc part65))
private theorem part67 : Route 5 10 13 13 0 14 14 :=
  (Route.split 5 10 6 7 6 7 0 0 6 8 14 (Route.bc part21) (Route.bc part66))
private theorem part68 : Route 5 10 26 27 0 27 0 :=
  (Route.split 5 10 13 13 14 13 0 0 13 14 0 part64 part67)
private theorem part69 : Route 5 20 26 54 0 0 0 :=
  (Route.bc (Route.split 5 26 10 10 27 27 0 0 0 0 0 (Route.bc part68) (Route.bc part68)))
theorem route_5_20_26 : Route 5 20 26 54 0 0 0 := part69
private theorem part70 : Route 3 5 7 2 13 0 6 :=
  (Route.split 3 5 3 4 1 1 5 8 0 0 6 (Route.bc part17) (Route.bc part60))
private theorem part71 : Route 5 6 7 4 0 11 12 :=
  (Route.bc (Route.split 5 7 3 3 2 2 0 0 6 6 11 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70))))
private theorem part72 : Route 5 7 12 8 0 24 7 :=
  (Route.split 5 7 6 6 4 4 0 0 12 12 7 (Route.bc part71) (Route.bc part71))
private theorem part73 : Route 5 7 22 15 0 44 0 :=
  (Route.split 5 7 10 12 7 8 0 0 20 24 0 part66 part72)
private theorem part74 : Route 5 14 22 30 0 29 0 :=
  (Route.bc (Route.split 5 22 7 7 15 15 0 0 0 0 29 (Route.bc part73) (Route.bc part73)))
private theorem part75 : Route 1 1 5 0 3 3 0 :=
  (Route.split 1 1 2 3 0 0 1 2 1 2 0 part1 part47)
private theorem part76 : Route 1 2 5 0 5 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 2 0 0 3 (Route.bc part75) (Route.bc part3)))
private theorem part77 : Route 2 2 5 0 5 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 5 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part76)))))
private theorem part78 : Route 2 5 5 0 14 0 5 :=
  (Route.split 2 5 2 3 0 0 6 8 0 0 5 (Route.bc (Route.ab part77)) (Route.bc part59))
private theorem part79 : Route 4 5 5 1 13 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 1 0 0 5 3 13 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part37)))))
private theorem part80 : Route 5 5 7 2 0 13 12 :=
  (Route.split 5 5 3 4 1 1 0 0 5 8 12 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part79)))
private theorem part81 : Route 5 7 10 6 0 21 9 :=
  (Route.split 5 7 5 5 2 4 0 0 12 9 9 (Route.bc part80) (Route.bc part62))
private theorem part82 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part38 part9)
private theorem part83 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part13))))
private theorem part84 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part38 part83)
private theorem part85 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 0 1 1 0 4 4 1 part82 part84)
private theorem part86 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part41) part42)
private theorem part87 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part86)))))
private theorem part88 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41))))
private theorem part89 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part90 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part11) (Route.bc part1))
private theorem part91 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part7)))
private theorem part92 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part7)) (Route.ab part91))
private theorem part93 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part89)) (Route.bc part92))
private theorem part94 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part88)) part93)
private theorem part95 : Route 2 3 10 1 17 1 1 :=
  (Route.split 2 3 5 5 0 1 10 7 0 1 1 part87 part94)
private theorem part96 : Route 2 5 10 2 25 0 2 :=
  (Route.bc (Route.split 2 10 2 3 1 1 8 17 1 1 0 (Route.bc (Route.ab part85)) (Route.bc part95)))
private theorem part97 : Route 4 5 10 4 23 0 4 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 2 2 0 0 2 2 23 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part96)))))
private theorem part98 : Route 5 7 10 7 0 20 7 :=
  (Route.bc (Route.split 5 10 3 4 3 4 0 0 3 4 20 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part97))))
private theorem part99 : Route 5 10 14 13 0 16 14 :=
  (Route.split 5 10 7 7 6 7 0 0 9 7 14 (Route.bc part81) (Route.bc part98))
private theorem part100 : Route 3 5 6 2 10 0 6 :=
  (Route.split 3 5 3 3 1 1 5 5 0 0 6 (Route.bc part17) (Route.bc part17))
private theorem part101 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part59)) (Route.bc part17))
private theorem part102 : Route 3 5 8 2 15 0 6 :=
  (Route.split 3 5 3 5 1 1 5 10 0 0 6 (Route.bc part17) part101)
private theorem part103 : Route 3 5 14 4 25 0 4 :=
  (Route.split 3 5 6 8 2 2 10 15 0 0 4 part100 part102)
private theorem part104 : Route 5 6 14 8 0 21 8 :=
  (Route.bc (Route.split 5 14 3 3 4 4 0 0 4 4 21 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part105 : Route 5 12 14 16 0 13 16 :=
  (Route.bc (Route.split 5 14 6 6 8 8 0 0 8 8 13 (Route.bc part104) (Route.bc part104)))
private theorem part106 : Route 5 14 22 29 0 30 0 :=
  (Route.split 5 14 10 12 13 16 0 0 14 16 0 (Route.bc part99) (Route.bc part105))
private theorem part107 : Route 5 22 28 59 0 0 0 :=
  (Route.split 5 22 14 14 30 29 0 0 0 0 0 (Route.bc part74) (Route.bc part106))
theorem route_5_22_28 : Route 5 22 28 59 0 0 0 := part107
private theorem part108 : Route 3 5 15 4 28 0 4 :=
  (Route.split 3 5 7 8 2 2 13 15 0 0 4 part70 part102)
private theorem part109 : Route 5 6 15 8 0 24 8 :=
  (Route.bc (Route.split 5 15 3 3 4 4 0 0 4 4 24 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part108))))
private theorem part110 : Route 5 6 30 16 0 48 0 :=
  (Route.split 5 6 15 15 8 8 0 0 24 24 0 part109 part109)
private theorem part111 : Route 5 12 30 32 0 32 0 :=
  (Route.bc (Route.split 5 30 6 6 16 16 0 0 0 0 32 (Route.bc part110) (Route.bc part110)))
private theorem part112 : Route 5 24 30 64 0 0 0 :=
  (Route.bc (Route.split 5 30 12 12 32 32 0 0 0 0 0 (Route.bc part111) (Route.bc part111)))
theorem route_5_24_30 : Route 5 24 30 64 0 0 0 := part112
private theorem part113 : Route 3 5 16 4 30 0 4 :=
  (Route.split 3 5 8 8 2 2 15 15 0 0 4 part102 part102)
private theorem part114 : Route 3 5 8 2 16 0 6 :=
  (Route.split 3 5 4 4 1 1 8 8 0 0 6 (Route.bc part60) (Route.bc part60))
private theorem part115 : Route 3 5 16 4 31 0 4 :=
  (Route.split 3 5 8 8 2 2 15 16 0 0 4 part102 part114)
private theorem part116 : Route 3 5 32 8 61 0 0 :=
  (Route.split 3 5 16 16 4 4 30 31 0 0 0 part113 part115)
private theorem part117 : Route 5 6 32 16 0 53 0 :=
  (Route.bc (Route.split 5 32 3 3 8 8 0 0 0 0 53 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part116))))
private theorem part118 : Route 5 12 32 32 0 37 0 :=
  (Route.bc (Route.split 5 32 6 6 16 16 0 0 0 0 37 (Route.bc part117) (Route.bc part117)))
private theorem part119 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part6))))
private theorem part120 : Route 2 5 5 1 10 0 4 :=
  (Route.split 2 5 2 3 0 1 5 5 0 0 4 (Route.bc part39) (Route.bc part16))
private theorem part121 : Route 1 5 5 0 11 0 3 :=
  (Route.split 1 5 2 3 0 0 5 6 0 0 3 (Route.bc part76) (Route.bc part5))
private theorem part122 : Route 2 5 5 0 11 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 11 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))))
private theorem part123 : Route 4 5 5 1 10 0 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 0 0 4 6 10 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part122)))))
private theorem part124 : Route 4 5 8 2 15 0 9 :=
  (Route.split 4 5 3 5 1 1 5 10 0 0 9 (Route.bc (Route.ab part119)) part123)
private theorem part125 : Route 5 7 8 4 0 13 15 :=
  (Route.bc (Route.split 5 8 3 4 2 2 0 0 6 9 13 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part124))))
private theorem part126 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part38 part8)
private theorem part127 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part83 part126)
private theorem part128 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))))
private theorem part129 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part88)) (Route.bc part92))
private theorem part130 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part128 part129)
private theorem part131 : Route 2 5 7 2 16 0 2 :=
  (Route.bc (Route.split 2 7 2 3 1 1 5 11 1 1 0 (Route.bc (Route.ab part127)) (Route.bc part130)))
private theorem part132 : Route 4 5 7 4 14 0 4 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 2 0 0 2 2 14 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part131)))))
private theorem part133 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part39) (Route.bc part39)))
private theorem part134 : Route 2 5 7 0 18 0 5 :=
  (Route.split 2 5 3 4 0 0 8 10 0 0 5 (Route.bc part59) (Route.bc part133))
private theorem part135 : Route 4 5 7 2 16 0 7 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 0 0 0 2 5 16 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part134)))))
private theorem part136 : Route 5 7 8 6 0 11 12 :=
  (Route.split 5 7 4 4 4 2 0 0 4 7 12 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part135)))
private theorem part137 : Route 5 8 14 10 0 27 7 :=
  (Route.split 5 8 7 7 4 6 0 0 15 12 7 (Route.bc part125) (Route.bc part136))
private theorem part138 : Route 5 14 16 20 0 14 17 :=
  (Route.split 5 14 8 8 10 10 0 0 7 7 17 (Route.bc part137) (Route.bc part137))
private theorem part139 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part57))
private theorem part140 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part40) (Route.bc part139))
private theorem part141 : Route 2 3 5 0 7 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 7 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part140)))))
private theorem part142 : Route 3 3 5 0 7 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 7 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part141)))))
private theorem part143 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part56) (Route.bc part83))
private theorem part144 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part23)
private theorem part145 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part144) (Route.bc (Route.ab part2))))
private theorem part146 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part41) (Route.bc part145))
private theorem part147 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part14) (Route.bc part14))
private theorem part148 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part147))))
private theorem part149 : Route 3 4 5 1 9 6 0 :=
  (Route.split 3 4 2 3 1 0 3 6 2 4 0 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 3 5 7 1 18 0 6 :=
  (Route.split 3 5 3 4 0 1 9 9 0 0 6 (Route.bc (Route.ab part142)) (Route.bc part149))
private theorem part151 : Route 5 5 7 2 0 17 9 :=
  (Route.split 5 5 3 4 1 1 0 0 7 10 9 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part123)))
private theorem part152 : Route 5 7 8 3 0 15 16 :=
  (Route.split 5 7 3 5 1 2 0 0 6 9 16 (Route.bc (Route.ab part150)) (Route.bc part151))
private theorem part153 : Route 5 7 16 7 0 28 12 :=
  (Route.split 5 7 8 8 4 3 0 0 13 15 12 part125 part152)
private theorem part154 : Route 5 7 8 4 0 14 14 :=
  (Route.split 5 7 4 4 2 2 0 0 7 7 14 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part135)))
private theorem part155 : Route 5 7 16 10 0 25 8 :=
  (Route.split 5 7 8 8 6 4 0 0 11 14 8 part136 part154)
private theorem part156 : Route 5 14 16 17 0 18 20 :=
  (Route.bc (Route.split 5 16 7 7 7 10 0 0 12 8 18 (Route.bc part153) (Route.bc part155)))
private theorem part157 : Route 5 14 32 37 0 32 0 :=
  (Route.split 5 14 16 16 20 17 0 0 14 18 0 part138 part156)
private theorem part158 : Route 5 26 32 69 0 0 0 :=
  (Route.bc (Route.split 5 32 12 14 32 37 0 0 0 0 0 (Route.bc part118) (Route.bc part157)))
theorem route_5_26_32 : Route 5 26 32 69 0 0 0 := part158
private theorem part159 : Route 5 6 8 4 0 13 12 :=
  (Route.bc (Route.split 5 8 3 3 2 2 0 0 6 6 13 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part102))))
private theorem part160 : Route 5 8 12 8 0 24 9 :=
  (Route.split 5 8 6 6 4 4 0 0 12 12 9 (Route.bc part159) (Route.bc part159))
private theorem part161 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part162 : Route 2 5 6 1 16 0 3 :=
  (Route.split 2 5 3 3 0 1 9 7 0 0 3 (Route.bc part161) (Route.bc part36))
private theorem part163 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part164 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part163)
private theorem part165 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part144))))
private theorem part166 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part47) (Route.bc part57))
private theorem part167 : Route 1 3 5 0 9 3 0 :=
  (Route.split 1 3 2 3 0 0 4 5 1 2 0 (Route.bc part165) (Route.bc part166))
private theorem part168 : Route 2 3 5 0 9 5 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 2 0 0 9 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part43)))))
private theorem part169 : Route 2 5 6 0 17 0 5 :=
  (Route.split 2 5 3 3 0 0 9 8 0 0 5 (Route.bc part168) (Route.bc part59))
private theorem part170 : Route 4 5 6 1 16 0 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 0 0 0 3 5 16 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part9 part83)
private theorem part172 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part128 part93)
private theorem part173 : Route 2 5 6 2 13 0 2 :=
  (Route.bc (Route.split 2 6 2 3 1 1 4 9 1 1 0 (Route.bc (Route.ab part171)) (Route.bc part172)))
private theorem part174 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part56 part56)
private theorem part175 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part14) part147)
private theorem part176 : Route 2 5 6 0 15 0 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 6 9 2 3 0 (Route.bc (Route.ab part174)) (Route.bc part175)))
private theorem part177 : Route 4 5 6 2 13 0 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 2 0 0 0 2 5 13 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part176)))))
private theorem part178 : Route 4 5 12 3 29 0 6 :=
  (Route.split 4 5 6 6 1 2 16 13 0 0 6 part170 part177)
private theorem part179 : Route 5 5 6 2 0 14 9 :=
  (Route.split 5 5 3 3 1 1 0 0 7 7 9 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))
private theorem part180 : Route 5 5 12 4 0 28 7 :=
  (Route.split 5 5 6 6 2 2 0 0 14 14 7 part179 part179)
private theorem part181 : Route 5 9 12 7 0 25 13 :=
  (Route.bc (Route.split 5 12 4 5 3 4 0 0 6 7 25 (Route.bc (Route.ab part178)) (Route.bc part180)))
private theorem part182 : Route 5 12 17 15 0 22 17 :=
  (Route.split 5 12 8 9 8 7 0 0 9 13 17 (Route.bc part160) (Route.bc part181))
private theorem part183 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part38 part91)
private theorem part184 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part126 part183)
private theorem part185 : Route 2 3 8 1 13 1 1 :=
  (Route.split 2 3 3 5 0 1 6 7 0 1 1 part128 part94)
private theorem part186 : Route 2 5 8 2 19 0 2 :=
  (Route.bc (Route.split 2 8 2 3 1 1 6 13 1 1 0 (Route.bc (Route.ab part184)) (Route.bc part185)))
private theorem part187 : Route 2 4 5 0 11 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 6 0 0 5 (Route.bc part39) (Route.bc (Route.ab part77))))
private theorem part188 : Route 2 5 8 0 21 0 5 :=
  (Route.split 2 5 4 4 0 0 11 10 0 0 5 (Route.bc part187) (Route.bc part133))
private theorem part189 : Route 4 5 8 2 19 0 7 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 2 0 0 0 2 5 19 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part188)))))
private theorem part190 : Route 5 8 8 4 0 14 17 :=
  (Route.split 5 8 4 4 2 2 0 0 7 7 17 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part189)))
private theorem part191 : Route 4 5 8 4 17 0 4 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 2 2 0 0 2 2 17 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part186)))))
private theorem part192 : Route 4 5 5 2 9 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 4 4 9 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120)))))
private theorem part193 : Route 5 5 8 3 0 18 8 :=
  (Route.split 5 5 4 4 2 1 0 0 8 10 8 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part123)))
private theorem part194 : Route 5 8 9 7 0 12 14 :=
  (Route.split 5 8 4 5 4 3 0 0 4 8 14 (Route.bc (Route.ab part191)) (Route.bc part193))
private theorem part195 : Route 5 8 17 11 0 26 10 :=
  (Route.split 5 8 8 9 4 7 0 0 14 12 10 part190 part194)
private theorem part196 : Route 5 16 17 22 0 15 20 :=
  (Route.bc (Route.split 5 17 8 8 11 11 0 0 10 10 15 (Route.bc part195) (Route.bc part195)))
private theorem part197 : Route 5 17 28 37 0 37 0 :=
  (Route.split 5 17 12 16 15 22 0 0 17 20 0 (Route.bc part182) (Route.bc part196))
private theorem part198 : Route 5 28 34 74 0 0 0 :=
  (Route.split 5 28 17 17 37 37 0 0 0 0 0 (Route.bc part197) (Route.bc part197))
theorem route_5_28_34 : Route 5 28 34 74 0 0 0 := part198

end RectangularH3.SplitRoute26
