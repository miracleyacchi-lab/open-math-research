import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part3 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part4 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part3 part3)
private theorem part5 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4))))
private theorem part6 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part7 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part6) (Route.ab (Route.bc part6)))
private theorem part8 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part9 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part8) (Route.bc part8))
private theorem part10 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part11 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part9)) part10)
private theorem part12 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part7) (Route.bc (Route.ab part11)))
private theorem part13 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part12)))
private theorem part14 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part15 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part14)
private theorem part16 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15))))
private theorem part17 : Route 2 4 5 0 0 5 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 0 0 2 2 5 (Route.bc part16) (Route.bc part16)))
private theorem part18 : Route 4 4 5 0 0 10 8 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 5 5 4 4 0 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17)))))
private theorem part19 : Route 4 4 9 0 1 17 8 :=
  (Route.split 4 4 4 5 0 0 1 0 7 10 8 part13 part18)
private theorem part20 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part6)
private theorem part21 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part3 part20)
private theorem part22 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part4 part21)
private theorem part23 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part24 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part23)
private theorem part25 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part24) (Route.bc part1))
private theorem part26 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part2)))
private theorem part27 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part2)) part26)
private theorem part28 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part3 part27)
private theorem part29 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part4 part28)
private theorem part30 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part29))))
private theorem part31 : Route 1 1 4 0 0 4 0 :=
  (Route.split 1 1 2 2 0 0 0 0 2 2 0 part8 part8)
private theorem part32 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part33 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part8 part32)
private theorem part34 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 0 1 4 4 0 part31 part33)
private theorem part35 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc part34) (Route.bc part34)))
private theorem part36 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc part34) (Route.bc part35)))
private theorem part37 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part32) (Route.bc part32)))
private theorem part38 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part32) (Route.bc part37))
private theorem part39 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part14)) (Route.bc part10))
private theorem part40 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part39))))
private theorem part41 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part40 part40)
private theorem part42 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part40 part41)
private theorem part43 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part42))))
private theorem part44 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part43))))
private theorem part45 : Route 4 9 9 1 4 16 16 :=
  (Route.split 4 9 4 5 0 1 1 3 8 8 16 (Route.bc part19) (Route.bc part44))
private theorem part46 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part10) (Route.bc part10))
private theorem part47 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part10) part39)
private theorem part48 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part46 part47)
private theorem part49 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48))))
private theorem part50 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11)))
private theorem part51 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50)))
private theorem part52 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part11) (Route.bc part11))
private theorem part53 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14))))
private theorem part54 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53)))
private theorem part55 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32))))
private theorem part56 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55))))
private theorem part57 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part26))
private theorem part58 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part56)) (Route.bc part57))
private theorem part59 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part58)))
private theorem part60 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part59)))
private theorem part61 : Route 4 4 9 1 1 20 5 :=
  (Route.split 4 4 4 5 0 1 0 1 10 10 5 (Route.bc part51) part60)
private theorem part62 : Route 4 7 9 1 32 1 11 :=
  (Route.bc (Route.split 4 9 3 4 0 1 12 20 6 5 1 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part61))))
private theorem part63 : Route 2 4 5 1 0 4 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 0 0 1 2 4 (Route.bc part28) (Route.bc part16)))
private theorem part64 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part32)
private theorem part65 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part64) (Route.bc part64)))
private theorem part66 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part64) (Route.bc part65)))
private theorem part67 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part65) (Route.bc part66))
private theorem part68 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))))
private theorem part69 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part21)) (Route.bc part47)))
private theorem part70 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part69)))))
private theorem part71 : Route 4 5 7 1 14 14 0 :=
  (Route.split 4 5 2 5 1 0 4 10 3 11 0 (Route.bc (Route.ab part63)) (Route.bc part70))
private theorem part72 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part21))))
private theorem part73 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part47) (Route.bc part72))
private theorem part74 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part14)) (Route.bc part27))
private theorem part75 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part53) part74)
private theorem part76 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part69)))))
private theorem part77 : Route 3 5 7 1 14 10 0 :=
  (Route.split 3 5 2 5 1 0 4 10 2 8 0 (Route.bc (Route.ab part75)) (Route.bc part76))
private theorem part78 : Route 5 5 7 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 6 10 0 0 13 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part77)))))
private theorem part79 : Route 5 7 9 3 30 0 12 :=
  (Route.split 5 7 4 5 1 2 14 16 0 0 12 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part78)))
private theorem part80 : Route 7 9 9 4 1 23 29 :=
  (Route.split 7 9 4 5 1 3 1 0 11 12 29 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part79)))
private theorem part81 : Route 9 9 11 5 39 45 0 :=
  (Route.split 9 9 4 7 1 4 16 23 16 29 0 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part80)))
private theorem part82 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part22) (Route.bc part22)))
private theorem part83 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56)))
private theorem part84 : Route 3 4 4 0 0 4 8 :=
  (Route.split 3 4 2 2 0 0 0 0 2 2 8 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part83)))
private theorem part85 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part56) (Route.bc part56))
private theorem part86 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part25)
private theorem part87 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part32)) (Route.bc part86))
private theorem part88 : Route 3 3 4 1 1 3 4 :=
  (Route.split 3 3 1 3 1 0 0 1 0 3 4 (Route.bc (Route.ab part87)) part40)
private theorem part89 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part85)) (Route.bc part88))
private theorem part90 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc part84) part89)
private theorem part91 : Route 4 5 9 1 24 1 7 :=
  (Route.bc (Route.split 4 9 2 3 0 1 8 16 4 3 1 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part76))))
private theorem part93 : Route 5 5 9 0 2 25 10 :=
  (Route.split 5 5 4 5 0 0 1 1 11 14 10 (Route.bc (Route.ab part70)) (Route.bc part92))
private theorem part94 : Route 5 9 9 1 3 17 24 :=
  (Route.split 5 9 4 5 1 0 1 2 7 10 24 (Route.bc (Route.ab part91)) (Route.bc part93))
private theorem part95 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part86)) (Route.bc part10))
private theorem part96 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part10) part95)
private theorem part97 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part46 part96)
private theorem part98 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 1 0 12 12 2 3 0 (Route.bc part97) (Route.bc part48)))
private theorem part99 : Route 4 6 9 2 23 0 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 0 0 5 5 23 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98)))))
private theorem part100 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part32 (Route.ab part32))
private theorem part101 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part100) (Route.bc part100)))
private theorem part102 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part32)) (Route.bc part55))
private theorem part103 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part102) (Route.bc part38))
private theorem part104 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part101) (Route.bc part103)))
private theorem part105 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part104)))))
private theorem part106 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part105)))))
private theorem part107 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part39) (Route.bc part95))
private theorem part108 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part102)) (Route.bc (Route.ab (Route.bc part102))))))
private theorem part109 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part108)))
private theorem part110 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part40))) (Route.bc (Route.ab part109)))
private theorem part111 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part110))))
private theorem part112 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 6 6 0 1 14 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part111))))
private theorem part113 : Route 5 6 9 1 24 1 14 :=
  (Route.split 5 6 4 5 0 1 12 12 0 1 14 (Route.bc (Route.ab part106)) (Route.bc part112))
private theorem part114 : Route 6 9 9 3 1 22 24 :=
  (Route.bc (Route.split 6 9 4 5 2 1 0 1 10 14 22 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part113))))
private theorem part115 : Route 9 9 11 4 41 46 0 :=
  (Route.split 9 9 5 6 1 3 17 24 24 22 0 (Route.bc (Route.ab part94)) (Route.bc (Route.ab (Route.bc part114))))
private theorem part116 : Route 9 11 18 8 82 0 42 :=
  (Route.split 9 11 9 9 4 4 41 41 0 0 42 (Route.bc part115) (Route.bc part115))
private theorem part117 : Route 9 11 27 13 121 0 37 :=
  (Route.split 9 11 9 18 5 8 39 82 0 0 37 (Route.bc part81) part116)
private theorem part118 : Route 11 18 27 26 0 108 74 :=
  (Route.bc (Route.split 11 27 9 9 13 13 0 0 37 37 108 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part8)
private theorem part120 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part119) (Route.bc part119)))
private theorem part121 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part119) (Route.bc part120))
private theorem part122 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part121)) (Route.bc (Route.ab (Route.bc part121))))))
private theorem part123 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part102)))))
private theorem part124 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part123)))
private theorem part125 : Route 3 3 5 0 6 9 0 :=
  (Route.split 3 3 2 3 0 0 3 3 3 6 0 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part124)))
private theorem part126 : Route 3 3 5 1 4 8 0 :=
  (Route.split 3 3 2 3 1 0 2 2 2 6 0 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part109)))
private theorem part127 : Route 3 5 6 1 10 0 8 :=
  (Route.split 3 5 3 3 0 1 6 4 0 0 8 (Route.bc part125) (Route.bc part126))
private theorem part128 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part103) (Route.bc part103))
private theorem part129 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part20 part53)
private theorem part130 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part11)) part12)
private theorem part131 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part129)) (Route.bc part130)))
private theorem part132 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part131)))))
private theorem part133 : Route 3 6 11 1 28 16 0 :=
  (Route.split 3 6 5 6 1 0 10 18 8 8 0 (Route.bc part127) (Route.bc part132))
private theorem part134 : Route 6 6 11 2 27 32 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 1 1 16 16 0 0 27 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133)))))
private theorem part135 : Route 6 9 11 3 48 26 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 16 32 0 0 26 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part137 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part136) (Route.bc part136))
private theorem part138 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part12)))))
private theorem part139 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part108)))
private theorem part140 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part25)
private theorem part141 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part8 part1)
private theorem part142 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part141))))
private theorem part143 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part140) (Route.bc part142))
private theorem part144 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part50)))))
private theorem part145 : Route 3 4 7 1 12 9 0 :=
  (Route.split 3 4 3 4 0 1 3 9 6 3 0 (Route.bc (Route.ab part139)) (Route.bc part144))
private theorem part146 : Route 3 4 11 1 20 14 0 :=
  (Route.split 3 4 4 7 0 1 8 12 5 9 0 (Route.bc part138) part145)
private theorem part147 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66)))))
private theorem part148 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part125)))
private theorem part149 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103)))))
private theorem part150 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part124)) (Route.bc (Route.ab (Route.bc part124))))
private theorem part151 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part149)) (Route.bc part150)))
private theorem part152 : Route 3 5 11 0 30 15 0 :=
  (Route.split 3 5 5 6 0 0 15 15 6 9 0 (Route.bc part148) part151)
private theorem part153 : Route 3 9 11 1 50 14 0 :=
  (Route.bc (Route.split 3 11 4 5 1 0 20 30 0 0 14 (Route.bc part146) (Route.bc part152)))
private theorem part154 : Route 6 9 11 2 49 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 1 1 14 14 0 0 49 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part153)))))
private theorem part155 : Route 9 11 12 5 54 0 46 :=
  (Route.split 9 11 6 6 3 2 26 28 0 0 46 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part154)))
private theorem part156 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab part22)) (Route.bc part48)))
private theorem part157 : Route 2 9 11 1 44 10 0 :=
  (Route.split 2 9 5 6 0 1 20 24 5 5 0 (Route.bc part156) (Route.bc part98))
private theorem part158 : Route 1 1 11 0 5 6 0 :=
  (Route.split 1 1 5 6 0 0 2 3 3 3 0 part64 part100)
private theorem part159 : Route 1 2 11 0 10 6 0 :=
  (Route.bc (Route.split 1 11 1 1 0 0 5 5 0 0 6 (Route.bc part158) (Route.bc part158)))
private theorem part160 : Route 1 4 11 0 20 6 0 :=
  (Route.bc (Route.split 1 11 2 2 0 0 10 10 0 0 6 (Route.bc part159) (Route.bc part159)))
private theorem part161 : Route 1 5 11 0 25 6 0 :=
  (Route.split 1 5 5 6 0 0 10 15 3 3 0 (Route.bc part67) part104)
private theorem part162 : Route 1 9 11 0 45 6 0 :=
  (Route.bc (Route.split 1 11 4 5 0 0 20 25 0 0 6 (Route.bc part160) (Route.bc part161)))
private theorem part163 : Route 2 9 11 0 45 12 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 1 0 0 6 6 0 0 45 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162)))))
private theorem part164 : Route 4 9 11 1 44 22 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 1 0 10 12 0 0 44 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part163)))))
private theorem part165 : Route 3 9 11 1 44 16 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 2 0 1 6 10 0 0 44 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part157)))))
private theorem part166 : Route 5 9 11 2 43 26 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 1 1 10 16 0 0 43 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part165)))))
private theorem part167 : Route 9 9 11 3 42 48 0 :=
  (Route.ab (Route.bc (Route.split 9 11 4 5 1 2 22 26 0 0 42 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part166)))))
private theorem part168 : Route 9 11 15 5 70 0 46 :=
  (Route.split 9 11 6 9 2 3 28 42 0 0 46 (Route.bc (Route.ab part154)) (Route.bc part167))
private theorem part169 : Route 9 11 27 10 124 0 41 :=
  (Route.split 9 11 12 15 5 5 54 70 0 0 41 part155 part168)
private theorem part170 : Route 11 18 27 23 0 111 78 :=
  (Route.bc (Route.split 11 27 9 9 13 10 0 0 37 41 111 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part169))))
private theorem part171 : Route 11 27 27 36 0 98 115 :=
  (Route.bc (Route.split 11 27 9 18 13 23 0 0 37 78 98 (Route.bc (Route.ab part117)) (Route.bc part170)))
private theorem part172 : Route 11 27 45 62 0 189 72 :=
  (Route.split 11 27 18 27 26 36 0 0 74 115 72 (Route.bc part118) (Route.bc part171))
private theorem part173 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64))))
private theorem part174 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part64)) (Route.bc part173)))
private theorem part175 : Route 1 3 11 0 18 5 0 :=
  (Route.split 1 3 5 6 0 0 9 9 2 3 0 part174 part103)
private theorem part176 : Route 2 3 11 0 18 10 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 5 5 0 0 18 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part175)))))
private theorem part177 : Route 3 4 11 0 20 18 0 :=
  (Route.bc (Route.split 3 11 2 2 0 0 10 10 0 0 18 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part176))))
private theorem part178 : Route 4 6 11 0 36 20 0 :=
  (Route.bc (Route.split 4 11 3 3 0 0 18 18 0 0 20 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part177))))
private theorem part179 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part173))))
private theorem part180 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part181 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part180)
private theorem part182 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part181))
private theorem part183 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part182)) (Route.bc part6))
private theorem part184 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 2 2 1 3 1 (Route.ab (Route.bc part6)) part183)
private theorem part185 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 4 0 1 4 (Route.bc (Route.ab part179)) (Route.bc part184)))
private theorem part186 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part3)) part10)
private theorem part187 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part186) (Route.bc part186)))
private theorem part188 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part187))))
private theorem part189 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 1 0 0 0 1 2 1 part26 part3)
private theorem part190 : Route 2 4 4 1 0 3 3 :=
  (Route.split 2 4 2 2 1 0 0 0 1 2 3 (Route.bc part189) (Route.bc part4))
private theorem part191 : Route 4 4 6 1 10 11 0 :=
  (Route.split 4 4 2 4 1 0 3 7 3 8 0 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part13)))
private theorem part192 : Route 4 4 11 1 19 21 0 :=
  (Route.split 4 4 5 6 0 1 9 10 10 11 0 part188 part191)
private theorem part193 : Route 4 7 11 1 39 19 0 :=
  (Route.bc (Route.split 4 11 3 4 0 1 18 21 0 0 19 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 4 11 13 1 75 0 19 :=
  (Route.split 4 11 6 7 0 1 36 39 0 0 19 (Route.bc part178) (Route.bc part193))
private theorem part195 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part174)))))
private theorem part196 : Route 3 5 5 0 10 0 9 :=
  (Route.split 3 5 2 3 0 0 4 6 0 0 9 (Route.bc (Route.ab part195)) (Route.bc part125))
private theorem part197 : Route 3 5 11 0 25 18 0 :=
  (Route.split 3 5 5 6 0 0 10 15 9 9 0 (Route.bc part196) part151)
private theorem part198 : Route 3 9 11 0 45 18 0 :=
  (Route.bc (Route.split 3 11 4 5 0 0 20 25 0 0 18 (Route.bc part177) (Route.bc part197)))
private theorem part199 : Route 6 9 11 1 44 34 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 0 1 18 16 0 0 44 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part165)))))
private theorem part200 : Route 7 9 11 1 44 40 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 0 1 18 22 0 0 44 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part164)))))
private theorem part201 : Route 9 11 13 2 74 0 43 :=
  (Route.split 9 11 6 7 1 1 34 40 0 0 43 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part200)))
private theorem part202 : Route 11 13 13 3 0 62 73 :=
  (Route.split 11 13 4 9 1 2 0 0 19 43 73 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part201)))
private theorem part203 : Route 3 3 11 0 15 18 0 :=
  (Route.split 3 3 5 6 0 0 6 9 9 9 0 part125 part150)
private theorem part204 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part40)))
private theorem part205 : Route 3 3 11 1 14 14 0 :=
  (Route.split 3 3 5 6 1 0 7 7 5 9 0 (Route.ab part204) part110)
private theorem part206 : Route 3 6 11 1 32 14 0 :=
  (Route.bc (Route.split 3 11 3 3 0 1 18 14 0 0 14 (Route.bc (Route.ab part203)) (Route.bc part205)))
private theorem part207 : Route 3 7 11 2 34 13 0 :=
  (Route.bc (Route.split 3 11 3 4 1 1 14 20 0 0 13 (Route.bc part205) (Route.bc part146)))
private theorem part208 : Route 3 11 13 3 66 0 12 :=
  (Route.split 3 11 6 7 1 2 32 34 0 0 12 (Route.bc part206) (Route.bc part207))
private theorem part209 : Route 6 11 13 6 63 0 24 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 3 3 0 0 12 12 63 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part208)))))
private theorem part210 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))
private theorem part211 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part210)) part144)
private theorem part212 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part3 part6)
private theorem part213 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part212))))
private theorem part214 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part213))))
private theorem part215 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part52)) (Route.bc part214))
private theorem part216 : Route 4 6 7 1 2 9 13 :=
  (Route.split 4 6 3 4 1 0 1 1 3 6 13 (Route.bc (Route.ab part211)) (Route.bc part215))
private theorem part217 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part53) (Route.bc part10))
private theorem part218 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part122 part217)
private theorem part219 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part218))))
private theorem part220 : Route 4 4 7 1 0 9 9 :=
  (Route.split 4 4 3 4 1 0 0 0 3 6 9 (Route.bc (Route.ab part144)) part51)
private theorem part221 : Route 4 7 7 1 3 9 15 :=
  (Route.bc (Route.split 4 7 3 4 0 1 3 0 6 9 9 (Route.bc (Route.ab part219)) (Route.bc part220)))
private theorem part222 : Route 4 7 13 2 5 28 8 :=
  (Route.split 4 7 6 7 1 1 2 3 13 15 8 (Route.bc part216) (Route.bc part221))
private theorem part223 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part39 part46)
private theorem part224 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part223))))
private theorem part225 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part52)) part60)
private theorem part226 : Route 4 7 7 1 24 1 11 :=
  (Route.bc (Route.split 4 7 3 4 0 1 9 15 6 5 1 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part225))))
private theorem part227 : Route 4 5 7 2 13 12 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 6 6 0 0 13 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part73)))))
private theorem part228 : Route 5 7 7 3 22 0 12 :=
  (Route.split 5 7 3 4 1 2 10 12 0 0 12 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part227)))
private theorem part229 : Route 7 7 9 4 1 23 21 :=
  (Route.split 7 7 4 5 1 3 1 0 11 12 21 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part228)))
private theorem part230 : Route 7 7 13 5 2 34 20 :=
  (Route.split 7 7 4 9 1 4 1 1 11 23 20 (Route.bc (Route.ab part226)) part229)
private theorem part231 : Route 7 11 13 7 62 0 28 :=
  (Route.bc (Route.split 7 13 4 7 2 5 28 34 8 20 0 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part230))))
private theorem part232 : Route 11 13 13 13 0 52 56 :=
  (Route.split 11 13 6 7 6 7 0 0 24 28 56 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part231)))
private theorem part233 : Route 11 13 26 16 0 129 49 :=
  (Route.split 11 13 13 13 3 13 0 0 73 56 49 (Route.bc part202) (Route.bc part232))
private theorem part234 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part46) (Route.bc part46))
private theorem part235 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part53) (Route.bc part27))
private theorem part236 : Route 3 4 6 1 11 7 0 :=
  (Route.split 3 4 2 4 1 0 3 8 2 5 0 (Route.bc (Route.ab part235)) (Route.bc part138))
private theorem part237 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part236))))
private theorem part238 : Route 4 5 11 1 23 22 0 :=
  (Route.split 4 5 5 6 0 1 10 13 11 11 0 (Route.bc part70) part237)
private theorem part239 : Route 4 11 14 2 67 0 21 :=
  (Route.split 4 11 5 9 1 1 23 44 0 0 21 (Route.bc part238) (Route.bc part164))
private theorem part240 : Route 8 11 14 4 65 0 42 :=
  (Route.ab (Route.bc (Route.split 11 14 4 4 2 2 0 0 21 21 65 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part239)))))
private theorem part241 : Route 11 12 14 6 0 63 63 :=
  (Route.bc (Route.split 11 14 4 8 2 4 0 0 21 42 63 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part20)) part108)
private theorem part243 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part242)) (Route.bc part204))
private theorem part244 : Route 3 5 11 2 22 13 0 :=
  (Route.split 3 5 5 6 1 1 8 14 7 6 0 (Route.bc part243) part111)
private theorem part245 : Route 5 7 11 3 35 21 0 :=
  (Route.bc (Route.split 5 11 3 4 2 1 13 22 0 0 21 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part238))))
private theorem part246 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part14) (Route.bc part14))
private theorem part247 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part102) part246)
private theorem part248 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part249 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part32 part248)
private theorem part250 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249))))
private theorem part251 : Route 1 4 7 0 16 3 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 8 8 0 0 3 (Route.bc part250) (Route.bc part250)))
private theorem part252 : Route 1 7 7 0 28 0 3 :=
  (Route.split 1 7 3 4 0 0 12 16 0 0 3 (Route.bc part247) (Route.bc part251))
private theorem part253 : Route 2 7 7 0 28 0 6 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 0 3 3 28 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part252)))))
private theorem part254 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part141)) (Route.bc part142)))
private theorem part255 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part254)))))
private theorem part256 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part6) (Route.bc part6))
private theorem part257 : Route 2 2 4 0 2 6 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 1 1 0 0 6 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part142))))
private theorem part258 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part257)))
private theorem part259 : Route 2 4 7 0 19 1 2 :=
  (Route.split 2 4 3 4 0 0 9 10 0 1 2 (Route.bc part255) part258)
private theorem part260 : Route 2 7 7 0 28 1 5 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 19 3 2 1 (Route.bc part223) (Route.bc part259)))
private theorem part261 : Route 4 7 7 0 28 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 0 0 0 1 6 5 28 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part260)))))
private theorem part262 : Route 4 7 11 1 37 20 0 :=
  (Route.split 4 7 4 7 1 0 9 28 9 11 0 (Route.bc (Route.ab part220)) (Route.bc part261))
private theorem part263 : Route 7 9 11 4 41 34 0 :=
  (Route.bc (Route.split 7 11 4 5 1 3 20 21 0 0 34 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part245))))
private theorem part264 : Route 7 11 14 7 62 0 31 :=
  (Route.split 7 11 5 9 3 4 21 41 0 0 31 (Route.bc (Route.ab part245)) (Route.bc part263))
private theorem part265 : Route 11 14 14 14 0 55 62 :=
  (Route.bc (Route.split 11 14 7 7 7 7 0 0 31 31 55 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part264))))
private theorem part266 : Route 11 14 26 20 0 125 49 :=
  (Route.split 11 14 12 14 6 14 0 0 63 62 49 (Route.bc part241) (Route.bc part265))
private theorem part267 : Route 11 26 27 36 0 98 109 :=
  (Route.split 11 26 13 14 16 20 0 0 49 49 109 (Route.bc part233) (Route.bc part266))
private theorem part268 : Route 11 27 53 72 0 224 62 :=
  (Route.split 11 27 26 27 36 36 0 0 109 115 62 (Route.bc part267) (Route.bc part171))
private theorem part269 : Route 11 27 98 134 0 413 0 :=
  (Route.split 11 27 45 53 62 72 0 0 189 224 0 part172 part268)
private theorem part270 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part40))) (Route.bc (Route.ab part40)))
private theorem part271 : Route 3 3 11 1 13 15 0 :=
  (Route.split 3 3 5 6 1 0 5 8 7 8 0 part204 part270)
private theorem part272 : Route 3 6 11 2 26 14 0 :=
  (Route.bc (Route.split 3 11 3 3 1 1 13 13 0 0 14 (Route.bc part271) (Route.bc part271)))
private theorem part273 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 1 0 2 3 6 part109 part124)
private theorem part274 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33))))
private theorem part275 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part33)) (Route.bc part274)))
private theorem part276 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part55) part87)
private theorem part277 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 0 1 12 8 0 0 0 (Route.bc part275) (Route.bc part276))
private theorem part278 : Route 1 2 2 0 4 0 0 :=
  (Route.split 1 2 1 1 0 0 2 2 0 0 0 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8)))
private theorem part279 : Route 2 2 2 0 0 0 4 :=
  (Route.split 2 2 1 1 0 0 0 0 0 0 4 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part278)))
private theorem part280 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part279) part10)
private theorem part281 : Route 2 4 5 0 14 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 7 7 0 0 3 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part280))))
private theorem part282 : Route 2 5 6 0 21 0 3 :=
  (Route.split 2 5 2 4 0 0 7 14 0 0 3 (Route.bc (Route.ab part280)) (Route.bc part281))
private theorem part283 : Route 3 5 6 1 20 0 3 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 1 0 0 0 0 3 20 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part282)))))
private theorem part284 : Route 3 6 8 1 25 9 0 :=
  (Route.split 3 6 3 5 0 1 5 20 6 3 0 (Route.bc (Route.ab part273)) (Route.bc part283))
private theorem part285 : Route 3 6 11 1 30 15 0 :=
  (Route.split 3 6 3 8 0 1 5 25 6 9 0 (Route.bc (Route.ab part273)) part284)
private theorem part286 : Route 3 11 12 3 56 0 13 :=
  (Route.split 3 11 6 6 2 1 26 30 0 0 13 (Route.bc part272) (Route.bc part285))
private theorem part287 : Route 6 11 12 6 53 0 26 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 3 3 0 0 13 13 53 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286)))))
private theorem part288 : Route 2 3 6 0 0 6 3 :=
  (Route.split 2 3 3 3 0 0 0 0 3 3 3 part122 part122)
private theorem part289 : Route 3 4 6 0 12 0 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 3 3 0 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part288))))
private theorem part290 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part27)))
private theorem part291 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part290)) part138)
private theorem part292 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part291)))
private theorem part293 : Route 4 6 6 0 0 12 12 :=
  (Route.split 4 6 3 3 0 0 0 0 6 6 12 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part289)))
private theorem part294 : Route 4 6 12 1 1 22 11 :=
  (Route.split 4 6 6 6 1 0 1 0 10 12 11 part292 part293)
private theorem part295 : Route 3 3 5 0 0 5 6 :=
  (Route.split 3 3 2 3 0 0 0 0 2 3 6 (Route.bc (Route.ab part123)) part124)
private theorem part296 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part53) part122)
private theorem part297 : Route 3 4 5 0 10 0 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 3 3 0 (Route.bc (Route.ab part296)) (Route.bc (Route.ab part296))))
private theorem part298 : Route 3 5 7 0 15 12 0 :=
  (Route.split 3 5 3 4 0 0 5 10 6 6 0 (Route.bc (Route.ab part295)) (Route.bc part297))
private theorem part299 : Route 5 6 7 1 22 14 0 :=
  (Route.bc (Route.split 5 7 3 3 1 0 10 12 0 0 14 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part298))))
private theorem part300 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc part38) part246)
private theorem part301 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part249) (Route.bc part249)))
private theorem part302 : Route 1 4 7 0 12 4 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 6 6 0 0 4 (Route.bc part301) (Route.bc part301)))
private theorem part303 : Route 1 7 7 0 21 0 4 :=
  (Route.split 1 7 3 4 0 0 9 12 0 0 4 (Route.bc part300) (Route.bc part302))
private theorem part304 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part53 part212)
private theorem part305 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part304))))
private theorem part306 : Route 2 7 7 0 21 1 7 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 12 3 4 1 (Route.bc part223) (Route.bc part305)))
private theorem part307 : Route 3 7 7 0 21 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 1 2 0 0 0 1 4 7 21 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part306)))))
private theorem part308 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122)))
private theorem part309 : Route 3 3 7 0 9 12 0 :=
  (Route.split 3 3 3 4 0 0 3 6 6 6 0 (Route.bc (Route.ab part124)) part308)
private theorem part310 : Route 2 3 7 0 12 6 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 3 3 0 0 12 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part247)))))
private theorem part311 : Route 3 4 7 0 12 12 0 :=
  (Route.bc (Route.split 3 7 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310))))
private theorem part312 : Route 3 7 7 0 21 0 12 :=
  (Route.split 3 7 3 4 0 0 9 12 0 0 12 (Route.bc part309) (Route.bc part311))
private theorem part313 : Route 6 7 7 0 21 1 23 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 0 0 1 0 11 12 21 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part312)))))
private theorem part314 : Route 6 7 12 1 35 1 22 :=
  (Route.split 6 7 5 7 1 0 14 21 0 1 22 (Route.bc (Route.ab part299)) part313)
private theorem part315 : Route 6 11 12 2 57 0 33 :=
  (Route.bc (Route.split 6 12 4 7 1 1 22 35 11 22 0 (Route.bc (Route.ab part294)) (Route.bc part314)))
private theorem part316 : Route 11 12 12 8 0 51 59 :=
  (Route.bc (Route.split 11 12 6 6 6 2 0 0 26 33 51 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part315))))
private theorem part317 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part58))))
private theorem part318 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part308) (Route.bc part317))
private theorem part319 : Route 3 4 12 1 21 1 5 :=
  (Route.split 3 4 6 6 1 0 9 12 1 0 5 part318 part289)
private theorem part320 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54)))
private theorem part321 : Route 4 4 6 0 1 11 8 :=
  (Route.split 4 4 3 3 0 0 0 1 6 5 8 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part138)))
private theorem part322 : Route 4 4 12 0 2 22 8 :=
  (Route.split 4 4 6 6 0 0 1 1 11 11 8 part321 part321)
private theorem part323 : Route 4 7 12 1 3 21 13 :=
  (Route.bc (Route.split 4 12 3 4 1 0 1 2 5 8 21 (Route.bc (Route.ab part319)) (Route.bc part322)))
private theorem part324 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part40) (Route.bc part124))
private theorem part325 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part123)))
private theorem part326 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part325) (Route.bc part88))
private theorem part327 : Route 3 6 7 1 2 6 10 :=
  (Route.split 3 6 3 4 0 1 1 1 3 3 10 (Route.bc part324) (Route.bc part326))
private theorem part328 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part181)
private theorem part329 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part328) (Route.bc (Route.ab part32))))
private theorem part330 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part329)) (Route.bc part20)))
private theorem part331 : Route 2 3 3 2 0 1 1 :=
  (Route.split 2 3 1 2 1 1 0 0 0 1 1 (Route.bc (Route.ab part86)) (Route.bc part27))
private theorem part332 : Route 3 3 4 2 3 4 0 :=
  (Route.split 3 3 2 2 0 2 2 1 3 1 0 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part331)))
private theorem part333 : Route 3 4 6 2 9 0 4 :=
  (Route.split 3 4 3 3 0 2 6 3 0 0 4 (Route.bc part308) (Route.bc part332))
private theorem part334 : Route 4 6 7 2 1 12 9 :=
  (Route.split 4 6 3 4 2 0 0 1 4 8 9 (Route.bc (Route.ab part333)) (Route.bc part321))
private theorem part335 : Route 6 7 7 3 18 0 19 :=
  (Route.bc (Route.split 6 7 3 4 1 2 6 12 10 9 0 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part334))))
private theorem part336 : Route 7 7 12 3 1 42 18 :=
  (Route.split 7 7 6 6 0 3 1 0 23 19 18 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part335)))
private theorem part337 : Route 7 11 12 4 63 0 31 :=
  (Route.bc (Route.split 7 12 4 7 1 3 21 42 13 18 0 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part336))))
private theorem part338 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part129) (Route.bc part129)))
private theorem part339 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part58)))
private theorem part340 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part46)) part339)
private theorem part341 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part10) part46)
private theorem part343 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part20) (Route.bc (Route.ab part56)))
private theorem part344 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 2 4 0 0 4 5 0 2 2 (Route.bc (Route.ab part56)) part343)
private theorem part345 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 10 5 3 1 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part326))))
private theorem part347 : Route 4 6 11 2 31 17 0 :=
  (Route.split 4 6 5 6 1 1 12 19 9 8 0 (Route.bc part341) (Route.bc part346))
private theorem part348 : Route 2 5 6 0 15 0 5 :=
  (Route.split 2 5 2 4 0 0 5 10 0 0 5 (Route.bc part186) (Route.bc part187))
private theorem part349 : Route 2 6 6 0 18 0 6 :=
  (Route.split 2 6 3 3 0 0 9 9 0 0 6 (Route.bc part149) (Route.bc part149))
private theorem part350 : Route 2 6 11 0 33 11 0 :=
  (Route.split 2 6 5 6 0 0 15 18 5 6 0 (Route.bc part348) (Route.bc part349))
private theorem part351 : Route 5 6 11 1 32 25 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 0 1 11 14 0 0 32 (Route.bc (Route.ab part350)) (Route.bc (Route.ab part206)))))
private theorem part352 : Route 6 9 11 3 42 30 0 :=
  (Route.bc (Route.split 6 11 4 5 2 1 17 25 0 0 30 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part351))))
private theorem part353 : Route 6 9 11 2 43 32 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 1 1 16 16 0 0 43 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part165)))))
private theorem part354 : Route 9 11 12 5 62 0 40 :=
  (Route.split 9 11 6 6 3 2 30 32 0 0 40 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part353)))
private theorem part355 : Route 11 12 16 9 0 71 58 :=
  (Route.split 11 12 7 9 4 5 0 0 31 40 58 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part354)))
private theorem part356 : Route 11 12 28 17 0 122 50 :=
  (Route.split 11 12 12 16 8 9 0 0 51 71 50 part316 part355)
private theorem part357 : Route 11 24 28 34 0 105 100 :=
  (Route.bc (Route.split 11 28 12 12 17 17 0 0 50 50 105 (Route.bc part356) (Route.bc part356)))
private theorem part358 : Route 6 7 11 3 31 30 0 :=
  (Route.bc (Route.split 6 11 3 4 1 2 14 17 0 0 30 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part347))))
private theorem part359 : Route 6 11 14 6 62 0 27 :=
  (Route.split 6 11 7 7 3 3 31 31 0 0 27 (Route.bc part358) (Route.bc part358))
private theorem part360 : Route 6 6 11 2 28 31 0 :=
  (Route.bc (Route.split 6 11 3 3 1 1 14 14 0 0 31 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part206))))
private theorem part361 : Route 6 8 11 2 39 31 0 :=
  (Route.bc (Route.split 6 11 3 5 1 1 14 25 0 0 31 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part351))))
private theorem part362 : Route 6 11 14 4 67 0 29 :=
  (Route.split 6 11 6 8 2 2 28 39 0 0 29 (Route.bc part360) (Route.bc part361))
private theorem part363 : Route 6 11 28 10 129 0 23 :=
  (Route.split 6 11 14 14 6 4 62 67 0 0 23 part359 part362)
private theorem part364 : Route 11 12 28 20 0 119 46 :=
  (Route.bc (Route.split 11 28 6 6 10 10 0 0 23 23 119 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part363))))
private theorem part365 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part320)) part13)
private theorem part366 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part212))))
private theorem part367 : Route 4 4 6 1 1 11 6 :=
  (Route.split 4 4 2 4 1 0 0 1 3 8 6 (Route.bc (Route.ab part366)) (Route.bc part13))
private theorem part368 : Route 4 6 7 1 1 12 11 :=
  (Route.split 4 6 3 4 0 1 0 1 6 6 11 (Route.bc (Route.ab part289)) (Route.bc part367))
private theorem part369 : Route 4 7 10 1 2 19 12 :=
  (Route.split 4 7 4 6 0 1 1 1 8 11 12 (Route.bc part365) (Route.bc part368))
private theorem part370 : Route 5 7 7 1 26 0 14 :=
  (Route.split 5 7 3 4 0 1 12 14 0 0 14 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part71)))
private theorem part371 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21))))
private theorem part372 : Route 2 5 7 0 14 7 1 :=
  (Route.split 2 5 3 4 0 0 6 8 3 4 1 (Route.bc part47) (Route.bc part371))
private theorem part373 : Route 2 5 5 1 0 4 4 :=
  (Route.split 2 5 2 3 0 1 0 0 2 2 4 (Route.bc part16) (Route.bc part75))
private theorem part374 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part173) (Route.bc part174))
private theorem part375 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part374)))))
private theorem part376 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part280)) (Route.bc part242))
private theorem part377 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 5 5 5 0 1 9 15 :=
  (Route.split 5 5 2 3 0 0 0 1 4 5 15 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part377)))
private theorem part379 : Route 5 5 7 1 13 19 0 :=
  (Route.split 5 5 2 5 1 0 4 9 4 15 0 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part378)))
private theorem part380 : Route 5 7 7 1 26 1 13 :=
  (Route.split 5 7 2 5 0 1 7 19 1 0 13 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part379)))
private theorem part381 : Route 7 7 10 2 1 27 25 :=
  (Route.split 7 7 5 5 1 1 0 1 14 13 25 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part380)))
private theorem part382 : Route 7 10 11 3 46 37 0 :=
  (Route.split 7 10 4 7 1 2 19 27 12 25 0 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part381)))
private theorem part383 : Route 7 9 11 2 43 38 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 1 1 16 22 0 0 43 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part164)))))
private theorem part384 : Route 7 11 18 4 86 0 36 :=
  (Route.split 7 11 9 9 2 2 43 43 0 0 36 (Route.bc part383) (Route.bc part383))
private theorem part385 : Route 7 11 28 7 132 0 33 :=
  (Route.split 7 11 10 18 3 4 46 86 0 0 33 (Route.bc part382) part384)
private theorem part386 : Route 11 13 28 17 0 122 56 :=
  (Route.bc (Route.split 11 28 6 7 10 7 0 0 23 33 122 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part385))))
private theorem part387 : Route 11 25 28 37 0 102 102 :=
  (Route.bc (Route.split 11 28 12 13 20 17 0 0 46 56 102 (Route.bc part364) (Route.bc part386)))
private theorem part388 : Route 11 28 49 71 0 202 68 :=
  (Route.split 11 28 24 25 34 37 0 0 100 102 68 (Route.bc part357) (Route.bc part387))
private theorem part389 : Route 11 25 28 34 0 105 106 :=
  (Route.bc (Route.split 11 28 12 13 17 17 0 0 50 56 105 (Route.bc part356) (Route.bc part386)))
private theorem part390 : Route 11 28 49 68 0 206 71 :=
  (Route.split 11 28 24 25 34 34 0 0 100 106 71 (Route.bc part357) (Route.bc part389))
private theorem part391 : Route 11 28 98 139 0 408 0 :=
  (Route.split 11 28 49 49 71 68 0 0 202 206 0 part388 part390)
private theorem part392 : Route 11 55 98 273 0 274 0 :=
  (Route.bc (Route.split 11 98 27 28 134 139 0 0 0 0 274 (Route.bc part269) (Route.bc part391)))
private theorem part393 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part394 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part393)
private theorem part395 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part394) (Route.bc (Route.ab part328))))
private theorem part396 : Route 1 3 3 0 1 0 3 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 1 1 2 0 (Route.bc part394) (Route.bc part395)))
private theorem part397 : Route 1 3 6 0 1 0 3 :=
  (Route.split 1 3 3 3 0 0 1 0 0 0 3 part396 part121)
private theorem part398 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part55) (Route.bc part329))
private theorem part399 : Route 1 4 6 0 15 1 1 :=
  (Route.split 1 4 3 3 0 0 9 6 0 1 1 (Route.bc part254) (Route.bc part398))
private theorem part400 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part11)) part50)
private theorem part401 : Route 3 4 6 0 15 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 0 1 0 1 3 15 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part400)))))
private theorem part402 : Route 3 5 6 0 15 1 7 :=
  (Route.bc (Route.split 3 6 1 4 0 0 0 15 3 4 1 (Route.bc (Route.ab part397)) (Route.bc part401)))
private theorem part403 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))))
private theorem part404 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part180)) part1)
private theorem part405 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part404) (Route.bc part32)))
private theorem part406 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part405)) (Route.bc part10))
private theorem part407 : Route 2 3 6 0 8 7 0 :=
  (Route.split 2 3 3 3 0 0 3 5 4 3 0 (Route.bc part403) (Route.bc part406))
private theorem part408 : Route 3 6 6 1 18 0 7 :=
  (Route.split 3 6 2 4 0 1 7 11 0 0 7 (Route.bc (Route.ab part407)) (Route.bc part236))
private theorem part409 : Route 3 6 11 1 33 14 0 :=
  (Route.split 3 6 5 6 0 1 15 18 7 7 0 (Route.bc part402) (Route.bc part408))
private theorem part410 : Route 3 11 12 2 65 0 13 :=
  (Route.split 3 11 6 6 1 1 32 33 0 0 13 (Route.bc part206) (Route.bc part409))
private theorem part411 : Route 6 11 12 4 63 0 26 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 2 2 0 0 13 13 63 (Route.bc (Route.ab part410)) (Route.bc (Route.ab part410)))))
private theorem part412 : Route 11 12 13 8 0 57 59 :=
  (Route.split 11 12 6 7 4 4 0 0 26 31 59 (Route.bc (Route.ab part411)) (Route.bc (Route.ab part337)))
private theorem part413 : Route 11 12 14 8 0 62 59 :=
  (Route.split 11 12 7 7 4 4 0 0 31 31 59 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part337)))
private theorem part414 : Route 11 12 27 16 0 119 51 :=
  (Route.split 11 12 13 14 8 8 0 0 57 62 51 part412 part413)
private theorem part415 : Route 1 3 4 0 5 0 2 :=
  (Route.split 1 3 2 2 0 0 3 2 0 0 2 (Route.bc part405) (Route.bc part37))
private theorem part416 : Route 2 3 4 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part415)) (Route.bc (Route.ab part415)))))
private theorem part417 : Route 3 4 6 1 1 9 4 :=
  (Route.split 3 4 2 4 0 1 0 1 4 5 4 (Route.bc (Route.ab part416)) (Route.bc part339))
private theorem part418 : Route 4 5 6 1 14 1 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 9 4 4 1 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part417))))
private theorem part419 : Route 5 6 7 1 2 15 14 :=
  (Route.split 5 6 3 4 0 1 1 1 7 8 14 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part418)))
private theorem part420 : Route 3 6 6 0 18 0 9 :=
  (Route.split 3 6 3 3 0 0 9 9 0 0 9 (Route.bc part150) (Route.bc part150))
private theorem part421 : Route 2 3 6 1 8 0 2 :=
  (Route.split 2 3 3 3 1 0 3 5 0 0 2 part95 part406)
private theorem part422 : Route 3 4 6 1 2 8 4 :=
  (Route.bc (Route.split 3 6 2 2 1 0 0 2 2 2 8 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part344))))
private theorem part423 : Route 4 6 6 2 16 1 8 :=
  (Route.bc (Route.split 4 6 3 3 1 1 8 8 4 4 1 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part422))))
private theorem part424 : Route 6 6 7 2 1 17 16 :=
  (Route.split 6 6 3 4 0 2 0 1 9 8 16 (Route.bc (Route.ab part420)) (Route.bc (Route.ab part423)))
private theorem part425 : Route 6 7 11 3 32 30 0 :=
  (Route.split 6 7 5 6 1 2 15 17 14 16 0 (Route.bc (Route.ab part419)) (Route.bc (Route.ab part424)))
private theorem part426 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part53)) (Route.bc part406))
private theorem part427 : Route 3 5 7 0 15 1 8 :=
  (Route.split 3 5 2 5 0 0 5 10 0 1 8 (Route.bc (Route.ab part426)) part76)
private theorem part428 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part183)))
private theorem part429 : Route 2 3 6 1 8 4 0 :=
  (Route.split 2 3 3 3 0 1 5 3 2 2 0 (Route.bc part428) (Route.bc part95))
private theorem part430 : Route 3 4 6 1 10 8 0 :=
  (Route.bc (Route.split 3 6 2 2 1 0 4 6 0 0 8 (Route.bc (Route.ab part429)) (Route.bc (Route.ab part149))))
private theorem part431 : Route 3 6 7 1 19 0 8 :=
  (Route.split 3 6 3 4 0 1 9 10 0 0 8 (Route.bc part150) (Route.bc part430))
private theorem part432 : Route 3 7 11 1 34 16 0 :=
  (Route.split 3 7 5 6 0 1 15 19 8 8 0 (Route.bc part427) (Route.bc part431))
private theorem part433 : Route 6 7 11 2 33 32 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 1 1 16 16 0 0 33 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part432)))))
private theorem part434 : Route 7 11 12 5 62 0 30 :=
  (Route.split 7 11 6 6 3 2 30 32 0 0 30 (Route.bc (Route.ab part425)) (Route.bc (Route.ab part433)))
private theorem part435 : Route 11 12 14 9 0 61 58 :=
  (Route.split 11 12 7 7 5 4 0 0 30 31 58 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part337)))
private theorem part436 : Route 11 12 27 17 0 118 50 :=
  (Route.split 11 12 13 14 8 9 0 0 57 61 50 part412 part435)
private theorem part437 : Route 11 24 27 33 0 102 101 :=
  (Route.bc (Route.split 11 27 12 12 16 17 0 0 51 50 102 (Route.bc part414) (Route.bc part436)))
private theorem part438 : Route 3 7 11 1 38 14 0 :=
  (Route.bc (Route.split 3 11 3 4 0 1 18 20 0 0 14 (Route.bc (Route.ab part203)) (Route.bc part146)))
private theorem part439 : Route 3 11 13 2 71 0 13 :=
  (Route.split 3 11 6 7 1 1 33 38 0 0 13 (Route.bc part409) (Route.bc part438))
private theorem part440 : Route 6 11 13 4 69 0 26 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 2 2 0 0 13 13 69 (Route.bc (Route.ab part439)) (Route.bc (Route.ab part439)))))
private theorem part441 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part304) (Route.bc part304)))
private theorem part442 : Route 2 2 3 0 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 0 0 3 (Route.bc (Route.ab part405)) (Route.bc (Route.ab part405)))))
private theorem part443 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part180)))
private theorem part444 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part23 part180)
private theorem part445 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part443) (Route.bc part444))
private theorem part446 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part2))))
private theorem part447 : Route 2 2 3 1 2 3 0 :=
  (Route.split 2 2 1 2 0 1 1 1 1 2 0 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part446)))
private theorem part448 : Route 2 3 4 1 5 0 3 :=
  (Route.split 2 3 2 2 0 1 3 2 0 0 3 (Route.bc part442) (Route.bc part447))
private theorem part449 : Route 2 3 7 1 8 0 3 :=
  (Route.split 2 3 3 4 0 1 3 5 0 0 3 part403 part448)
private theorem part450 : Route 3 4 7 1 1 8 6 :=
  (Route.bc (Route.split 3 7 2 2 1 0 0 1 3 3 8 (Route.bc (Route.ab part449)) (Route.bc (Route.ab part223))))
private theorem part451 : Route 4 5 7 1 14 1 10 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 8 4 6 1 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part450))))
private theorem part452 : Route 5 7 7 1 2 14 18 :=
  (Route.bc (Route.split 5 7 3 4 0 1 1 1 8 10 14 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part451))))
private theorem part453 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part403)) (Route.bc (Route.ab part403)))
private theorem part454 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 1 0 5 8 3 (Route.bc part40) part453)
private theorem part455 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 1 0 1 0 4 8 3 (Route.bc part88) (Route.bc part84))
private theorem part456 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part454) (Route.bc part455))
private theorem part457 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 12 6 6 12 1 (Route.bc (Route.ab (Route.bc part456))) (Route.bc (Route.ab part456)))))
private theorem part458 : Route 7 7 11 3 32 36 0 :=
  (Route.split 7 7 5 6 1 2 14 18 18 18 0 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part457)))
private theorem part459 : Route 7 11 13 5 68 0 30 :=
  (Route.split 7 11 6 7 2 3 32 36 0 0 30 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part458)))
private theorem part460 : Route 11 13 13 9 0 56 64 :=
  (Route.split 11 13 6 7 4 5 0 0 26 30 64 (Route.bc (Route.ab part440)) (Route.bc (Route.ab part459)))
private theorem part461 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part308) part59)
private theorem part462 : Route 3 4 13 1 23 1 5 :=
  (Route.split 3 4 6 7 0 1 12 11 0 1 5 part289 part461)
private theorem part463 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part464 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part14 part463)
private theorem part465 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part464))))
private theorem part466 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 1 0 5 7 2 part129 part465)
private theorem part467 : Route 2 4 13 0 2 12 4 :=
  (Route.bc (Route.split 2 13 2 2 0 0 1 1 2 2 12 (Route.bc part466) (Route.bc part466)))
private theorem part468 : Route 4 4 13 0 2 24 8 :=
  (Route.ab (Route.bc (Route.split 4 13 2 2 0 0 12 12 4 4 2 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part467)))))
private theorem part469 : Route 4 7 13 1 3 23 13 :=
  (Route.bc (Route.split 4 13 3 4 1 0 1 2 5 8 23 (Route.bc (Route.ab part462)) (Route.bc part468)))
private theorem part470 : Route 6 7 7 0 21 0 24 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 0 0 0 0 12 12 21 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part312)))))
private theorem part471 : Route 1 2 2 1 0 0 1 :=
  (Route.split 1 2 1 1 0 1 0 0 0 0 1 (Route.bc part8) (Route.bc part444))
private theorem part472 : Route 2 2 3 1 1 3 0 :=
  (Route.split 2 2 1 2 1 0 0 1 1 2 0 (Route.bc (Route.ab part471)) (Route.bc part6))
private theorem part473 : Route 2 3 3 1 2 0 3 :=
  (Route.split 2 3 1 2 0 1 1 1 0 0 3 (Route.bc (Route.ab part55)) (Route.bc part472))
private theorem part474 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 2 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part473)))
private theorem part475 : Route 3 3 7 1 1 12 2 :=
  (Route.split 3 3 3 4 0 1 0 1 6 6 2 (Route.bc part124) part474)
private theorem part476 : Route 3 7 7 2 2 5 11 :=
  (Route.split 3 7 3 4 1 1 1 1 2 3 11 (Route.bc part475) (Route.bc part455))
private theorem part477 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part461))))
private theorem part478 : Route 4 7 7 1 3 11 13 :=
  (Route.bc (Route.split 4 7 2 5 0 1 1 2 4 9 11 (Route.bc (Route.ab part305)) (Route.bc part477)))
private theorem part479 : Route 7 7 7 3 1 18 22 :=
  (Route.ab (Route.bc (Route.split 7 7 3 4 2 1 5 13 11 11 1 (Route.bc (Route.ab part476)) (Route.bc (Route.ab (Route.bc part478))))))
private theorem part480 : Route 7 7 13 3 1 46 18 :=
  (Route.split 7 7 6 7 0 3 0 1 24 22 18 (Route.bc (Route.ab part470)) (Route.bc part479))
private theorem part481 : Route 7 11 13 4 69 0 31 :=
  (Route.bc (Route.split 7 13 4 7 1 3 23 46 13 18 0 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part480))))
private theorem part482 : Route 11 13 14 9 0 61 64 :=
  (Route.split 11 13 7 7 4 5 0 0 31 30 64 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part459)))
private theorem part483 : Route 11 13 27 18 0 117 55 :=
  (Route.split 11 13 13 14 9 9 0 0 56 61 55 part460 part482)
private theorem part484 : Route 11 25 27 35 0 100 105 :=
  (Route.bc (Route.split 11 27 12 13 17 18 0 0 50 55 100 (Route.bc part436) (Route.bc part483)))
private theorem part485 : Route 11 27 49 68 0 206 67 :=
  (Route.split 11 27 24 25 33 35 0 0 101 105 67 (Route.bc part437) (Route.bc part484))
private theorem part486 : Route 3 11 13 2 70 0 13 :=
  (Route.split 3 11 6 7 1 1 32 38 0 0 13 (Route.bc part206) (Route.bc part438))
private theorem part487 : Route 6 11 13 4 68 0 26 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 2 2 0 0 13 13 68 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part486)))))
private theorem part488 : Route 11 12 13 8 0 64 52 :=
  (Route.bc (Route.split 11 13 6 6 4 4 0 0 26 26 64 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part487))))
private theorem part489 : Route 9 11 13 6 66 0 39 :=
  (Route.split 9 11 6 7 2 4 32 34 0 0 39 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part263)))
private theorem part490 : Route 11 13 15 10 0 65 62 :=
  (Route.split 11 13 6 9 4 6 0 0 26 39 62 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part489)))
private theorem part491 : Route 11 13 27 18 0 117 54 :=
  (Route.split 11 13 12 15 8 10 0 0 52 65 54 (Route.bc part488) part490)
private theorem part492 : Route 11 25 27 34 0 101 105 :=
  (Route.bc (Route.split 11 27 12 13 16 18 0 0 51 54 101 (Route.bc part414) (Route.bc part491)))
private theorem part493 : Route 11 27 49 67 0 206 68 :=
  (Route.split 11 27 24 25 33 34 0 0 101 105 68 (Route.bc part437) (Route.bc part492))
private theorem part494 : Route 11 27 98 135 0 412 0 :=
  (Route.split 11 27 49 49 68 67 0 0 206 206 0 part485 part493)
private theorem part495 : Route 11 55 98 274 0 273 0 :=
  (Route.bc (Route.split 11 98 27 28 135 139 0 0 0 0 273 (Route.bc part494) (Route.bc part391)))
private theorem part496 : Route 11 98 110 547 0 0 0 :=
  (Route.split 11 98 55 55 273 274 0 0 0 0 0 (Route.bc part392) (Route.bc part495))
theorem route_11_98_110 : Route 11 98 110 547 0 0 0 := part496
private theorem part497 : Route 6 11 13 5 59 0 28 :=
  (Route.split 6 11 6 7 2 3 28 31 0 0 28 (Route.bc part360) (Route.bc part358))
private theorem part498 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part376)))))
private theorem part499 : Route 4 5 11 1 28 18 0 :=
  (Route.split 4 5 5 6 0 1 15 13 7 11 0 (Route.bc part498) part237)
private theorem part500 : Route 4 11 11 3 59 0 16 :=
  (Route.split 4 11 5 6 1 2 28 31 0 0 16 (Route.bc part499) (Route.bc part347))
private theorem part501 : Route 9 11 11 4 58 0 41 :=
  (Route.split 9 11 5 6 2 2 26 32 0 0 41 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part353)))
private theorem part502 : Route 11 11 13 7 0 57 55 :=
  (Route.split 11 11 4 9 3 4 0 0 16 41 55 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part501)))
private theorem part503 : Route 11 13 17 12 0 83 52 :=
  (Route.split 11 13 6 11 5 7 0 0 28 55 52 (Route.bc (Route.ab part497)) (Route.bc part502))
private theorem part504 : Route 11 12 13 10 0 54 56 :=
  (Route.bc (Route.split 11 13 6 6 5 5 0 0 28 28 54 (Route.bc (Route.ab part497)) (Route.bc (Route.ab part497))))
private theorem part505 : Route 11 13 23 17 0 111 47 :=
  (Route.split 11 13 11 12 7 10 0 0 55 56 47 (Route.bc part502) (Route.bc part504))
private theorem part506 : Route 11 13 40 29 0 194 35 :=
  (Route.split 11 13 17 23 12 17 0 0 83 111 35 part503 part505)
private theorem part507 : Route 11 26 40 58 0 165 70 :=
  (Route.bc (Route.split 11 40 13 13 29 29 0 0 35 35 165 (Route.bc part506) (Route.bc part506)))
private theorem part508 : Route 5 11 18 4 86 0 24 :=
  (Route.split 5 11 9 9 2 2 43 43 0 0 24 (Route.bc part166) (Route.bc part166))
private theorem part509 : Route 5 11 27 6 129 0 22 :=
  (Route.split 5 11 9 18 2 4 43 86 0 0 22 (Route.bc part166) part508)
private theorem part510 : Route 10 11 27 12 123 0 44 :=
  (Route.ab (Route.bc (Route.split 11 27 5 5 6 6 0 0 22 22 123 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part509)))))
private theorem part511 : Route 11 20 27 24 0 111 88 :=
  (Route.bc (Route.split 11 27 10 10 12 12 0 0 44 44 111 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part510))))
private theorem part512 : Route 4 5 6 0 15 0 10 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 5 5 15 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part348)))))
private theorem part513 : Route 5 6 6 0 0 15 15 :=
  (Route.split 5 6 2 4 0 0 0 0 5 10 15 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part512)))
private theorem part514 : Route 5 6 10 0 0 25 15 :=
  (Route.split 5 6 4 6 0 0 0 0 10 15 15 (Route.bc (Route.ab part512)) part513)
private theorem part515 : Route 5 6 6 0 18 0 15 :=
  (Route.split 5 6 3 3 0 0 9 9 0 0 15 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part151)))
private theorem part516 : Route 6 6 10 0 0 30 18 :=
  (Route.split 6 6 5 5 0 0 0 0 15 15 18 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515)))
private theorem part517 : Route 6 10 11 0 55 33 0 :=
  (Route.split 6 10 5 6 0 0 25 30 15 18 0 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part516)))
private theorem part518 : Route 2 5 7 0 15 1 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 6 9 2 3 1 (Route.bc (Route.ab part304)) (Route.bc part223)))
private theorem part519 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part95 part46)
private theorem part520 : Route 2 6 7 1 18 0 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 9 9 3 2 0 (Route.bc part223) (Route.bc part519)))
private theorem part521 : Route 2 7 11 1 33 10 0 :=
  (Route.split 2 7 5 6 0 1 15 18 5 5 0 (Route.bc part518) (Route.bc part520))
private theorem part522 : Route 4 7 11 2 32 20 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 1 1 10 10 0 0 32 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part521)))))
private theorem part523 : Route 7 10 11 5 50 29 0 :=
  (Route.bc (Route.split 7 11 4 6 2 3 20 30 0 0 29 (Route.bc (Route.ab part522)) (Route.bc (Route.ab part358))))
private theorem part524 : Route 10 11 13 5 62 0 50 :=
  (Route.split 10 11 6 7 0 5 33 29 0 0 50 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part523)))
private theorem part525 : Route 10 11 14 10 58 0 45 :=
  (Route.split 10 11 7 7 5 5 29 29 0 0 45 (Route.bc (Route.ab part523)) (Route.bc (Route.ab part523)))
private theorem part526 : Route 10 11 27 15 120 0 40 :=
  (Route.split 10 11 13 14 5 10 62 58 0 0 40 part524 part525)
private theorem part527 : Route 11 20 27 27 0 108 84 :=
  (Route.bc (Route.split 11 27 10 10 12 15 0 0 44 40 108 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part526))))
private theorem part528 : Route 11 27 40 51 0 172 84 :=
  (Route.split 11 27 20 20 24 27 0 0 88 84 84 (Route.bc part511) (Route.bc part527))
private theorem part529 : Route 11 40 53 109 0 154 114 :=
  (Route.split 11 40 26 27 58 51 0 0 70 84 114 (Route.bc part507) (Route.bc part528))
private theorem part530 : Route 9 10 11 4 52 41 0 :=
  (Route.bc (Route.split 9 11 5 5 2 2 26 26 0 0 41 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part166))))
private theorem part531 : Route 9 11 19 8 98 0 37 :=
  (Route.split 9 11 9 10 4 4 46 52 0 0 37 (Route.bc (Route.ab part115)) (Route.bc part530))
private theorem part532 : Route 9 11 11 5 56 0 40 :=
  (Route.split 9 11 5 6 2 3 26 30 0 0 40 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part352)))
private theorem part533 : Route 9 11 21 9 108 0 36 :=
  (Route.split 9 11 10 11 4 5 52 56 0 0 36 (Route.bc part530) part532)
private theorem part534 : Route 9 11 40 17 206 0 28 :=
  (Route.split 9 11 19 21 8 9 98 108 0 0 28 part531 part533)
private theorem part535 : Route 11 18 40 34 0 189 56 :=
  (Route.bc (Route.split 11 40 9 9 17 17 0 0 28 28 189 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part534))))
private theorem part536 : Route 11 31 40 63 0 160 91 :=
  (Route.bc (Route.split 11 40 13 18 29 34 0 0 35 56 160 (Route.bc part506) (Route.bc part535)))
private theorem part537 : Route 11 40 58 114 0 175 109 :=
  (Route.split 11 40 27 31 51 63 0 0 84 91 109 (Route.bc part528) (Route.bc part536))
private theorem part538 : Route 11 40 111 223 0 329 0 :=
  (Route.split 11 40 53 58 109 114 0 0 154 175 0 part529 part537)
private theorem part539 : Route 6 7 11 2 37 28 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 1 1 14 14 0 0 37 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part438)))))
private theorem part540 : Route 7 11 12 4 56 0 35 :=
  (Route.split 7 11 6 6 2 2 28 28 0 0 35 (Route.bc (Route.ab part539)) (Route.bc (Route.ab part539)))
private theorem part541 : Route 7 9 11 3 42 36 0 :=
  (Route.bc (Route.split 7 11 3 6 1 2 14 28 0 0 36 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part539))))
private theorem part542 : Route 7 11 15 5 70 0 34 :=
  (Route.split 7 11 6 9 2 3 28 42 0 0 34 (Route.bc (Route.ab part539)) (Route.bc part541))
private theorem part543 : Route 7 11 27 9 126 0 30 :=
  (Route.split 7 11 12 15 4 5 56 70 0 0 30 part540 part542)
private theorem part544 : Route 11 14 27 18 0 117 60 :=
  (Route.bc (Route.split 11 27 7 7 9 9 0 0 30 30 117 (Route.bc (Route.ab part543)) (Route.bc (Route.ab part543))))
private theorem part545 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part16 part129)
private theorem part546 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 part47 part342)
private theorem part547 : Route 2 5 11 0 25 1 5 :=
  (Route.bc (Route.split 2 11 2 3 0 0 10 15 2 3 1 (Route.bc (Route.ab part545)) (Route.bc part546)))
private theorem part548 : Route 2 3 11 1 15 0 2 :=
  (Route.split 2 3 5 6 1 0 6 9 0 0 2 part96 part342)
private theorem part549 : Route 2 6 11 1 30 0 5 :=
  (Route.bc (Route.split 2 11 3 3 0 1 15 15 3 2 0 (Route.bc part546) (Route.bc part548)))
private theorem part550 : Route 2 11 11 1 55 0 10 :=
  (Route.bc (Route.split 2 11 5 6 0 1 25 30 5 5 0 (Route.bc part547) (Route.bc part549)))
private theorem part551 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part4 part212)
private theorem part552 : Route 2 2 16 0 2 14 2 :=
  (Route.split 2 2 8 8 0 0 1 1 7 7 2 part551 part551)
private theorem part553 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part46 part46)
private theorem part554 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part10) (Route.bc part27))
private theorem part555 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 0 1 6 3 0 1 2 part46 part554)
private theorem part556 : Route 2 3 16 1 21 1 2 :=
  (Route.split 2 3 8 8 0 1 12 9 0 1 2 part553 part555)
private theorem part557 : Route 2 5 16 1 35 1 4 :=
  (Route.bc (Route.split 2 16 2 3 0 1 14 21 2 2 1 (Route.bc (Route.ab part552)) (Route.bc part556)))
private theorem part558 : Route 2 3 16 0 21 2 3 :=
  (Route.split 2 3 7 9 0 0 9 12 1 1 3 part223 part48)
private theorem part559 : Route 2 6 16 1 42 1 5 :=
  (Route.bc (Route.split 2 16 3 3 1 0 21 21 2 3 1 (Route.bc part556) (Route.bc part558)))
private theorem part560 : Route 2 11 16 2 77 0 9 :=
  (Route.bc (Route.split 2 16 5 6 1 1 35 42 4 5 0 (Route.bc part557) (Route.bc part559)))
private theorem part561 : Route 2 11 27 3 132 0 8 :=
  (Route.split 2 11 11 16 1 2 55 77 0 0 8 part550 part560)
private theorem part562 : Route 4 11 27 6 129 0 16 :=
  (Route.ab (Route.bc (Route.split 11 27 2 2 3 3 0 0 8 8 129 (Route.bc (Route.ab part561)) (Route.bc (Route.ab part561)))))
private theorem part563 : Route 8 11 27 12 123 0 32 :=
  (Route.ab (Route.bc (Route.split 11 27 4 4 6 6 0 0 16 16 123 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part562)))))
private theorem part564 : Route 11 15 27 21 0 114 62 :=
  (Route.bc (Route.split 11 27 7 8 9 12 0 0 30 32 114 (Route.bc (Route.ab part543)) (Route.bc (Route.ab part563))))
private theorem part565 : Route 11 27 29 39 0 122 96 :=
  (Route.split 11 27 14 15 18 21 0 0 60 62 96 (Route.bc part544) (Route.bc part564))
private theorem part566 : Route 11 13 29 22 0 139 42 :=
  (Route.split 11 13 12 17 10 12 0 0 56 83 42 (Route.bc part504) part503)
private theorem part567 : Route 3 7 11 0 35 18 0 :=
  (Route.bc (Route.split 3 11 3 4 0 0 15 20 0 0 18 (Route.bc part203) (Route.bc part177)))
private theorem part568 : Route 6 7 11 0 35 36 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 0 0 18 18 0 0 35 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part567)))))
private theorem part569 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 1 0 2 3 1 part20 part189)
private theorem part570 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part304) (Route.bc part569)))
private theorem part571 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part403)) (Route.bc (Route.ab part39)))
private theorem part572 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part85))))
private theorem part573 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part571) part572)
private theorem part574 : Route 4 5 7 2 11 1 9 :=
  (Route.bc (Route.split 4 7 2 3 1 1 5 6 3 6 1 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part573))))
private theorem part575 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part20)) (Route.bc part39))
private theorem part576 : Route 1 1 5 0 2 4 0 :=
  (Route.split 1 1 2 3 0 0 1 1 2 2 0 part443 part32)
private theorem part577 : Route 1 2 5 0 7 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 3 0 0 2 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part64))))
private theorem part578 : Route 2 3 5 0 5 7 0 :=
  (Route.bc (Route.split 2 5 1 2 0 0 2 3 0 0 7 (Route.bc (Route.ab part577)) (Route.bc part280)))
private theorem part579 : Route 3 4 5 0 12 5 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 7 1 0 5 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part578))))
private theorem part580 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part179))))
private theorem part581 : Route 4 4 5 0 8 12 0 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 4 0 0 12 (Route.bc (Route.ab part580)) (Route.bc (Route.ab part580))))
private theorem part582 : Route 4 5 7 0 13 1 12 :=
  (Route.split 4 5 3 4 0 0 5 8 1 0 12 (Route.bc (Route.ab part579)) (Route.bc part581))
private theorem part583 : Route 5 7 8 2 2 21 11 :=
  (Route.split 5 7 4 4 2 0 1 1 9 12 11 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part582)))
private theorem part584 : Route 4 6 7 1 21 1 9 :=
  (Route.bc (Route.split 4 7 3 3 1 0 12 9 3 6 1 (Route.bc (Route.ab part455)) (Route.bc (Route.ab part224))))
private theorem part585 : Route 6 7 8 2 2 18 20 :=
  (Route.split 6 7 4 4 1 1 1 1 9 9 20 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part584)))
private theorem part586 : Route 7 8 11 4 39 31 0 :=
  (Route.split 7 8 5 6 2 2 21 18 11 20 0 (Route.bc (Route.ab part583)) (Route.bc (Route.ab part585)))
private theorem part587 : Route 7 11 14 4 75 0 31 :=
  (Route.split 7 11 6 8 0 4 36 39 0 0 31 (Route.bc (Route.ab part568)) (Route.bc part586))
private theorem part588 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part195))))
private theorem part589 : Route 3 5 8 0 16 0 9 :=
  (Route.split 3 5 4 4 0 0 8 8 0 0 9 (Route.bc part588) (Route.bc part588))
private theorem part590 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part20)) (Route.bc part95))
private theorem part591 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part147))))
private theorem part592 : Route 4 5 8 1 15 1 10 :=
  (Route.split 4 5 3 5 1 0 5 10 0 1 10 (Route.bc (Route.ab part591)) part70)
private theorem part593 : Route 5 7 8 1 1 15 19 :=
  (Route.bc (Route.split 5 8 3 4 0 1 0 1 9 10 15 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part592))))
private theorem part594 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part455))))
private theorem part595 : Route 5 7 8 2 2 14 17 :=
  (Route.split 5 7 4 4 1 1 1 1 7 7 17 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part594)))
private theorem part596 : Route 5 8 14 3 3 36 13 :=
  (Route.split 5 8 7 7 1 2 1 2 19 17 13 (Route.bc part593) (Route.bc part595))
private theorem part597 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part149))))
private theorem part598 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 1 0 7 9 0 0 11 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part597)))
private theorem part599 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 7 5 5 1 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part340))))
private theorem part600 : Route 6 6 8 2 1 21 15 :=
  (Route.split 6 6 4 4 1 1 0 1 11 10 15 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part599)))
private theorem part601 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part551) (Route.bc part551)))
private theorem part602 : Route 4 4 8 0 2 16 7 :=
  (Route.split 4 4 4 4 0 0 1 1 8 8 7 (Route.bc part13) (Route.bc part13))
private theorem part603 : Route 4 6 8 0 23 2 11 :=
  (Route.bc (Route.split 4 8 2 4 0 0 7 16 4 7 2 (Route.bc (Route.ab part601)) (Route.bc (Route.ab part602))))
private theorem part604 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))
private theorem part605 : Route 4 4 6 0 12 12 0 :=
  (Route.split 4 4 3 3 0 0 6 6 6 6 0 (Route.bc (Route.ab part604)) (Route.bc (Route.ab part604)))
private theorem part606 : Route 4 6 8 1 22 0 11 :=
  (Route.split 4 6 4 4 0 1 12 10 0 0 11 (Route.bc part605) (Route.bc part191))
private theorem part607 : Route 6 8 8 1 2 22 22 :=
  (Route.split 6 8 4 4 0 1 2 0 11 11 22 (Route.bc (Route.ab part603)) (Route.bc (Route.ab part606)))
private theorem part608 : Route 6 8 14 3 3 37 20 :=
  (Route.split 6 8 6 8 2 1 1 2 15 22 20 (Route.bc part600) part607)
private theorem part609 : Route 8 11 14 6 73 0 33 :=
  (Route.bc (Route.split 8 14 5 6 3 3 36 37 13 20 0 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part608))))
private theorem part610 : Route 11 14 15 10 0 64 69 :=
  (Route.split 11 14 7 8 4 6 0 0 31 33 69 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part609)))
private theorem part611 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part20 part20)
private theorem part612 : Route 2 5 6 0 13 2 4 :=
  (Route.bc (Route.split 2 6 2 3 0 0 4 9 2 2 2 (Route.bc (Route.ab part611)) (Route.bc part344)))
private theorem part613 : Route 5 6 6 1 3 12 13 :=
  (Route.bc (Route.split 5 6 2 4 0 1 2 1 4 9 12 (Route.bc (Route.ab part612)) (Route.bc (Route.ab part341))))
private theorem part614 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part20 part27)
private theorem part615 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 1 1 2 4 (Route.bc part614) (Route.bc part129)))
private theorem part616 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part129) (Route.bc part615)))
private theorem part617 : Route 4 6 6 2 2 8 10 :=
  (Route.bc (Route.split 4 6 3 3 1 1 1 1 5 5 8 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part318))))
private theorem part618 : Route 6 6 6 3 1 12 15 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 8 5 10 1 (Route.bc (Route.ab part616)) (Route.bc (Route.ab part617)))))
private theorem part619 : Route 6 6 11 4 25 27 0 :=
  (Route.split 6 6 5 6 1 3 13 12 12 15 0 (Route.bc (Route.ab (Route.bc part613))) (Route.bc (Route.ab part618)))
private theorem part620 : Route 6 11 15 7 75 0 22 :=
  (Route.split 6 11 6 9 4 3 27 48 0 0 22 (Route.bc (Route.ab part619)) (Route.bc part135))
private theorem part621 : Route 4 9 11 2 43 20 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 1 1 10 10 0 0 43 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157)))))
private theorem part622 : Route 8 9 11 4 41 40 0 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 2 2 20 20 0 0 41 (Route.bc (Route.ab part621)) (Route.bc (Route.ab part621)))))
private theorem part623 : Route 9 11 15 8 74 0 37 :=
  (Route.split 9 11 7 8 4 4 34 40 0 0 37 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part622)))
private theorem part624 : Route 11 15 15 15 0 59 67 :=
  (Route.split 11 15 6 9 7 8 0 0 22 37 67 (Route.bc (Route.ab part620)) (Route.bc (Route.ab part623)))
private theorem part625 : Route 11 15 29 25 0 136 49 :=
  (Route.split 11 15 14 15 10 15 0 0 69 67 49 (Route.bc part610) (Route.bc part624))
private theorem part626 : Route 11 28 29 47 0 114 91 :=
  (Route.bc (Route.split 11 29 13 15 22 25 0 0 42 49 114 (Route.bc part566) (Route.bc part625)))
private theorem part627 : Route 11 29 55 86 0 187 75 :=
  (Route.split 11 29 27 28 39 47 0 0 96 91 75 (Route.bc part565) (Route.bc part626))
private theorem part628 : Route 1 3 11 0 15 6 0 :=
  (Route.split 1 3 5 6 0 0 6 9 3 3 0 part66 part103)
private theorem part629 : Route 2 3 11 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 6 6 0 0 15 (Route.bc (Route.ab part628)) (Route.bc (Route.ab part628)))))
private theorem part630 : Route 3 4 11 0 24 15 0 :=
  (Route.bc (Route.split 3 11 2 2 0 0 12 12 0 0 15 (Route.bc (Route.ab part629)) (Route.bc (Route.ab part629))))
private theorem part631 : Route 3 8 11 1 44 14 0 :=
  (Route.bc (Route.split 3 11 4 4 0 1 24 20 0 0 14 (Route.bc part630) (Route.bc part146)))
private theorem part632 : Route 3 11 15 2 82 0 13 :=
  (Route.split 3 11 7 8 1 1 38 44 0 0 13 (Route.bc part438) (Route.bc part631))
private theorem part633 : Route 6 11 15 4 80 0 26 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 2 2 0 0 13 13 80 (Route.bc (Route.ab part632)) (Route.bc (Route.ab part632)))))
private theorem part634 : Route 11 12 15 8 0 76 52 :=
  (Route.bc (Route.split 11 15 6 6 4 4 0 0 26 26 76 (Route.bc (Route.ab part633)) (Route.bc (Route.ab part633))))
private theorem part635 : Route 11 14 15 11 0 73 58 :=
  (Route.split 11 14 7 8 7 4 0 0 31 42 58 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part240)))
private theorem part636 : Route 11 15 26 19 0 110 65 :=
  (Route.split 11 15 12 14 8 11 0 0 52 58 65 (Route.bc part634) (Route.bc part635))
private theorem part637 : Route 6 8 11 2 43 28 0 :=
  (Route.ab (Route.bc (Route.split 8 11 3 3 1 1 14 14 0 0 43 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part631)))))
private theorem part638 : Route 8 9 11 3 42 42 0 :=
  (Route.bc (Route.split 8 11 3 6 1 2 14 28 0 0 42 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part637))))
private theorem part639 : Route 8 11 15 5 70 0 40 :=
  (Route.split 8 11 6 9 2 3 28 42 0 0 40 (Route.bc (Route.ab part637)) (Route.bc part638))
private theorem part640 : Route 11 15 15 10 0 65 74 :=
  (Route.bc (Route.split 11 15 7 8 5 5 0 0 34 40 65 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part639))))
private theorem part641 : Route 11 15 29 21 0 123 63 :=
  (Route.split 11 15 14 15 11 10 0 0 58 65 63 (Route.bc part635) part640)
private theorem part642 : Route 11 15 55 40 0 233 44 :=
  (Route.split 11 15 26 29 19 21 0 0 110 123 44 part636 part641)
private theorem part643 : Route 11 30 55 80 0 193 88 :=
  (Route.bc (Route.split 11 55 15 15 40 40 0 0 44 44 193 (Route.bc part642) (Route.bc part642)))
private theorem part644 : Route 11 55 59 166 0 163 107 :=
  (Route.split 11 55 29 30 86 80 0 0 75 88 107 (Route.bc part627) (Route.bc part643))
private theorem part645 : Route 11 15 27 18 0 117 66 :=
  (Route.split 11 15 12 15 8 10 0 0 52 65 66 (Route.bc part634) part640)
private theorem part646 : Route 11 27 29 36 0 126 99 :=
  (Route.split 11 27 14 15 18 18 0 0 60 66 99 (Route.bc part544) (Route.bc part645))
private theorem part647 : Route 7 11 14 4 65 0 36 :=
  (Route.split 7 11 4 10 1 3 19 46 0 0 36 (Route.bc (Route.ab part193)) (Route.bc part382))
private theorem part648 : Route 11 14 14 11 0 58 67 :=
  (Route.bc (Route.split 11 14 7 7 7 4 0 0 31 36 58 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part647))))
private theorem part649 : Route 11 14 15 10 0 65 68 :=
  (Route.bc (Route.split 11 15 7 7 5 5 0 0 34 34 65 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part542))))
private theorem part650 : Route 11 14 29 21 0 123 57 :=
  (Route.split 11 14 14 15 11 10 0 0 58 65 57 part648 part649)
private theorem part651 : Route 11 29 29 42 0 102 120 :=
  (Route.bc (Route.split 11 29 14 15 21 21 0 0 57 63 102 (Route.bc part650) (Route.bc part641)))
private theorem part652 : Route 11 29 56 78 0 201 84 :=
  (Route.split 11 29 27 29 36 42 0 0 99 102 84 (Route.bc part646) part651)
private theorem part653 : Route 5 5 7 0 1 20 10 :=
  (Route.split 5 5 3 4 0 0 0 1 9 11 10 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part70)))
private theorem part654 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part26 part20)
private theorem part655 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part21) (Route.bc part654)))
private theorem part656 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part183) part95)
private theorem part657 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part656))))
private theorem part658 : Route 4 5 5 2 8 1 8 :=
  (Route.bc (Route.split 4 5 2 3 1 1 3 5 3 5 1 (Route.bc (Route.ab part655)) (Route.bc (Route.ab part657))))
private theorem part659 : Route 4 5 5 0 10 0 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 6 6 10 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68)))))
private theorem part660 : Route 5 5 8 2 1 20 8 :=
  (Route.split 5 5 4 4 2 0 1 0 8 12 8 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part659)))
private theorem part661 : Route 5 5 15 2 2 40 8 :=
  (Route.split 5 5 7 8 0 2 1 1 20 20 8 part653 part660)
private theorem part662 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47))))
private theorem part663 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 1 0 8 6 3 6 1 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part662)))
private theorem part664 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part663)))
private theorem part665 : Route 5 6 8 1 21 1 14 :=
  (Route.split 5 6 4 4 0 1 12 9 0 1 14 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part663)))
private theorem part666 : Route 5 6 15 2 39 2 13 :=
  (Route.split 5 6 7 8 1 1 18 21 1 1 13 part664 part665)
private theorem part667 : Route 5 11 15 4 79 0 21 :=
  (Route.bc (Route.split 5 15 5 6 2 2 40 39 8 13 0 (Route.bc (Route.ab part661)) (Route.bc part666)))
private theorem part668 : Route 9 11 15 7 76 0 38 :=
  (Route.split 9 11 7 8 3 4 36 40 0 0 38 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part622)))
private theorem part669 : Route 11 14 15 11 0 72 59 :=
  (Route.bc (Route.split 11 15 5 9 4 7 0 0 21 38 72 (Route.bc (Route.ab part667)) (Route.bc (Route.ab part668))))
private theorem part670 : Route 11 15 28 22 0 118 61 :=
  (Route.split 11 15 14 14 11 11 0 0 59 59 61 (Route.bc part669) (Route.bc part669))
private theorem part671 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part53) (Route.bc part53))
private theorem part672 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part122 part671)
private theorem part673 : Route 3 4 7 0 14 0 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 7 7 3 3 0 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part672))))
private theorem part674 : Route 2 2 2 0 1 2 2 :=
  (Route.ab (Route.bc (Route.split 2 2 1 1 0 0 1 1 1 1 1 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part182)))))
private theorem part675 : Route 2 2 4 1 3 3 0 :=
  (Route.split 2 2 2 2 1 0 1 2 1 2 0 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part674)))
private theorem part676 : Route 2 2 4 0 4 4 0 :=
  (Route.split 2 2 2 2 0 0 2 2 2 2 0 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3)))
private theorem part677 : Route 2 4 4 1 7 0 3 :=
  (Route.split 2 4 2 2 1 0 3 4 0 0 3 (Route.bc part675) (Route.bc part676))
private theorem part678 : Route 4 4 4 1 0 7 7 :=
  (Route.split 4 4 2 2 1 0 0 0 3 4 7 (Route.bc (Route.ab part677)) (Route.bc (Route.ab part5)))
private theorem part679 : Route 4 4 7 1 0 13 7 :=
  (Route.split 4 4 3 4 0 1 0 0 6 7 7 (Route.bc (Route.ab part320)) part678)
private theorem part680 : Route 4 7 7 1 0 13 13 :=
  (Route.split 4 7 3 4 0 1 0 0 6 7 13 (Route.bc (Route.ab part673)) (Route.bc part679))
private theorem part681 : Route 2 7 7 0 21 0 8 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 0 4 4 21 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303)))))
private theorem part682 : Route 4 7 7 0 21 1 15 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 0 0 0 1 8 7 21 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part306)))))
private theorem part683 : Route 7 7 7 0 1 21 27 :=
  (Route.bc (Route.split 7 7 3 4 0 0 0 1 12 15 21 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part682))))
private theorem part684 : Route 7 7 11 1 34 40 0 :=
  (Route.split 7 7 4 7 1 0 13 21 13 27 0 (Route.bc (Route.ab part680)) (Route.bc (Route.ab part683)))
private theorem part685 : Route 7 11 15 5 79 0 30 :=
  (Route.split 7 11 7 8 1 4 40 39 0 0 30 (Route.bc (Route.ab part684)) (Route.bc part586))
private theorem part686 : Route 11 13 15 9 0 75 56 :=
  (Route.bc (Route.split 11 15 6 7 4 5 0 0 26 30 75 (Route.bc (Route.ab part633)) (Route.bc (Route.ab part685))))
private theorem part687 : Route 11 15 28 19 0 121 65 :=
  (Route.split 11 15 13 15 9 10 0 0 56 65 65 (Route.bc part686) part640)
private theorem part688 : Route 11 28 30 41 0 126 99 :=
  (Route.split 11 28 15 15 22 19 0 0 61 65 99 (Route.bc part670) (Route.bc part687))
private theorem part689 : Route 11 18 28 27 0 112 73 :=
  (Route.bc (Route.split 11 28 6 12 10 17 0 0 23 50 112 (Route.bc (Route.ab part363)) (Route.bc part356)))
private theorem part690 : Route 11 28 30 44 0 123 95 :=
  (Route.split 11 28 12 18 17 27 0 0 50 73 95 (Route.bc part356) (Route.bc part689))
private theorem part691 : Route 11 30 56 85 0 194 82 :=
  (Route.split 11 30 28 28 41 44 0 0 99 95 82 (Route.bc part688) (Route.bc part690))
private theorem part692 : Route 11 56 59 163 0 166 116 :=
  (Route.split 11 56 29 30 78 85 0 0 84 82 116 (Route.bc part652) (Route.bc part691))
private theorem part693 : Route 11 59 111 329 0 223 0 :=
  (Route.split 11 59 55 56 166 163 0 0 107 116 0 (Route.bc part644) (Route.bc part692))
private theorem part694 : Route 11 99 111 552 0 0 0 :=
  (Route.bc (Route.split 11 111 40 59 223 329 0 0 0 0 0 (Route.bc part538) (Route.bc part693)))
theorem route_11_99_111 : Route 11 99 111 552 0 0 0 := part694
private theorem part695 : Route 11 12 28 16 0 124 51 :=
  (Route.split 11 12 14 14 8 8 0 0 62 62 51 part413 part413)
private theorem part696 : Route 4 5 6 0 14 1 10 :=
  (Route.split 4 5 2 4 0 0 5 9 0 1 10 (Route.bc (Route.ab part187)) (Route.bc part188))
private theorem part697 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part10 part56)
private theorem part698 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part697) (Route.bc part697)))
private theorem part699 : Route 2 2 6 0 6 6 0 :=
  (Route.split 2 2 3 3 0 0 3 3 3 3 0 part10 part10)
private theorem part700 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab part26)) (Route.bc part6))
private theorem part701 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part6) part700)
private theorem part702 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc part699) (Route.bc part701)))
private theorem part703 : Route 4 4 6 1 9 12 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 7 5 0 0 9 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part702)))))
private theorem part704 : Route 4 6 6 1 19 0 9 :=
  (Route.split 4 6 2 4 0 1 7 12 0 0 9 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part703)))
private theorem part705 : Route 4 6 11 1 33 19 0 :=
  (Route.split 4 6 5 6 0 1 14 19 10 9 0 (Route.bc part696) (Route.bc part704))
private theorem part706 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part56)))
private theorem part707 : Route 2 3 7 0 13 1 2 :=
  (Route.split 2 3 3 4 0 0 6 7 0 1 2 part123 part706)
private theorem part708 : Route 2 6 7 1 22 0 4 :=
  (Route.bc (Route.split 2 7 3 3 0 1 13 9 2 2 0 (Route.bc part707) (Route.bc part519)))
private theorem part709 : Route 2 7 11 1 37 9 0 :=
  (Route.split 2 7 5 6 0 1 15 22 5 4 0 (Route.bc part518) (Route.bc part708))
private theorem part710 : Route 4 7 11 2 36 18 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 1 1 9 9 0 0 36 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part709)))))
private theorem part711 : Route 4 11 13 3 69 0 17 :=
  (Route.split 4 11 6 7 1 2 33 36 0 0 17 (Route.bc part705) (Route.bc part710))
private theorem part712 : Route 7 11 13 5 67 0 30 :=
  (Route.ab (Route.bc (Route.split 11 13 3 4 2 3 0 0 13 17 67 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part711)))))
private theorem part713 : Route 11 13 13 9 0 56 63 :=
  (Route.split 11 13 6 7 4 5 0 0 26 30 63 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part712)))
private theorem part714 : Route 11 13 28 19 0 121 53 :=
  (Route.split 11 13 13 15 9 10 0 0 56 65 53 part713 part490)
private theorem part715 : Route 11 25 28 35 0 105 104 :=
  (Route.bc (Route.split 11 28 12 13 16 19 0 0 51 53 105 (Route.bc part695) (Route.bc part714)))
private theorem part716 : Route 11 14 25 17 0 123 53 :=
  (Route.split 11 14 12 13 8 9 0 0 59 64 53 (Route.bc part413) (Route.bc part482))
private theorem part717 : Route 11 25 28 34 0 106 106 :=
  (Route.split 11 25 14 14 17 17 0 0 53 53 106 (Route.bc part716) (Route.bc part716))
private theorem part718 : Route 11 28 50 69 0 210 71 :=
  (Route.split 11 28 25 25 35 34 0 0 104 106 71 (Route.bc part715) (Route.bc part717))
private theorem part719 : Route 11 28 50 71 0 208 68 :=
  (Route.split 11 28 25 25 37 34 0 0 102 106 68 (Route.bc part387) (Route.bc part389))
private theorem part720 : Route 11 50 56 140 0 139 139 :=
  (Route.split 11 50 28 28 69 71 0 0 71 68 139 (Route.bc part718) (Route.bc part719))
private theorem part721 : Route 2 4 11 0 20 1 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 10 10 2 2 1 (Route.bc (Route.ab part545)) (Route.bc (Route.ab part545))))
private theorem part722 : Route 3 4 11 1 19 1 5 :=
  (Route.split 3 4 5 6 0 1 10 9 0 1 5 part297 part318)
private theorem part723 : Route 4 5 11 1 2 19 9 :=
  (Route.bc (Route.split 4 11 2 3 0 1 1 1 4 5 19 (Route.bc (Route.ab part721)) (Route.bc (Route.ab part722))))
private theorem part724 : Route 4 7 11 1 3 19 13 :=
  (Route.bc (Route.split 4 11 2 5 0 1 1 2 4 9 19 (Route.bc (Route.ab part721)) (Route.bc part723)))
private theorem part725 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part329)) (Route.bc part57)))
private theorem part726 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part725))))
private theorem part727 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 0 1 0 1 4 4 2 (Route.bc (Route.ab part403)) (Route.bc part726))
private theorem part728 : Route 3 3 6 0 0 12 3 :=
  (Route.split 3 3 3 3 0 0 0 0 6 6 3 (Route.bc part124) (Route.bc part124))
private theorem part729 : Route 3 3 11 1 1 20 2 :=
  (Route.split 3 3 5 6 1 0 1 0 8 12 2 part727 part728)
private theorem part730 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part55) part102)
private theorem part731 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part730)) (Route.bc (Route.ab part730)))))
private theorem part732 : Route 3 4 5 0 0 10 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 2 2 10 (Route.bc (Route.ab part731)) (Route.bc (Route.ab part731))))
private theorem part733 : Route 3 4 11 1 1 20 3 :=
  (Route.split 3 4 5 6 0 1 0 1 10 10 3 part732 part326)
private theorem part734 : Route 3 7 11 2 2 19 5 :=
  (Route.bc (Route.split 3 11 3 4 1 1 1 1 2 3 19 (Route.bc part729) (Route.bc part733)))
private theorem part735 : Route 7 7 11 3 1 38 18 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 2 1 19 19 5 13 1 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part724)))))
private theorem part736 : Route 7 11 11 4 57 0 31 :=
  (Route.bc (Route.split 7 11 4 7 1 3 19 38 13 18 0 (Route.bc (Route.ab part724)) (Route.bc (Route.ab part735))))
private theorem part737 : Route 7 11 23 8 120 0 27 :=
  (Route.split 7 11 11 12 4 4 57 63 0 0 27 part736 part337)
private theorem part738 : Route 7 11 27 9 142 0 26 :=
  (Route.split 7 11 13 14 5 4 67 75 0 0 26 part712 part587)
private theorem part739 : Route 7 11 50 17 262 0 18 :=
  (Route.split 7 11 23 27 8 9 120 142 0 0 18 part737 part738)
private theorem part740 : Route 11 14 50 34 0 245 36 :=
  (Route.bc (Route.split 11 50 7 7 17 17 0 0 18 18 245 (Route.bc (Route.ab part739)) (Route.bc (Route.ab part739))))
private theorem part741 : Route 11 28 50 68 0 211 72 :=
  (Route.bc (Route.split 11 50 14 14 34 34 0 0 36 36 211 (Route.bc part740) (Route.bc part740)))
private theorem part742 : Route 11 50 56 139 0 140 140 :=
  (Route.split 11 50 28 28 68 71 0 0 72 68 140 (Route.bc part741) (Route.bc part719))
private theorem part743 : Route 11 50 112 279 0 279 0 :=
  (Route.split 11 50 56 56 140 139 0 0 139 140 0 part720 part742)
private theorem part744 : Route 11 100 112 558 0 0 0 :=
  (Route.bc (Route.split 11 112 50 50 279 279 0 0 0 0 0 (Route.bc part743) (Route.bc part743)))
theorem route_11_100_112 : Route 11 100 112 558 0 0 0 := part744
private theorem part745 : Route 11 12 27 15 0 120 52 :=
  (Route.bc (Route.split 11 27 5 7 6 9 0 0 22 30 120 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part543))))
private theorem part746 : Route 11 24 27 30 0 105 104 :=
  (Route.bc (Route.split 11 27 12 12 15 15 0 0 52 52 105 (Route.bc part745) (Route.bc part745)))
private theorem part747 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part21)) (Route.bc part96)))
private theorem part748 : Route 2 2 6 0 4 8 0 :=
  (Route.split 2 2 3 3 0 0 2 2 4 4 0 part56 part56)
private theorem part749 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part39) part108)
private theorem part750 : Route 2 5 6 0 17 4 1 :=
  (Route.bc (Route.split 2 6 2 3 0 0 8 9 0 1 4 (Route.bc (Route.ab part748)) (Route.bc part749)))
private theorem part751 : Route 2 5 11 1 27 8 0 :=
  (Route.split 2 5 5 6 1 0 10 17 4 4 0 (Route.bc part747) part750)
private theorem part752 : Route 5 11 11 3 51 0 25 :=
  (Route.split 5 11 2 9 1 2 8 43 0 0 25 (Route.bc (Route.ab part751)) (Route.bc part166))
private theorem part753 : Route 5 11 29 7 137 0 21 :=
  (Route.split 5 11 11 18 3 4 51 86 0 0 21 part752 part508)
private theorem part754 : Route 10 11 29 14 130 0 42 :=
  (Route.ab (Route.bc (Route.split 11 29 5 5 7 7 0 0 21 21 130 (Route.bc (Route.ab part753)) (Route.bc (Route.ab part753)))))
private theorem part755 : Route 11 24 29 35 0 109 99 :=
  (Route.bc (Route.split 11 29 10 14 14 21 0 0 42 57 109 (Route.bc (Route.ab part754)) (Route.bc part650)))
private theorem part756 : Route 11 24 56 65 0 214 69 :=
  (Route.split 11 24 27 29 30 35 0 0 105 109 69 part746 part755)
private theorem part757 : Route 11 48 56 130 0 149 138 :=
  (Route.bc (Route.split 11 56 24 24 65 65 0 0 69 69 149 (Route.bc part756) (Route.bc part756)))
private theorem part758 : Route 11 27 53 69 0 226 66 :=
  (Route.split 11 27 24 29 30 39 0 0 104 122 66 (Route.bc part746) part565)
private theorem part759 : Route 11 25 29 35 0 109 105 :=
  (Route.bc (Route.split 11 29 10 15 14 21 0 0 42 63 109 (Route.bc (Route.ab part754)) (Route.bc part641)))
private theorem part760 : Route 4 5 11 2 26 16 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 8 8 0 0 26 (Route.bc (Route.ab part751)) (Route.bc (Route.ab part751)))))
private theorem part761 : Route 5 11 13 4 59 0 24 :=
  (Route.split 5 11 4 9 2 2 16 43 0 0 24 (Route.bc (Route.ab part760)) (Route.bc part166))
private theorem part762 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part6 part6)
private theorem part763 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 2 5 2 1 1 (Route.bc part762) (Route.bc part58))
private theorem part764 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part763) (Route.bc part580))
private theorem part765 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part212) (Route.bc part212)))
private theorem part766 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part765)) (Route.bc (Route.ab part339)))
private theorem part767 : Route 4 5 8 2 18 2 6 :=
  (Route.split 4 5 4 4 1 1 9 9 1 1 6 (Route.bc (Route.ab part766)) (Route.bc (Route.ab part766)))
private theorem part768 : Route 5 6 8 3 3 17 9 :=
  (Route.bc (Route.split 5 8 2 4 1 2 1 2 3 6 17 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part767))))
private theorem part769 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129))))
private theorem part770 : Route 2 6 6 0 15 1 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 10 2 4 1 (Route.bc (Route.ab part129)) (Route.bc part769)))
private theorem part771 : Route 2 3 6 0 6 0 4 :=
  (Route.split 2 3 3 3 0 0 3 3 0 0 4 part403 part403)
private theorem part772 : Route 2 6 6 0 15 0 7 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 6 3 4 0 (Route.bc part342) (Route.bc part771)))
private theorem part773 : Route 4 6 6 0 15 1 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 1 0 6 7 15 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part772)))))
private theorem part774 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab (Route.bc part38))))))
private theorem part775 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part37)) (Route.bc part57))
private theorem part776 : Route 2 3 6 1 6 3 1 :=
  (Route.split 2 3 3 3 0 1 3 3 2 1 1 part774 part775)
private theorem part777 : Route 3 4 6 2 8 5 1 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 3 0 1 5 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part776))))
private theorem part778 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39)))
private theorem part779 : Route 3 4 6 1 9 7 1 :=
  (Route.split 3 4 3 3 0 1 6 3 3 4 1 (Route.bc (Route.ab part778)) (Route.bc (Route.ab part88)))
private theorem part780 : Route 4 6 6 3 12 2 7 :=
  (Route.split 4 6 3 3 2 1 5 7 1 1 7 (Route.bc (Route.ab part777)) (Route.bc (Route.ab part779)))
private theorem part781 : Route 6 6 8 3 3 20 12 :=
  (Route.split 6 6 4 4 0 3 1 2 13 7 12 (Route.bc (Route.ab part773)) (Route.bc (Route.ab part780)))
private theorem part782 : Route 6 8 11 6 37 21 0 :=
  (Route.split 6 8 5 6 3 3 17 20 9 12 0 (Route.bc (Route.ab part768)) (Route.bc (Route.ab part781)))
private theorem part783 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part53 part189)
private theorem part784 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 6 6 1 2 0 (Route.bc (Route.ab part783)) (Route.bc (Route.ab part304))))
private theorem part785 : Route 4 4 7 2 0 11 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 0 0 3 3 11 (Route.bc (Route.ab part784)) (Route.bc (Route.ab part784))))
private theorem part786 : Route 4 7 8 2 1 14 11 :=
  (Route.split 4 7 4 4 0 2 1 0 8 6 11 (Route.bc part365) (Route.bc part785))
private theorem part787 : Route 3 3 8 0 1 15 3 :=
  (Route.split 3 3 4 4 0 0 1 0 7 8 3 part571 part453)
private theorem part788 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part84) (Route.bc part572))
private theorem part789 : Route 3 7 8 1 2 14 6 :=
  (Route.bc (Route.split 3 8 3 4 0 1 1 1 3 3 14 (Route.bc part787) (Route.bc part788)))
private theorem part790 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part671 part217)
private theorem part791 : Route 3 4 8 0 12 3 6 :=
  (Route.bc (Route.split 3 8 2 2 0 0 6 6 3 3 3 (Route.bc (Route.ab part790)) (Route.bc (Route.ab part790))))
private theorem part792 : Route 4 4 8 0 0 12 10 :=
  (Route.split 4 4 4 4 0 0 0 0 6 6 10 part51 part51)
private theorem part793 : Route 4 7 8 0 3 12 16 :=
  (Route.bc (Route.split 4 8 3 4 0 0 3 0 6 10 12 (Route.bc (Route.ab part791)) (Route.bc part792)))
private theorem part794 : Route 7 7 8 1 2 26 22 :=
  (Route.ab (Route.bc (Route.split 7 8 3 4 1 0 14 12 6 16 2 (Route.bc (Route.ab part789)) (Route.bc (Route.ab part793)))))
private theorem part795 : Route 7 8 11 3 40 33 0 :=
  (Route.split 7 8 4 7 2 1 14 26 11 22 0 (Route.bc (Route.ab part786)) (Route.bc (Route.ab part794)))
private theorem part796 : Route 8 11 13 9 54 0 34 :=
  (Route.split 8 11 6 7 6 3 21 33 0 0 34 (Route.bc (Route.ab part782)) (Route.bc (Route.ab part795)))
private theorem part797 : Route 11 13 13 13 0 50 58 :=
  (Route.bc (Route.split 11 13 5 8 4 9 0 0 24 34 50 (Route.bc (Route.ab part761)) (Route.bc (Route.ab part796))))
private theorem part798 : Route 2 3 11 1 14 8 0 :=
  (Route.split 2 3 5 6 0 1 8 6 3 5 0 part242 part107)
private theorem part799 : Route 2 6 11 2 28 7 0 :=
  (Route.bc (Route.split 2 11 3 3 1 1 14 14 0 0 7 (Route.bc part798) (Route.bc part798)))
private theorem part800 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab part304)) (Route.bc part519)))
private theorem part801 : Route 2 3 6 0 12 4 0 :=
  (Route.split 2 3 3 3 0 0 6 6 2 2 0 (Route.bc part123) (Route.bc part123))
private theorem part802 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part6) part7)
private theorem part803 : Route 2 4 6 0 13 4 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 8 5 0 1 4 (Route.bc (Route.ab part748)) (Route.bc (Route.ab part802))))
private theorem part804 : Route 2 6 7 0 25 1 4 :=
  (Route.split 2 6 3 4 0 0 12 13 0 1 4 (Route.bc part801) (Route.bc part803))
private theorem part805 : Route 2 7 11 1 40 8 0 :=
  (Route.split 2 7 5 6 1 0 15 25 4 4 0 (Route.bc part800) (Route.bc part804))
private theorem part806 : Route 2 11 13 3 68 0 6 :=
  (Route.split 2 11 6 7 2 1 28 40 0 0 6 (Route.bc part799) (Route.bc part805))
private theorem part807 : Route 4 11 13 6 65 0 12 :=
  (Route.ab (Route.bc (Route.split 11 13 2 2 3 3 0 0 6 6 65 (Route.bc (Route.ab part806)) (Route.bc (Route.ab part806)))))
private theorem part808 : Route 4 6 11 0 33 22 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 0 0 11 11 0 0 33 (Route.bc (Route.ab part350)) (Route.bc (Route.ab part350)))))
private theorem part809 : Route 6 7 11 1 36 32 0 :=
  (Route.bc (Route.split 6 11 3 4 1 0 14 22 0 0 32 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part808))))
private theorem part810 : Route 6 11 12 2 61 0 31 :=
  (Route.split 6 11 5 7 1 1 25 36 0 0 31 (Route.bc (Route.ab part351)) (Route.bc part809))
private theorem part811 : Route 7 8 11 2 40 36 0 :=
  (Route.bc (Route.split 7 11 4 4 1 1 20 20 0 0 36 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part262))))
private theorem part812 : Route 7 11 12 3 60 0 35 :=
  (Route.split 7 11 4 8 1 2 20 40 0 0 35 (Route.bc (Route.ab part262)) (Route.bc part811))
private theorem part813 : Route 11 12 13 5 0 66 58 :=
  (Route.split 11 12 6 7 2 3 0 0 31 35 58 (Route.bc (Route.ab part810)) (Route.bc (Route.ab part812)))
private theorem part814 : Route 11 13 16 11 0 70 60 :=
  (Route.split 11 13 4 12 6 5 0 0 12 58 60 (Route.bc (Route.ab part807)) (Route.bc part813))
private theorem part815 : Route 11 13 29 24 0 120 47 :=
  (Route.split 11 13 13 16 13 11 0 0 50 70 47 part797 part814)
private theorem part816 : Route 11 28 29 45 0 99 110 :=
  (Route.bc (Route.split 11 29 13 15 24 21 0 0 47 63 99 (Route.bc part815) (Route.bc part641)))
private theorem part817 : Route 11 29 53 80 0 215 64 :=
  (Route.split 11 29 25 28 35 45 0 0 105 110 64 (Route.bc part759) (Route.bc part816))
private theorem part818 : Route 11 53 56 149 0 130 146 :=
  (Route.split 11 53 27 29 69 80 0 0 66 64 146 (Route.bc part758) (Route.bc part817))
private theorem part819 : Route 11 56 101 279 0 284 0 :=
  (Route.split 11 56 48 53 130 149 0 0 138 146 0 (Route.bc part757) (Route.bc part818))
private theorem part820 : Route 11 14 23 16 0 112 54 :=
  (Route.bc (Route.split 11 23 7 7 8 8 0 0 27 27 112 (Route.bc (Route.ab part737)) (Route.bc (Route.ab part737))))
private theorem part821 : Route 11 23 27 33 0 101 95 :=
  (Route.split 11 23 13 14 17 16 0 0 47 54 95 (Route.bc part505) (Route.bc part820))
private theorem part822 : Route 11 27 50 69 0 210 65 :=
  (Route.split 11 27 23 27 33 36 0 0 95 115 65 (Route.bc part821) (Route.bc part171))
private theorem part823 : Route 4 5 5 0 15 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 4 4 15 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part375)))))
private theorem part824 : Route 5 5 7 0 0 14 15 :=
  (Route.split 5 5 3 4 0 0 0 0 6 8 15 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part823)))
private theorem part825 : Route 5 6 7 0 21 0 15 :=
  (Route.split 5 6 3 4 0 0 9 12 0 0 15 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part106)))
private theorem part826 : Route 5 7 11 0 35 30 0 :=
  (Route.split 5 7 5 6 0 0 14 21 15 15 0 (Route.bc (Route.ab part824)) (Route.bc part825))
private theorem part827 : Route 7 11 11 0 66 0 35 :=
  (Route.split 7 11 5 6 0 0 30 36 0 0 35 (Route.bc (Route.ab part826)) (Route.bc (Route.ab part568)))
private theorem part828 : Route 3 4 5 0 10 5 2 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 1 1 5 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part575))))
private theorem part829 : Route 4 5 7 1 12 3 9 :=
  (Route.split 4 5 3 4 0 1 5 7 2 1 9 (Route.bc (Route.ab part828)) (Route.bc part766))
private theorem part830 : Route 5 7 8 3 4 18 10 :=
  (Route.split 5 7 4 4 1 2 3 1 9 9 10 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part574)))
private theorem part831 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part141) (Route.bc part141)))
private theorem part832 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part831)) (Route.bc (Route.ab part256))))
private theorem part833 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part55) (Route.bc part86))
private theorem part834 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part833)) (Route.bc (Route.ab part833)))))
private theorem part835 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part832)) (Route.bc (Route.ab part834)))
private theorem part836 : Route 3 4 7 2 3 11 1 :=
  (Route.split 3 4 3 4 0 2 1 2 6 5 1 (Route.bc part139) (Route.bc part835))
private theorem part837 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 1 2 3 2 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part774)))
private theorem part838 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part837) (Route.bc part339))
private theorem part839 : Route 4 6 7 3 19 2 5 :=
  (Route.bc (Route.split 4 7 3 3 2 1 11 8 1 4 2 (Route.bc (Route.ab part836)) (Route.bc (Route.ab part838))))
private theorem part840 : Route 6 7 8 4 3 14 18 :=
  (Route.split 6 7 4 4 1 3 1 2 9 5 18 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part839)))
private theorem part841 : Route 7 8 11 7 32 28 0 :=
  (Route.split 7 8 5 6 3 4 18 14 10 18 0 (Route.bc (Route.ab part830)) (Route.bc (Route.ab part840)))
private theorem part842 : Route 7 11 14 7 68 0 28 :=
  (Route.split 7 11 6 8 0 7 36 32 0 0 28 (Route.bc (Route.ab part568)) (Route.bc part841))
private theorem part843 : Route 7 11 25 7 134 0 28 :=
  (Route.split 7 11 11 14 0 7 66 68 0 0 28 part827 part842)
private theorem part844 : Route 1 5 6 0 18 0 2 :=
  (Route.split 1 5 3 3 0 0 9 9 0 0 2 (Route.bc part174) (Route.bc part174))
private theorem part845 : Route 1 5 11 0 33 0 2 :=
  (Route.split 1 5 5 6 0 0 15 18 0 0 2 part374 part844)
private theorem part846 : Route 2 5 11 0 33 0 4 :=
  (Route.ab (Route.bc (Route.split 5 11 1 1 0 0 0 0 2 2 33 (Route.bc (Route.ab part845)) (Route.bc (Route.ab part845)))))
private theorem part847 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 1 0 0 1 6 6 1 part783 part304)
private theorem part848 : Route 2 3 6 0 12 0 2 :=
  (Route.split 2 3 3 3 0 0 6 6 0 0 2 part123 part123)
private theorem part849 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part83 part343)
private theorem part850 : Route 2 3 14 0 25 2 2 :=
  (Route.split 2 3 6 8 0 0 12 13 0 2 2 part848 part849)
private theorem part851 : Route 2 5 14 1 37 1 3 :=
  (Route.bc (Route.split 2 14 2 3 1 0 12 25 1 2 1 (Route.bc (Route.ab part847)) (Route.bc part850)))
private theorem part852 : Route 2 5 25 1 70 1 3 :=
  (Route.split 2 5 11 14 0 1 33 37 0 1 3 part846 part851)
private theorem part853 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 1 0 6 7 2 part304 part465)
private theorem part854 : Route 2 4 14 0 26 1 4 :=
  (Route.bc (Route.split 2 14 2 2 0 0 13 13 2 2 1 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part853))))
private theorem part855 : Route 2 6 14 0 39 1 6 :=
  (Route.bc (Route.split 2 14 2 4 0 0 13 26 2 4 1 (Route.bc (Route.ab part853)) (Route.bc part854)))
private theorem part856 : Route 2 6 25 1 69 1 5 :=
  (Route.split 2 6 11 14 1 0 30 39 0 1 5 part549 part855)
private theorem part857 : Route 2 11 25 2 139 0 8 :=
  (Route.bc (Route.split 2 25 5 6 1 1 70 69 3 5 0 (Route.bc part852) (Route.bc part856)))
private theorem part858 : Route 4 11 25 4 137 0 16 :=
  (Route.ab (Route.bc (Route.split 11 25 2 2 2 2 0 0 8 8 137 (Route.bc (Route.ab part857)) (Route.bc (Route.ab part857)))))
private theorem part859 : Route 8 11 25 8 133 0 32 :=
  (Route.ab (Route.bc (Route.split 11 25 4 4 4 4 0 0 16 16 133 (Route.bc (Route.ab part858)) (Route.bc (Route.ab part858)))))
private theorem part860 : Route 11 15 25 15 0 126 60 :=
  (Route.bc (Route.split 11 25 7 8 7 8 0 0 28 32 126 (Route.bc (Route.ab part843)) (Route.bc (Route.ab part859))))
private theorem part861 : Route 6 11 15 5 70 0 28 :=
  (Route.split 6 11 6 9 2 3 28 42 0 0 28 (Route.bc part360) (Route.bc part352))
private theorem part862 : Route 11 12 15 10 0 65 56 :=
  (Route.bc (Route.split 11 15 6 6 5 5 0 0 28 28 65 (Route.bc (Route.ab part861)) (Route.bc (Route.ab part861))))
private theorem part863 : Route 11 15 25 20 0 118 55 :=
  (Route.split 11 15 12 13 10 10 0 0 56 62 55 (Route.bc part862) (Route.bc part490))
private theorem part864 : Route 11 15 50 35 0 244 40 :=
  (Route.split 11 15 25 25 15 20 0 0 126 118 40 part860 part863)
private theorem part865 : Route 11 30 50 70 0 209 80 :=
  (Route.bc (Route.split 11 50 15 15 35 35 0 0 40 40 209 (Route.bc part864) (Route.bc part864)))
private theorem part866 : Route 11 50 57 139 0 145 140 :=
  (Route.split 11 50 27 30 69 70 0 0 65 80 140 (Route.bc part822) (Route.bc part865))
private theorem part867 : Route 11 12 18 10 0 80 57 :=
  (Route.split 11 12 9 9 5 5 0 0 40 40 57 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part354)))
private theorem part868 : Route 11 12 30 18 0 131 49 :=
  (Route.split 11 12 12 18 8 10 0 0 51 80 49 part316 part867)
private theorem part869 : Route 11 12 57 33 0 251 34 :=
  (Route.split 11 12 27 30 15 18 0 0 120 131 34 part745 part868)
private theorem part870 : Route 11 24 57 66 0 218 68 :=
  (Route.bc (Route.split 11 57 12 12 33 33 0 0 34 34 218 (Route.bc part869) (Route.bc part869)))
private theorem part871 : Route 11 12 15 11 0 72 48 :=
  (Route.split 11 12 6 9 6 5 0 0 26 46 48 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part155)))
private theorem part872 : Route 11 15 18 14 0 76 69 :=
  (Route.split 11 15 9 9 7 7 0 0 38 38 69 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part668)))
private theorem part873 : Route 11 15 30 25 0 124 58 :=
  (Route.split 11 15 12 18 11 14 0 0 48 76 58 (Route.bc part871) part872)
private theorem part874 : Route 11 15 57 46 0 238 37 :=
  (Route.split 11 15 27 30 21 25 0 0 114 124 37 part564 part873)
private theorem part875 : Route 11 27 57 79 0 205 71 :=
  (Route.bc (Route.split 11 57 12 15 33 46 0 0 34 37 205 (Route.bc part869) (Route.bc part874)))
private theorem part876 : Route 11 51 57 145 0 139 139 :=
  (Route.bc (Route.split 11 57 24 27 66 79 0 0 68 71 139 (Route.bc part870) (Route.bc part875)))
private theorem part877 : Route 11 57 101 284 0 279 0 :=
  (Route.split 11 57 50 51 139 145 0 0 140 139 0 (Route.bc part866) (Route.bc part876))
private theorem part878 : Route 11 101 113 563 0 0 0 :=
  (Route.split 11 101 56 57 279 284 0 0 0 0 0 (Route.bc part819) (Route.bc part877))
theorem route_11_101_113 : Route 11 101 113 563 0 0 0 := part878
private theorem part879 : Route 3 11 14 2 76 0 13 :=
  (Route.split 3 11 7 7 1 1 38 38 0 0 13 (Route.bc part438) (Route.bc part438))
private theorem part880 : Route 4 5 11 1 27 19 0 :=
  (Route.bc (Route.split 4 11 1 4 0 1 6 21 0 0 19 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part192))))
private theorem part881 : Route 2 8 11 1 43 9 0 :=
  (Route.bc (Route.split 2 11 1 7 0 1 6 37 0 0 9 (Route.bc (Route.ab part159)) (Route.bc part709)))
private theorem part882 : Route 2 9 11 1 49 9 0 :=
  (Route.bc (Route.split 2 11 1 8 0 1 6 43 0 0 9 (Route.bc (Route.ab part159)) (Route.bc part881)))
private theorem part883 : Route 4 9 11 2 48 18 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 1 1 9 9 0 0 48 (Route.bc (Route.ab part882)) (Route.bc (Route.ab part882)))))
private theorem part884 : Route 4 11 14 3 75 0 17 :=
  (Route.split 4 11 5 9 1 2 27 48 0 0 17 (Route.bc part880) (Route.bc part883))
private theorem part885 : Route 7 11 14 5 73 0 30 :=
  (Route.ab (Route.bc (Route.split 11 14 3 4 2 3 0 0 13 17 73 (Route.bc (Route.ab part879)) (Route.bc (Route.ab part884)))))
private theorem part886 : Route 7 11 26 9 136 0 26 :=
  (Route.split 7 11 12 14 4 5 63 73 0 0 26 part337 part885)
private theorem part887 : Route 11 14 26 18 0 127 52 :=
  (Route.bc (Route.split 11 26 7 7 9 9 0 0 26 26 127 (Route.bc (Route.ab part886)) (Route.bc (Route.ab part886))))
private theorem part888 : Route 11 14 51 35 0 250 35 :=
  (Route.split 11 14 25 26 17 18 0 0 123 127 35 part716 part887)
private theorem part889 : Route 11 28 51 70 0 215 70 :=
  (Route.bc (Route.split 11 51 14 14 35 35 0 0 35 35 215 (Route.bc part888) (Route.bc part888)))
private theorem part890 : Route 5 8 11 2 38 26 0 :=
  (Route.bc (Route.split 5 11 4 4 1 1 19 19 0 0 26 (Route.bc (Route.ab part880)) (Route.bc (Route.ab part880))))
private theorem part891 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part21) (Route.bc part21)))
private theorem part892 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part32) (Route.bc part405))
private theorem part893 : Route 1 3 5 0 6 0 2 :=
  (Route.split 1 3 2 3 0 0 2 4 0 0 2 (Route.bc part37) part892)
private theorem part894 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part404) (Route.bc part405))
private theorem part895 : Route 3 3 5 1 1 5 4 :=
  (Route.split 3 3 1 4 0 1 0 1 2 3 4 (Route.bc (Route.ab part894)) part88)
private theorem part896 : Route 3 4 5 1 1 5 6 :=
  (Route.bc (Route.split 3 5 1 3 0 1 0 1 2 4 5 (Route.bc (Route.ab part893)) (Route.bc part895)))
private theorem part897 : Route 4 5 5 1 9 1 10 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 5 4 6 1 (Route.bc (Route.ab part891)) (Route.bc (Route.ab part896))))
private theorem part898 : Route 5 5 5 1 1 9 13 :=
  (Route.bc (Route.split 5 5 1 4 0 1 0 1 3 10 9 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part897))))
private theorem part899 : Route 5 5 6 1 1 16 9 :=
  (Route.split 5 5 1 5 0 1 0 1 3 13 9 (Route.bc (Route.ab part67)) (Route.bc part898))
private theorem part900 : Route 5 5 7 1 1 19 9 :=
  (Route.split 5 5 1 6 0 1 0 1 3 16 9 (Route.bc (Route.ab part67)) part899)
private theorem part901 : Route 5 7 11 2 37 23 0 :=
  (Route.split 5 7 5 6 1 1 19 18 9 14 0 (Route.bc (Route.ab part900)) (Route.bc part664))
private theorem part902 : Route 7 8 11 3 37 36 0 :=
  (Route.bc (Route.split 7 11 3 5 1 2 14 23 0 0 36 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part901))))
private theorem part903 : Route 8 11 12 5 62 0 35 :=
  (Route.split 8 11 5 7 2 3 26 36 0 0 35 (Route.bc (Route.ab part890)) (Route.bc (Route.ab part902)))
private theorem part904 : Route 11 12 15 9 0 66 58 :=
  (Route.split 11 12 7 8 4 5 0 0 31 35 58 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part903)))
private theorem part905 : Route 2 3 11 0 17 11 0 :=
  (Route.split 2 3 5 6 0 0 8 9 5 6 0 part426 part149)
private theorem part906 : Route 3 8 11 1 39 16 0 :=
  (Route.bc (Route.split 3 11 2 6 0 1 11 28 0 0 16 (Route.bc (Route.ab part905)) (Route.bc part133)))
private theorem part907 : Route 8 8 11 3 37 42 0 :=
  (Route.ab (Route.bc (Route.split 8 11 3 5 1 2 16 26 0 0 37 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part890)))))
private theorem part908 : Route 8 11 13 5 68 0 35 :=
  (Route.split 8 11 5 8 2 3 26 42 0 0 35 (Route.bc (Route.ab part890)) (Route.bc (Route.ab part907)))
private theorem part909 : Route 11 13 15 10 0 65 63 :=
  (Route.split 11 13 7 8 5 5 0 0 30 35 63 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part908)))
private theorem part910 : Route 11 15 25 19 0 121 56 :=
  (Route.split 11 15 12 13 9 10 0 0 58 63 56 (Route.bc part904) (Route.bc part909))
private theorem part911 : Route 2 5 15 1 40 1 3 :=
  (Route.split 2 5 1 14 0 1 3 37 0 1 3 (Route.bc (Route.ab part65)) part851)
private theorem part912 : Route 2 5 16 1 43 1 3 :=
  (Route.split 2 5 1 15 0 1 3 40 0 1 3 (Route.bc (Route.ab part65)) part911)
private theorem part913 : Route 2 5 18 1 49 1 3 :=
  (Route.split 2 5 2 16 0 1 6 43 0 1 3 (Route.bc (Route.ab part179)) part912)
private theorem part914 : Route 2 5 19 1 52 1 3 :=
  (Route.split 2 5 1 18 0 1 3 49 0 1 3 (Route.bc (Route.ab part65)) part913)
private theorem part915 : Route 2 5 21 1 58 1 3 :=
  (Route.split 2 5 2 19 0 1 6 52 0 1 3 (Route.bc (Route.ab part179)) part914)
private theorem part916 : Route 2 6 17 1 45 1 5 :=
  (Route.split 2 6 1 16 0 1 3 42 0 1 5 (Route.bc (Route.ab part101)) part559)
private theorem part917 : Route 2 6 19 1 51 1 5 :=
  (Route.split 2 6 2 17 0 1 6 45 0 1 5 (Route.bc part699) part916)
private theorem part918 : Route 2 6 20 1 54 1 5 :=
  (Route.split 2 6 1 19 0 1 3 51 0 1 5 (Route.bc (Route.ab part101)) part917)
private theorem part919 : Route 2 6 21 1 57 1 5 :=
  (Route.split 2 6 1 20 0 1 3 54 0 1 5 (Route.bc (Route.ab part101)) part918)
private theorem part920 : Route 2 11 21 2 115 0 8 :=
  (Route.bc (Route.split 2 21 5 6 1 1 58 57 3 5 0 (Route.bc part915) (Route.bc part919)))
private theorem part921 : Route 4 11 21 4 113 0 16 :=
  (Route.ab (Route.bc (Route.split 11 21 2 2 2 2 0 0 8 8 113 (Route.bc (Route.ab part920)) (Route.bc (Route.ab part920)))))
private theorem part922 : Route 4 11 26 5 140 0 15 :=
  (Route.split 4 11 5 21 1 4 27 113 0 0 15 (Route.bc part880) part921)
private theorem part923 : Route 8 11 26 10 135 0 30 :=
  (Route.ab (Route.bc (Route.split 11 26 4 4 5 5 0 0 15 15 135 (Route.bc (Route.ab part922)) (Route.bc (Route.ab part922)))))
private theorem part924 : Route 11 15 26 19 0 126 56 :=
  (Route.bc (Route.split 11 26 7 8 9 10 0 0 26 30 126 (Route.bc (Route.ab part886)) (Route.bc (Route.ab part923))))
private theorem part925 : Route 11 15 51 38 0 247 37 :=
  (Route.split 11 15 25 26 19 19 0 0 121 126 37 part910 part924)
private theorem part926 : Route 11 29 51 73 0 212 72 :=
  (Route.bc (Route.split 11 51 14 15 35 38 0 0 35 37 212 (Route.bc part888) (Route.bc part925)))
private theorem part927 : Route 11 51 57 143 0 142 142 :=
  (Route.split 11 51 28 29 70 73 0 0 70 72 142 (Route.bc part889) (Route.bc part926))
private theorem part928 : Route 11 14 24 16 0 118 54 :=
  (Route.split 11 14 12 12 8 8 0 0 59 59 54 (Route.bc part413) (Route.bc part413))
private theorem part929 : Route 11 14 27 19 0 131 51 :=
  (Route.split 11 14 12 15 8 11 0 0 59 72 51 (Route.bc part413) part669)
private theorem part930 : Route 11 14 51 35 0 249 35 :=
  (Route.split 11 14 24 27 16 19 0 0 118 131 35 part928 part929)
private theorem part931 : Route 11 28 51 70 0 214 70 :=
  (Route.bc (Route.split 11 51 14 14 35 35 0 0 35 35 214 (Route.bc part930) (Route.bc part930)))
private theorem part932 : Route 7 11 24 8 126 0 27 :=
  (Route.split 7 11 12 12 4 4 63 63 0 0 27 part337 part337)
private theorem part933 : Route 8 11 21 8 109 0 32 :=
  (Route.ab (Route.bc (Route.split 11 21 4 4 4 4 0 0 16 16 109 (Route.bc (Route.ab part921)) (Route.bc (Route.ab part921)))))
private theorem part934 : Route 8 11 24 9 125 0 31 :=
  (Route.split 8 11 3 21 1 8 16 109 0 0 31 (Route.bc (Route.ab part906)) part933)
private theorem part935 : Route 11 15 24 17 0 117 58 :=
  (Route.bc (Route.split 11 24 7 8 8 9 0 0 27 31 117 (Route.bc (Route.ab part932)) (Route.bc (Route.ab part934))))
private theorem part936 : Route 11 15 27 20 0 130 55 :=
  (Route.split 11 15 13 14 10 10 0 0 62 68 55 (Route.bc part490) (Route.bc part649))
private theorem part937 : Route 11 15 51 37 0 247 38 :=
  (Route.split 11 15 24 27 17 20 0 0 117 130 38 part935 part936)
private theorem part938 : Route 11 29 51 72 0 212 73 :=
  (Route.bc (Route.split 11 51 14 15 35 37 0 0 35 38 212 (Route.bc part930) (Route.bc part937)))
private theorem part939 : Route 11 51 57 142 0 143 142 :=
  (Route.split 11 51 28 29 70 72 0 0 70 73 142 (Route.bc part931) (Route.bc part938))
private theorem part940 : Route 11 57 102 285 0 284 0 :=
  (Route.split 11 57 51 51 143 142 0 0 142 142 0 (Route.bc part927) (Route.bc part939))
private theorem part941 : Route 11 15 57 40 0 244 44 :=
  (Route.split 11 15 28 29 19 21 0 0 121 123 44 part687 part641)
private theorem part942 : Route 11 27 57 73 0 211 78 :=
  (Route.bc (Route.split 11 57 12 15 33 40 0 0 34 44 211 (Route.bc part869) (Route.bc part941)))
private theorem part943 : Route 11 51 57 139 0 145 146 :=
  (Route.bc (Route.split 11 57 24 27 66 73 0 0 68 78 145 (Route.bc part870) (Route.bc part942)))
private theorem part944 : Route 11 57 102 284 0 285 0 :=
  (Route.split 11 57 51 51 139 145 0 0 146 139 0 (Route.bc part943) (Route.bc part876))
private theorem part945 : Route 11 102 114 569 0 0 0 :=
  (Route.split 11 102 57 57 285 284 0 0 0 0 0 (Route.bc part940) (Route.bc part944))
theorem route_11_102_114 : Route 11 102 114 569 0 0 0 := part945
private theorem part946 : Route 3 5 11 1 26 14 0 :=
  (Route.bc (Route.split 3 11 1 4 0 1 6 20 0 0 14 (Route.bc (Route.ab part628)) (Route.bc part146)))
private theorem part947 : Route 3 6 11 0 36 15 0 :=
  (Route.bc (Route.split 3 11 3 3 0 0 18 18 0 0 15 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part203))))
private theorem part948 : Route 3 11 11 1 62 0 14 :=
  (Route.split 3 11 5 6 1 0 26 36 0 0 14 (Route.bc part946) (Route.bc part947))
private theorem part949 : Route 3 11 12 2 64 0 13 :=
  (Route.split 3 11 6 6 1 1 32 32 0 0 13 (Route.bc part206) (Route.bc part206))
private theorem part950 : Route 3 11 23 3 126 0 12 :=
  (Route.split 3 11 11 12 1 2 62 64 0 0 12 part948 part949)
private theorem part951 : Route 3 11 28 4 152 0 11 :=
  (Route.split 3 11 14 14 2 2 76 76 0 0 11 part879 part879)
private theorem part952 : Route 3 11 51 7 278 0 8 :=
  (Route.split 3 11 23 28 3 4 126 152 0 0 8 part950 part951)
private theorem part953 : Route 3 11 26 4 141 0 11 :=
  (Route.split 3 11 13 13 2 2 70 71 0 0 11 part486 part439)
private theorem part954 : Route 3 11 26 4 140 0 11 :=
  (Route.split 3 11 13 13 2 2 70 70 0 0 11 part486 part486)
private theorem part955 : Route 3 11 52 8 281 0 7 :=
  (Route.split 3 11 26 26 4 4 141 140 0 0 7 part953 part954)
private theorem part956 : Route 3 11 103 15 559 0 0 :=
  (Route.split 3 11 51 52 7 8 278 281 0 0 0 part952 part955)
private theorem part957 : Route 11 40 54 102 0 168 121 :=
  (Route.split 11 40 27 27 51 51 0 0 84 84 121 (Route.bc part528) (Route.bc part528))
private theorem part958 : Route 11 40 112 216 0 343 7 :=
  (Route.split 11 40 54 58 102 114 0 0 168 175 7 part957 part537)
private theorem part959 : Route 3 11 11 2 58 0 13 :=
  (Route.split 3 11 5 6 1 1 26 32 0 0 13 (Route.bc part946) (Route.bc part206))
private theorem part960 : Route 3 11 22 3 120 0 12 :=
  (Route.split 3 11 11 11 1 2 62 58 0 0 12 part948 part959)
private theorem part961 : Route 3 11 35 5 190 0 10 :=
  (Route.split 3 11 13 22 2 3 70 120 0 0 10 part486 part960)
private theorem part962 : Route 3 11 63 9 342 0 6 :=
  (Route.split 3 11 28 35 4 5 152 190 0 0 6 part951 part961)
private theorem part963 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part173) (Route.bc part173)))
private theorem part964 : Route 1 5 7 0 21 0 2 :=
  (Route.split 1 5 3 4 0 0 9 12 0 0 2 (Route.bc part174) (Route.bc part963))
private theorem part965 : Route 1 5 8 0 24 0 2 :=
  (Route.split 1 5 4 4 0 0 12 12 0 0 2 (Route.bc part963) (Route.bc part963))
private theorem part966 : Route 1 5 15 0 45 0 2 :=
  (Route.split 1 5 7 8 0 0 21 24 0 0 2 part964 part965)
private theorem part967 : Route 2 5 15 0 45 0 4 :=
  (Route.ab (Route.bc (Route.split 5 15 1 1 0 0 0 0 2 2 45 (Route.bc (Route.ab part966)) (Route.bc (Route.ab part966)))))
private theorem part968 : Route 2 5 31 1 88 1 3 :=
  (Route.split 2 5 15 16 0 1 45 43 0 1 3 part967 part912)
private theorem part969 : Route 2 6 7 0 18 1 6 :=
  (Route.bc (Route.split 2 7 3 3 0 0 9 9 3 3 1 (Route.bc part223) (Route.bc part223)))
private theorem part970 : Route 2 6 8 1 21 0 5 :=
  (Route.split 2 6 4 4 1 0 9 12 0 0 5 (Route.bc part702) (Route.bc part234))
private theorem part971 : Route 2 6 15 1 39 1 5 :=
  (Route.split 2 6 7 8 0 1 18 21 1 0 5 part969 part970)
private theorem part972 : Route 2 3 16 0 24 0 3 :=
  (Route.split 2 3 8 8 0 0 12 12 0 0 3 part553 part553)
private theorem part973 : Route 2 6 16 0 48 0 6 :=
  (Route.bc (Route.split 2 16 3 3 0 0 24 24 3 3 0 (Route.bc part972) (Route.bc part972)))
private theorem part974 : Route 2 6 31 1 87 1 5 :=
  (Route.split 2 6 15 16 1 0 39 48 1 0 5 part971 part973)
private theorem part975 : Route 2 11 31 2 175 0 8 :=
  (Route.bc (Route.split 2 31 5 6 1 1 88 87 3 5 0 (Route.bc part968) (Route.bc part974)))
private theorem part976 : Route 1 3 4 0 8 0 1 :=
  (Route.split 1 3 2 2 0 0 4 4 0 0 1 (Route.bc part55) (Route.bc part55))
private theorem part977 : Route 1 3 7 0 14 0 1 :=
  (Route.split 1 3 3 4 0 0 6 8 0 0 1 part102 part976)
private theorem part978 : Route 2 3 7 0 14 0 2 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 0 0 1 1 14 (Route.bc (Route.ab part977)) (Route.bc (Route.ab part977)))))
private theorem part979 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part56)) part774)
private theorem part980 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part83 part979)
private theorem part981 : Route 2 3 16 0 29 2 2 :=
  (Route.split 2 3 7 9 0 0 14 15 0 2 2 part978 part980)
private theorem part982 : Route 2 6 16 1 50 1 4 :=
  (Route.bc (Route.split 2 16 3 3 1 0 21 29 2 2 1 (Route.bc part556) (Route.bc part981)))
private theorem part983 : Route 2 11 16 2 85 0 8 :=
  (Route.bc (Route.split 2 16 5 6 1 1 35 50 4 4 0 (Route.bc part557) (Route.bc part982)))
private theorem part984 : Route 2 11 32 4 170 0 6 :=
  (Route.split 2 11 16 16 2 2 85 85 0 0 6 part983 part983)
private theorem part985 : Route 2 11 63 6 345 0 4 :=
  (Route.split 2 11 31 32 2 4 175 170 0 0 4 part975 part984)
private theorem part986 : Route 4 11 63 12 339 0 8 :=
  (Route.ab (Route.bc (Route.split 11 63 2 2 6 6 0 0 4 4 339 (Route.bc (Route.ab part985)) (Route.bc (Route.ab part985)))))
private theorem part987 : Route 7 11 63 21 330 0 14 :=
  (Route.ab (Route.bc (Route.split 11 63 3 4 9 12 0 0 6 8 330 (Route.bc (Route.ab part962)) (Route.bc (Route.ab part986)))))
private theorem part988 : Route 11 14 63 42 0 309 28 :=
  (Route.bc (Route.split 11 63 7 7 21 21 0 0 14 14 309 (Route.bc (Route.ab part987)) (Route.bc (Route.ab part987))))
private theorem part989 : Route 11 28 63 84 0 267 56 :=
  (Route.bc (Route.split 11 63 14 14 42 42 0 0 28 28 267 (Route.bc part988) (Route.bc part988)))
private theorem part990 : Route 11 56 63 168 0 183 112 :=
  (Route.bc (Route.split 11 63 28 28 84 84 0 0 56 56 183 (Route.bc part989) (Route.bc part989)))
private theorem part991 : Route 11 14 30 22 0 146 47 :=
  (Route.split 11 14 15 15 11 11 0 0 73 73 47 part635 part635)
private theorem part992 : Route 7 8 11 4 40 30 0 :=
  (Route.bc (Route.split 7 11 4 4 2 2 20 20 0 0 30 (Route.bc (Route.ab part522)) (Route.bc (Route.ab part522))))
private theorem part993 : Route 7 11 18 9 90 0 25 :=
  (Route.split 7 11 8 10 4 5 40 50 0 0 25 (Route.bc part992) (Route.bc part523))
private theorem part994 : Route 3 9 11 2 46 13 0 :=
  (Route.bc (Route.split 3 11 4 5 1 1 20 26 0 0 13 (Route.bc part146) (Route.bc part946)))
private theorem part995 : Route 3 11 18 3 96 0 12 :=
  (Route.split 3 11 9 9 1 2 50 46 0 0 12 (Route.bc part153) (Route.bc part994))
private theorem part996 : Route 2 5 9 1 20 0 4 :=
  (Route.split 2 5 2 7 0 1 5 15 0 0 4 (Route.bc part186) part800)
private theorem part997 : Route 2 5 18 1 40 1 4 :=
  (Route.split 2 5 9 9 1 0 20 20 0 1 4 part996 part156)
private theorem part998 : Route 2 3 18 1 24 1 2 :=
  (Route.split 2 3 9 9 1 0 12 12 0 1 2 part97 part48)
private theorem part999 : Route 1 3 9 0 18 0 1 :=
  (Route.split 1 3 4 5 0 0 8 10 0 0 1 part976 part730)
private theorem part1000 : Route 2 3 9 0 18 0 2 :=
  (Route.ab (Route.bc (Route.split 3 9 1 1 0 0 0 0 1 1 18 (Route.bc (Route.ab part999)) (Route.bc (Route.ab part999)))))
private theorem part1001 : Route 2 3 18 0 33 2 2 :=
  (Route.split 2 3 9 9 0 0 15 18 2 0 2 part980 part1000)
private theorem part1002 : Route 2 6 18 1 57 1 4 :=
  (Route.bc (Route.split 2 18 3 3 1 0 24 33 2 2 1 (Route.bc part998) (Route.bc part1001)))
private theorem part1003 : Route 2 11 18 2 97 0 8 :=
  (Route.bc (Route.split 2 18 5 6 1 1 40 57 4 4 0 (Route.bc part997) (Route.bc part1002)))
private theorem part1004 : Route 4 11 18 4 95 0 16 :=
  (Route.ab (Route.bc (Route.split 11 18 2 2 2 2 0 0 8 8 95 (Route.bc (Route.ab part1003)) (Route.bc (Route.ab part1003)))))
private theorem part1005 : Route 7 11 18 7 92 0 28 :=
  (Route.ab (Route.bc (Route.split 11 18 3 4 3 4 0 0 12 16 92 (Route.bc (Route.ab part995)) (Route.bc (Route.ab part1004)))))
private theorem part1006 : Route 11 14 18 16 0 83 53 :=
  (Route.bc (Route.split 11 18 7 7 9 7 0 0 25 28 83 (Route.bc (Route.ab part993)) (Route.bc (Route.ab part1005))))
private theorem part1007 : Route 11 14 33 27 0 156 42 :=
  (Route.split 11 14 15 18 11 16 0 0 73 83 42 part635 part1006)
private theorem part1008 : Route 11 14 63 49 0 302 20 :=
  (Route.split 11 14 30 33 22 27 0 0 146 156 20 part991 part1007)
private theorem part1009 : Route 11 28 63 91 0 260 48 :=
  (Route.bc (Route.split 11 63 14 14 42 49 0 0 28 20 260 (Route.bc part988) (Route.bc part1008)))
private theorem part1010 : Route 11 56 63 175 0 176 104 :=
  (Route.bc (Route.split 11 63 28 28 91 84 0 0 48 56 176 (Route.bc part1009) (Route.bc part989)))
private theorem part1011 : Route 11 63 112 343 0 216 8 :=
  (Route.split 11 63 56 56 168 175 0 0 112 104 8 (Route.bc part990) (Route.bc part1010))
private theorem part1012 : Route 11 103 112 559 0 0 15 :=
  (Route.bc (Route.split 11 112 40 63 216 343 0 0 7 8 0 (Route.bc part958) (Route.bc part1011)))
private theorem part1013 : Route 11 103 115 574 0 0 0 :=
  (Route.split 11 103 3 112 15 559 0 0 0 0 0 (Route.bc (Route.ab part956)) part1012)
theorem route_11_103_115 : Route 11 103 115 574 0 0 0 := part1013
private theorem part1014 : Route 3 6 8 1 23 2 6 :=
  (Route.split 3 6 3 5 0 1 9 14 1 1 6 (Route.bc (Route.ab part110)) (Route.bc part111))
private theorem part1015 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part53) part39)
private theorem part1016 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 0 3 5 3 3 part296 part1015)
private theorem part1017 : Route 3 4 10 2 22 1 2 :=
  (Route.split 3 4 4 6 1 1 9 13 0 1 2 part144 part211)
private theorem part1018 : Route 3 6 10 2 30 1 5 :=
  (Route.bc (Route.split 3 10 2 4 0 2 8 22 3 2 1 (Route.bc (Route.ab part1016)) (Route.bc part1017)))
private theorem part1019 : Route 3 6 18 3 53 3 4 :=
  (Route.split 3 6 8 10 1 2 23 30 2 1 4 part1014 part1018)
private theorem part1020 : Route 1 3 6 0 6 4 0 :=
  (Route.split 1 3 3 3 0 0 3 3 2 2 0 (Route.bc part38) (Route.bc part38))
private theorem part1021 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part20) (Route.bc part20))
private theorem part1022 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part20) part1021)
private theorem part1023 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part57) (Route.bc part20))
private theorem part1024 : Route 2 3 8 1 4 7 1 :=
  (Route.split 2 3 4 4 1 0 2 2 3 4 1 part1023 part1021)
private theorem part1025 : Route 2 3 10 1 5 9 1 :=
  (Route.split 2 3 2 8 0 1 1 4 2 7 1 (Route.bc part20) part1024)
private theorem part1026 : Route 2 3 16 1 8 15 1 :=
  (Route.split 2 3 6 10 0 1 3 5 6 9 1 part1022 part1025)
private theorem part1027 : Route 3 4 16 2 30 7 2 :=
  (Route.bc (Route.split 3 16 2 2 1 1 15 15 1 1 7 (Route.bc (Route.ab part1026)) (Route.bc (Route.ab part1026))))
private theorem part1028 : Route 3 6 16 3 45 6 3 :=
  (Route.bc (Route.split 3 16 2 4 1 2 15 30 1 2 6 (Route.bc (Route.ab part1026)) (Route.bc part1027)))
private theorem part1029 : Route 3 6 17 3 49 6 3 :=
  (Route.split 3 6 1 16 0 3 4 45 0 6 3 (Route.bc (Route.ab part1020)) part1028)
private theorem part1030 : Route 3 6 18 3 53 6 3 :=
  (Route.split 3 6 1 17 0 3 4 49 0 6 3 (Route.bc (Route.ab part1020)) part1029)
private theorem part1031 : Route 6 6 18 6 9 50 7 :=
  (Route.bc (Route.split 6 18 3 3 3 3 3 6 4 3 50 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1030))))
private theorem part1032 : Route 6 6 18 6 6 50 8 :=
  (Route.bc (Route.split 6 18 3 3 3 3 3 3 4 4 50 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1019))))
private theorem part1033 : Route 6 12 18 12 15 44 15 :=
  (Route.bc (Route.split 6 18 6 6 6 6 9 6 7 8 44 (Route.bc part1031) (Route.bc part1032)))
private theorem part1034 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part21) (Route.bc part655))
private theorem part1035 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 2 6 0 1 1 3 2 5 3 (Route.bc part21) part1034)
private theorem part1036 : Route 4 5 8 2 3 14 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 7 7 3 3 3 (Route.bc (Route.ab part1035)) (Route.bc (Route.ab part1035)))))
private theorem part1037 : Route 5 6 8 3 21 2 9 :=
  (Route.bc (Route.split 5 8 2 4 1 2 7 14 3 6 2 (Route.bc (Route.ab part1035)) (Route.bc (Route.ab part1036))))
private theorem part1038 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part20 part212)
private theorem part1039 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 4 1 2 1 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part611))))
private theorem part1040 : Route 2 4 7 1 10 1 3 :=
  (Route.split 2 4 1 6 0 1 2 8 0 1 3 (Route.bc (Route.ab part136)) part1039)
private theorem part1041 : Route 2 6 7 1 15 1 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 5 10 2 3 1 (Route.bc (Route.ab part1038)) (Route.bc part1040)))
private theorem part1042 : Route 4 6 7 2 14 2 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 1 1 5 5 14 (Route.bc (Route.ab part1041)) (Route.bc (Route.ab part1041)))))
private theorem part1043 : Route 6 7 8 4 4 20 12 :=
  (Route.split 6 7 4 4 2 2 2 2 10 10 12 (Route.bc (Route.ab part1042)) (Route.bc (Route.ab part1042)))
private theorem part1044 : Route 6 8 12 7 6 21 17 :=
  (Route.split 6 8 5 7 3 4 2 4 9 12 17 (Route.bc (Route.ab part1037)) (Route.bc part1043))
private theorem part1045 : Route 5 6 6 2 12 2 13 :=
  (Route.split 5 6 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part111)))
private theorem part1046 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 1 4 0 1 2 5 0 1 1 (Route.bc (Route.ab part37)) part58)
private theorem part1047 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part1046) (Route.bc part1046))
private theorem part1048 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part571)) (Route.bc (Route.ab part139)))
private theorem part1049 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part1048))))
private theorem part1050 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part1047)) (Route.bc (Route.ab part1049)))
private theorem part1051 : Route 6 6 10 4 3 27 10 :=
  (Route.split 6 6 5 5 2 2 2 1 13 14 10 (Route.bc (Route.ab part1045)) (Route.bc (Route.ab part1050)))
private theorem part1052 : Route 6 10 12 8 6 20 23 :=
  (Route.split 6 10 6 6 4 4 3 3 10 10 23 (Route.bc part1051) (Route.bc part1051))
private theorem part1053 : Route 6 12 18 15 12 40 13 :=
  (Route.split 6 12 8 10 7 8 6 6 17 23 13 (Route.bc part1044) (Route.bc part1052))
private theorem part1054 : Route 12 12 18 27 0 84 28 :=
  (Route.ab (Route.bc (Route.split 12 18 6 6 12 15 44 40 15 13 0 (Route.bc (Route.ab part1033)) (Route.bc (Route.ab part1053)))))
private theorem part1055 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part101) (Route.bc part101)))
private theorem part1056 : Route 1 1 6 0 2 4 0 :=
  (Route.split 1 1 3 3 0 0 1 1 2 2 0 part32 part32)
private theorem part1057 : Route 1 2 6 0 4 4 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 2 2 0 0 4 (Route.bc part1056) (Route.bc part1056)))
private theorem part1058 : Route 1 4 6 0 8 4 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 4 4 0 0 4 (Route.bc part1057) (Route.bc part1057)))
private theorem part1059 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part1023))))
private theorem part1060 : Route 3 4 6 1 7 7 2 :=
  (Route.split 3 4 2 4 0 1 2 5 3 4 2 (Route.bc (Route.ab part217)) (Route.bc part1059))
private theorem part1061 : Route 4 4 6 1 7 11 2 :=
  (Route.ab (Route.bc (Route.split 4 6 1 3 0 1 4 7 0 2 7 (Route.bc (Route.ab part1058)) (Route.bc (Route.ab part1060)))))
private theorem part1062 : Route 4 5 6 1 10 11 2 :=
  (Route.bc (Route.split 4 6 1 4 0 1 3 7 0 2 11 (Route.bc (Route.ab part1055)) (Route.bc part1061)))
private theorem part1063 : Route 4 6 6 1 13 2 11 :=
  (Route.split 4 6 1 5 0 1 3 10 0 2 11 (Route.bc (Route.ab part1055)) (Route.bc part1062))
private theorem part1064 : Route 6 6 9 3 4 24 11 :=
  (Route.split 6 6 4 5 1 2 2 2 11 13 11 (Route.bc (Route.ab part1063)) (Route.bc (Route.ab part1045)))
private theorem part1065 : Route 6 6 19 7 7 51 7 :=
  (Route.split 6 6 9 10 3 4 4 3 24 27 7 part1064 part1051)
private theorem part1066 : Route 6 12 19 14 14 44 14 :=
  (Route.bc (Route.split 6 19 6 6 7 7 7 7 7 7 44 (Route.bc part1065) (Route.bc part1065)))
private theorem part1067 : Route 2 3 6 1 9 3 0 :=
  (Route.bc (Route.split 2 6 1 2 0 1 4 5 0 0 3 (Route.bc (Route.ab part1057)) (Route.bc (Route.ab part701))))
private theorem part1068 : Route 2 4 6 1 13 3 0 :=
  (Route.bc (Route.split 2 6 1 3 0 1 4 9 0 0 3 (Route.bc (Route.ab part1057)) (Route.bc part1067)))
private theorem part1069 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part697))))
private theorem part1070 : Route 4 4 6 1 8 13 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 3 5 0 0 13 (Route.bc (Route.ab part1068)) (Route.bc (Route.ab part1069))))
private theorem part1071 : Route 2 4 6 0 9 6 1 :=
  (Route.split 2 4 2 4 0 0 3 6 2 4 1 (Route.bc (Route.ab part212)) (Route.bc part213))
private theorem part1072 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 0 1 5 3 2 2 1 (Route.bc part343) (Route.bc part554))
private theorem part1073 : Route 4 4 6 1 8 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 6 4 1 1 8 (Route.bc (Route.ab part1071)) (Route.bc (Route.ab part1072)))))
private theorem part1074 : Route 4 6 8 2 23 2 7 :=
  (Route.split 4 6 4 4 1 1 13 10 0 2 7 (Route.bc (Route.ab part1070)) (Route.bc (Route.ab part1073)))
private theorem part1075 : Route 6 8 8 4 4 14 21 :=
  (Route.split 6 8 4 4 2 2 2 2 7 7 21 (Route.bc (Route.ab part1074)) (Route.bc (Route.ab part1074)))
private theorem part1076 : Route 6 8 12 6 6 21 19 :=
  (Route.split 6 8 4 8 2 4 2 4 7 14 19 (Route.bc (Route.ab part1074)) part1075)
private theorem part1077 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part37) part38)
private theorem part1078 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part774))))
private theorem part1079 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part775)) part1078)
private theorem part1080 : Route 3 4 5 1 3 4 5 :=
  (Route.bc (Route.split 3 5 1 3 0 1 0 3 2 3 4 (Route.bc (Route.ab part1077)) (Route.bc part1079)))
private theorem part1081 : Route 3 5 5 1 3 4 7 :=
  (Route.bc (Route.split 3 5 1 4 0 1 0 3 2 5 4 (Route.bc (Route.ab part1077)) (Route.bc part1080)))
private theorem part1082 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part39)) (Route.bc part40))
private theorem part1083 : Route 3 4 5 1 1 7 4 :=
  (Route.split 3 4 1 4 0 1 0 1 2 5 4 (Route.bc (Route.ab part415)) (Route.bc part339))
private theorem part1084 : Route 3 5 7 1 3 7 7 :=
  (Route.split 3 5 3 4 0 1 2 1 3 4 7 (Route.bc part1082) (Route.bc part1083))
private theorem part1085 : Route 3 5 12 2 6 11 6 :=
  (Route.split 3 5 5 7 1 1 3 3 4 7 6 part1081 part1084)
private theorem part1086 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part892)) (Route.bc (Route.ab part95))))
private theorem part1087 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part40 part1086)
private theorem part1088 : Route 3 3 9 1 2 9 4 :=
  (Route.split 3 3 3 6 0 1 1 1 3 6 4 part40 part1087)
private theorem part1089 : Route 3 3 12 1 3 12 4 :=
  (Route.split 3 3 3 9 0 1 1 2 3 9 4 part40 part1088)
private theorem part1090 : Route 3 6 12 2 6 11 8 :=
  (Route.bc (Route.split 3 12 3 3 1 1 3 3 4 4 11 (Route.bc part1089) (Route.bc part1089)))
private theorem part1091 : Route 3 11 12 4 12 9 14 :=
  (Route.bc (Route.split 3 12 5 6 2 2 6 6 6 8 9 (Route.bc part1085) (Route.bc part1090)))
private theorem part1092 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part37) (Route.bc part37))
private theorem part1093 : Route 3 4 4 1 5 3 3 :=
  (Route.split 3 4 2 2 0 1 4 1 1 2 3 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part554)))
private theorem part1094 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 1 4 0 1 0 5 2 3 3 (Route.bc (Route.ab part1092)) part1093)
private theorem part1095 : Route 3 4 6 1 5 7 3 :=
  (Route.split 3 4 1 5 0 1 0 5 2 5 3 (Route.bc (Route.ab part1092)) part1094)
private theorem part1096 : Route 3 4 7 1 5 9 3 :=
  (Route.split 3 4 1 6 0 1 0 5 2 7 3 (Route.bc (Route.ab part1092)) part1095)
private theorem part1097 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 1 7 0 1 0 5 2 9 3 (Route.bc (Route.ab part1092)) part1096)
private theorem part1098 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part553)) (Route.bc part1097)))
private theorem part1099 : Route 3 6 11 2 6 15 5 :=
  (Route.split 3 6 3 8 1 1 1 5 4 11 5 (Route.bc part1087) part1098)
private theorem part1100 : Route 3 11 12 4 12 10 13 :=
  (Route.split 3 11 6 6 2 2 6 6 5 5 13 (Route.bc part1099) (Route.bc part1099))
private theorem part1101 : Route 6 11 12 8 8 19 27 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 4 4 9 10 14 13 8 (Route.bc (Route.ab part1091)) (Route.bc (Route.ab part1100)))))
private theorem part1102 : Route 6 12 19 14 14 46 13 :=
  (Route.split 6 12 8 11 6 8 6 8 19 27 13 (Route.bc part1076) (Route.bc part1101))
private theorem part1103 : Route 12 12 19 28 0 90 27 :=
  (Route.ab (Route.bc (Route.split 12 19 6 6 14 14 44 46 14 13 0 (Route.bc (Route.ab part1066)) (Route.bc (Route.ab part1102)))))
private theorem part1104 : Route 12 12 37 55 0 174 0 :=
  (Route.split 12 12 18 19 27 28 0 0 84 90 0 part1054 part1103)
private theorem part1105 : Route 12 24 37 110 0 119 0 :=
  (Route.bc (Route.split 12 37 12 12 55 55 0 0 0 0 119 (Route.bc part1104) (Route.bc part1104)))
private theorem part1106 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part778) part339)
private theorem part1107 : Route 3 7 8 2 6 10 6 :=
  (Route.split 3 7 4 4 1 1 3 3 5 5 6 (Route.bc part1106) (Route.bc part1106))
private theorem part1108 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part46))))
private theorem part1109 : Route 3 4 7 1 2 8 5 :=
  (Route.split 3 4 3 4 0 1 1 1 4 4 5 (Route.bc part1108) part339)
private theorem part1110 : Route 3 7 8 2 6 9 7 :=
  (Route.split 3 7 4 4 1 1 4 2 4 5 7 (Route.bc part838) (Route.bc part1109))
private theorem part1111 : Route 6 7 8 4 4 19 13 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 2 10 9 6 7 4 (Route.bc (Route.ab part1107)) (Route.bc (Route.ab part1110)))))
private theorem part1112 : Route 5 6 7 2 15 2 13 :=
  (Route.split 5 6 3 4 1 1 6 9 1 1 13 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part663)))
private theorem part1113 : Route 6 7 10 4 4 26 13 :=
  (Route.split 6 7 5 5 2 2 2 2 13 13 13 (Route.bc (Route.ab part1112)) (Route.bc (Route.ab part1112)))
private theorem part1114 : Route 6 7 18 8 8 45 9 :=
  (Route.split 6 7 8 10 4 4 4 4 19 26 9 part1111 part1113)
private theorem part1115 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part144)))
private theorem part1116 : Route 4 4 7 1 1 8 9 :=
  (Route.split 4 4 2 5 0 1 0 1 3 5 9 (Route.bc (Route.ab part50)) part1115)
private theorem part1117 : Route 4 6 7 1 14 1 13 :=
  (Route.bc (Route.split 4 7 2 4 0 1 6 8 4 9 1 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part1116))))
private theorem part1118 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 1 4 0 1 0 3 1 1 2 (Route.bc (Route.ab part14)) part554)
private theorem part1119 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 1 5 0 1 0 3 1 2 2 (Route.bc (Route.ab part14)) part1118)
private theorem part1120 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 1 6 0 1 0 3 1 3 2 (Route.bc (Route.ab part14)) part1119)
private theorem part1121 : Route 2 5 7 1 5 4 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 3 2 2 4 (Route.bc part1038) (Route.bc part1120)))
private theorem part1122 : Route 4 5 7 2 4 8 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 4 4 4 4 4 (Route.bc (Route.ab part1121)) (Route.bc (Route.ab part1121)))))
private theorem part1123 : Route 5 6 7 3 12 3 12 :=
  (Route.bc (Route.split 5 7 2 4 1 2 4 8 4 8 3 (Route.bc (Route.ab part1121)) (Route.bc (Route.ab part1122))))
private theorem part1124 : Route 6 7 9 4 4 25 11 :=
  (Route.split 6 7 4 5 1 3 1 3 13 12 11 (Route.bc (Route.ab part1117)) (Route.bc (Route.ab part1123)))
private theorem part1125 : Route 6 7 18 8 8 50 7 :=
  (Route.split 6 7 9 9 4 4 4 4 25 25 7 part1124 part1124)
private theorem part1126 : Route 7 12 18 16 95 0 16 :=
  (Route.bc (Route.split 7 18 6 6 8 8 45 50 9 7 0 (Route.bc (Route.ab part1114)) (Route.bc (Route.ab part1125))))
private theorem part1127 : Route 12 14 18 32 0 79 32 :=
  (Route.bc (Route.split 12 18 7 7 16 16 0 0 16 16 79 (Route.bc (Route.ab part1126)) (Route.bc (Route.ab part1126))))
private theorem part1128 : Route 12 18 26 59 0 60 52 :=
  (Route.split 12 18 12 14 27 32 0 0 28 32 52 (Route.bc part1054) (Route.bc part1127))
private theorem part1129 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part39 part95)
private theorem part1130 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part611)) (Route.bc part1129)))
private theorem part1131 : Route 2 5 6 0 16 2 3 :=
  (Route.split 2 5 3 3 0 0 8 8 1 1 3 (Route.bc part242) (Route.bc part242))
private theorem part1132 : Route 4 5 6 1 15 1 7 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 10 4 3 1 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part326))))
private theorem part1133 : Route 5 6 6 1 3 10 15 :=
  (Route.split 5 6 2 4 0 1 2 1 3 7 15 (Route.bc (Route.ab part1131)) (Route.bc (Route.ab part1132)))
private theorem part1134 : Route 5 6 8 2 4 19 9 :=
  (Route.split 5 6 2 6 1 1 1 3 4 15 9 (Route.bc (Route.ab part1130)) (Route.bc part1133))
private theorem part1135 : Route 5 8 13 5 8 19 16 :=
  (Route.split 5 8 6 7 2 3 4 4 9 10 16 (Route.bc part1134) (Route.bc part830))
private theorem part1136 : Route 2 2 9 0 3 6 2 :=
  (Route.split 2 2 3 6 0 0 1 2 2 4 2 part20 part611)
private theorem part1137 : Route 2 3 9 1 9 2 2 :=
  (Route.split 2 3 3 6 0 1 3 6 1 1 2 part39 part1129)
private theorem part1138 : Route 2 5 9 1 15 2 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 6 9 2 2 2 (Route.bc (Route.ab part1136)) (Route.bc part1137)))
private theorem part1139 : Route 4 5 9 2 14 4 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 2 2 4 4 14 (Route.bc (Route.ab part1138)) (Route.bc (Route.ab part1138)))))
private theorem part1140 : Route 4 5 13 3 21 5 7 :=
  (Route.split 4 5 4 9 1 2 7 14 1 4 7 (Route.bc part766) part1139)
private theorem part1141 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 1 4 0 1 3 10 0 0 5 (Route.bc (Route.ab part66)) (Route.bc part591))
private theorem part1142 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part126)))
private theorem part1143 : Route 5 5 6 2 1 9 12 :=
  (Route.split 5 5 3 3 1 1 0 1 5 4 12 (Route.bc (Route.ab part1141)) (Route.bc (Route.ab part1142)))
private theorem part1144 : Route 5 6 7 3 2 16 8 :=
  (Route.split 5 6 2 5 1 2 1 1 4 12 8 (Route.bc (Route.ab part1130)) (Route.bc part1143))
private theorem part1145 : Route 3 5 7 1 18 2 4 :=
  (Route.split 3 5 2 5 0 1 5 13 1 1 4 (Route.bc (Route.ab part575)) part1142)
private theorem part1146 : Route 5 7 7 2 3 11 17 :=
  (Route.split 5 7 3 4 1 1 2 1 4 7 17 (Route.bc (Route.ab part1145)) (Route.bc (Route.ab part594)))
private theorem part1147 : Route 5 7 13 5 5 19 14 :=
  (Route.split 5 7 6 7 3 2 2 3 8 11 14 (Route.bc part1144) part1146)
private theorem part1148 : Route 5 11 13 8 10 16 21 :=
  (Route.bc (Route.split 5 13 4 7 3 5 5 5 7 14 16 (Route.bc (Route.ab part1140)) (Route.bc part1147)))
private theorem part1149 : Route 5 13 19 13 18 37 11 :=
  (Route.split 5 13 8 11 5 8 8 10 16 21 11 (Route.bc part1135) (Route.bc part1148))
private theorem part1150 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part95)) part1078)
private theorem part1151 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part47)) (Route.bc part1150)))
private theorem part1152 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 2 5 0 1 1 3 3 6 5 (Route.bc (Route.ab part47)) (Route.bc part1151))
private theorem part1153 : Route 3 5 9 1 5 12 5 :=
  (Route.split 3 5 2 7 0 1 1 4 3 9 5 (Route.bc (Route.ab part47)) part1152)
private theorem part1154 : Route 3 4 8 0 3 10 6 :=
  (Route.split 3 4 3 5 0 0 1 2 4 6 6 (Route.bc part1108) part662)
private theorem part1155 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part96))))
private theorem part1156 : Route 3 5 8 2 4 8 5 :=
  (Route.split 3 5 4 4 1 1 2 2 4 4 5 (Route.bc part1155) (Route.bc part1155))
private theorem part1157 : Route 3 8 9 2 7 11 8 :=
  (Route.split 3 8 4 5 0 2 3 4 6 5 8 (Route.bc part1154) (Route.bc part1156))
private theorem part1158 : Route 3 9 13 3 12 13 10 :=
  (Route.split 3 9 5 8 1 2 5 7 5 8 10 (Route.bc part1153) (Route.bc part1157))
private theorem part1159 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 2 5 0 1 1 1 4 10 5 (Route.bc (Route.ab part213)) part60)
private theorem part1160 : Route 4 4 9 1 3 18 5 :=
  (Route.split 4 4 2 7 0 1 1 2 4 14 5 (Route.bc (Route.ab part213)) part1159)
private theorem part1161 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part6 part20)
private theorem part1162 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part654)) (Route.bc (Route.ab part1161))))
private theorem part1163 : Route 2 4 9 1 12 2 3 :=
  (Route.split 2 4 4 5 0 1 6 6 1 1 3 part213 part1162)
private theorem part1164 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part20) part774)
private theorem part1165 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 2 2 3 (Route.bc (Route.ab part1118)) (Route.bc (Route.ab part1164))))
private theorem part1166 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part144)))
private theorem part1167 : Route 4 5 7 2 3 13 5 :=
  (Route.split 4 5 3 4 1 1 3 0 4 9 5 (Route.bc (Route.ab part1165)) (Route.bc part1166))
private theorem part1168 : Route 4 7 9 3 5 10 12 :=
  (Route.split 4 7 4 5 1 2 2 3 5 5 12 (Route.bc part1159) (Route.bc part1167))
private theorem part1169 : Route 4 9 9 4 7 9 15 :=
  (Route.bc (Route.split 4 9 2 7 1 3 2 5 3 12 9 (Route.bc (Route.ab part1163)) (Route.bc part1168)))
private theorem part1170 : Route 4 9 13 5 10 14 14 :=
  (Route.split 4 9 4 9 1 4 3 7 5 9 14 (Route.bc part1160) part1169)
private theorem part1171 : Route 7 9 13 8 7 27 24 :=
  (Route.ab (Route.bc (Route.split 9 13 3 4 3 5 13 14 10 14 7 (Route.bc (Route.ab part1158)) (Route.bc (Route.ab part1170)))))
private theorem part1172 : Route 2 5 6 0 3 6 4 :=
  (Route.split 2 5 2 4 0 0 1 2 2 4 4 (Route.bc part21) (Route.bc part891))
private theorem part1173 : Route 5 6 7 2 15 16 1 :=
  (Route.split 5 6 2 5 0 2 6 9 4 12 1 (Route.bc (Route.ab part1172)) (Route.bc (Route.ab part1143)))
private theorem part1174 : Route 3 5 7 2 3 7 5 :=
  (Route.split 3 5 2 5 1 1 0 3 2 5 5 (Route.bc (Route.ab part96)) part1151)
private theorem part1175 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part141) (Route.bc part831)))
private theorem part1176 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part1175)) (Route.bc (Route.ab part1175)))))
private theorem part1177 : Route 3 4 5 0 11 3 3 :=
  (Route.split 3 4 2 3 0 0 6 5 0 3 3 (Route.bc (Route.ab part1176)) (Route.bc (Route.ab part837)))
private theorem part1178 : Route 4 5 7 1 4 8 10 :=
  (Route.split 4 5 3 4 0 1 3 1 3 5 10 (Route.bc (Route.ab part1177)) (Route.bc part60))
private theorem part1179 : Route 5 7 7 3 15 2 15 :=
  (Route.bc (Route.split 5 7 3 4 2 1 7 8 5 10 2 (Route.bc (Route.ab part1174)) (Route.bc (Route.ab part1178))))
private theorem part1180 : Route 5 7 13 5 30 3 13 :=
  (Route.split 5 7 6 7 2 3 15 15 1 2 13 (Route.bc part1173) part1179)
private theorem part1181 : Route 7 10 13 10 6 25 26 :=
  (Route.bc (Route.split 7 13 5 5 5 5 3 3 13 13 25 (Route.bc (Route.ab part1180)) (Route.bc (Route.ab part1180))))
private theorem part1182 : Route 7 13 19 18 13 50 17 :=
  (Route.split 7 13 9 10 8 10 7 6 24 26 17 (Route.bc part1171) (Route.bc part1181))
private theorem part1183 : Route 12 13 19 31 0 87 28 :=
  (Route.ab (Route.bc (Route.split 13 19 5 7 13 18 37 50 11 17 0 (Route.bc (Route.ab part1149)) (Route.bc (Route.ab part1182)))))
private theorem part1184 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part212 part21)
private theorem part1185 : Route 2 2 9 1 2 6 1 :=
  (Route.split 2 2 4 5 0 1 1 1 3 3 1 part212 part654)
private theorem part1186 : Route 2 4 9 1 4 6 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 2 2 1 2 6 (Route.bc part1185) (Route.bc part1184)))
private theorem part1187 : Route 2 6 9 1 6 6 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 2 4 2 3 6 (Route.bc part1184) (Route.bc part1186)))
private theorem part1188 : Route 1 4 6 0 6 0 3 :=
  (Route.split 1 4 3 3 0 0 3 3 0 0 3 (Route.bc part1175) (Route.bc part1175))
private theorem part1189 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part1175)) (Route.bc (Route.ab part1023)))))
private theorem part1190 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 1 3 0 1 3 6 0 1 2 (Route.bc (Route.ab part1175)) (Route.bc (Route.ab part1189)))
private theorem part1191 : Route 3 4 6 1 13 4 1 :=
  (Route.split 3 4 2 4 0 1 4 9 2 2 1 (Route.bc (Route.ab part1021)) (Route.bc part1190))
private theorem part1192 : Route 4 6 6 2 5 4 12 :=
  (Route.split 4 6 3 3 1 1 1 4 3 1 12 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part1191)))
private theorem part1193 : Route 4 6 7 2 5 15 4 :=
  (Route.split 4 6 1 6 0 2 0 5 3 12 4 (Route.bc (Route.ab part1188)) (Route.bc part1192))
private theorem part1194 : Route 4 6 8 2 5 18 4 :=
  (Route.split 4 6 1 7 0 2 0 5 3 15 4 (Route.bc (Route.ab part1188)) part1193)
private theorem part1195 : Route 4 6 9 2 5 21 4 :=
  (Route.split 4 6 1 8 0 2 0 5 3 18 4 (Route.bc (Route.ab part1188)) part1194)
private theorem part1196 : Route 6 6 9 3 4 27 9 :=
  (Route.ab (Route.bc (Route.split 6 9 2 4 1 2 6 21 5 4 4 (Route.bc (Route.ab part1187)) (Route.bc (Route.ab part1195)))))
private theorem part1197 : Route 3 4 6 0 14 6 1 :=
  (Route.split 3 4 3 3 0 0 7 7 3 3 1 (Route.bc (Route.ab part571)) (Route.bc (Route.ab part571)))
private theorem part1198 : Route 4 5 6 0 11 14 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 6 0 1 14 (Route.bc (Route.ab part1069)) (Route.bc (Route.ab part1197))))
private theorem part1199 : Route 4 6 7 0 16 1 14 :=
  (Route.split 4 6 2 5 0 0 5 11 0 1 14 (Route.bc (Route.ab part1069)) (Route.bc part1198))
private theorem part1200 : Route 3 4 4 2 6 1 2 :=
  (Route.bc (Route.split 3 4 2 2 1 1 3 3 1 1 1 (Route.bc (Route.ab part1023)) (Route.bc (Route.ab part1023))))
private theorem part1201 : Route 3 4 6 3 9 3 0 :=
  (Route.split 3 4 2 4 1 2 3 6 1 2 0 (Route.bc (Route.ab part1023)) (Route.bc part1200))
private theorem part1202 : Route 3 5 6 3 13 3 0 :=
  (Route.bc (Route.split 3 6 1 4 0 3 4 9 0 0 3 (Route.bc (Route.ab part1020)) (Route.bc part1201)))
private theorem part1203 : Route 5 6 7 3 13 1 13 :=
  (Route.split 5 6 3 4 3 0 3 10 0 1 13 (Route.bc (Route.ab part1202)) (Route.bc (Route.ab part1049)))
private theorem part1204 : Route 6 7 9 3 2 27 13 :=
  (Route.split 6 7 4 5 0 3 1 1 14 13 13 (Route.bc (Route.ab part1199)) (Route.bc (Route.ab part1203)))
private theorem part1205 : Route 6 9 13 6 6 22 24 :=
  (Route.split 6 9 6 7 3 3 4 2 9 13 24 (Route.bc part1196) (Route.bc part1204))
private theorem part1206 : Route 2 5 10 1 5 9 3 :=
  (Route.split 2 5 2 8 0 1 1 4 2 7 3 (Route.bc part21) part1035)
private theorem part1207 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part6 part26)
private theorem part1208 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part1207))))
private theorem part1209 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part11)) part1208)
private theorem part1210 : Route 2 4 8 1 16 1 2 :=
  (Route.split 2 4 2 6 0 1 5 11 0 1 2 (Route.bc (Route.ab part11)) part1209)
private theorem part1211 : Route 2 4 10 1 21 1 2 :=
  (Route.split 2 4 2 8 0 1 5 16 0 1 2 (Route.bc (Route.ab part11)) part1210)
private theorem part1212 : Route 3 4 8 1 17 2 3 :=
  (Route.split 3 4 2 6 0 1 4 13 1 1 3 (Route.bc (Route.ab part210)) part211)
private theorem part1213 : Route 3 4 10 1 21 3 3 :=
  (Route.split 3 4 2 8 0 1 4 17 1 2 3 (Route.bc (Route.ab part210)) part1212)
private theorem part1214 : Route 4 5 10 2 4 20 5 :=
  (Route.bc (Route.split 4 10 2 3 1 1 1 3 2 3 20 (Route.bc (Route.ab part1211)) (Route.bc (Route.ab part1213))))
private theorem part1215 : Route 5 6 10 3 29 3 8 :=
  (Route.bc (Route.split 5 10 2 4 1 2 9 20 3 5 3 (Route.bc (Route.ab part1206)) (Route.bc (Route.ab part1214))))
private theorem part1216 : Route 2 4 6 1 12 2 1 :=
  (Route.split 2 4 3 3 1 0 5 7 1 1 1 (Route.bc part58) (Route.bc part832))
private theorem part1217 : Route 4 4 6 1 6 12 2 :=
  (Route.bc (Route.split 4 6 2 2 0 1 4 2 1 1 12 (Route.bc (Route.ab part803)) (Route.bc (Route.ab part1216))))
private theorem part1218 : Route 4 6 8 2 15 2 11 :=
  (Route.split 4 6 4 4 1 1 9 6 0 2 11 (Route.bc part703) (Route.bc part1217))
private theorem part1219 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 1 5 0 1 2 7 0 1 1 (Route.bc (Route.ab part37)) part1046)
private theorem part1220 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 1 0 9 9 1 2 1 (Route.bc part1219) (Route.bc part344)))
private theorem part1221 : Route 4 6 6 2 17 2 6 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 3 3 17 (Route.bc (Route.ab part1220)) (Route.bc (Route.ab part1220)))))
private theorem part1222 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 2 2 1 3 0 (Route.ab (Route.bc part6)) part700)
private theorem part1223 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part697)) (Route.bc part1222)))
private theorem part1224 : Route 2 6 6 1 18 0 4 :=
  (Route.split 2 6 2 4 0 1 7 11 0 0 4 (Route.bc (Route.ab part697)) (Route.bc part1223))
private theorem part1225 : Route 4 6 6 2 17 1 7 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 0 1 4 3 17 (Route.bc (Route.ab part1224)) (Route.bc (Route.ab part1220)))))
private theorem part1226 : Route 6 6 8 4 3 13 15 :=
  (Route.split 6 6 4 4 2 2 2 1 6 7 15 (Route.bc (Route.ab part1221)) (Route.bc (Route.ab part1225)))
private theorem part1227 : Route 6 8 10 6 5 26 11 :=
  (Route.split 6 8 4 6 2 4 2 3 11 15 11 (Route.bc (Route.ab part1218)) (Route.bc part1226))
private theorem part1228 : Route 6 10 13 9 8 19 23 :=
  (Route.split 6 10 5 8 3 6 3 5 8 11 23 (Route.bc (Route.ab part1215)) (Route.bc part1227))
private theorem part1229 : Route 6 13 19 15 14 47 13 :=
  (Route.split 6 13 9 10 6 9 6 8 24 23 13 (Route.bc part1205) (Route.bc part1228))
private theorem part1230 : Route 2 3 13 1 15 2 2 :=
  (Route.split 2 3 5 8 0 1 6 9 1 1 2 part47 part555)
private theorem part1231 : Route 3 4 13 2 4 14 4 :=
  (Route.bc (Route.split 3 13 2 2 1 1 2 2 2 2 14 (Route.bc (Route.ab part1230)) (Route.bc (Route.ab part1230))))
private theorem part1232 : Route 3 6 13 3 6 13 6 :=
  (Route.bc (Route.split 3 13 2 4 1 2 2 4 2 4 13 (Route.bc (Route.ab part1230)) (Route.bc part1231)))
private theorem part1233 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part979)) (Route.bc part1155))
private theorem part1234 : Route 3 6 13 2 9 17 5 :=
  (Route.split 3 6 5 8 1 1 4 5 6 11 5 (Route.bc part1233) part1098)
private theorem part1235 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part223)) (Route.bc part1174)))
private theorem part1236 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 2 7 0 2 1 4 3 8 7 (Route.bc (Route.ab part223)) (Route.bc part1235))
private theorem part1237 : Route 3 7 11 2 6 14 7 :=
  (Route.split 3 7 2 9 0 2 1 5 3 11 7 (Route.bc (Route.ab part223)) part1236)
private theorem part1238 : Route 3 7 13 2 7 17 7 :=
  (Route.split 3 7 2 11 0 2 1 6 3 14 7 (Route.bc (Route.ab part223)) part1237)
private theorem part1239 : Route 3 13 13 4 16 12 15 :=
  (Route.split 3 13 6 7 2 2 9 7 5 7 15 (Route.bc part1234) (Route.bc part1238))
private theorem part1240 : Route 3 13 19 7 22 21 9 :=
  (Route.split 3 13 6 13 3 4 6 16 6 15 9 (Route.bc part1232) (Route.bc part1239))
private theorem part1241 : Route 6 13 19 14 15 42 18 :=
  (Route.ab (Route.bc (Route.split 13 19 3 3 7 7 21 21 9 9 15 (Route.bc (Route.ab part1240)) (Route.bc (Route.ab part1240)))))
private theorem part1242 : Route 12 13 19 29 0 89 31 :=
  (Route.ab (Route.bc (Route.split 13 19 6 6 15 14 47 42 13 18 0 (Route.bc (Route.ab part1229)) (Route.bc (Route.ab part1241)))))
private theorem part1243 : Route 12 19 26 60 0 59 58 :=
  (Route.split 12 19 13 13 31 29 0 0 28 31 58 (Route.bc part1183) (Route.bc part1242))
private theorem part1244 : Route 12 26 37 119 0 110 0 :=
  (Route.split 12 26 18 19 59 60 0 0 52 58 0 (Route.bc part1128) (Route.bc part1243))
private theorem part1245 : Route 12 37 50 229 0 0 0 :=
  (Route.split 12 37 24 26 110 119 0 0 0 0 0 (Route.bc part1105) (Route.bc part1244))
theorem route_12_37_50 : Route 12 37 50 229 0 0 0 := part1245
private theorem part1246 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part183) (Route.bc part10))
private theorem part1247 : Route 3 4 7 1 3 9 4 :=
  (Route.split 3 4 2 5 0 1 1 2 3 6 4 (Route.bc (Route.ab part1246)) part1155)
private theorem part1248 : Route 3 4 9 1 4 12 4 :=
  (Route.split 3 4 2 7 0 1 1 3 3 9 4 (Route.bc (Route.ab part1246)) part1247)
private theorem part1249 : Route 3 9 11 3 9 11 10 :=
  (Route.split 3 9 4 7 1 2 4 5 4 7 10 (Route.bc part1248) (Route.bc part1236))
private theorem part1250 : Route 3 4 11 1 3 13 5 :=
  (Route.split 3 4 5 6 0 1 2 1 6 7 5 part662 part340)
private theorem part1251 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part343)) (Route.bc part339))
private theorem part1252 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part223)) (Route.bc part838)))
private theorem part1253 : Route 3 6 11 2 8 12 6 :=
  (Route.split 3 6 4 7 1 1 3 5 4 8 6 (Route.bc part1251) part1252)
private theorem part1254 : Route 3 10 11 3 11 11 11 :=
  (Route.bc (Route.split 3 11 4 6 1 2 3 8 5 6 11 (Route.bc part1250) (Route.bc part1253)))
private theorem part1255 : Route 3 11 19 6 20 21 8 :=
  (Route.split 3 11 9 10 3 3 9 11 10 11 8 (Route.bc part1249) (Route.bc part1254))
private theorem part1256 : Route 3 4 8 1 5 7 5 :=
  (Route.split 3 4 3 5 0 1 2 3 3 4 5 (Route.bc part778) part1080)
private theorem part1257 : Route 3 4 11 1 7 10 5 :=
  (Route.split 3 4 3 8 0 1 2 5 3 7 5 (Route.bc part778) part1256)
private theorem part1258 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part403)) (Route.bc part40))
private theorem part1259 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part1258) (Route.bc part89))
private theorem part1260 : Route 3 5 11 2 3 9 7 :=
  (Route.split 3 5 4 7 1 1 1 2 3 6 7 (Route.bc part89) part1259)
private theorem part1261 : Route 3 9 11 3 10 8 12 :=
  (Route.bc (Route.split 3 11 4 5 1 2 7 3 5 7 8 (Route.bc part1257) (Route.bc part1260)))
private theorem part1262 : Route 3 5 8 1 5 7 7 :=
  (Route.split 3 5 3 5 0 1 2 3 3 4 7 (Route.bc part1082) part1081)
private theorem part1263 : Route 3 5 11 1 7 10 7 :=
  (Route.split 3 5 3 8 0 1 2 5 3 7 7 (Route.bc part1082) part1262)
private theorem part1264 : Route 3 10 11 3 10 8 14 :=
  (Route.bc (Route.split 3 11 5 5 1 2 7 3 7 7 8 (Route.bc part1263) (Route.bc part1260)))
private theorem part1265 : Route 3 11 19 6 20 26 5 :=
  (Route.split 3 11 9 10 3 3 10 10 12 14 5 (Route.bc part1261) (Route.bc part1264))
private theorem part1266 : Route 6 11 19 12 14 47 13 :=
  (Route.ab (Route.bc (Route.split 11 19 3 3 6 6 21 26 8 5 14 (Route.bc (Route.ab part1255)) (Route.bc (Route.ab part1265)))))
private theorem part1267 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part11) part52)
private theorem part1268 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part1039)) (Route.bc (Route.ab part1267))))
private theorem part1269 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 2 4 0 1 5 8 4 8 1 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part1268))))
private theorem part1270 : Route 6 6 9 3 3 25 11 :=
  (Route.split 6 6 4 5 1 2 1 2 12 13 11 (Route.bc (Route.ab part1269)) (Route.bc (Route.ab part1045)))
private theorem part1271 : Route 6 6 19 7 6 52 7 :=
  (Route.split 6 6 9 10 3 4 3 3 25 27 7 part1270 part1051)
private theorem part1272 : Route 6 12 19 14 12 45 14 :=
  (Route.bc (Route.split 6 19 6 6 7 7 6 6 7 7 45 (Route.bc part1271) (Route.bc part1271)))
private theorem part1273 : Route 6 19 23 26 26 27 33 :=
  (Route.split 6 19 11 12 12 14 14 12 13 14 33 (Route.bc part1266) (Route.bc part1272))
private theorem part1274 : Route 12 19 23 52 0 54 66 :=
  (Route.ab (Route.bc (Route.split 19 23 6 6 26 26 27 27 33 33 0 (Route.bc (Route.ab part1273)) (Route.bc (Route.ab part1273)))))
private theorem part1275 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part339 part662)
private theorem part1276 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part472)))
private theorem part1277 : Route 3 3 4 1 1 2 5 :=
  (Route.split 3 3 2 2 1 0 0 1 1 1 5 (Route.bc (Route.ab part1276)) (Route.bc (Route.ab part108)))
private theorem part1278 : Route 3 4 6 1 2 11 2 :=
  (Route.split 3 4 3 3 1 0 1 1 5 6 2 (Route.bc part1277) (Route.bc part139))
private theorem part1279 : Route 3 4 9 1 3 17 2 :=
  (Route.split 3 4 3 6 0 1 1 2 6 11 2 (Route.bc part139) part1278)
private theorem part1280 : Route 4 6 9 2 27 2 7 :=
  (Route.bc (Route.split 4 9 3 3 1 1 10 17 5 2 2 (Route.bc (Route.ab part1275)) (Route.bc (Route.ab part1279))))
private theorem part1281 : Route 6 9 11 6 6 18 23 :=
  (Route.split 6 9 4 7 2 4 2 4 7 11 23 (Route.bc (Route.ab part1280)) (Route.bc part1124))
private theorem part1282 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 2 4 0 1 2 1 1 3 6 (Route.bc (Route.ab part832)) part572)
private theorem part1283 : Route 3 4 9 1 4 7 6 :=
  (Route.split 3 4 3 6 0 1 1 3 3 4 6 (Route.bc part571) part1282)
private theorem part1284 : Route 3 4 12 1 5 10 6 :=
  (Route.split 3 4 3 9 0 1 1 4 3 7 6 (Route.bc part571) part1283)
private theorem part1285 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part123)) part109)
private theorem part1286 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part1118)) (Route.bc part1285)))
private theorem part1287 : Route 3 5 12 2 5 9 7 :=
  (Route.split 3 5 5 7 1 1 3 2 3 6 7 part1286 part1259)
private theorem part1288 : Route 3 9 12 3 10 8 13 :=
  (Route.bc (Route.split 3 12 4 5 1 2 5 5 6 7 8 (Route.bc part1284) (Route.bc part1287)))
private theorem part1289 : Route 3 9 12 3 10 12 10 :=
  (Route.split 3 9 5 7 1 2 5 5 5 7 10 (Route.bc part1153) (Route.bc part1236))
private theorem part1290 : Route 6 9 12 6 7 20 23 :=
  (Route.ab (Route.bc (Route.split 9 12 3 3 3 3 8 12 13 10 7 (Route.bc (Route.ab part1288)) (Route.bc (Route.ab part1289)))))
private theorem part1291 : Route 6 9 23 12 13 38 17 :=
  (Route.split 6 9 11 12 6 6 6 7 18 20 17 part1281 part1290)
private theorem part1292 : Route 6 10 10 6 6 16 26 :=
  (Route.split 6 10 5 5 3 3 3 3 8 8 26 (Route.bc (Route.ab part1215)) (Route.bc (Route.ab part1215)))
private theorem part1293 : Route 6 10 23 15 14 35 17 :=
  (Route.split 6 10 10 13 6 9 6 8 16 19 17 part1292 part1228)
private theorem part1294 : Route 6 19 23 27 27 23 34 :=
  (Route.bc (Route.split 6 23 9 10 12 15 13 14 17 17 23 (Route.bc part1291) (Route.bc part1293)))
private theorem part1295 : Route 2 4 10 1 4 7 3 :=
  (Route.split 2 4 5 5 1 0 2 2 3 4 3 part655 part891)
private theorem part1296 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part21 part21)
private theorem part1297 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 1 7 0 1 0 3 1 4 2 (Route.bc (Route.ab part14)) part1120)
private theorem part1298 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 1 8 0 1 0 3 1 5 2 (Route.bc (Route.ab part14)) part1297)
private theorem part1299 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 1 9 0 1 0 3 1 6 2 (Route.bc (Route.ab part14)) part1298)
private theorem part1300 : Route 2 5 10 1 5 7 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 2 3 2 2 7 (Route.bc part1296) (Route.bc part1299)))
private theorem part1301 : Route 2 9 10 2 9 6 7 :=
  (Route.bc (Route.split 2 10 4 5 1 1 4 5 3 4 6 (Route.bc part1295) (Route.bc part1300)))
private theorem part1302 : Route 4 9 10 4 7 12 14 :=
  (Route.ab (Route.bc (Route.split 9 10 2 2 2 2 6 6 7 7 7 (Route.bc (Route.ab part1301)) (Route.bc (Route.ab part1301)))))
private theorem part1303 : Route 6 9 10 6 5 18 21 :=
  (Route.ab (Route.bc (Route.split 9 10 2 4 2 4 6 12 7 14 5 (Route.bc (Route.ab part1301)) (Route.bc (Route.ab part1302)))))
private theorem part1304 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 1 4 0 1 2 5 0 1 5 (Route.bc (Route.ab part246)) part59)
private theorem part1305 : Route 4 5 5 1 2 7 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 1 1 4 5 7 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part1304))))
private theorem part1306 : Route 4 5 10 2 4 14 8 :=
  (Route.split 4 5 5 5 1 1 2 2 7 7 8 part1305 part1305)
private theorem part1307 : Route 5 6 10 3 21 3 12 :=
  (Route.bc (Route.split 5 10 2 4 1 2 7 14 4 8 3 (Route.bc (Route.ab part1300)) (Route.bc (Route.ab part1306))))
private theorem part1308 : Route 3 5 10 2 6 10 5 :=
  (Route.split 3 5 5 5 1 1 3 3 5 5 5 part1151 part1151)
private theorem part1309 : Route 5 6 10 4 20 4 10 :=
  (Route.bc (Route.split 5 10 3 3 2 2 10 10 5 5 4 (Route.bc (Route.ab part1308)) (Route.bc (Route.ab part1308))))
private theorem part1310 : Route 6 10 10 7 7 17 22 :=
  (Route.bc (Route.split 6 10 5 5 3 4 3 4 12 10 17 (Route.bc (Route.ab part1307)) (Route.bc (Route.ab part1309))))
private theorem part1311 : Route 6 10 19 13 12 43 11 :=
  (Route.split 6 10 9 10 6 7 5 7 21 22 11 (Route.bc part1303) (Route.bc part1310))
private theorem part1312 : Route 6 19 23 27 27 29 29 :=
  (Route.split 6 19 10 13 13 14 12 15 11 18 29 (Route.bc part1311) (Route.bc part1241))
private theorem part1313 : Route 12 19 23 54 0 52 63 :=
  (Route.ab (Route.bc (Route.split 19 23 6 6 27 27 23 29 34 29 0 (Route.bc (Route.ab part1294)) (Route.bc (Route.ab part1312)))))
private theorem part1314 : Route 12 23 38 106 0 129 0 :=
  (Route.split 12 23 19 19 52 54 0 0 66 63 0 (Route.bc part1274) (Route.bc part1313))
private theorem part1315 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part443)))
private theorem part1316 : Route 1 2 4 0 5 0 1 :=
  (Route.split 1 2 2 2 0 0 3 2 0 0 1 part1315 part2)
private theorem part1317 : Route 1 4 4 0 9 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 5 4 1 1 0 (Route.bc part1316) (Route.bc part463)))
private theorem part1318 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 1 3 0 1 3 5 0 1 1 (Route.bc (Route.ab part831)) (Route.bc part58))
private theorem part1319 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part1318)) part214)
private theorem part1320 : Route 4 4 7 1 2 9 8 :=
  (Route.split 4 4 1 6 0 1 0 2 2 7 8 (Route.bc (Route.ab part1317)) part1319)
private theorem part1321 : Route 4 4 7 1 2 7 9 :=
  (Route.split 4 4 2 5 0 1 1 1 2 5 9 (Route.bc (Route.ab part258)) part1115)
private theorem part1322 : Route 4 7 8 2 21 14 1 :=
  (Route.split 4 7 4 4 1 1 7 14 9 5 1 (Route.bc (Route.ab part1321)) (Route.bc (Route.ab part1159)))
private theorem part1323 : Route 4 7 12 3 30 22 0 :=
  (Route.split 4 7 4 8 1 2 9 21 8 14 0 (Route.bc (Route.ab part1320)) part1322)
private theorem part1324 : Route 1 1 8 0 3 5 0 :=
  (Route.split 1 1 3 5 0 0 1 2 2 3 0 part32 part64)
private theorem part1325 : Route 1 2 8 0 6 5 0 :=
  (Route.bc (Route.split 1 8 1 1 0 0 3 3 0 0 5 (Route.bc part1324) (Route.bc part1324)))
private theorem part1326 : Route 2 2 8 1 5 6 0 :=
  (Route.split 2 2 4 4 1 0 2 3 3 3 0 part700 part7)
private theorem part1327 : Route 2 3 8 1 11 5 0 :=
  (Route.bc (Route.split 2 8 1 2 0 1 5 6 0 0 5 (Route.bc (Route.ab part1325)) (Route.bc (Route.ab part1326))))
private theorem part1328 : Route 2 4 8 1 16 5 0 :=
  (Route.bc (Route.split 2 8 1 3 0 1 5 11 0 0 5 (Route.bc (Route.ab part1325)) (Route.bc part1327)))
private theorem part1329 : Route 2 4 12 1 24 8 0 :=
  (Route.split 2 4 4 8 0 1 8 16 3 5 0 (Route.bc part12) part1328)
private theorem part1330 : Route 4 4 12 2 16 23 0 :=
  (Route.bc (Route.split 4 12 2 2 1 1 8 8 0 0 23 (Route.bc (Route.ab part1329)) (Route.bc (Route.ab part1329))))
private theorem part1331 : Route 4 8 12 4 32 21 0 :=
  (Route.bc (Route.split 4 12 4 4 2 2 16 16 0 0 21 (Route.bc part1330) (Route.bc part1330)))
private theorem part1332 : Route 4 12 15 7 62 0 18 :=
  (Route.split 4 12 7 8 3 4 30 32 0 0 18 (Route.bc part1323) (Route.bc part1331))
private theorem part1333 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part257)) (Route.bc part832))
private theorem part1334 : Route 3 4 5 1 12 1 2 :=
  (Route.split 3 4 1 4 0 1 3 9 0 1 2 (Route.bc (Route.ab part1175)) part1190)
private theorem part1335 : Route 4 5 5 1 2 4 12 :=
  (Route.split 4 5 2 3 0 1 1 1 2 2 12 (Route.bc (Route.ab part1333)) (Route.bc (Route.ab part1334)))
private theorem part1336 : Route 5 5 8 2 13 19 1 :=
  (Route.split 5 5 4 4 1 1 4 9 12 7 1 (Route.bc (Route.ab part1335)) (Route.bc (Route.ab (Route.bc part1305))))
private theorem part1337 : Route 5 5 12 3 20 28 0 :=
  (Route.split 5 5 4 8 1 2 7 13 9 19 0 (Route.bc (Route.ab part1305)) part1336)
private theorem part1338 : Route 5 10 12 6 40 25 0 :=
  (Route.bc (Route.split 5 12 5 5 3 3 20 20 0 0 25 (Route.bc part1337) (Route.bc part1337)))
private theorem part1339 : Route 5 12 15 9 60 0 22 :=
  (Route.split 5 12 5 10 3 6 20 40 0 0 22 (Route.bc part1337) (Route.bc part1338))
private theorem part1340 : Route 9 12 15 16 53 0 40 :=
  (Route.ab (Route.bc (Route.split 12 15 4 5 7 9 0 0 18 22 53 (Route.bc (Route.ab part1332)) (Route.bc (Route.ab part1339)))))
private theorem part1341 : Route 10 12 15 18 51 0 44 :=
  (Route.ab (Route.bc (Route.split 12 15 5 5 9 9 0 0 22 22 51 (Route.bc (Route.ab part1339)) (Route.bc (Route.ab part1339)))))
private theorem part1342 : Route 12 15 19 34 0 84 35 :=
  (Route.split 12 15 9 10 16 18 0 0 40 44 35 (Route.bc (Route.ab part1340)) (Route.bc (Route.ab part1341)))
private theorem part1343 : Route 12 19 28 63 0 66 55 :=
  (Route.split 12 19 13 15 29 34 0 0 31 35 55 (Route.bc part1242) (Route.bc part1342))
private theorem part1344 : Route 2 5 6 1 14 3 1 :=
  (Route.split 2 5 3 3 1 0 7 7 1 2 1 (Route.bc part1046) (Route.bc part979))
private theorem part1345 : Route 2 6 9 1 27 2 3 :=
  (Route.split 2 6 4 5 0 1 13 14 1 1 3 (Route.bc part803) (Route.bc part1344))
private theorem part1346 : Route 4 6 9 2 26 4 6 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 2 2 3 3 26 (Route.bc (Route.ab part1345)) (Route.bc (Route.ab part1345)))))
private theorem part1347 : Route 4 6 9 2 26 1 8 :=
  (Route.split 4 6 4 5 1 1 12 14 0 1 8 (Route.bc (Route.ab part703)) (Route.bc part663))
private theorem part1348 : Route 6 8 9 4 5 24 14 :=
  (Route.bc (Route.split 6 9 4 4 2 2 4 1 6 8 24 (Route.bc (Route.ab part1346)) (Route.bc (Route.ab part1347))))
private theorem part1349 : Route 6 9 14 7 8 25 21 :=
  (Route.split 6 9 6 8 3 4 3 5 11 14 21 (Route.bc part1270) (Route.bc part1348))
private theorem part1350 : Route 4 6 10 2 29 3 7 :=
  (Route.split 4 6 4 6 1 1 10 19 2 1 7 (Route.bc (Route.ab part1073)) part346)
private theorem part1351 : Route 6 8 10 4 6 27 14 :=
  (Route.bc (Route.split 6 10 4 4 2 2 3 3 7 7 27 (Route.bc (Route.ab part1350)) (Route.bc (Route.ab part1350))))
private theorem part1352 : Route 6 10 14 8 9 24 23 :=
  (Route.split 6 10 6 8 4 4 3 6 10 14 23 (Route.bc part1051) (Route.bc part1351))
private theorem part1353 : Route 6 14 19 15 17 44 17 :=
  (Route.split 6 14 9 10 7 8 8 9 21 23 17 (Route.bc part1349) (Route.bc part1352))
private theorem part1354 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part212 part212)
private theorem part1355 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 1 7 0 1 0 1 1 5 1 (Route.bc (Route.ab part2)) part569)
private theorem part1356 : Route 2 4 8 1 12 1 3 :=
  (Route.bc (Route.split 2 8 2 2 0 1 6 6 2 1 1 (Route.bc (Route.ab part1354)) (Route.bc (Route.ab part1355))))
private theorem part1357 : Route 2 6 8 1 18 1 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 6 12 2 3 1 (Route.bc (Route.ab part1354)) (Route.bc part1356)))
private theorem part1358 : Route 4 6 8 2 17 2 10 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 1 1 1 5 5 17 (Route.bc (Route.ab part1357)) (Route.bc (Route.ab part1357)))))
private theorem part1359 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part329)
private theorem part1360 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part1359)) (Route.bc part654)))
private theorem part1361 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 1 5 0 1 0 2 1 3 2 (Route.bc (Route.ab part14)) part1360)
private theorem part1362 : Route 2 3 7 1 2 5 2 :=
  (Route.split 2 3 1 6 0 1 0 2 1 4 2 (Route.bc (Route.ab part14)) part1361)
private theorem part1363 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 1 7 0 1 0 2 1 5 2 (Route.bc (Route.ab part14)) part1362)
private theorem part1364 : Route 2 5 8 1 3 6 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 1 2 2 2 6 (Route.bc part551) (Route.bc part1363)))
private theorem part1365 : Route 4 5 8 2 2 10 9 :=
  (Route.split 4 5 4 4 1 1 1 1 5 5 9 (Route.bc part60) (Route.bc part60))
private theorem part1366 : Route 5 6 8 3 16 1 13 :=
  (Route.bc (Route.split 5 8 2 4 1 2 6 10 4 9 1 (Route.bc (Route.ab part1364)) (Route.bc (Route.ab part1365))))
private theorem part1367 : Route 6 8 9 5 3 23 14 :=
  (Route.split 6 8 4 5 2 3 2 1 10 13 14 (Route.bc (Route.ab part1358)) (Route.bc (Route.ab part1366)))
private theorem part1368 : Route 6 6 8 3 3 16 15 :=
  (Route.bc (Route.split 6 8 2 4 1 2 1 2 5 10 16 (Route.bc (Route.ab part1357)) (Route.bc (Route.ab part1358))))
private theorem part1369 : Route 6 8 10 5 5 25 14 :=
  (Route.split 6 8 4 6 2 3 2 3 10 15 14 (Route.bc (Route.ab part1358)) (Route.bc part1368))
private theorem part1370 : Route 6 8 19 10 8 48 9 :=
  (Route.split 6 8 9 10 5 5 3 5 23 25 9 part1367 part1369)
private theorem part1371 : Route 6 14 19 17 15 41 16 :=
  (Route.bc (Route.split 6 19 6 8 7 10 7 8 7 9 41 (Route.bc part1065) (Route.bc part1370)))
private theorem part1372 : Route 12 14 19 32 0 85 33 :=
  (Route.ab (Route.bc (Route.split 14 19 6 6 15 17 44 41 17 16 0 (Route.bc (Route.ab part1353)) (Route.bc (Route.ab part1371)))))
private theorem part1373 : Route 2 6 7 2 3 4 4 :=
  (Route.bc (Route.split 2 7 2 4 1 1 1 2 1 3 4 (Route.bc part569) (Route.bc part570)))
private theorem part1374 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part14 part14)
private theorem part1375 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part1374) (Route.bc part1374)))
private theorem part1376 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part1022)) (Route.bc (Route.ab part1022))))
private theorem part1377 : Route 4 6 6 1 4 8 11 :=
  (Route.split 4 6 3 3 1 0 1 3 4 4 11 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part1376)))
private theorem part1378 : Route 4 6 7 1 4 10 11 :=
  (Route.split 4 6 1 6 0 1 0 4 2 8 11 (Route.bc (Route.ab part1375)) part1377)
private theorem part1379 : Route 6 6 7 3 2 14 15 :=
  (Route.ab (Route.bc (Route.split 6 7 2 4 2 1 4 10 4 11 2 (Route.bc (Route.ab part1373)) (Route.bc (Route.ab part1378)))))
private theorem part1380 : Route 6 7 11 5 4 28 12 :=
  (Route.split 6 7 5 6 2 3 2 2 13 15 12 (Route.bc (Route.ab part1112)) (Route.bc part1379))
private theorem part1381 : Route 6 7 19 9 8 47 8 :=
  (Route.split 6 7 8 11 4 5 4 4 19 28 8 part1111 part1380)
private theorem part1382 : Route 2 6 10 1 31 2 3 :=
  (Route.split 2 6 5 5 1 0 14 17 1 1 3 (Route.bc part1344) (Route.bc part750))
private theorem part1383 : Route 6 7 10 4 5 28 11 :=
  (Route.bc (Route.split 6 10 2 5 1 3 2 3 3 8 28 (Route.bc (Route.ab part1382)) (Route.bc (Route.ab part1215))))
private theorem part1384 : Route 6 7 19 8 9 53 7 :=
  (Route.split 6 7 9 10 4 4 4 5 25 28 7 part1124 part1383)
private theorem part1385 : Route 7 12 19 17 100 0 15 :=
  (Route.bc (Route.split 7 19 6 6 9 8 47 53 8 7 0 (Route.bc (Route.ab part1381)) (Route.bc (Route.ab part1384))))
private theorem part1386 : Route 12 14 19 34 0 83 30 :=
  (Route.bc (Route.split 12 19 7 7 17 17 0 0 15 15 83 (Route.bc (Route.ab part1385)) (Route.bc (Route.ab part1385))))
private theorem part1387 : Route 12 19 28 66 0 63 51 :=
  (Route.split 12 19 14 14 32 34 0 0 33 30 51 (Route.bc part1372) (Route.bc part1386))
private theorem part1388 : Route 12 28 38 129 0 106 0 :=
  (Route.split 12 28 19 19 63 66 0 0 55 51 0 (Route.bc part1343) (Route.bc part1387))
private theorem part1389 : Route 12 38 51 235 0 0 0 :=
  (Route.split 12 38 23 28 106 129 0 0 0 0 0 (Route.bc part1314) (Route.bc part1388))
theorem route_12_38_51 : Route 12 38 51 235 0 0 0 := part1389
private theorem part1390 : Route 2 4 11 1 4 8 3 :=
  (Route.split 2 4 5 6 0 1 2 2 4 4 3 part891 part615)
private theorem part1391 : Route 2 8 11 2 8 7 6 :=
  (Route.bc (Route.split 2 11 4 4 1 1 4 4 3 3 7 (Route.bc part1390) (Route.bc part1390)))
private theorem part1392 : Route 2 4 8 0 18 1 3 :=
  (Route.split 2 4 4 4 0 0 8 10 1 0 3 part12 part50)
private theorem part1393 : Route 4 5 8 1 3 17 6 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 2 3 3 17 (Route.bc (Route.ab part1392)) (Route.bc (Route.ab part1212))))
private theorem part1394 : Route 4 6 8 2 4 16 6 :=
  (Route.bc (Route.split 4 8 3 3 1 1 2 2 3 3 16 (Route.bc (Route.ab part1212)) (Route.bc (Route.ab part1212))))
private theorem part1395 : Route 4 8 11 3 7 12 15 :=
  (Route.split 4 8 5 6 1 2 3 4 6 6 15 (Route.bc part1393) (Route.bc part1394))
private theorem part1396 : Route 6 8 11 5 5 19 21 :=
  (Route.ab (Route.bc (Route.split 8 11 2 4 2 3 7 12 6 15 5 (Route.bc (Route.ab part1391)) (Route.bc (Route.ab part1395)))))
private theorem part1397 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part217)) (Route.bc part139))
private theorem part1398 : Route 3 5 8 1 4 6 8 :=
  (Route.split 3 5 4 4 0 1 3 1 3 3 8 (Route.bc part1397) (Route.bc part89))
private theorem part1399 : Route 3 5 11 1 5 9 8 :=
  (Route.split 3 5 3 8 0 1 1 4 3 6 8 (Route.bc part1258) part1398)
private theorem part1400 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part119 part32)
private theorem part1401 : Route 1 2 6 0 2 5 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 1 1 0 0 5 (Route.bc part1400) (Route.bc part1400)))
private theorem part1402 : Route 1 3 6 0 3 5 0 :=
  (Route.bc (Route.split 1 6 1 2 0 0 1 2 0 0 5 (Route.bc part1400) (Route.bc part1401)))
private theorem part1403 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part1402)) (Route.bc (Route.ab part1022)))))
private theorem part1404 : Route 3 6 7 1 4 5 10 :=
  (Route.split 3 6 3 4 0 1 3 1 2 3 10 (Route.bc part1403) (Route.bc part326))
private theorem part1405 : Route 3 6 11 2 5 8 9 :=
  (Route.split 3 6 4 7 1 1 1 4 3 5 9 (Route.bc part326) part1404)
private theorem part1406 : Route 3 11 11 3 10 7 17 :=
  (Route.bc (Route.split 3 11 5 6 1 2 5 5 8 9 7 (Route.bc part1399) (Route.bc part1405)))
private theorem part1407 : Route 3 4 11 1 4 15 4 :=
  (Route.split 3 4 5 6 1 0 2 2 6 9 4 part1155 part345)
private theorem part1408 : Route 3 11 11 3 10 11 13 :=
  (Route.split 3 11 4 7 1 2 4 6 4 7 13 (Route.bc part1407) (Route.bc part1237))
private theorem part1409 : Route 6 11 11 6 7 18 30 :=
  (Route.ab (Route.bc (Route.split 11 11 3 3 3 3 7 11 17 13 7 (Route.bc (Route.ab part1406)) (Route.bc (Route.ab part1408)))))
private theorem part1410 : Route 6 11 19 11 12 51 13 :=
  (Route.split 6 11 8 11 5 6 5 7 21 30 13 (Route.bc part1396) (Route.bc part1409))
private theorem part1411 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part21 part129)
private theorem part1412 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 1 10 0 1 0 3 1 7 2 (Route.bc (Route.ab part14)) part1299)
private theorem part1413 : Route 2 5 11 1 5 8 4 :=
  (Route.bc (Route.split 2 11 2 3 0 1 2 3 2 2 8 (Route.bc part1411) (Route.bc part1412)))
private theorem part1414 : Route 2 9 11 2 9 7 7 :=
  (Route.bc (Route.split 2 11 4 5 1 1 4 5 3 4 7 (Route.bc part1390) (Route.bc part1413)))
private theorem part1415 : Route 4 9 11 4 7 14 14 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 2 2 7 7 7 7 7 (Route.bc (Route.ab part1414)) (Route.bc (Route.ab part1414)))))
private theorem part1416 : Route 6 9 11 6 5 21 21 :=
  (Route.ab (Route.bc (Route.split 9 11 2 4 2 4 7 14 7 14 5 (Route.bc (Route.ab part1414)) (Route.bc (Route.ab part1415)))))
private theorem part1417 : Route 5 6 11 3 24 3 12 :=
  (Route.split 5 6 4 7 1 2 9 15 1 2 12 (Route.bc (Route.ab part663)) part1112)
private theorem part1418 : Route 6 10 11 6 6 21 24 :=
  (Route.bc (Route.split 6 11 5 5 3 3 3 3 12 12 21 (Route.bc (Route.ab part1417)) (Route.bc (Route.ab part1417))))
private theorem part1419 : Route 6 11 19 12 11 45 15 :=
  (Route.split 6 11 9 10 6 6 5 6 21 24 15 (Route.bc part1416) (Route.bc part1418))
private theorem part1420 : Route 11 12 19 23 96 0 28 :=
  (Route.bc (Route.split 11 19 6 6 11 12 51 45 13 15 0 (Route.bc (Route.ab part1410)) (Route.bc (Route.ab part1419))))
private theorem part1421 : Route 5 5 6 2 9 13 2 :=
  (Route.split 5 5 3 3 1 1 5 4 6 7 2 (Route.bc (Route.ab part1151)) (Route.bc (Route.ab part1081)))
private theorem part1422 : Route 1 3 6 0 10 3 0 :=
  (Route.split 1 3 3 3 0 0 6 4 1 2 0 (Route.bc part102) (Route.bc part892))
private theorem part1423 : Route 1 5 6 0 16 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 10 0 0 3 (Route.bc part101) (Route.bc part1422)))
private theorem part1424 : Route 4 5 6 1 15 7 2 :=
  (Route.split 4 5 3 3 0 1 9 6 3 4 2 (Route.bc (Route.ab part1397)) (Route.bc (Route.ab part1155)))
private theorem part1425 : Route 5 5 6 1 10 15 2 :=
  (Route.bc (Route.split 5 6 1 4 0 1 3 7 0 2 15 (Route.bc (Route.ab part1423)) (Route.bc (Route.ab part1424))))
private theorem part1426 : Route 5 6 10 3 28 4 8 :=
  (Route.split 5 6 5 5 2 1 13 15 2 2 8 (Route.bc (Route.ab part1421)) (Route.bc (Route.ab part1425)))
private theorem part1427 : Route 6 10 11 7 7 18 24 :=
  (Route.split 6 10 5 6 3 4 4 3 8 10 24 (Route.bc (Route.ab part1426)) (Route.bc part1051))
private theorem part1428 : Route 4 5 10 2 4 18 6 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 9 9 3 3 4 (Route.bc (Route.ab part1206)) (Route.bc (Route.ab part1206)))))
private theorem part1429 : Route 5 6 10 3 27 3 9 :=
  (Route.bc (Route.split 5 10 2 4 1 2 9 18 3 6 3 (Route.bc (Route.ab part1206)) (Route.bc (Route.ab part1428))))
private theorem part1430 : Route 6 6 10 4 4 26 10 :=
  (Route.split 6 6 5 5 2 2 2 2 13 13 10 (Route.bc (Route.ab part1045)) (Route.bc (Route.ab part1045)))
private theorem part1431 : Route 6 10 11 7 7 19 23 :=
  (Route.split 6 10 5 6 3 4 3 4 9 10 23 (Route.bc (Route.ab part1429)) (Route.bc part1430))
private theorem part1432 : Route 10 11 12 14 37 47 0 :=
  (Route.split 10 11 6 6 7 7 18 19 24 23 0 (Route.bc (Route.ab part1427)) (Route.bc (Route.ab part1431)))
private theorem part1433 : Route 11 12 20 28 94 0 23 :=
  (Route.split 11 12 10 10 14 14 47 47 0 0 23 (Route.bc (Route.ab part1432)) (Route.bc (Route.ab part1432)))
private theorem part1434 : Route 11 12 39 51 190 0 0 :=
  (Route.split 11 12 19 20 23 28 96 94 0 0 0 part1420 part1433)
private theorem part1435 : Route 12 22 39 102 0 139 0 :=
  (Route.bc (Route.split 12 39 11 11 51 51 0 0 0 0 139 (Route.bc (Route.ab part1434)) (Route.bc (Route.ab part1434))))
private theorem part1436 : Route 6 8 8 4 4 15 20 :=
  (Route.bc (Route.split 6 8 4 4 2 2 2 2 10 10 15 (Route.bc (Route.ab part1358)) (Route.bc (Route.ab part1358))))
private theorem part1437 : Route 8 8 12 8 29 41 0 :=
  (Route.split 8 8 6 6 4 4 15 14 20 21 0 (Route.bc (Route.ab part1436)) (Route.bc (Route.ab part1075)))
private theorem part1438 : Route 8 12 16 16 58 0 33 :=
  (Route.split 8 12 8 8 8 8 29 29 0 0 33 (Route.bc part1437) (Route.bc part1437))
private theorem part1439 : Route 4 6 16 4 30 4 9 :=
  (Route.split 4 6 8 8 2 2 15 15 2 2 9 part1218 part1218)
private theorem part1440 : Route 2 6 7 1 22 1 3 :=
  (Route.split 2 6 1 6 0 1 4 18 0 1 3 (Route.bc (Route.ab part1057)) part1220)
private theorem part1441 : Route 4 6 7 2 21 2 6 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 1 1 3 3 21 (Route.bc (Route.ab part1440)) (Route.bc (Route.ab part1440)))))
private theorem part1442 : Route 6 7 8 4 4 12 19 :=
  (Route.split 6 7 4 4 2 2 2 2 6 6 19 (Route.bc (Route.ab part1441)) (Route.bc (Route.ab part1441)))
private theorem part1443 : Route 3 6 6 0 14 2 9 :=
  (Route.split 3 6 3 3 0 0 7 7 1 1 9 (Route.bc part110) (Route.bc part110))
private theorem part1444 : Route 4 6 6 1 13 0 13 :=
  (Route.split 4 6 2 4 0 1 5 8 0 0 13 (Route.bc (Route.ab part1069)) (Route.bc part1070))
private theorem part1445 : Route 6 6 7 1 2 22 13 :=
  (Route.split 6 6 3 4 0 1 2 0 9 13 13 (Route.bc (Route.ab part1443)) (Route.bc (Route.ab part1444)))
private theorem part1446 : Route 6 7 8 2 3 16 21 :=
  (Route.split 6 7 2 6 1 1 1 2 3 13 21 (Route.bc (Route.ab part1440)) (Route.bc part1445))
private theorem part1447 : Route 6 7 16 6 7 28 17 :=
  (Route.split 6 7 8 8 4 2 4 3 12 16 17 part1442 part1446)
private theorem part1448 : Route 6 11 16 10 11 24 26 :=
  (Route.bc (Route.split 6 16 4 7 4 6 4 7 9 17 24 (Route.bc (Route.ab part1439)) (Route.bc part1447)))
private theorem part1449 : Route 5 6 6 2 12 3 12 :=
  (Route.bc (Route.split 5 6 3 3 1 1 6 6 6 6 3 (Route.bc (Route.ab part1233)) (Route.bc (Route.ab part1233))))
private theorem part1450 : Route 4 5 10 2 4 16 7 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 7 9 4 3 4 (Route.bc (Route.ab part1300)) (Route.bc (Route.ab part1206)))))
private theorem part1451 : Route 5 6 10 3 23 3 11 :=
  (Route.bc (Route.split 5 10 2 4 1 2 7 16 4 7 3 (Route.bc (Route.ab part1300)) (Route.bc (Route.ab part1450))))
private theorem part1452 : Route 5 6 16 5 35 6 9 :=
  (Route.split 5 6 6 10 2 3 12 23 3 3 9 part1449 part1451)
private theorem part1453 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 2 8 0 1 3 9 0 1 2 (Route.bc part10) part555)
private theorem part1454 : Route 3 4 10 2 2 11 4 :=
  (Route.bc (Route.split 3 10 2 2 1 1 1 1 2 2 11 (Route.bc (Route.ab part1453)) (Route.bc (Route.ab part1453))))
private theorem part1455 : Route 3 6 10 3 3 10 6 :=
  (Route.bc (Route.split 3 10 2 4 1 2 1 2 2 4 10 (Route.bc (Route.ab part1453)) (Route.bc part1454)))
private theorem part1456 : Route 3 6 12 3 5 12 6 :=
  (Route.split 3 6 2 10 0 3 2 3 2 10 6 (Route.bc (Route.ab part344)) part1455)
private theorem part1457 : Route 3 6 16 3 7 17 6 :=
  (Route.split 3 6 4 12 0 3 2 5 5 12 6 (Route.bc part345) part1456)
private theorem part1458 : Route 6 6 16 6 4 34 12 :=
  (Route.ab (Route.bc (Route.split 6 16 3 3 3 3 17 17 6 6 4 (Route.bc (Route.ab part1457)) (Route.bc (Route.ab part1457)))))
private theorem part1459 : Route 6 11 16 11 10 29 21 :=
  (Route.bc (Route.split 6 16 5 6 5 6 6 4 9 12 29 (Route.bc (Route.ab part1452)) (Route.bc part1458)))
private theorem part1460 : Route 11 12 16 21 53 0 47 :=
  (Route.bc (Route.split 11 16 6 6 10 11 24 29 26 21 0 (Route.bc (Route.ab part1448)) (Route.bc (Route.ab part1459))))
private theorem part1461 : Route 12 16 19 37 0 80 37 :=
  (Route.split 12 16 8 11 16 21 0 0 33 47 37 (Route.bc (Route.ab part1438)) (Route.bc (Route.ab part1460)))
private theorem part1462 : Route 12 19 30 69 0 70 48 :=
  (Route.split 12 19 14 16 32 37 0 0 33 37 48 (Route.bc part1372) (Route.bc part1461))
private theorem part1463 : Route 5 10 12 6 56 17 0 :=
  (Route.bc (Route.split 5 12 5 5 3 3 28 28 0 0 17 (Route.bc (Route.ab part1337)) (Route.bc (Route.ab part1337))))
private theorem part1464 : Route 5 5 12 1 23 33 0 :=
  (Route.split 5 5 5 7 0 1 10 13 14 19 0 (Route.bc (Route.ab part92)) part379)
private theorem part1465 : Route 5 5 6 2 10 12 2 :=
  (Route.split 5 5 3 3 1 1 5 5 6 6 2 (Route.bc (Route.ab part1151)) (Route.bc (Route.ab part1151)))
private theorem part1466 : Route 5 5 12 4 20 24 0 :=
  (Route.split 5 5 6 6 2 2 10 10 12 12 0 part1465 part1465)
private theorem part1467 : Route 5 10 12 5 57 19 0 :=
  (Route.bc (Route.split 5 12 5 5 1 4 33 24 0 0 19 (Route.bc (Route.ab part1464)) (Route.bc (Route.ab part1466))))
private theorem part1468 : Route 10 10 12 11 36 51 0 :=
  (Route.bc (Route.split 10 12 5 5 5 6 19 17 0 0 51 (Route.bc (Route.ab part1467)) (Route.bc (Route.ab part1463))))
private theorem part1469 : Route 10 12 15 17 53 0 45 :=
  (Route.split 10 12 5 10 6 11 17 36 0 0 45 (Route.bc (Route.ab part1463)) (Route.bc part1468))
private theorem part1470 : Route 10 12 30 35 104 0 27 :=
  (Route.split 10 12 15 15 17 18 53 51 0 0 27 part1469 part1341)
private theorem part1471 : Route 12 20 30 70 0 69 54 :=
  (Route.bc (Route.split 12 30 10 10 35 35 0 0 27 27 69 (Route.bc (Route.ab part1470)) (Route.bc (Route.ab part1470))))
private theorem part1472 : Route 12 30 39 139 0 102 0 :=
  (Route.split 12 30 19 20 69 70 0 0 48 54 0 (Route.bc part1462) (Route.bc part1471))
private theorem part1473 : Route 12 39 52 241 0 0 0 :=
  (Route.split 12 39 22 30 102 139 0 0 0 0 0 (Route.bc part1435) (Route.bc part1472))
theorem route_12_39_52 : Route 12 39 52 241 0 0 0 := part1473
private theorem part1474 : Route 3 4 12 1 25 13 0 :=
  (Route.split 3 4 6 6 0 1 14 11 6 7 0 part1197 part236)
private theorem part1475 : Route 3 5 12 2 28 12 0 :=
  (Route.split 3 5 6 6 1 1 14 14 6 6 0 part111 part111)
private theorem part1476 : Route 3 9 12 3 53 11 0 :=
  (Route.bc (Route.split 3 12 4 5 1 2 25 28 0 0 11 (Route.bc part1474) (Route.bc part1475)))
private theorem part1477 : Route 3 10 12 4 56 10 0 :=
  (Route.bc (Route.split 3 12 5 5 2 2 28 28 0 0 10 (Route.bc part1475) (Route.bc part1475)))
private theorem part1478 : Route 3 12 19 7 109 0 7 :=
  (Route.split 3 12 9 10 3 4 53 56 0 0 7 (Route.bc part1476) (Route.bc part1477))
private theorem part1479 : Route 3 3 6 1 6 9 0 :=
  (Route.split 3 3 3 3 1 0 3 3 4 5 0 (Route.bc (Route.ab part1086)) (Route.bc (Route.ab part40)))
private theorem part1480 : Route 3 3 12 1 13 18 0 :=
  (Route.split 3 3 6 6 0 1 7 6 9 9 0 part110 part1479)
private theorem part1481 : Route 3 7 12 2 43 12 0 :=
  (Route.bc (Route.split 3 12 3 4 1 1 18 25 0 0 12 (Route.bc (Route.ab part1480)) (Route.bc part1474)))
private theorem part1482 : Route 3 12 12 4 71 0 10 :=
  (Route.split 3 12 5 7 2 2 28 43 0 0 10 (Route.bc part1475) (Route.bc part1481))
private theorem part1483 : Route 3 12 21 7 124 0 7 :=
  (Route.split 3 12 9 12 3 4 53 71 0 0 7 (Route.bc part1476) part1482)
private theorem part1484 : Route 3 12 40 14 233 0 0 :=
  (Route.split 3 12 19 21 7 7 109 124 0 0 0 part1478 part1483)
private theorem part1485 : Route 2 6 10 1 6 7 5 :=
  (Route.split 2 6 5 5 0 1 3 3 4 3 5 (Route.bc part1172) (Route.bc part1034))
private theorem part1486 : Route 4 6 10 2 5 19 7 :=
  (Route.split 4 6 4 6 1 1 1 4 8 11 7 (Route.bc part1268) (Route.bc part1377))
private theorem part1487 : Route 6 6 10 3 4 26 12 :=
  (Route.ab (Route.bc (Route.split 6 10 2 4 1 2 7 19 5 7 4 (Route.bc (Route.ab part1485)) (Route.bc (Route.ab part1486)))))
private theorem part1488 : Route 6 10 12 6 8 24 23 :=
  (Route.split 6 10 6 6 3 3 4 4 12 12 23 (Route.bc part1487) (Route.bc part1487))
private theorem part1489 : Route 6 10 24 12 16 48 17 :=
  (Route.split 6 10 12 12 6 6 8 8 24 24 17 part1488 part1488)
private theorem part1490 : Route 5 6 9 2 21 2 13 :=
  (Route.split 5 6 4 5 1 1 9 12 1 1 13 (Route.bc (Route.ab part663)) (Route.bc part112))
private theorem part1491 : Route 5 6 14 3 33 3 12 :=
  (Route.split 5 6 5 9 1 2 12 21 1 2 12 (Route.bc part112) part1490)
private theorem part1492 : Route 5 6 9 3 21 2 11 :=
  (Route.split 5 6 4 5 1 2 11 10 0 2 11 (Route.bc (Route.ab part237)) (Route.bc part1465))
private theorem part1493 : Route 5 6 14 5 31 4 9 :=
  (Route.split 5 6 5 9 2 3 10 21 2 2 9 (Route.bc part1465) part1492)
private theorem part1494 : Route 6 10 14 8 7 28 21 :=
  (Route.bc (Route.split 6 14 5 5 3 5 3 4 12 9 28 (Route.bc (Route.ab part1491)) (Route.bc (Route.ab part1493))))
private theorem part1495 : Route 6 10 26 14 15 52 15 :=
  (Route.split 6 10 12 14 6 8 8 7 24 28 15 part1488 part1494)
private theorem part1496 : Route 6 10 50 26 31 100 3 :=
  (Route.split 6 10 24 26 12 14 16 15 48 52 3 part1489 part1495)
private theorem part1497 : Route 2 2 12 1 3 8 1 :=
  (Route.split 2 2 6 6 1 0 1 2 4 4 1 part614 part611)
private theorem part1498 : Route 2 2 12 0 3 9 2 :=
  (Route.split 2 2 6 6 0 0 2 1 4 5 2 part611 part129)
private theorem part1499 : Route 2 4 12 1 6 8 3 :=
  (Route.bc (Route.split 2 12 2 2 1 0 3 3 1 2 8 (Route.bc part1497) (Route.bc part1498)))
private theorem part1500 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part700)))
private theorem part1501 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part831) (Route.bc part831))
private theorem part1502 : Route 2 4 4 0 4 0 6 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 0 3 3 4 (Route.bc (Route.ab part1501)) (Route.bc (Route.ab part1501)))))
private theorem part1503 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part1501))) (Route.bc (Route.ab part1501)))))
private theorem part1504 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part1502)) (Route.bc (Route.ab part1503))))
private theorem part1505 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part1500)) part1504)
private theorem part1506 : Route 4 4 12 2 5 13 7 :=
  (Route.split 4 4 6 6 1 1 2 3 7 6 7 part1319 part1505)
private theorem part1507 : Route 4 6 12 3 21 4 10 :=
  (Route.bc (Route.split 4 12 2 4 1 2 8 13 3 7 4 (Route.bc (Route.ab part1499)) (Route.bc (Route.ab part1506))))
private theorem part1508 : Route 4 6 6 2 11 1 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 4 7 3 8 1 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part1319))))
private theorem part1509 : Route 4 6 12 3 24 2 10 :=
  (Route.split 4 6 6 6 2 1 11 13 1 1 10 part1508 part1269)
private theorem part1510 : Route 4 6 24 6 45 6 7 :=
  (Route.split 4 6 12 12 3 3 21 24 4 2 7 part1507 part1509)
private theorem part1511 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part1077)) (Route.bc (Route.ab part1077)))))
private theorem part1512 : Route 3 4 5 2 1 3 5 :=
  (Route.split 3 4 1 4 1 1 0 1 0 3 5 (Route.bc (Route.ab part833)) part572)
private theorem part1513 : Route 3 5 6 2 1 9 3 :=
  (Route.split 3 5 2 4 0 2 0 1 4 5 3 (Route.bc (Route.ab part1511)) (Route.bc part1512))
private theorem part1514 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part47)) (Route.bc part662))
private theorem part1515 : Route 5 6 6 2 18 1 9 :=
  (Route.bc (Route.split 5 6 3 3 2 0 9 9 3 6 1 (Route.bc (Route.ab part1513)) (Route.bc (Route.ab part1514))))
private theorem part1516 : Route 3 5 6 1 3 9 4 :=
  (Route.split 3 5 1 5 0 1 0 3 2 7 4 (Route.bc (Route.ab part1077)) (Route.bc part1081))
private theorem part1517 : Route 5 6 6 2 18 2 8 :=
  (Route.bc (Route.split 5 6 3 3 1 1 9 9 4 4 2 (Route.bc (Route.ab part1516)) (Route.bc (Route.ab part1516))))
private theorem part1518 : Route 6 6 10 4 3 17 16 :=
  (Route.split 6 6 5 5 2 2 1 2 9 8 16 (Route.bc (Route.ab part1515)) (Route.bc (Route.ab part1517)))
private theorem part1519 : Route 6 6 9 3 3 16 17 :=
  (Route.split 6 6 4 5 1 2 1 2 8 8 17 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part1517)))
private theorem part1520 : Route 6 6 14 5 4 25 15 :=
  (Route.split 6 6 5 9 2 3 1 3 9 16 15 (Route.bc (Route.ab part1515)) part1519)
private theorem part1521 : Route 6 6 24 9 7 42 11 :=
  (Route.split 6 6 10 14 4 5 3 4 17 25 11 part1518 part1520)
private theorem part1522 : Route 6 10 24 15 13 36 18 :=
  (Route.bc (Route.split 6 24 4 6 6 9 6 7 7 11 36 (Route.bc (Route.ab part1510)) (Route.bc part1521)))
private theorem part1523 : Route 4 6 12 4 22 2 9 :=
  (Route.split 4 6 6 6 2 2 11 11 1 1 9 part1508 part1508)
private theorem part1524 : Route 2 4 6 0 3 6 3 :=
  (Route.split 2 4 2 4 0 0 1 2 2 4 3 (Route.bc part212) (Route.bc part765))
private theorem part1525 : Route 2 4 6 1 13 0 2 :=
  (Route.split 2 4 2 4 0 1 5 8 0 0 2 (Route.bc (Route.ab part11)) part1500)
private theorem part1526 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part832) (Route.bc part832))
private theorem part1527 : Route 4 4 6 1 2 13 4 :=
  (Route.bc (Route.split 4 6 2 2 1 0 0 2 2 2 13 (Route.bc (Route.ab part1525)) (Route.bc (Route.ab part1526))))
private theorem part1528 : Route 4 6 6 1 19 2 7 :=
  (Route.bc (Route.split 4 6 2 4 0 1 6 13 3 4 2 (Route.bc (Route.ab part1524)) (Route.bc (Route.ab part1527))))
private theorem part1529 : Route 6 6 8 2 3 15 18 :=
  (Route.split 6 6 4 4 1 1 2 1 7 8 18 (Route.bc (Route.ab part1528)) (Route.bc (Route.ab part346)))
private theorem part1530 : Route 6 6 12 3 4 23 17 :=
  (Route.split 6 6 4 8 1 2 1 3 8 15 17 (Route.bc (Route.ab part346)) part1529)
private theorem part1531 : Route 6 10 12 7 6 19 26 :=
  (Route.bc (Route.split 6 12 4 6 4 3 2 4 9 17 19 (Route.bc (Route.ab part1523)) (Route.bc part1530)))
private theorem part1532 : Route 4 6 14 4 26 3 9 :=
  (Route.split 4 6 6 8 2 2 11 15 1 2 9 part1508 part1218)
private theorem part1533 : Route 6 10 14 9 7 21 24 :=
  (Route.bc (Route.split 6 14 4 6 4 5 3 4 9 15 21 (Route.bc (Route.ab part1532)) (Route.bc part1520)))
private theorem part1534 : Route 6 10 26 16 13 40 17 :=
  (Route.split 6 10 12 14 7 9 6 7 19 21 17 part1531 part1533)
private theorem part1535 : Route 6 10 50 31 26 76 2 :=
  (Route.split 6 10 24 26 15 16 13 13 36 40 2 part1522 part1534)
private theorem part1536 : Route 10 12 50 57 176 0 5 :=
  (Route.bc (Route.split 10 50 6 6 26 31 100 76 3 2 0 (Route.bc (Route.ab part1496)) (Route.bc (Route.ab part1535))))
private theorem part1537 : Route 12 20 50 114 0 119 10 :=
  (Route.bc (Route.split 12 50 10 10 57 57 0 0 5 5 119 (Route.bc (Route.ab part1536)) (Route.bc (Route.ab part1536))))
private theorem part1538 : Route 2 2 10 1 2 7 1 :=
  (Route.split 2 2 5 5 1 0 1 1 3 4 1 part654 part21)
private theorem part1539 : Route 2 2 15 1 3 11 1 :=
  (Route.split 2 2 5 10 0 1 1 2 4 7 1 part21 part1538)
private theorem part1540 : Route 2 2 25 1 5 19 1 :=
  (Route.split 2 2 10 15 0 1 2 3 8 11 1 part1296 part1539)
private theorem part1541 : Route 2 4 25 2 10 18 2 :=
  (Route.bc (Route.split 2 25 2 2 1 1 5 5 1 1 18 (Route.bc part1540) (Route.bc part1540)))
private theorem part1542 : Route 2 6 25 3 15 17 3 :=
  (Route.bc (Route.split 2 25 2 4 1 2 5 10 1 2 17 (Route.bc part1540) (Route.bc part1541)))
private theorem part1543 : Route 2 10 25 5 25 15 5 :=
  (Route.bc (Route.split 2 25 4 6 2 3 10 15 2 3 15 (Route.bc part1541) (Route.bc part1542)))
private theorem part1544 : Route 2 20 25 10 50 10 10 :=
  (Route.bc (Route.split 2 25 10 10 5 5 25 25 5 5 10 (Route.bc part1543) (Route.bc part1543)))
private theorem part1545 : Route 2 2 12 0 2 10 2 :=
  (Route.split 2 2 6 6 0 0 1 1 5 5 2 part129 part129)
private theorem part1546 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 4 8 0 1 0 3 4 5 2 part671 part1297)
private theorem part1547 : Route 2 5 12 1 5 9 4 :=
  (Route.bc (Route.split 2 12 2 3 0 1 2 3 2 2 9 (Route.bc part1545) (Route.bc part1546)))
private theorem part1548 : Route 2 10 12 2 10 8 8 :=
  (Route.bc (Route.split 2 12 5 5 1 1 5 5 4 4 8 (Route.bc part1547) (Route.bc part1547)))
private theorem part1549 : Route 2 6 10 1 5 9 4 :=
  (Route.split 2 6 4 6 0 1 2 3 4 5 4 (Route.bc part338) (Route.bc part616))
private theorem part1550 : Route 2 5 7 0 5 5 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 2 3 2 3 5 (Route.bc part1038) (Route.bc part218)))
private theorem part1551 : Route 2 7 10 1 10 9 4 :=
  (Route.split 2 7 5 5 1 0 5 5 4 5 4 (Route.bc part1121) (Route.bc part1550))
private theorem part1552 : Route 2 10 13 2 15 8 8 :=
  (Route.split 2 10 6 7 1 1 5 10 4 4 8 (Route.bc part1549) (Route.bc part1551))
private theorem part1553 : Route 2 10 25 4 25 16 6 :=
  (Route.split 2 10 12 13 2 2 10 15 8 8 6 part1548 part1552)
private theorem part1554 : Route 2 20 25 9 50 11 11 :=
  (Route.bc (Route.split 2 25 10 10 4 5 25 25 6 5 11 (Route.bc part1553) (Route.bc part1543)))
private theorem part1555 : Route 2 20 50 19 100 21 1 :=
  (Route.split 2 20 25 25 10 9 50 50 10 11 1 part1544 part1554)
private theorem part1556 : Route 4 20 50 38 81 42 2 :=
  (Route.ab (Route.bc (Route.split 20 50 2 2 19 19 21 21 1 1 81 (Route.bc (Route.ab part1555)) (Route.bc (Route.ab part1555)))))
private theorem part1557 : Route 6 20 50 57 62 63 3 :=
  (Route.ab (Route.bc (Route.split 20 50 2 4 19 38 21 42 1 2 62 (Route.bc (Route.ab part1555)) (Route.bc (Route.ab part1556)))))
private theorem part1558 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part39 part39)
private theorem part1559 : Route 2 6 6 1 12 1 5 :=
  (Route.bc (Route.split 2 6 3 3 0 1 6 6 3 2 1 (Route.bc part1558) (Route.bc part1129)))
private theorem part1560 : Route 4 6 6 2 11 2 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 5 5 11 (Route.bc (Route.ab part1559)) (Route.bc (Route.ab part1559)))))
private theorem part1561 : Route 6 6 6 3 3 10 15 :=
  (Route.bc (Route.split 6 6 2 4 1 2 1 2 5 10 10 (Route.bc (Route.ab part1559)) (Route.bc (Route.ab part1560))))
private theorem part1562 : Route 6 6 10 5 4 26 8 :=
  (Route.split 6 6 4 6 2 3 1 3 11 15 8 (Route.bc (Route.ab part1508)) (Route.bc part1561))
private theorem part1563 : Route 6 10 12 9 7 18 22 :=
  (Route.split 6 10 6 6 4 5 3 4 10 8 22 (Route.bc part1051) (Route.bc part1562))
private theorem part1564 : Route 3 6 6 0 4 6 10 :=
  (Route.bc (Route.split 3 6 3 3 0 0 2 2 5 5 6 (Route.bc part41) (Route.bc part41)))
private theorem part1565 : Route 3 6 12 0 8 12 10 :=
  (Route.split 3 6 6 6 0 0 4 4 6 6 10 part1564 part1564)
private theorem part1566 : Route 6 6 12 3 5 24 16 :=
  (Route.ab (Route.bc (Route.split 6 12 3 3 0 3 12 12 10 6 5 (Route.bc (Route.ab part1565)) (Route.bc (Route.ab part1456)))))
private theorem part1567 : Route 6 10 12 6 7 21 26 :=
  (Route.bc (Route.split 6 12 4 6 3 3 2 5 10 16 21 (Route.bc (Route.ab part1509)) (Route.bc part1566)))
private theorem part1568 : Route 6 12 20 15 14 48 12 :=
  (Route.split 6 12 10 10 9 6 7 7 22 26 12 (Route.bc part1563) (Route.bc part1567))
private theorem part1569 : Route 6 20 24 30 28 24 33 :=
  (Route.split 6 20 12 12 15 15 14 14 12 12 33 (Route.bc part1568) (Route.bc part1568))
private theorem part1570 : Route 6 6 10 4 2 28 10 :=
  (Route.split 6 6 5 5 2 2 1 1 14 14 10 (Route.bc (Route.ab part1050)) (Route.bc (Route.ab part1050)))
private theorem part1571 : Route 6 8 10 5 4 27 13 :=
  (Route.bc (Route.split 6 10 3 5 2 3 1 3 5 8 27 (Route.bc (Route.ab part1018)) (Route.bc (Route.ab part1215))))
private theorem part1572 : Route 6 10 14 9 6 23 23 :=
  (Route.split 6 10 6 8 4 5 2 4 10 13 23 (Route.bc part1570) (Route.bc part1571))
private theorem part1573 : Route 6 14 20 17 15 46 15 :=
  (Route.split 6 14 10 10 9 8 6 9 23 23 15 (Route.bc part1572) (Route.bc part1352))
private theorem part1574 : Route 6 20 26 32 29 27 31 :=
  (Route.split 6 20 12 14 15 17 14 15 12 15 31 (Route.bc part1568) (Route.bc part1573))
private theorem part1575 : Route 6 20 50 62 57 51 1 :=
  (Route.split 6 20 24 26 30 32 28 29 24 27 1 part1569 part1574)
private theorem part1576 : Route 12 20 50 119 0 114 4 :=
  (Route.ab (Route.bc (Route.split 20 50 6 6 57 62 63 51 3 1 0 (Route.bc (Route.ab part1557)) (Route.bc (Route.ab part1575)))))
private theorem part1577 : Route 12 40 50 233 0 0 14 :=
  (Route.bc (Route.split 12 50 20 20 114 119 0 0 10 4 0 (Route.bc part1537) (Route.bc part1576)))
private theorem part1578 : Route 12 40 53 247 0 0 0 :=
  (Route.split 12 40 3 50 14 233 0 0 0 0 0 (Route.bc (Route.ab part1484)) part1577)
theorem route_12_40_53 : Route 12 40 53 247 0 0 0 := part1578

end RectangularH3.SplitRoute26
