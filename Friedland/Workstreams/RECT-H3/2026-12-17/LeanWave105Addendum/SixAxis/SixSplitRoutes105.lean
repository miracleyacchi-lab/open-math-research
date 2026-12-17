import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part1 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part0) (Route.bc part0))
private theorem part2 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part3 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part2) (Route.ab (Route.bc part2)))
private theorem part4 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part2) part3)
private theorem part5 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4))))
private theorem part6 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part7 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part8 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part2 part7)
private theorem part9 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part8) (Route.bc part3))
private theorem part10 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part3) (Route.bc part3))
private theorem part11 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab (Route.bc part10))))
private theorem part12 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 1 0 0 1 0 1 1 (Route.bc (Route.ab part9)) part11)
private theorem part13 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part6)) (Route.bc part12))
private theorem part14 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part1)) (Route.bc (Route.ab part13)))
private theorem part15 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part1)) part14)
private theorem part16 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part2 part8)
private theorem part17 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part4)) (Route.bc part16)))
private theorem part18 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part17)) (Route.bc part0))
private theorem part19 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part0) part18)
private theorem part20 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part4) (Route.bc part4)))
private theorem part21 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part4) (Route.bc part20))
private theorem part22 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab (Route.bc part21))))))
private theorem part23 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part6)) part22)
private theorem part24 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part19))))
private theorem part25 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part19)) (Route.bc part24))
private theorem part26 : Route 3 6 9 3 3 10 5 :=
  (Route.split 3 6 4 5 1 2 1 2 5 5 5 (Route.bc part15) (Route.bc part25))
private theorem part27 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part4)) (Route.bc part5))
private theorem part28 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27)))))
private theorem part29 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part20)) (Route.bc part12))
private theorem part30 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part28 part29)
private theorem part31 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 3 6 0 1 6 9 0 1 1 part28 part30)
private theorem part32 : Route 3 4 9 2 2 14 2 :=
  (Route.bc (Route.split 3 9 2 2 1 1 1 1 1 1 14 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part33 : Route 3 6 9 3 3 13 3 :=
  (Route.bc (Route.split 3 9 2 4 1 2 1 2 1 2 13 (Route.bc (Route.ab part31)) (Route.bc part32)))
private theorem part34 : Route 6 6 9 6 0 23 8 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 3 10 13 5 3 0 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part27)) (Route.bc (Route.ab (Route.bc part27))))))
private theorem part36 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part35)))
private theorem part37 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28)))
private theorem part38 : Route 3 3 7 0 1 6 6 :=
  (Route.split 3 3 3 4 0 0 1 0 2 4 6 part36 part37)
private theorem part39 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part4)) (Route.bc part17))
private theorem part40 : Route 1 3 6 1 10 0 0 :=
  (Route.split 1 3 3 3 0 1 6 4 0 0 0 part27 part39)
private theorem part41 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part42 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part2) part41)
private theorem part43 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 1 0 2 3 0 part4 part42)
private theorem part44 : Route 1 2 6 0 2 5 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 1 1 0 0 5 (Route.bc part43) (Route.bc part43)))
private theorem part45 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part42) (Route.bc part42)))
private theorem part46 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part42) (Route.bc part45))
private theorem part47 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part46) (Route.bc part21))
private theorem part48 : Route 1 5 6 0 5 5 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 2 3 0 0 5 (Route.bc part44) (Route.bc part47)))
private theorem part49 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part3) part10)
private theorem part50 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part17))))
private theorem part51 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 0 1 1 0 1 2 1 part11 part50)
private theorem part52 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))
private theorem part53 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part10)) part11)
private theorem part54 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part52 part53)
private theorem part55 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part51) (Route.bc part54)))
private theorem part56 : Route 2 5 6 2 3 4 2 :=
  (Route.split 2 5 2 4 1 1 1 2 1 3 2 (Route.bc part51) (Route.bc part55))
private theorem part57 : Route 3 5 6 2 3 9 2 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 2 5 4 0 2 3 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part56)))))
private theorem part58 : Route 3 6 6 3 3 2 8 :=
  (Route.split 3 6 1 5 1 2 0 3 0 2 8 (Route.bc (Route.ab part40)) (Route.bc part57))
private theorem part59 : Route 3 6 7 4 3 2 7 :=
  (Route.split 3 6 1 6 1 3 0 3 0 2 7 (Route.bc (Route.ab part40)) part58)
private theorem part60 : Route 3 7 9 4 4 13 2 :=
  (Route.split 3 7 3 6 0 4 1 3 6 7 2 (Route.bc part38) (Route.bc part59))
private theorem part61 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part62 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part2 part61)
private theorem part63 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part2 part62)
private theorem part64 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part63) (Route.bc (Route.ab part4))))
private theorem part65 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part64)))))
private theorem part66 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part65) (Route.bc part0))
private theorem part67 : Route 2 3 9 1 11 1 2 :=
  (Route.split 2 3 4 5 0 1 5 6 1 0 2 part66 part19)
private theorem part68 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part69 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part49)) (Route.bc part0))
private theorem part70 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part0) part69)
private theorem part71 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part22))))
private theorem part72 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part18)) part71)
private theorem part73 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part70)) (Route.bc part72)))
private theorem part74 : Route 3 5 9 3 3 9 4 :=
  (Route.split 3 5 4 5 2 1 0 3 4 5 4 (Route.bc part68) part73)
private theorem part75 : Route 3 7 9 4 4 8 6 :=
  (Route.bc (Route.split 3 9 2 5 1 3 1 3 2 4 8 (Route.bc (Route.ab part67)) (Route.bc part74)))
private theorem part76 : Route 6 7 9 8 0 21 8 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 4 4 13 8 2 6 0 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part75)))))
private theorem part77 : Route 6 9 13 14 0 16 15 :=
  (Route.split 6 9 6 7 6 8 0 0 8 8 15 (Route.bc part34) (Route.bc part76))
private theorem part78 : Route 3 5 13 5 3 13 2 :=
  (Route.split 3 5 4 9 2 3 0 3 4 9 2 (Route.bc part68) part74)
private theorem part79 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part20) (Route.bc part20))
private theorem part80 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part79)))))
private theorem part81 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part50) (Route.bc part0))
private theorem part82 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part81))))
private theorem part83 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part80)) (Route.bc part82))
private theorem part84 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part50) part69)
private theorem part85 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part28)) part36)
private theorem part86 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part84)) (Route.bc part85)))
private theorem part87 : Route 3 5 9 2 4 6 7 :=
  (Route.split 3 5 4 5 1 1 1 3 3 3 7 (Route.bc part83) part86)
private theorem part88 : Route 3 5 13 3 5 9 6 :=
  (Route.split 3 5 4 9 1 2 1 4 3 6 6 (Route.bc part83) part87)
private theorem part89 : Route 5 6 13 8 22 0 8 :=
  (Route.bc (Route.split 5 13 3 3 5 3 13 9 2 6 0 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 6 10 13 16 0 14 16 :=
  (Route.bc (Route.split 6 13 5 5 8 8 0 0 8 8 14 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part89))))
private theorem part91 : Route 6 13 19 30 0 31 0 :=
  (Route.split 6 13 9 10 14 16 0 0 15 16 0 (Route.bc part77) (Route.bc part90))
private theorem part92 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21)))))
private theorem part93 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part69)))
private theorem part94 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part61)) part3)
private theorem part95 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part94) (Route.bc part4)))
private theorem part96 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part4) (Route.bc part95))
private theorem part97 : Route 2 3 3 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part96)))))
private theorem part98 : Route 3 3 4 1 0 6 3 :=
  (Route.split 3 3 2 2 1 0 0 0 2 4 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part97)))
private theorem part99 : Route 3 4 6 1 1 6 6 :=
  (Route.split 3 4 3 3 0 1 1 0 3 3 6 (Route.bc part93) (Route.bc part98))
private theorem part100 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 1 0 3 3 0 1 2 part18 part69)
private theorem part101 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part69))))
private theorem part102 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part18))))
private theorem part103 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part101 part102)
private theorem part104 : Route 3 5 6 2 2 5 6 :=
  (Route.bc (Route.split 3 6 2 3 1 1 1 1 2 4 5 (Route.bc (Route.ab part100)) (Route.bc part103)))
private theorem part105 : Route 3 6 9 3 3 12 4 :=
  (Route.split 3 6 4 5 1 2 1 2 6 6 4 (Route.bc part99) (Route.bc part104))
private theorem part106 : Route 3 6 10 4 4 12 3 :=
  (Route.split 3 6 5 5 2 2 2 2 6 6 3 (Route.bc part104) (Route.bc part104))
private theorem part107 : Route 3 6 19 7 7 24 0 :=
  (Route.split 3 6 9 10 3 4 3 4 12 12 0 part105 part106)
private theorem part108 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part80))))
private theorem part109 : Route 3 4 7 2 1 6 5 :=
  (Route.split 3 4 3 4 1 1 0 1 3 3 5 (Route.bc part98) part108)
private theorem part110 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part69)) (Route.bc part101))
private theorem part111 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part6)) part29)
private theorem part112 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part95)) (Route.bc part0))
private theorem part113 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part0) part112)
private theorem part114 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part113))))
private theorem part115 : Route 3 5 7 1 3 7 7 :=
  (Route.split 3 5 3 4 0 1 2 1 3 4 7 (Route.bc part110) (Route.bc part114))
private theorem part116 : Route 3 7 9 3 4 12 5 :=
  (Route.split 3 7 4 5 2 1 1 3 5 7 5 (Route.bc part109) (Route.bc part115))
private theorem part117 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part18 part81)
private theorem part118 : Route 3 3 7 2 1 6 3 :=
  (Route.split 3 3 3 4 1 1 0 1 3 3 3 part102 part82)
private theorem part119 : Route 3 5 7 4 2 4 4 :=
  (Route.bc (Route.split 3 7 2 3 2 2 1 1 1 3 4 (Route.bc (Route.ab part117)) (Route.bc part118)))
private theorem part120 : Route 3 7 10 5 5 11 3 :=
  (Route.split 3 7 5 5 1 4 3 2 7 4 3 (Route.bc part115) (Route.bc part119))
private theorem part121 : Route 3 7 19 8 9 23 0 :=
  (Route.split 3 7 9 10 3 5 4 5 12 11 0 part116 part120)
private theorem part122 : Route 3 13 19 15 16 16 0 :=
  (Route.bc (Route.split 3 19 6 7 7 8 7 9 0 0 16 (Route.bc part107) (Route.bc part121)))
private theorem part123 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70))))
private theorem part124 : Route 3 3 5 2 0 6 2 :=
  (Route.split 3 3 2 3 1 1 0 0 2 4 2 (Route.bc (Route.ab part18)) (Route.bc part102))
private theorem part125 : Route 3 5 5 3 1 3 5 :=
  (Route.split 3 5 2 3 1 2 1 0 1 2 5 (Route.bc (Route.ab part111)) (Route.bc part124))
private theorem part126 : Route 3 5 9 3 3 11 3 :=
  (Route.split 3 5 4 5 0 3 2 1 6 5 3 (Route.bc part123) (Route.bc part125))
private theorem part127 : Route 3 4 9 2 2 12 3 :=
  (Route.split 3 4 4 5 1 1 1 1 5 7 3 (Route.bc part14) part114)
private theorem part128 : Route 3 8 9 4 4 10 6 :=
  (Route.bc (Route.split 3 9 4 4 2 2 2 2 3 3 10 (Route.bc part127) (Route.bc part127)))
private theorem part129 : Route 3 9 13 7 7 9 7 :=
  (Route.split 3 9 5 8 3 4 3 4 3 6 7 (Route.bc part126) (Route.bc part128))
private theorem part130 : Route 2 3 7 1 8 1 2 :=
  (Route.split 2 3 3 4 1 0 3 5 0 1 2 part18 part66)
private theorem part131 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part65)))
private theorem part132 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part17))))
private theorem part133 : Route 2 3 3 1 4 0 2 :=
  (Route.split 2 3 1 2 0 1 2 2 0 0 2 (Route.bc (Route.ab part95)) (Route.bc part132))
private theorem part134 : Route 3 3 4 1 1 4 4 :=
  (Route.split 3 3 2 2 0 1 1 0 2 2 4 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part133)))
private theorem part135 : Route 3 3 7 2 1 7 3 :=
  (Route.split 3 3 3 4 1 1 0 1 3 4 3 part102 part134)
private theorem part136 : Route 3 5 7 3 2 6 5 :=
  (Route.bc (Route.split 3 7 2 3 1 2 1 1 2 3 6 (Route.bc (Route.ab part130)) (Route.bc part135)))
private theorem part137 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part4)) (Route.bc part64))
private theorem part138 : Route 2 3 3 0 4 1 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 2 1 4 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part137)))))
private theorem part139 : Route 3 3 5 1 1 7 3 :=
  (Route.split 3 3 2 3 0 1 1 0 3 4 3 (Route.bc (Route.ab part138)) (Route.bc part102))
private theorem part140 : Route 3 5 7 2 2 7 6 :=
  (Route.split 3 5 3 4 1 1 1 1 3 4 6 (Route.bc part139) (Route.bc part114))
private theorem part141 : Route 3 7 10 5 4 11 4 :=
  (Route.split 3 7 5 5 3 2 2 2 5 6 4 (Route.bc part136) (Route.bc part140))
private theorem part142 : Route 3 10 13 9 8 7 7 :=
  (Route.split 3 10 6 7 4 5 4 4 3 4 7 (Route.bc part106) (Route.bc part141))
private theorem part143 : Route 3 13 19 16 15 14 0 :=
  (Route.split 3 13 9 10 7 9 7 8 7 7 0 (Route.bc part129) (Route.bc part142))
private theorem part144 : Route 6 13 19 31 0 30 0 :=
  (Route.ab (Route.bc (Route.split 13 19 3 3 15 16 16 14 0 0 0 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part143)))))
private theorem part145 : Route 6 19 26 61 0 0 0 :=
  (Route.split 6 19 13 13 30 31 0 0 0 0 0 (Route.bc part91) (Route.bc part144))
theorem route_6_19_26 : Route 6 19 26 61 0 0 0 := part145
private theorem part146 : Route 3 5 8 2 2 8 6 :=
  (Route.split 3 5 4 4 1 1 1 1 4 4 6 (Route.bc part114) (Route.bc part114))
private theorem part147 : Route 3 5 14 4 4 13 4 :=
  (Route.split 3 5 6 8 2 2 2 2 5 8 4 part104 part146)
private theorem part148 : Route 5 6 14 8 26 0 8 :=
  (Route.bc (Route.split 5 14 3 3 4 4 13 13 4 4 0 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147))))
private theorem part149 : Route 5 6 27 16 48 0 0 :=
  (Route.split 5 6 13 14 8 8 22 26 0 0 0 part89 part148)
private theorem part150 : Route 6 10 27 32 0 32 0 :=
  (Route.bc (Route.split 6 27 5 5 16 16 0 0 0 0 32 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part149))))
private theorem part151 : Route 6 20 27 64 0 0 0 :=
  (Route.bc (Route.split 6 27 10 10 32 32 0 0 0 0 0 (Route.bc part150) (Route.bc part150)))
theorem route_6_20_27 : Route 6 20 27 64 0 0 0 := part151
private theorem part152 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part20) part21)
private theorem part153 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part50) part18)
private theorem part154 : Route 3 3 5 2 1 3 3 :=
  (Route.bc (Route.split 3 5 1 2 0 2 0 1 2 1 3 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part153))))
private theorem part155 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 1 3 0 2 0 1 2 3 3 (Route.bc (Route.ab part152)) (Route.bc part154)))
private theorem part156 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 1 4 0 2 0 1 2 5 3 (Route.bc (Route.ab part152)) (Route.bc part155)))
private theorem part157 : Route 3 5 9 3 2 6 6 :=
  (Route.split 3 5 4 5 1 2 1 1 3 3 6 (Route.bc part83) part156)
private theorem part158 : Route 3 5 14 5 3 9 4 :=
  (Route.split 3 5 5 9 2 3 1 2 3 6 4 part156 part157)
private theorem part159 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part5) (Route.bc part64))
private theorem part160 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part1))))
private theorem part161 : Route 3 4 5 0 1 7 6 :=
  (Route.split 3 4 2 3 0 0 0 1 3 4 6 (Route.bc (Route.ab part1)) (Route.bc part160))
private theorem part162 : Route 3 5 8 1 3 10 6 :=
  (Route.split 3 5 4 4 1 0 2 1 4 6 6 (Route.bc part24) (Route.bc part161))
private theorem part163 : Route 3 5 14 3 5 16 4 :=
  (Route.split 3 5 6 8 2 1 2 3 6 10 4 part25 part162)
private theorem part164 : Route 5 6 14 8 25 0 8 :=
  (Route.bc (Route.split 5 14 3 3 5 3 9 16 4 4 0 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part163))))
private theorem part165 : Route 5 6 28 16 51 0 0 :=
  (Route.split 5 6 14 14 8 8 25 26 0 0 0 part164 part148)
private theorem part166 : Route 6 10 28 32 0 35 0 :=
  (Route.bc (Route.split 6 28 5 5 16 16 0 0 0 0 35 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part165))))
private theorem part167 : Route 2 3 6 0 8 7 0 :=
  (Route.split 2 3 3 3 0 0 3 5 4 3 0 (Route.bc part92) (Route.bc part112))
private theorem part168 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part4 (Route.ab part4))
private theorem part169 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part168) (Route.bc part168)))
private theorem part170 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part169) (Route.bc part169)))
private theorem part171 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part0 part6)
private theorem part172 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part10)))
private theorem part173 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part11) (Route.bc (Route.ab part172)))
private theorem part174 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part11) (Route.ab part173))
private theorem part175 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part171)) (Route.bc part174)))
private theorem part176 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part175)))))
private theorem part177 : Route 3 6 6 1 18 0 7 :=
  (Route.split 3 6 2 4 0 1 7 11 0 0 7 (Route.bc (Route.ab part167)) (Route.bc part176))
private theorem part178 : Route 2 6 6 1 18 0 4 :=
  (Route.split 2 6 2 4 0 1 7 11 0 0 4 (Route.bc (Route.ab part171)) (Route.bc part175))
private theorem part179 : Route 4 6 6 2 17 0 8 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 0 0 4 4 17 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part178)))))
private theorem part180 : Route 6 6 7 3 0 15 16 :=
  (Route.split 6 6 3 4 1 2 0 0 7 8 16 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part179)))
private theorem part181 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part101 part82)
private theorem part182 : Route 3 6 7 2 4 5 8 :=
  (Route.bc (Route.split 3 7 3 3 1 1 2 2 4 4 5 (Route.bc part181) (Route.bc part181)))
private theorem part183 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))
private theorem part184 : Route 3 4 7 3 1 6 3 :=
  (Route.split 3 4 3 4 2 1 0 1 2 4 3 (Route.bc part183) part14)
private theorem part185 : Route 3 6 7 4 2 5 5 :=
  (Route.bc (Route.split 3 7 2 4 1 3 1 1 2 3 5 (Route.bc (Route.ab part130)) (Route.bc part184)))
private theorem part186 : Route 6 6 7 6 0 10 13 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 4 5 5 8 5 0 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part185)))))
private theorem part187 : Route 6 6 14 9 0 25 10 :=
  (Route.split 6 6 7 7 3 6 0 0 15 10 10 part180 part186)
private theorem part188 : Route 3 3 3 0 0 3 6 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 0 2 4 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part92))))
private theorem part189 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part101) (Route.bc part188))
private theorem part190 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part37) (Route.bc part82))
private theorem part191 : Route 3 6 7 1 2 6 10 :=
  (Route.split 3 6 3 4 0 1 1 1 3 3 10 (Route.bc part189) (Route.bc part190))
private theorem part192 : Route 3 6 14 5 5 8 6 :=
  (Route.split 3 6 7 7 4 1 3 2 2 6 6 part59 part191)
private theorem part193 : Route 3 6 14 5 5 15 3 :=
  (Route.split 3 6 5 9 2 3 2 3 5 10 3 (Route.bc part25) part26)
private theorem part194 : Route 6 6 14 10 0 23 9 :=
  (Route.ab (Route.bc (Route.split 6 14 3 3 5 5 8 15 6 3 0 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part193)))))
private theorem part195 : Route 6 6 28 19 0 48 0 :=
  (Route.split 6 6 14 14 9 10 0 0 25 23 0 part187 part194)
private theorem part196 : Route 6 11 28 35 0 32 0 :=
  (Route.bc (Route.split 6 28 5 6 16 19 0 0 0 0 32 (Route.bc (Route.ab part165)) (Route.bc part195)))
private theorem part197 : Route 6 21 28 67 0 0 0 :=
  (Route.bc (Route.split 6 28 10 11 32 35 0 0 0 0 0 (Route.bc part166) (Route.bc part196)))
theorem route_6_21_28 : Route 6 21 28 67 0 0 0 := part197
private theorem part198 : Route 6 11 14 17 0 17 18 :=
  (Route.bc (Route.split 6 14 5 6 8 9 0 0 8 10 17 (Route.bc (Route.ab part148)) (Route.bc part187)))
private theorem part199 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part64)) (Route.bc part12)))
private theorem part200 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part199))))
private theorem part201 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 0 1 0 1 4 4 2 (Route.bc (Route.ab part92)) (Route.bc part200))
private theorem part202 : Route 3 5 7 2 2 5 7 :=
  (Route.split 3 5 3 4 1 1 1 1 2 3 7 (Route.bc part201) (Route.bc part83))
private theorem part203 : Route 3 5 8 2 2 6 7 :=
  (Route.split 3 5 4 4 1 1 1 1 3 3 7 (Route.bc part83) (Route.bc part83))
private theorem part204 : Route 3 5 15 4 4 11 5 :=
  (Route.split 3 5 7 8 2 2 2 2 5 6 5 part202 part203)
private theorem part205 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part69 part1)
private theorem part206 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part18)) part72)
private theorem part207 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part205)) (Route.bc part206)))
private theorem part208 : Route 3 5 8 2 1 10 5 :=
  (Route.split 3 5 4 4 0 2 1 0 6 4 5 (Route.bc part161) (Route.bc part68))
private theorem part209 : Route 3 5 15 4 4 17 3 :=
  (Route.split 3 5 7 8 2 2 3 1 7 10 3 part207 part208)
private theorem part210 : Route 5 6 15 8 28 0 8 :=
  (Route.bc (Route.split 5 15 3 3 4 4 11 17 5 3 0 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part209))))
private theorem part211 : Route 6 6 8 4 0 16 15 :=
  (Route.split 6 6 4 4 2 2 0 0 8 8 15 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part179)))
private theorem part212 : Route 6 6 15 10 0 26 9 :=
  (Route.split 6 6 7 8 6 4 0 0 10 16 9 part186 part211)
private theorem part213 : Route 6 11 15 18 0 18 17 :=
  (Route.bc (Route.split 6 15 5 6 8 10 0 0 8 9 18 (Route.bc (Route.ab part210)) (Route.bc part212)))
private theorem part214 : Route 6 11 29 35 0 35 0 :=
  (Route.split 6 11 14 15 17 18 0 0 17 18 0 part198 part213)
private theorem part215 : Route 6 22 29 70 0 0 0 :=
  (Route.bc (Route.split 6 29 11 11 35 35 0 0 0 0 0 (Route.bc part214) (Route.bc part214)))
theorem route_6_22_29 : Route 6 22 29 70 0 0 0 := part215
private theorem part216 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part18 part1)
private theorem part217 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part216))))
private theorem part218 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part205)) (Route.bc part207)))
private theorem part219 : Route 3 7 11 4 4 11 6 :=
  (Route.split 3 7 4 7 2 2 0 4 4 7 6 (Route.bc part217) part218)
private theorem part220 : Route 3 3 6 1 1 10 2 :=
  (Route.split 3 3 3 3 1 0 1 0 4 6 2 (Route.bc part200) (Route.bc part188))
private theorem part221 : Route 3 6 7 2 2 5 9 :=
  (Route.split 3 6 3 4 1 1 1 1 2 3 9 (Route.bc part220) (Route.bc part190))
private theorem part222 : Route 3 7 11 4 4 16 3 :=
  (Route.split 3 7 5 6 2 2 2 2 7 9 3 (Route.bc part202) (Route.bc part221))
private theorem part223 : Route 6 7 11 8 0 27 9 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 4 4 11 16 6 3 0 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part222)))))
private theorem part224 : Route 3 4 6 1 2 8 4 :=
  (Route.split 3 4 2 4 0 1 1 1 3 5 4 (Route.bc (Route.ab part66)) (Route.bc part14))
private theorem part225 : Route 3 4 11 2 3 15 3 :=
  (Route.split 3 4 5 6 1 1 1 2 7 8 3 part114 part224)
private theorem part226 : Route 2 3 6 1 9 0 2 :=
  (Route.split 2 3 3 3 1 0 4 5 0 0 2 part133 part112)
private theorem part227 : Route 3 4 6 2 1 8 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 0 1 2 1 8 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part30))))
private theorem part228 : Route 3 4 11 3 2 15 2 :=
  (Route.split 3 4 5 6 1 2 1 1 7 8 2 part114 part227)
private theorem part229 : Route 4 6 11 5 30 0 5 :=
  (Route.bc (Route.split 4 11 3 3 2 3 15 15 3 2 0 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part228))))
private theorem part230 : Route 2 3 5 0 9 1 2 :=
  (Route.split 2 3 2 3 0 0 4 5 0 1 2 (Route.bc (Route.ab part6)) part131)
private theorem part231 : Route 2 5 6 1 15 4 0 :=
  (Route.split 2 5 3 3 1 0 6 9 2 2 0 (Route.bc part19) (Route.bc part230))
private theorem part232 : Route 2 6 11 2 33 0 3 :=
  (Route.split 2 6 5 6 1 1 15 18 0 0 3 (Route.bc part231) part178)
private theorem part233 : Route 4 6 11 4 31 0 6 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 2 2 0 0 3 3 31 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part232)))))
private theorem part234 : Route 6 8 11 9 0 26 11 :=
  (Route.bc (Route.split 6 11 4 4 5 4 0 0 5 6 26 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 6 11 15 17 0 20 18 :=
  (Route.split 6 11 7 8 8 9 0 0 9 11 18 (Route.bc part223) (Route.bc part234))
private theorem part236 : Route 6 11 30 35 0 38 0 :=
  (Route.split 6 11 15 15 17 18 0 0 20 18 0 part235 part213)
private theorem part237 : Route 3 6 7 3 2 6 6 :=
  (Route.bc (Route.split 3 7 2 4 0 3 1 1 3 3 6 (Route.bc (Route.ab part205)) (Route.bc part184)))
private theorem part238 : Route 3 3 6 1 2 9 2 :=
  (Route.split 3 3 3 3 0 1 1 1 5 4 2 (Route.bc part101) (Route.bc part200))
private theorem part239 : Route 2 3 6 0 10 0 3 :=
  (Route.split 2 3 3 3 0 0 5 5 0 0 3 part112 part112)
private theorem part240 : Route 3 4 6 1 1 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 1 0 1 3 1 9 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part30))))
private theorem part241 : Route 3 6 7 2 3 6 8 :=
  (Route.split 3 6 3 4 1 1 2 1 2 4 8 (Route.bc part238) (Route.bc part240))
private theorem part242 : Route 6 6 7 5 0 12 14 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 2 6 6 6 8 0 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part241)))))
private theorem part243 : Route 6 6 15 9 0 28 10 :=
  (Route.split 6 6 7 8 5 4 0 0 12 16 10 part242 part211)
private theorem part244 : Route 6 6 30 19 0 54 0 :=
  (Route.split 6 6 15 15 9 10 0 0 28 26 0 part243 part212)
private theorem part245 : Route 6 12 30 38 0 35 0 :=
  (Route.bc (Route.split 6 30 6 6 19 19 0 0 0 0 35 (Route.bc part244) (Route.bc part244)))
private theorem part246 : Route 6 23 30 73 0 0 0 :=
  (Route.bc (Route.split 6 30 11 12 35 38 0 0 0 0 0 (Route.bc part236) (Route.bc part245)))
theorem route_6_23_30 : Route 6 23 30 73 0 0 0 := part246
private theorem part247 : Route 3 4 6 2 2 8 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 1 1 8 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30))))
private theorem part248 : Route 3 6 8 3 3 6 7 :=
  (Route.split 3 6 4 4 1 2 1 2 4 2 7 (Route.bc part240) (Route.bc part247))
private theorem part249 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 0 1 6 3 0 1 2 part1 part81)
private theorem part250 : Route 3 4 8 2 2 8 4 :=
  (Route.split 3 4 4 4 1 1 1 1 4 4 4 part14 part14)
private theorem part251 : Route 3 6 8 3 3 7 6 :=
  (Route.bc (Route.split 3 8 2 4 1 2 1 2 2 4 7 (Route.bc (Route.ab part249)) (Route.bc part250)))
private theorem part252 : Route 6 6 8 6 0 13 13 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 3 3 6 7 7 6 0 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part251)))))
private theorem part253 : Route 6 6 16 10 0 29 9 :=
  (Route.split 6 6 8 8 6 4 0 0 13 16 9 part252 part211)
private theorem part254 : Route 6 6 31 19 0 57 0 :=
  (Route.split 6 6 15 16 9 10 0 0 28 29 0 part243 part253)
private theorem part255 : Route 6 12 31 38 0 38 0 :=
  (Route.bc (Route.split 6 31 6 6 19 19 0 0 0 0 38 (Route.bc part254) (Route.bc part254)))
private theorem part256 : Route 6 24 31 76 0 0 0 :=
  (Route.bc (Route.split 6 31 12 12 38 38 0 0 0 0 0 (Route.bc part255) (Route.bc part255)))
theorem route_6_24_31 : Route 6 24 31 76 0 0 0 := part256
private theorem part257 : Route 4 6 6 3 16 0 7 :=
  (Route.bc (Route.split 4 6 3 3 2 1 8 8 3 4 0 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part224))))
private theorem part258 : Route 6 6 8 5 0 15 14 :=
  (Route.split 6 6 4 4 3 2 0 0 7 8 14 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part179)))
private theorem part259 : Route 6 6 16 9 0 31 10 :=
  (Route.split 6 6 8 8 5 4 0 0 15 16 10 part258 part211)
private theorem part260 : Route 6 6 32 19 0 60 0 :=
  (Route.split 6 6 16 16 10 9 0 0 29 31 0 part253 part259)
private theorem part261 : Route 6 12 32 38 0 41 0 :=
  (Route.bc (Route.split 6 32 6 6 19 19 0 0 0 0 41 (Route.bc part260) (Route.bc part260)))
private theorem part262 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part53) (Route.bc part12))
private theorem part263 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part5) (Route.bc part17))
private theorem part264 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part41 part3)
private theorem part265 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part264) (Route.bc part264)))
private theorem part266 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part264) (Route.bc part265)))
private theorem part267 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part262)))))
private theorem part268 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 1 3 1 1 0 2 0 1 5 (Route.bc (Route.ab part263)) (Route.bc part267))
private theorem part269 : Route 3 4 6 3 5 6 0 :=
  (Route.split 3 4 2 4 1 2 3 2 1 5 0 (Route.bc (Route.ab part262)) (Route.bc part268))
private theorem part270 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part27) (Route.bc part21))
private theorem part271 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270)))))
private theorem part272 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part271))))
private theorem part273 : Route 3 6 8 3 17 0 6 :=
  (Route.split 3 6 4 4 3 0 5 12 0 0 6 (Route.bc part269) (Route.bc part272))
private theorem part274 : Route 2 2 6 0 6 6 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169))))
private theorem part275 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part11) part173)
private theorem part276 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc part274) (Route.bc part275)))
private theorem part277 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part171) (Route.bc part171)))
private theorem part278 : Route 4 4 6 1 9 12 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 0 5 7 0 0 9 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part277)))))
private theorem part279 : Route 4 6 8 2 18 0 11 :=
  (Route.split 4 6 4 4 1 1 9 9 0 0 11 (Route.bc part278) (Route.bc part278))
private theorem part280 : Route 6 7 8 5 0 15 17 :=
  (Route.bc (Route.split 6 8 3 4 3 2 0 0 6 11 15 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part279))))
private theorem part281 : Route 6 7 16 10 0 30 12 :=
  (Route.split 6 7 8 8 5 5 0 0 15 15 12 part280 part280)
private theorem part282 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part29)))
private theorem part283 : Route 3 4 7 3 2 7 2 :=
  (Route.split 3 4 3 4 2 1 1 1 2 5 2 (Route.bc part282) (Route.bc part14))
private theorem part284 : Route 3 7 8 5 2 6 5 :=
  (Route.split 3 7 4 4 2 3 0 2 4 2 5 (Route.bc part217) (Route.bc part283))
private theorem part285 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part7 part61)
private theorem part286 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part2 part285)
private theorem part287 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part286) (Route.bc part4)))
private theorem part288 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part4) (Route.bc part287))
private theorem part289 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 2 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part288)))))
private theorem part290 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part69)))
private theorem part291 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part101) part290)
private theorem part292 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part28 part13)
private theorem part293 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part101) part93)
private theorem part294 : Route 3 5 7 1 3 11 4 :=
  (Route.bc (Route.split 3 7 2 3 1 0 1 2 1 3 11 (Route.bc (Route.ab part292)) (Route.bc part293)))
private theorem part295 : Route 3 7 8 2 5 6 10 :=
  (Route.split 3 7 3 5 1 1 2 3 2 4 10 (Route.bc part291) (Route.bc part294))
private theorem part296 : Route 6 7 8 7 0 12 15 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 5 2 6 6 5 10 0 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part295)))))
private theorem part297 : Route 6 7 16 12 0 27 10 :=
  (Route.split 6 7 8 8 5 7 0 0 15 12 10 part280 part296)
private theorem part298 : Route 6 7 32 22 0 57 0 :=
  (Route.split 6 7 16 16 10 12 0 0 30 27 0 part281 part297)
private theorem part299 : Route 6 13 32 41 0 38 0 :=
  (Route.bc (Route.split 6 32 6 7 19 22 0 0 0 0 38 (Route.bc part260) (Route.bc part298)))
private theorem part300 : Route 6 25 32 79 0 0 0 :=
  (Route.bc (Route.split 6 32 12 13 38 41 0 0 0 0 0 (Route.bc part261) (Route.bc part299)))
theorem route_6_25_32 : Route 6 25 32 79 0 0 0 := part300
private theorem part301 : Route 1 3 6 0 10 3 0 :=
  (Route.split 1 3 3 3 0 0 4 6 2 1 0 (Route.bc part96) (Route.bc part27))
private theorem part302 : Route 2 3 6 0 10 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 10 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part301)))))
private theorem part303 : Route 2 3 6 1 9 3 0 :=
  (Route.split 2 3 3 3 1 0 3 6 2 1 0 (Route.bc part18) part35)
private theorem part304 : Route 3 4 6 1 9 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 1 6 3 0 0 9 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 4 4 6 2 8 10 0 :=
  (Route.split 4 4 3 3 1 1 4 4 5 5 0 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))
private theorem part306 : Route 4 6 7 3 19 0 7 :=
  (Route.split 4 6 3 4 1 2 9 10 0 0 7 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part305)))
private theorem part307 : Route 4 6 13 5 36 0 5 :=
  (Route.split 4 6 6 7 2 3 17 19 0 0 5 part179 part306)
private theorem part308 : Route 6 8 13 10 0 31 10 :=
  (Route.bc (Route.split 6 13 4 4 5 5 0 0 5 5 31 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part307))))
private theorem part309 : Route 6 13 16 20 0 20 21 :=
  (Route.split 6 13 8 8 10 10 0 0 10 10 21 (Route.bc part308) (Route.bc part308))
private theorem part310 : Route 6 8 13 9 0 32 11 :=
  (Route.split 6 8 6 7 4 5 0 0 15 17 11 (Route.bc part211) (Route.bc part280))
private theorem part311 : Route 3 4 13 3 1 15 3 :=
  (Route.split 3 4 6 7 1 2 1 0 7 8 3 part15 part217)
private theorem part312 : Route 3 9 13 8 4 10 5 :=
  (Route.bc (Route.split 3 13 4 5 3 5 1 3 3 2 10 (Route.bc part311) (Route.bc part78)))
private theorem part313 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part92)) (Route.bc part101))
private theorem part314 : Route 3 5 5 0 2 5 9 :=
  (Route.split 3 5 2 3 0 0 1 1 2 3 9 (Route.bc (Route.ab part230)) (Route.bc part313))
private theorem part315 : Route 3 5 9 1 3 8 8 :=
  (Route.split 3 5 4 5 1 0 1 2 3 5 8 (Route.bc part83) part314)
private theorem part316 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))
private theorem part317 : Route 2 3 8 1 13 1 1 :=
  (Route.split 2 3 4 4 0 1 8 5 0 1 1 part316 part13)
private theorem part318 : Route 3 4 8 2 2 12 2 :=
  (Route.bc (Route.split 3 8 2 2 1 1 1 1 1 1 12 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part317))))
private theorem part319 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part93 part93)
private theorem part320 : Route 3 5 8 1 3 13 4 :=
  (Route.bc (Route.split 3 8 2 3 1 0 1 2 1 3 13 (Route.bc (Route.ab part317)) (Route.bc part319)))
private theorem part321 : Route 3 8 9 3 5 6 11 :=
  (Route.split 3 8 4 5 2 1 2 3 2 4 11 (Route.bc part318) (Route.bc part320))
private theorem part322 : Route 3 9 13 4 8 19 5 :=
  (Route.split 3 9 5 8 1 3 3 5 8 11 5 (Route.bc part315) (Route.bc part321))
private theorem part323 : Route 6 9 13 12 0 29 10 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 8 4 10 19 5 5 0 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part322)))))
private theorem part324 : Route 6 13 17 21 0 21 20 :=
  (Route.split 6 13 8 9 9 12 0 0 11 10 20 (Route.bc part310) (Route.bc part323))
private theorem part325 : Route 6 13 33 41 0 41 0 :=
  (Route.split 6 13 16 17 20 21 0 0 20 21 0 part309 part324)
private theorem part326 : Route 6 26 33 82 0 0 0 :=
  (Route.bc (Route.split 6 33 13 13 41 41 0 0 0 0 0 (Route.bc part325) (Route.bc part325)))
theorem route_6_26_33 : Route 6 26 33 82 0 0 0 := part326
private theorem part327 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part0) part1)
private theorem part328 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part18)) part160)
private theorem part329 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part327)) (Route.bc part328)))
private theorem part330 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part18)))
private theorem part331 : Route 3 3 7 1 2 9 3 :=
  (Route.split 3 3 3 4 1 0 1 1 3 6 3 part330 part160)
private theorem part332 : Route 3 5 7 2 2 8 5 :=
  (Route.bc (Route.split 3 7 2 3 1 1 0 2 2 3 8 (Route.bc (Route.ab part216)) (Route.bc part331)))
private theorem part333 : Route 3 5 13 3 3 16 4 :=
  (Route.split 3 5 6 7 1 2 1 2 8 8 4 part329 part332)
private theorem part334 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part112)) part101)
private theorem part335 : Route 3 5 6 0 2 10 6 :=
  (Route.split 3 5 3 3 0 0 1 1 5 5 6 (Route.bc part334) (Route.bc part334))
private theorem part336 : Route 3 3 7 2 0 10 2 :=
  (Route.split 3 3 3 4 1 1 0 0 4 6 2 (Route.bc part102) part98)
private theorem part337 : Route 3 5 7 3 1 9 3 :=
  (Route.bc (Route.split 3 7 2 3 1 2 1 0 1 2 9 (Route.bc (Route.ab part292)) (Route.bc part336)))
private theorem part338 : Route 3 5 13 3 3 19 3 :=
  (Route.split 3 5 6 7 0 3 2 1 10 9 3 part335 part337)
private theorem part339 : Route 5 6 13 6 35 0 7 :=
  (Route.bc (Route.split 5 13 3 3 3 3 16 19 4 3 0 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part338))))
private theorem part340 : Route 6 9 13 11 0 30 12 :=
  (Route.bc (Route.split 6 13 4 5 5 6 0 0 5 7 30 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part339))))
private theorem part341 : Route 6 13 17 20 0 23 21 :=
  (Route.split 6 13 8 9 9 11 0 0 11 12 21 (Route.bc part310) (Route.bc part340))
private theorem part342 : Route 6 13 34 41 0 44 0 :=
  (Route.split 6 13 17 17 21 20 0 0 21 23 0 part324 part341)
private theorem part343 : Route 1 3 6 0 6 0 2 :=
  (Route.split 1 3 3 3 0 0 3 3 0 0 2 part21 part21)
private theorem part344 : Route 2 3 6 0 6 0 4 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 0 0 2 2 6 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part343)))))
private theorem part345 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part5) part39)
private theorem part346 : Route 2 3 5 2 7 0 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 1 0 0 0 0 7 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part345)))))
private theorem part347 : Route 3 5 6 3 1 3 6 :=
  (Route.split 3 5 2 4 2 1 0 1 0 3 6 (Route.bc (Route.ab part346)) (Route.bc part83))
private theorem part348 : Route 3 6 7 3 1 10 3 :=
  (Route.split 3 6 2 5 0 3 0 1 4 6 3 (Route.bc (Route.ab part344)) (Route.bc part347))
private theorem part349 : Route 3 4 7 1 2 8 5 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 1 3 2 8 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part130))))
private theorem part350 : Route 3 6 7 1 3 8 8 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 2 3 5 8 (Route.bc (Route.ab part205)) (Route.bc part349)))
private theorem part351 : Route 6 6 7 4 0 18 11 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 1 10 8 3 8 0 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part350)))))
private theorem part352 : Route 6 7 10 7 0 18 15 :=
  (Route.split 6 7 4 6 3 4 0 0 7 11 15 (Route.bc (Route.ab part306)) (Route.bc part351))
private theorem part353 : Route 6 7 18 12 0 33 10 :=
  (Route.split 6 7 8 10 5 7 0 0 15 18 10 part280 part352)
private theorem part354 : Route 6 7 34 22 0 63 0 :=
  (Route.split 6 7 16 18 10 12 0 0 30 33 0 part281 part353)
private theorem part355 : Route 6 14 34 44 0 41 0 :=
  (Route.bc (Route.split 6 34 7 7 22 22 0 0 0 0 41 (Route.bc part354) (Route.bc part354)))
private theorem part356 : Route 6 27 34 85 0 0 0 :=
  (Route.bc (Route.split 6 34 13 14 41 44 0 0 0 0 0 (Route.bc part342) (Route.bc part355)))
theorem route_6_27_34 : Route 6 27 34 85 0 0 0 := part356
private theorem part357 : Route 3 5 6 3 8 6 0 :=
  (Route.split 3 5 3 3 1 2 5 3 3 3 0 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part154)))
private theorem part358 : Route 3 6 9 3 20 0 6 :=
  (Route.split 3 6 4 5 0 3 12 8 0 0 6 (Route.bc part272) (Route.bc part357))
private theorem part359 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 0 1 6 6 3 2 0 (Route.bc part70) (Route.bc part19))
private theorem part360 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part152)))))
private theorem part361 : Route 2 5 6 0 13 7 0 :=
  (Route.split 2 5 3 3 0 0 8 5 3 4 0 (Route.bc part113) (Route.bc part360))
private theorem part362 : Route 4 5 6 1 12 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 0 5 7 0 0 12 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part361)))))
private theorem part363 : Route 4 6 9 2 21 0 11 :=
  (Route.split 4 6 4 5 1 1 9 12 0 0 11 (Route.bc part278) (Route.bc part362))
private theorem part364 : Route 6 7 9 5 0 18 17 :=
  (Route.bc (Route.split 6 9 3 4 3 2 0 0 6 11 18 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part363))))
private theorem part365 : Route 6 7 18 10 0 36 12 :=
  (Route.split 6 7 9 9 5 5 0 0 18 18 12 part364 part364)
private theorem part366 : Route 6 7 36 22 0 69 0 :=
  (Route.split 6 7 18 18 10 12 0 0 36 33 0 part365 part353)
private theorem part367 : Route 6 14 36 44 0 47 0 :=
  (Route.bc (Route.split 6 36 7 7 22 22 0 0 0 0 47 (Route.bc part366) (Route.bc part366)))
private theorem part368 : Route 6 7 17 10 0 33 12 :=
  (Route.split 6 7 8 9 5 5 0 0 15 18 12 part280 part364)
private theorem part369 : Route 4 6 8 3 22 0 7 :=
  (Route.split 4 6 4 4 1 2 12 10 0 0 7 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part305)))
private theorem part370 : Route 6 8 8 6 0 14 19 :=
  (Route.split 6 8 4 4 3 3 0 0 7 7 19 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part369)))
private theorem part371 : Route 4 5 6 2 11 10 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 0 0 11 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part359)))))
private theorem part372 : Route 5 6 8 3 22 0 10 :=
  (Route.split 5 6 4 4 2 1 10 12 0 0 10 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part362)))
private theorem part373 : Route 6 8 9 6 0 17 19 :=
  (Route.split 6 8 4 5 3 3 0 0 7 10 19 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part372)))
private theorem part374 : Route 6 8 17 12 0 31 13 :=
  (Route.split 6 8 8 9 6 6 0 0 14 17 13 part370 part373)
private theorem part375 : Route 6 15 17 22 0 21 25 :=
  (Route.bc (Route.split 6 17 7 8 10 12 0 0 12 13 21 (Route.bc part368) (Route.bc part374)))
private theorem part376 : Route 6 9 15 11 0 36 12 :=
  (Route.split 6 9 7 8 5 6 0 0 17 19 12 (Route.bc part364) (Route.bc part373))
private theorem part377 : Route 6 6 6 3 0 12 16 :=
  (Route.split 6 6 2 4 1 2 0 0 4 8 16 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part179)))
private theorem part378 : Route 6 6 10 5 0 20 14 :=
  (Route.split 6 6 4 6 2 3 0 0 8 12 14 (Route.bc (Route.ab part179)) part377)
private theorem part379 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 1 0 3 3 2 3 0 (Route.bc part18) (Route.bc part69))
private theorem part380 : Route 3 4 6 2 10 5 0 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 0 0 5 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part379))))
private theorem part381 : Route 4 6 6 3 12 0 9 :=
  (Route.split 4 6 3 3 1 2 7 5 0 0 9 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part380)))
private theorem part382 : Route 4 6 10 5 20 0 7 :=
  (Route.split 4 6 4 6 2 3 8 12 0 0 7 (Route.bc part305) part381)
private theorem part383 : Route 3 5 10 3 1 12 4 :=
  (Route.split 3 5 4 6 2 1 0 1 4 8 4 (Route.bc part68) part329)
private theorem part384 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part313) (Route.bc part83))
private theorem part385 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 3 7 0 1 1 2 3 6 8 (Route.bc part313) part384)
private theorem part386 : Route 5 6 10 4 21 0 12 :=
  (Route.bc (Route.split 5 10 3 3 3 1 12 9 4 8 0 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part385))))
private theorem part387 : Route 6 9 10 9 0 16 19 :=
  (Route.bc (Route.split 6 10 4 5 5 4 0 0 7 12 16 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part386))))
private theorem part388 : Route 6 10 15 14 0 33 11 :=
  (Route.split 6 10 6 9 5 9 0 0 14 19 11 (Route.bc part378) (Route.bc part387))
private theorem part389 : Route 6 15 19 25 0 23 22 :=
  (Route.split 6 15 9 10 11 14 0 0 12 11 22 (Route.bc part376) (Route.bc part388))
private theorem part390 : Route 6 15 36 47 0 44 0 :=
  (Route.split 6 15 17 19 22 25 0 0 21 23 0 part375 part389)
private theorem part391 : Route 6 29 36 91 0 0 0 :=
  (Route.bc (Route.split 6 36 14 15 44 47 0 0 0 0 0 (Route.bc part367) (Route.bc part390)))
theorem route_6_29_36 : Route 6 29 36 91 0 0 0 := part391
private theorem part392 : Route 6 15 18 22 0 24 25 :=
  (Route.split 6 15 9 9 11 11 0 0 12 12 25 (Route.bc part376) (Route.bc part376))
private theorem part393 : Route 6 15 37 47 0 47 0 :=
  (Route.split 6 15 18 19 22 25 0 0 24 23 0 part392 part389)
private theorem part394 : Route 6 30 37 94 0 0 0 :=
  (Route.bc (Route.split 6 37 15 15 47 47 0 0 0 0 0 (Route.bc part393) (Route.bc part393)))
theorem route_6_30_37 : Route 6 30 37 94 0 0 0 := part394

end RectangularH3.SplitRoute26
