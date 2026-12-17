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
private theorem part4 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part5 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part4)
private theorem part6 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part3 part5)
private theorem part7 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part8 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part9 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part8)) (Route.bc part7))
private theorem part10 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part7) part9)
private theorem part11 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part6)) (Route.bc part10)))
private theorem part12 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part13 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part12)
private theorem part14 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part13) (Route.bc part1))
private theorem part15 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part14)
private theorem part16 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part15)) (Route.bc part7))
private theorem part17 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part7) part16)
private theorem part18 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 0 1 6 6 3 2 0 (Route.bc part10) (Route.bc part17))
private theorem part19 : Route 2 5 11 1 22 10 0 :=
  (Route.split 2 5 5 6 0 1 10 12 5 5 0 (Route.bc part11) part18)
private theorem part20 : Route 2 10 11 2 44 9 0 :=
  (Route.bc (Route.split 2 11 5 5 1 1 22 22 0 0 9 (Route.bc part19) (Route.bc part19)))
private theorem part21 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part8)
private theorem part22 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21))))
private theorem part23 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part24 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part5 part23)
private theorem part25 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part22 part24)
private theorem part26 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part7) (Route.bc part7))
private theorem part27 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part7) part26)
private theorem part28 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 part10 part27)
private theorem part29 : Route 2 5 11 0 25 1 5 :=
  (Route.bc (Route.split 2 11 2 3 0 0 10 15 2 3 1 (Route.bc (Route.ab part25)) (Route.bc part28)))
private theorem part30 : Route 2 3 11 1 15 0 2 :=
  (Route.split 2 3 5 6 1 0 6 9 0 0 2 part17 part27)
private theorem part31 : Route 2 6 11 1 30 0 5 :=
  (Route.bc (Route.split 2 11 3 3 1 0 15 15 2 3 0 (Route.bc part30) (Route.bc part28)))
private theorem part32 : Route 2 11 11 1 55 0 10 :=
  (Route.bc (Route.split 2 11 5 6 0 1 25 30 5 5 0 (Route.bc part29) (Route.bc part31)))
private theorem part33 : Route 2 11 21 3 99 0 8 :=
  (Route.split 2 11 10 11 2 1 44 55 0 0 8 (Route.bc part20) part32)
private theorem part34 : Route 4 11 21 6 96 0 16 :=
  (Route.ab (Route.bc (Route.split 11 21 2 2 3 3 0 0 8 8 96 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 8 11 21 12 90 0 32 :=
  (Route.ab (Route.bc (Route.split 11 21 4 4 6 6 0 0 16 16 90 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))))
private theorem part36 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part3 part3)
private theorem part37 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part36 part6)
private theorem part38 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part37) (Route.bc part37)))
private theorem part39 : Route 4 4 9 0 2 16 8 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 0 0 8 8 4 4 2 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))))
private theorem part40 : Route 2 4 9 0 16 1 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 8 8 2 2 1 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37))))
private theorem part41 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))
private theorem part42 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))
private theorem part43 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part8) (Route.bc part8))
private theorem part44 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part45 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part45))))
private theorem part47 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part2)))
private theorem part48 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part47))
private theorem part49 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part46)) (Route.bc part48))
private theorem part50 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part49))))
private theorem part51 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part41)) (Route.bc part50))
private theorem part52 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 4 5 0 1 8 7 0 1 5 part42 part51)
private theorem part53 : Route 4 5 9 1 2 15 9 :=
  (Route.bc (Route.split 4 9 2 3 0 1 1 1 4 5 15 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part52))))
private theorem part54 : Route 4 9 9 1 4 15 17 :=
  (Route.bc (Route.split 4 9 4 5 0 1 2 2 8 9 15 (Route.bc part39) (Route.bc part53)))
private theorem part55 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part26 part10)
private theorem part56 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55))))
private theorem part57 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part58 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part57) (Route.bc part57))
private theorem part59 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part58)) part7)
private theorem part60 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part59)))
private theorem part61 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part60)))
private theorem part62 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part59) (Route.bc part59))
private theorem part63 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part49)))
private theorem part64 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part63)))
private theorem part65 : Route 4 4 9 1 1 20 5 :=
  (Route.split 4 4 4 5 0 1 0 1 10 10 5 (Route.bc part61) part64)
private theorem part66 : Route 4 7 9 1 32 1 11 :=
  (Route.bc (Route.split 4 9 3 4 0 1 12 20 6 5 1 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part65))))
private theorem part67 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part2)) part47)
private theorem part68 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part3 part67)
private theorem part69 : Route 2 4 5 1 0 4 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 0 0 1 2 4 (Route.bc part68) (Route.bc part22)))
private theorem part70 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part44)
private theorem part71 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part70) (Route.bc part70)))
private theorem part72 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part70) (Route.bc part71)))
private theorem part73 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part71) (Route.bc part72))
private theorem part74 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part73)))))
private theorem part75 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part11)))))
private theorem part76 : Route 4 5 7 1 14 14 0 :=
  (Route.split 4 5 2 5 1 0 4 10 3 11 0 (Route.bc (Route.ab part69)) (Route.bc part75))
private theorem part77 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part6))))
private theorem part78 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part10) (Route.bc part77))
private theorem part79 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part8)) (Route.bc part67))
private theorem part80 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part23) part79)
private theorem part81 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part11)))))
private theorem part82 : Route 3 5 7 1 14 10 0 :=
  (Route.split 3 5 2 5 1 0 4 10 2 8 0 (Route.bc (Route.ab part80)) (Route.bc part81))
private theorem part83 : Route 5 5 7 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 6 10 0 0 13 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part82)))))
private theorem part84 : Route 5 7 9 3 30 0 12 :=
  (Route.split 5 7 4 5 1 2 14 16 0 0 12 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part83)))
private theorem part85 : Route 7 9 9 4 1 23 29 :=
  (Route.split 7 9 4 5 1 3 1 0 11 12 29 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part84)))
private theorem part86 : Route 9 9 11 5 38 46 0 :=
  (Route.split 9 9 4 7 1 4 15 23 17 29 0 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part85)))
private theorem part87 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part57)
private theorem part88 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part87) (Route.bc part87)))
private theorem part89 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part87) (Route.bc part88))
private theorem part90 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part89)) (Route.bc (Route.ab (Route.bc part89))))))
private theorem part91 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part44)) (Route.bc part45))
private theorem part92 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part91)))))
private theorem part93 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part92)))
private theorem part94 : Route 3 3 5 0 6 9 0 :=
  (Route.split 3 3 2 3 0 0 3 3 3 6 0 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part93)))
private theorem part95 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part91)) (Route.bc (Route.ab (Route.bc part91))))))
private theorem part96 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part95)))
private theorem part97 : Route 3 3 5 1 4 8 0 :=
  (Route.split 3 3 2 3 1 0 2 2 2 6 0 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part96)))
private theorem part98 : Route 3 5 6 1 10 0 8 :=
  (Route.split 3 5 3 3 0 1 6 4 0 0 8 (Route.bc part94) (Route.bc part97))
private theorem part99 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part44) (Route.bc part44)))
private theorem part100 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part44) (Route.bc part99))
private theorem part101 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part91) (Route.bc part100))
private theorem part102 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part101) (Route.bc part101))
private theorem part103 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part4) (Route.ab (Route.bc part4)))
private theorem part104 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part103) (Route.bc (Route.ab part59)))
private theorem part105 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part59)) part104)
private theorem part106 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part24)) (Route.bc part105)))
private theorem part107 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part106)))))
private theorem part108 : Route 3 6 11 1 28 16 0 :=
  (Route.split 3 6 5 6 1 0 10 18 8 8 0 (Route.bc part98) (Route.bc part107))
private theorem part109 : Route 6 6 11 2 27 32 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 1 1 16 16 0 0 27 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part108)))))
private theorem part110 : Route 6 9 11 3 48 26 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 16 32 0 0 26 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part109))))
private theorem part111 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part112 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part111) (Route.bc part111))
private theorem part113 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part104)))))
private theorem part114 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part95)))
private theorem part115 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part14)
private theorem part116 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part57 part1)
private theorem part117 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part116))))
private theorem part118 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part115) (Route.bc part117))
private theorem part119 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part60)))))
private theorem part120 : Route 3 4 7 1 12 9 0 :=
  (Route.split 3 4 3 4 0 1 3 9 6 3 0 (Route.bc (Route.ab part114)) (Route.bc part119))
private theorem part121 : Route 3 4 11 1 20 14 0 :=
  (Route.split 3 4 4 7 0 1 8 12 5 9 0 (Route.bc part113) part120)
private theorem part122 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72)))))
private theorem part123 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part94)))
private theorem part124 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))))
private theorem part125 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part93)) (Route.bc (Route.ab (Route.bc part93))))
private theorem part126 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part124)) (Route.bc part125)))
private theorem part127 : Route 3 5 11 0 30 15 0 :=
  (Route.split 3 5 5 6 0 0 15 15 6 9 0 (Route.bc part123) part126)
private theorem part128 : Route 3 9 11 1 50 14 0 :=
  (Route.bc (Route.split 3 11 4 5 1 0 20 30 0 0 14 (Route.bc part121) (Route.bc part127)))
private theorem part129 : Route 6 9 11 2 49 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 1 1 14 14 0 0 49 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128)))))
private theorem part130 : Route 9 11 12 5 54 0 46 :=
  (Route.split 9 11 6 6 3 2 26 28 0 0 46 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part129)))
private theorem part131 : Route 9 11 21 10 92 0 41 :=
  (Route.split 9 11 9 12 5 5 38 54 0 0 41 (Route.bc part86) part130)
private theorem part132 : Route 11 17 21 22 0 80 73 :=
  (Route.bc (Route.split 11 21 8 9 12 10 0 0 32 41 80 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part131))))
private theorem part133 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part3 part4)
private theorem part134 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part36 part133)
private theorem part135 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part134) (Route.bc part134)))
private theorem part136 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))
private theorem part137 : Route 3 4 4 0 0 4 8 :=
  (Route.split 3 4 2 2 0 0 0 0 2 2 8 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136)))
private theorem part138 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part7) (Route.bc part67))
private theorem part139 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part46) (Route.bc part46))
private theorem part140 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part137) (Route.bc part140))
private theorem part142 : Route 4 5 8 1 21 1 7 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 14 4 3 1 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part141))))
private theorem part143 : Route 5 5 8 0 2 22 10 :=
  (Route.split 5 5 4 4 0 0 1 1 11 11 10 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75)))
private theorem part144 : Route 5 8 9 1 3 17 21 :=
  (Route.split 5 8 4 5 1 0 1 2 7 10 21 (Route.bc (Route.ab part142)) (Route.bc part143))
private theorem part145 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part146 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part145)
private theorem part147 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part146))
private theorem part148 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part147)) (Route.bc part4))
private theorem part149 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 2 3 6 1 8 4 0 :=
  (Route.split 2 3 3 3 0 1 5 3 2 2 0 (Route.bc part149) (Route.bc part16))
private theorem part151 : Route 3 4 6 1 10 8 0 :=
  (Route.bc (Route.split 3 6 2 2 1 0 4 6 0 0 8 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part124))))
private theorem part152 : Route 3 6 9 1 25 0 8 :=
  (Route.split 3 6 4 5 1 0 10 15 0 0 8 (Route.bc part151) (Route.bc part126))
private theorem part153 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part154 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part9))))
private theorem part155 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part153)) (Route.bc part154))
private theorem part156 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part155) (Route.bc part155))
private theorem part157 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc part155) part156)
private theorem part158 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part99) part100)
private theorem part159 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part158)))))
private theorem part160 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part44)) (Route.bc part15))
private theorem part162 : Route 3 3 4 1 1 3 4 :=
  (Route.split 3 3 1 3 1 0 0 1 0 3 4 (Route.bc (Route.ab part161)) part154)
private theorem part163 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part161)) part162)
private theorem part164 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part159)) (Route.bc part163)))
private theorem part165 : Route 3 5 9 2 1 15 3 :=
  (Route.split 3 5 4 5 0 2 0 1 8 7 3 (Route.bc part160) (Route.bc part164))
private theorem part166 : Route 5 6 9 2 24 1 12 :=
  (Route.bc (Route.split 5 9 3 3 0 2 9 15 9 3 1 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part165))))
private theorem part167 : Route 6 8 9 3 1 23 20 :=
  (Route.bc (Route.split 6 9 3 5 1 2 0 1 8 12 23 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part166))))
private theorem part168 : Route 8 9 11 4 40 41 0 :=
  (Route.split 8 9 5 6 1 3 17 23 21 20 0 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part167)))
private theorem part169 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36))))
private theorem part170 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part104)))
private theorem part171 : Route 2 4 5 0 0 5 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 0 0 2 2 5 (Route.bc part22) (Route.bc part22)))
private theorem part172 : Route 4 4 5 0 0 10 8 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 5 5 4 4 0 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part171)))))
private theorem part173 : Route 4 4 9 0 1 17 8 :=
  (Route.split 4 4 4 5 0 0 1 0 7 10 8 part170 part172)
private theorem part174 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part36 part68)
private theorem part175 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part174))))
private theorem part176 : Route 1 1 4 0 0 4 0 :=
  (Route.split 1 1 2 2 0 0 0 0 2 2 0 part57 part57)
private theorem part177 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part57 part44)
private theorem part178 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 0 1 4 4 0 part176 part177)
private theorem part179 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc part178) (Route.bc part178)))
private theorem part180 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc part178) (Route.bc part179)))
private theorem part181 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part154 part154)
private theorem part182 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part154 part181)
private theorem part183 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part182))))
private theorem part184 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 4 9 9 1 4 16 16 :=
  (Route.split 4 9 4 5 0 1 1 3 8 8 16 (Route.bc part173) (Route.bc part184))
private theorem part186 : Route 9 9 11 5 39 45 0 :=
  (Route.split 9 9 4 7 1 4 16 23 16 29 0 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part85)))
private theorem part187 : Route 9 11 17 9 86 0 35 :=
  (Route.split 9 11 8 9 4 5 41 45 0 0 35 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part186)))
private theorem part188 : Route 2 3 5 1 8 2 0 :=
  (Route.split 2 3 2 3 1 0 2 6 1 1 0 (Route.bc (Route.ab part67)) part95)
private theorem part189 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70))))
private theorem part190 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part70)) (Route.bc part189)))
private theorem part191 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part191))))
private theorem part193 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part189) (Route.bc part190))
private theorem part194 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part193)))))
private theorem part195 : Route 1 2 2 0 4 0 0 :=
  (Route.split 1 2 1 1 0 0 2 2 0 0 0 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part57)))
private theorem part196 : Route 2 2 2 0 0 0 4 :=
  (Route.split 2 2 1 1 0 0 0 0 0 0 4 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part195)))
private theorem part197 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part196) part7)
private theorem part198 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part5)) part95)
private theorem part199 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part197)) (Route.bc part198))
private theorem part200 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part199)))))
private theorem part201 : Route 4 5 8 1 23 1 6 :=
  (Route.split 4 5 3 5 1 0 8 15 0 1 6 (Route.bc (Route.ab part192)) part200)
private theorem part202 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part133) (Route.bc part133)))
private theorem part203 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part140)))
private theorem part204 : Route 4 5 9 1 25 2 6 :=
  (Route.split 4 5 4 5 1 0 10 15 1 1 6 (Route.bc (Route.ab part203)) part200)
private theorem part205 : Route 4 5 17 2 48 3 5 :=
  (Route.split 4 5 8 9 1 1 23 25 1 2 5 part201 part204)
private theorem part206 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 1 0 0 0 1 2 1 part47 part3)
private theorem part207 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part206 part6)
private theorem part208 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part207) (Route.bc part37)))
private theorem part209 : Route 2 4 17 1 4 14 3 :=
  (Route.split 2 4 8 9 0 1 2 2 7 7 3 part135 part208)
private theorem part210 : Route 4 4 17 2 3 28 6 :=
  (Route.ab (Route.bc (Route.split 4 17 2 2 1 1 14 14 3 3 3 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part209)))))
private theorem part211 : Route 4 6 17 3 42 2 9 :=
  (Route.bc (Route.split 4 17 2 4 1 2 14 28 3 6 2 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part210))))
private theorem part212 : Route 4 11 17 5 90 0 14 :=
  (Route.bc (Route.split 4 17 5 6 2 3 48 42 5 9 0 (Route.bc part205) (Route.bc part211)))
private theorem part213 : Route 8 11 17 10 85 0 28 :=
  (Route.ab (Route.bc (Route.split 11 17 4 4 5 5 0 0 14 14 85 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part212)))))
private theorem part214 : Route 11 12 17 15 0 80 42 :=
  (Route.bc (Route.split 11 17 4 8 5 10 0 0 14 28 80 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part213))))
private theorem part215 : Route 11 17 21 24 0 77 71 :=
  (Route.split 11 17 9 12 9 15 0 0 35 42 71 (Route.bc (Route.ab part187)) (Route.bc part214))
private theorem part216 : Route 11 17 42 46 0 157 49 :=
  (Route.split 11 17 21 21 22 24 0 0 80 77 49 part132 part215)
private theorem part217 : Route 4 6 9 2 2 14 10 :=
  (Route.bc (Route.split 4 9 3 3 1 1 1 1 5 5 14 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52))))
private theorem part218 : Route 4 9 9 3 3 13 15 :=
  (Route.bc (Route.split 4 9 3 6 1 2 1 2 5 10 13 (Route.bc (Route.ab part52)) (Route.bc part217)))
private theorem part219 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part9)))
private theorem part220 : Route 3 3 9 0 2 16 3 :=
  (Route.split 3 3 4 5 0 0 1 1 7 9 3 part219 part155)
private theorem part221 : Route 3 7 9 1 31 1 8 :=
  (Route.bc (Route.split 3 9 3 4 0 1 16 15 3 5 1 (Route.bc (Route.ab part220)) (Route.bc part52)))
private theorem part222 : Route 6 7 9 2 30 2 16 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 1 1 8 8 30 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part221)))))
private theorem part223 : Route 7 9 9 3 3 24 29 :=
  (Route.split 7 9 3 6 1 2 1 2 8 16 29 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part222)))
private theorem part224 : Route 9 9 11 6 37 44 0 :=
  (Route.split 9 9 4 7 3 3 13 24 15 29 0 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part223)))
private theorem part225 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part146)
private theorem part226 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part225) (Route.bc (Route.ab part44))))
private theorem part227 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part226)
private theorem part228 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part227)) (Route.bc part6)))
private theorem part229 : Route 2 5 5 0 3 4 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 1 2 2 3 4 (Route.bc part6) (Route.bc part228)))
private theorem part230 : Route 5 5 5 2 1 8 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 2 5 3 4 7 1 (Route.bc (Route.ab (Route.bc part229))) (Route.bc (Route.ab part164)))))
private theorem part231 : Route 5 5 9 2 2 22 8 :=
  (Route.split 5 5 4 5 0 2 1 1 11 11 8 (Route.bc (Route.ab part75)) (Route.bc part230))
private theorem part232 : Route 3 5 6 0 12 0 9 :=
  (Route.split 3 5 3 3 0 0 6 6 0 0 9 (Route.bc part94) (Route.bc part94))
private theorem part233 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part5) (Route.bc part48))
private theorem part234 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part5) part233)
private theorem part235 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab (Route.bc part100))))))
private theorem part236 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 3 3 6 0 4 6 4 :=
  (Route.split 3 3 3 3 0 0 2 2 3 3 4 part236 part236)
private theorem part238 : Route 3 5 6 1 11 3 5 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 6 1 4 3 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part237))))
private theorem part239 : Route 5 6 6 1 3 11 14 :=
  (Route.bc (Route.split 5 6 3 3 0 1 0 3 9 5 11 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part238))))
private theorem part240 : Route 5 6 9 1 3 23 11 :=
  (Route.split 5 6 3 6 0 1 0 3 9 14 11 (Route.bc (Route.ab part232)) (Route.bc part239))
private theorem part241 : Route 5 9 11 3 5 19 21 :=
  (Route.split 5 9 5 6 2 1 2 3 8 11 21 (Route.bc part231) (Route.bc part240))
private theorem part242 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part5 part67)
private theorem part243 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part24) (Route.bc part242)))
private theorem part244 : Route 2 4 6 0 3 6 3 :=
  (Route.split 2 4 2 4 0 0 1 2 2 4 3 (Route.bc part133) (Route.bc part202))
private theorem part245 : Route 4 4 6 1 2 10 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 6 4 3 3 2 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part243)))))
private theorem part246 : Route 4 6 6 2 14 1 9 :=
  (Route.bc (Route.split 4 6 2 4 1 1 4 10 3 6 1 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part245))))
private theorem part247 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part9) (Route.bc part16))
private theorem part248 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part154))) (Route.bc (Route.ab part96)))
private theorem part249 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part248))))
private theorem part250 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 3 3 0 1 9 6 0 1 14 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part249)))
private theorem part251 : Route 6 6 9 3 2 23 13 :=
  (Route.split 6 6 4 5 2 1 1 1 9 14 13 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part250)))
private theorem part252 : Route 6 9 11 5 3 25 21 :=
  (Route.split 6 9 5 6 2 3 1 2 12 13 21 (Route.bc (Route.ab part166)) (Route.bc part251))
private theorem part253 : Route 9 11 11 8 44 0 42 :=
  (Route.bc (Route.split 9 11 5 6 3 5 19 25 21 21 0 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 9 11 20 14 81 0 36 :=
  (Route.split 9 11 9 11 6 8 37 44 0 0 36 (Route.bc part224) part253)
private theorem part255 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part26) (Route.bc part26))
private theorem part256 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part23) (Route.bc part67))
private theorem part257 : Route 3 4 6 1 11 7 0 :=
  (Route.split 3 4 2 4 1 0 3 8 2 5 0 (Route.bc (Route.ab part256)) (Route.bc part113))
private theorem part258 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part257))))
private theorem part259 : Route 4 5 11 1 28 18 0 :=
  (Route.split 4 5 5 6 0 1 15 13 7 11 0 (Route.bc part200) part258)
private theorem part260 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part24) (Route.bc part24)))
private theorem part261 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part49)))
private theorem part262 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part26)) part261)
private theorem part263 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part262))))
private theorem part264 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part5) (Route.bc (Route.ab part46)))
private theorem part265 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 2 4 0 0 4 5 0 2 2 (Route.bc (Route.ab part46)) part264)
private theorem part266 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part265))))
private theorem part267 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))
private theorem part268 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part267) (Route.bc part162))
private theorem part269 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 10 5 3 1 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part268))))
private theorem part270 : Route 4 6 11 2 31 17 0 :=
  (Route.split 4 6 5 6 1 1 12 19 9 8 0 (Route.bc part263) (Route.bc part269))
private theorem part271 : Route 4 11 11 3 59 0 16 :=
  (Route.split 4 11 5 6 1 2 28 31 0 0 16 (Route.bc part259) (Route.bc part270))
private theorem part272 : Route 8 11 11 6 56 0 32 :=
  (Route.ab (Route.bc (Route.split 11 11 4 4 3 3 0 0 16 16 56 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part271)))))
private theorem part273 : Route 11 11 12 9 0 48 53 :=
  (Route.split 11 11 4 8 3 6 0 0 16 32 53 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part272)))
private theorem part274 : Route 11 11 20 15 0 80 47 :=
  (Route.split 11 11 8 12 6 9 0 0 32 48 47 (Route.bc (Route.ab part272)) part273)
private theorem part275 : Route 11 20 20 29 0 66 83 :=
  (Route.bc (Route.split 11 20 9 11 14 15 0 0 36 47 66 (Route.bc (Route.ab part254)) (Route.bc part274)))
private theorem part276 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part6)) (Route.bc part17)))
private theorem part277 : Route 2 2 4 0 2 6 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 1 1 0 0 6 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part117))))
private theorem part278 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part116) (Route.bc part116)))
private theorem part279 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part4) (Route.bc part4))
private theorem part280 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part279))))
private theorem part281 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part277)) (Route.bc part280))
private theorem part282 : Route 2 5 6 0 17 4 1 :=
  (Route.split 2 5 2 4 0 0 4 13 2 2 1 (Route.bc (Route.ab part6)) (Route.bc part281))
private theorem part283 : Route 2 5 11 1 27 8 0 :=
  (Route.split 2 5 5 6 1 0 10 17 4 4 0 (Route.bc part276) part282)
private theorem part284 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab part37)) (Route.bc part55)))
private theorem part285 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part26 part17)
private theorem part286 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 1 0 12 12 2 3 0 (Route.bc part285) (Route.bc part55)))
private theorem part287 : Route 2 9 11 1 44 10 0 :=
  (Route.split 2 9 5 6 0 1 20 24 5 5 0 (Route.bc part284) (Route.bc part286))
private theorem part288 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part44 (Route.ab part44))
private theorem part289 : Route 1 1 11 0 5 6 0 :=
  (Route.split 1 1 5 6 0 0 2 3 3 3 0 part70 part288)
private theorem part290 : Route 1 2 11 0 10 6 0 :=
  (Route.bc (Route.split 1 11 1 1 0 0 5 5 0 0 6 (Route.bc part289) (Route.bc part289)))
private theorem part291 : Route 1 4 11 0 20 6 0 :=
  (Route.bc (Route.split 1 11 2 2 0 0 10 10 0 0 6 (Route.bc part290) (Route.bc part290)))
private theorem part292 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part288) (Route.bc part288)))
private theorem part293 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part292) (Route.bc part101)))
private theorem part294 : Route 1 5 11 0 25 6 0 :=
  (Route.split 1 5 5 6 0 0 10 15 3 3 0 (Route.bc part73) part293)
private theorem part295 : Route 1 9 11 0 45 6 0 :=
  (Route.bc (Route.split 1 11 4 5 0 0 20 25 0 0 6 (Route.bc part291) (Route.bc part294)))
private theorem part296 : Route 3 9 11 1 44 16 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 2 0 1 6 10 0 0 44 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part287)))))
private theorem part297 : Route 5 9 11 2 43 26 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 1 1 10 16 0 0 43 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part296)))))
private theorem part298 : Route 5 11 11 3 51 0 25 :=
  (Route.split 5 11 2 9 1 2 8 43 0 0 25 (Route.bc (Route.ab part283)) (Route.bc part297))
private theorem part299 : Route 10 11 11 6 48 0 50 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 3 3 0 0 25 25 48 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part298)))))
private theorem part300 : Route 11 11 20 12 0 100 42 :=
  (Route.split 11 11 10 10 6 6 0 0 50 50 42 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part299)))
private theorem part301 : Route 11 20 22 24 0 84 88 :=
  (Route.split 11 20 11 11 12 12 0 0 42 42 88 (Route.bc part300) (Route.bc part300))
private theorem part302 : Route 11 20 42 53 0 150 59 :=
  (Route.split 11 20 20 22 29 24 0 0 66 84 59 part275 part301)
private theorem part303 : Route 11 37 42 99 0 104 108 :=
  (Route.bc (Route.split 11 42 17 20 46 53 0 0 49 59 104 (Route.bc part216) (Route.bc part302)))
private theorem part304 : Route 3 4 7 0 15 8 1 :=
  (Route.split 3 4 3 4 0 0 7 8 3 5 1 (Route.bc (Route.ab part219)) (Route.bc part113))
private theorem part305 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part199)))))
private theorem part306 : Route 3 5 7 1 19 7 0 :=
  (Route.split 3 5 2 5 1 0 4 15 2 5 0 (Route.bc (Route.ab part80)) (Route.bc part305))
private theorem part307 : Route 3 7 9 1 34 1 7 :=
  (Route.split 3 7 4 5 0 1 15 19 1 0 7 (Route.bc part304) (Route.bc part306))
private theorem part308 : Route 3 9 11 2 49 12 0 :=
  (Route.split 3 9 4 7 1 1 15 34 5 7 0 (Route.bc part52) (Route.bc part307))
private theorem part309 : Route 6 9 11 4 47 24 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 2 2 12 12 0 0 47 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308)))))
private theorem part310 : Route 9 11 12 8 48 0 43 :=
  (Route.split 9 11 6 6 4 4 24 24 0 0 43 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part309)))
private theorem part311 : Route 9 11 24 13 102 0 38 :=
  (Route.split 9 11 12 12 8 5 48 54 0 0 38 part310 part130)
private theorem part312 : Route 9 11 45 23 194 0 28 :=
  (Route.split 9 11 21 24 10 13 92 102 0 0 28 part131 part311)
private theorem part313 : Route 9 11 18 11 76 0 39 :=
  (Route.split 9 11 9 9 6 5 37 39 0 0 39 (Route.bc part224) (Route.bc part186))
private theorem part314 : Route 9 11 27 17 113 0 33 :=
  (Route.split 9 11 9 18 6 11 37 76 0 0 33 (Route.bc part224) part313)
private theorem part315 : Route 9 11 45 28 189 0 22 :=
  (Route.split 9 11 18 27 11 17 76 113 0 0 22 part313 part314)
private theorem part316 : Route 11 18 45 51 0 166 50 :=
  (Route.bc (Route.split 11 45 9 9 23 28 0 0 28 22 166 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part315))))
private theorem part317 : Route 10 11 22 12 96 0 44 :=
  (Route.split 10 11 11 11 6 6 48 48 0 0 44 part299 part299)
private theorem part318 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part145)) part1)
private theorem part319 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part318) (Route.bc part44)))
private theorem part320 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part319)) (Route.bc part7))
private theorem part321 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part320 part9)
private theorem part322 : Route 2 5 6 0 13 1 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 5 8 2 3 1 (Route.bc (Route.ab part24)) (Route.bc part321)))
private theorem part323 : Route 5 6 6 1 2 12 14 :=
  (Route.bc (Route.split 5 6 2 4 0 1 1 1 5 9 12 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part263))))
private theorem part324 : Route 5 6 10 2 3 23 11 :=
  (Route.split 5 6 4 6 1 1 1 2 9 14 11 (Route.bc (Route.ab part263)) (Route.bc part323))
private theorem part325 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24))))
private theorem part326 : Route 2 6 6 0 15 1 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 10 2 4 1 (Route.bc (Route.ab part24)) (Route.bc part325)))
private theorem part327 : Route 2 3 6 0 6 0 4 :=
  (Route.split 2 3 3 3 0 0 3 3 0 0 4 part153 part153)
private theorem part328 : Route 2 6 6 0 15 0 7 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 6 3 4 0 (Route.bc part27) (Route.bc part327)))
private theorem part329 : Route 4 6 6 0 15 1 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 1 0 6 7 15 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part328)))))
private theorem part330 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part5) (Route.bc part5))
private theorem part331 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part5) part330)
private theorem part332 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part79 part90)
private theorem part333 : Route 2 6 6 1 3 4 5 :=
  (Route.split 2 6 3 3 0 1 3 0 2 2 5 (Route.bc part331) (Route.bc part332))
private theorem part334 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part67)))
private theorem part335 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part334)) part113)
private theorem part336 : Route 4 6 6 2 2 8 10 :=
  (Route.split 4 6 3 3 1 1 1 1 4 4 10 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part335)))
private theorem part337 : Route 6 6 6 3 1 12 15 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 8 5 10 1 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part336)))))
private theorem part338 : Route 6 6 10 3 2 28 12 :=
  (Route.split 6 6 4 6 0 3 1 1 13 15 12 (Route.bc (Route.ab part329)) (Route.bc part337))
private theorem part339 : Route 6 10 11 5 51 23 0 :=
  (Route.split 6 10 5 6 2 3 23 28 11 12 0 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part338)))
private theorem part340 : Route 4 5 11 2 26 16 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 8 8 0 0 26 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part283)))))
private theorem part341 : Route 5 6 11 3 24 25 0 :=
  (Route.bc (Route.split 5 11 2 4 1 2 8 16 0 0 25 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 6 10 11 6 50 21 0 :=
  (Route.bc (Route.split 6 11 5 5 3 3 25 25 0 0 21 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part341))))
private theorem part343 : Route 10 11 12 11 44 0 45 :=
  (Route.split 10 11 6 6 5 6 23 21 0 0 45 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part342)))
private theorem part344 : Route 10 11 23 17 92 0 39 :=
  (Route.split 10 11 11 12 6 11 48 44 0 0 39 part299 part343)
private theorem part345 : Route 10 11 45 29 188 0 27 :=
  (Route.split 10 11 22 23 12 17 96 92 0 0 27 part317 part344)
private theorem part346 : Route 11 19 45 57 0 160 49 :=
  (Route.bc (Route.split 11 45 9 10 28 29 0 0 22 27 160 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part345))))
private theorem part347 : Route 11 37 45 108 0 109 99 :=
  (Route.bc (Route.split 11 45 18 19 51 57 0 0 50 49 109 (Route.bc part316) (Route.bc part346)))
private theorem part348 : Route 11 37 87 207 0 213 0 :=
  (Route.split 11 37 42 45 99 108 0 0 104 109 0 part303 part347)
private theorem part349 : Route 4 5 11 1 23 22 0 :=
  (Route.split 4 5 5 6 0 1 10 13 11 11 0 (Route.bc part75) part258)
private theorem part350 : Route 5 8 11 2 44 22 0 :=
  (Route.bc (Route.split 5 11 4 4 1 1 22 22 0 0 22 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part349))))
private theorem part351 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part154)))
private theorem part352 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part198)) (Route.bc part351))
private theorem part353 : Route 3 5 11 2 22 13 0 :=
  (Route.split 3 5 5 6 1 1 8 14 7 6 0 (Route.bc part352) part249)
private theorem part354 : Route 5 7 11 3 35 21 0 :=
  (Route.bc (Route.split 5 11 3 4 2 1 13 22 0 0 21 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part349))))
private theorem part355 : Route 5 11 11 4 57 0 20 :=
  (Route.split 5 11 4 7 1 3 22 35 0 0 20 (Route.bc (Route.ab part349)) (Route.bc part354))
private theorem part356 : Route 5 11 19 6 101 0 18 :=
  (Route.split 5 11 8 11 2 4 44 57 0 0 18 (Route.bc part350) part355)
private theorem part357 : Route 10 11 19 12 95 0 36 :=
  (Route.ab (Route.bc (Route.split 11 19 5 5 6 6 0 0 18 18 95 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part356)))))
private theorem part358 : Route 4 5 5 0 10 0 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 6 6 10 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))))
private theorem part359 : Route 3 4 5 0 12 6 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 6 0 0 6 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122))))
private theorem part360 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part189) (Route.bc part189)))
private theorem part361 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part47 part5)
private theorem part362 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part177))))
private theorem part363 : Route 2 2 5 0 2 8 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 1 1 0 0 8 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part362))))
private theorem part364 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part363))))
private theorem part365 : Route 3 4 5 1 11 3 1 :=
  (Route.ab (Route.bc (Route.split 4 5 1 2 0 1 2 1 0 1 11 (Route.bc (Route.ab part360)) (Route.bc (Route.ab part364)))))
private theorem part366 : Route 4 5 6 1 9 1 11 :=
  (Route.split 4 5 3 3 0 1 6 3 0 1 11 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part365)))
private theorem part367 : Route 4 5 11 1 19 1 11 :=
  (Route.split 4 5 5 6 0 1 10 9 0 1 11 part358 part366)
private theorem part368 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part81))))
private theorem part369 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part5)) (Route.bc part9))
private theorem part370 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part97)))
private theorem part371 : Route 5 5 6 2 2 8 12 :=
  (Route.split 5 5 3 3 1 1 1 1 4 4 12 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part370)))
private theorem part372 : Route 5 5 11 2 3 18 12 :=
  (Route.split 5 5 5 6 0 2 1 2 10 8 12 part368 part371)
private theorem part373 : Route 5 9 11 3 4 17 23 :=
  (Route.bc (Route.split 5 11 4 5 1 2 1 3 11 12 17 (Route.bc (Route.ab part367)) (Route.bc part372)))
private theorem part374 : Route 2 3 5 0 9 1 2 :=
  (Route.split 2 3 2 3 0 0 4 5 0 1 2 (Route.bc (Route.ab part46)) part149)
private theorem part375 : Route 2 5 6 0 15 5 1 :=
  (Route.split 2 5 3 3 0 0 6 9 3 2 1 (Route.bc part10) (Route.bc part374))
private theorem part376 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part293)))))
private theorem part377 : Route 4 5 6 0 15 11 1 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 5 6 1 0 15 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 6 6 0 1 14 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part249))))
private theorem part379 : Route 5 6 9 1 23 2 14 :=
  (Route.split 5 6 4 5 0 1 11 12 1 1 14 (Route.bc (Route.ab part377)) (Route.bc part378))
private theorem part380 : Route 2 6 9 1 3 7 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 1 2 2 3 7 (Route.bc part37) (Route.bc part208)))
private theorem part381 : Route 6 6 9 3 1 21 15 :=
  (Route.ab (Route.bc (Route.split 6 9 2 4 1 2 7 14 5 10 1 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part217)))))
private theorem part382 : Route 6 9 11 4 3 29 20 :=
  (Route.split 6 9 5 6 1 3 2 1 14 15 20 (Route.bc (Route.ab part379)) (Route.bc part381))
private theorem part383 : Route 9 11 11 7 46 0 43 :=
  (Route.bc (Route.split 9 11 5 6 3 4 17 29 23 20 0 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part382))))
private theorem part384 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part3)) part7)
private theorem part385 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part384) (Route.bc part384)))
private theorem part386 : Route 2 5 6 0 15 0 5 :=
  (Route.split 2 5 2 4 0 0 5 10 0 0 5 (Route.bc part384) (Route.bc part385))
private theorem part387 : Route 2 5 11 1 25 0 4 :=
  (Route.split 2 5 5 6 1 0 10 15 0 0 4 part276 part386)
private theorem part388 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part23) (Route.bc part23))
private theorem part389 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part23) (Route.bc part7))
private theorem part390 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part388 part389)
private theorem part391 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9)))
private theorem part392 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 2 1 6 7 3 part391 part219)
private theorem part393 : Route 3 5 8 0 19 3 6 :=
  (Route.bc (Route.split 3 8 2 3 0 0 6 13 3 3 3 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part392))))
private theorem part394 : Route 4 4 5 0 10 10 0 :=
  (Route.bc (Route.split 4 5 2 2 0 0 5 5 0 0 10 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part385))))
private theorem part395 : Route 4 5 8 0 20 0 10 :=
  (Route.split 4 5 4 4 0 0 10 10 0 0 10 (Route.bc part394) (Route.bc part394))
private theorem part396 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part385) (Route.bc part385))
private theorem part397 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part4 part4)
private theorem part398 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 2 5 2 1 1 (Route.bc part397) (Route.bc part49))
private theorem part399 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part189))))
private theorem part400 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part399))))
private theorem part401 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part398) (Route.bc part400))
private theorem part402 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part401)))))
private theorem part403 : Route 5 8 8 1 1 18 19 :=
  (Route.split 5 8 4 4 0 1 0 1 10 8 19 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part402)))
private theorem part404 : Route 5 8 11 1 4 25 18 :=
  (Route.split 5 8 3 8 0 1 3 1 6 19 18 (Route.bc (Route.ab part393)) (Route.bc part403))
private theorem part405 : Route 5 10 11 2 4 24 22 :=
  (Route.bc (Route.split 5 11 2 8 1 1 0 4 4 18 24 (Route.bc (Route.ab part387)) (Route.bc part404)))
private theorem part406 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part7 part46)
private theorem part407 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part406))))
private theorem part408 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part4) (Route.bc (Route.ab part47)))
private theorem part409 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part4) (Route.ab part408))
private theorem part410 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part406)) (Route.bc part409)))
private theorem part411 : Route 2 6 6 1 18 0 4 :=
  (Route.split 2 6 2 4 0 1 7 11 0 0 4 (Route.bc (Route.ab part406)) (Route.bc part410))
private theorem part412 : Route 2 6 10 1 32 0 4 :=
  (Route.split 2 6 4 6 0 1 14 18 0 0 4 (Route.bc part407) part411)
private theorem part413 : Route 4 6 10 2 31 0 8 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 1 0 0 4 4 31 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part412)))))
private theorem part414 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part415 : Route 4 5 6 0 12 12 2 :=
  (Route.split 4 5 3 3 0 0 6 6 6 6 2 (Route.bc (Route.ab part414)) (Route.bc (Route.ab part414)))
private theorem part416 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part23) part90)
private theorem part417 : Route 2 5 6 1 0 5 4 :=
  (Route.split 2 5 3 3 1 0 0 0 2 3 4 (Route.bc part80) (Route.bc part416))
private theorem part418 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part59)) part60)
private theorem part419 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part116)) (Route.bc part117)))
private theorem part420 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part45) (Route.bc part226))
private theorem part421 : Route 1 4 6 0 15 1 1 :=
  (Route.split 1 4 3 3 0 0 9 6 0 1 1 (Route.bc part419) (Route.bc part420))
private theorem part422 : Route 3 4 6 0 15 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 0 1 0 1 3 15 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part418)))))
private theorem part423 : Route 4 5 6 0 1 15 7 :=
  (Route.bc (Route.split 4 6 2 3 0 0 0 1 3 4 15 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part422))))
private theorem part424 : Route 5 6 6 1 20 0 11 :=
  (Route.bc (Route.split 5 6 2 4 1 0 5 15 4 7 0 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part423))))
private theorem part425 : Route 5 6 10 1 32 2 11 :=
  (Route.split 5 6 4 6 0 1 12 20 2 0 11 (Route.bc (Route.ab part415)) part424)
private theorem part426 : Route 6 7 10 2 2 31 15 :=
  (Route.bc (Route.split 6 10 2 5 1 1 0 2 4 11 31 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part425))))
private theorem part427 : Route 6 10 11 4 2 23 29 :=
  (Route.split 6 10 4 7 2 2 0 2 8 15 29 (Route.bc (Route.ab part413)) (Route.bc part426))
private theorem part428 : Route 10 11 11 6 47 0 51 :=
  (Route.bc (Route.split 10 11 5 6 2 4 24 23 22 29 0 (Route.bc (Route.ab part405)) (Route.bc (Route.ab part427))))
private theorem part429 : Route 11 11 19 13 0 94 40 :=
  (Route.split 11 11 9 10 7 6 0 0 43 51 40 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part428)))
private theorem part430 : Route 11 19 21 25 0 76 82 :=
  (Route.split 11 19 10 11 12 13 0 0 36 40 82 (Route.bc (Route.ab part357)) (Route.bc part429))
private theorem part431 : Route 4 4 6 0 0 12 8 :=
  (Route.split 4 4 3 3 0 0 0 0 6 6 8 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))
private theorem part432 : Route 2 4 6 0 12 0 4 :=
  (Route.split 2 4 3 3 0 0 6 6 0 0 4 (Route.bc part41) (Route.bc part41))
private theorem part433 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part335))))
private theorem part434 : Route 4 6 9 1 1 16 11 :=
  (Route.split 4 6 4 5 0 1 0 1 8 8 11 (Route.bc part431) (Route.bc part433))
private theorem part435 : Route 4 9 11 2 4 19 15 :=
  (Route.split 4 9 5 6 1 1 3 1 8 11 15 (Route.bc part184) (Route.bc part434))
private theorem part436 : Route 2 6 7 0 18 7 1 :=
  (Route.split 2 6 3 4 0 0 8 10 3 4 1 (Route.bc part321) (Route.bc part325))
private theorem part437 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc part100) part43)
private theorem part438 : Route 2 3 7 0 9 8 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 4 4 0 0 9 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part437)))))
private theorem part439 : Route 2 6 7 0 18 8 0 :=
  (Route.bc (Route.split 2 7 3 3 0 0 9 9 0 0 8 (Route.bc part438) (Route.bc part438)))
private theorem part440 : Route 4 6 7 0 18 15 1 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 0 0 7 8 1 0 18 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part439)))))
private theorem part441 : Route 4 7 11 1 32 1 14 :=
  (Route.split 4 7 5 6 1 0 14 18 0 1 14 (Route.bc part76) (Route.bc part440))
private theorem part442 : Route 5 6 7 1 17 17 1 :=
  (Route.split 5 6 3 4 0 1 6 11 9 8 1 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part433)))
private theorem part443 : Route 5 7 11 3 30 1 15 :=
  (Route.split 5 7 5 6 2 1 13 17 0 1 15 (Route.bc part83) (Route.bc part442))
private theorem part444 : Route 7 9 11 4 2 29 29 :=
  (Route.bc (Route.split 7 11 4 5 1 3 1 1 14 15 29 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part443))))
private theorem part445 : Route 9 11 11 6 48 0 44 :=
  (Route.bc (Route.split 9 11 4 7 2 4 19 29 15 29 0 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part444))))
private theorem part446 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part145)))
private theorem part447 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part12 part145)
private theorem part448 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part446) (Route.bc part447))
private theorem part449 : Route 2 2 2 1 1 1 1 :=
  (Route.split 2 2 1 1 1 0 1 0 0 1 1 (Route.bc (Route.ab (Route.bc part448))) (Route.bc (Route.ab part2)))
private theorem part450 : Route 2 2 3 1 1 2 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 1 1 (Route.bc (Route.ab part2)) part449)
private theorem part451 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part8)) (Route.bc part450))
private theorem part452 : Route 2 3 5 1 1 4 2 :=
  (Route.split 2 3 2 3 0 1 0 1 2 2 2 (Route.bc part23) part451)
private theorem part453 : Route 2 5 5 1 1 4 4 :=
  (Route.split 2 5 2 3 0 1 0 1 2 2 4 (Route.bc part22) (Route.bc part452))
private theorem part454 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part320)) part154)
private theorem part455 : Route 3 5 5 0 2 6 8 :=
  (Route.bc (Route.split 3 5 2 3 0 0 1 1 3 5 6 (Route.bc (Route.ab part10)) (Route.bc part454)))
private theorem part456 : Route 5 5 5 1 1 10 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 0 4 6 4 8 1 (Route.bc (Route.ab part453)) (Route.bc (Route.ab part455)))))
private theorem part457 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part7) part320)
private theorem part458 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part145) part145)
private theorem part459 : Route 1 1 3 0 1 2 1 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 1 part145 part458)
private theorem part460 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part145 part146)
private theorem part461 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part460) (Route.bc part44)))
private theorem part462 : Route 1 3 3 0 2 2 2 :=
  (Route.split 1 3 1 2 0 0 1 1 1 1 2 (Route.bc part459) (Route.bc part461))
private theorem part463 : Route 3 3 3 1 1 4 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 2 2 2 2 1 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part451)))))
private theorem part464 : Route 3 3 5 1 1 7 4 :=
  (Route.split 3 3 2 3 0 1 0 1 3 4 4 (Route.bc (Route.ab part320)) part463)
private theorem part465 : Route 3 5 5 1 1 7 7 :=
  (Route.split 3 5 2 3 0 1 0 1 3 4 7 (Route.bc (Route.ab part457)) (Route.bc part464))
private theorem part466 : Route 5 5 6 1 13 15 1 :=
  (Route.split 5 5 3 3 1 0 7 6 7 8 1 (Route.bc (Route.ab part465)) (Route.bc (Route.ab part455)))
private theorem part467 : Route 5 5 11 2 23 27 0 :=
  (Route.split 5 5 5 6 1 1 10 13 12 15 0 (Route.bc (Route.ab part456)) part466)
private theorem part468 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part5))))
private theorem part469 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part44) (Route.bc part319))
private theorem part470 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part16))))
private theorem part471 : Route 3 3 5 1 1 7 3 :=
  (Route.split 3 3 2 3 0 1 1 0 3 4 3 (Route.bc (Route.ab part468)) (Route.bc part470))
private theorem part472 : Route 3 5 5 1 1 6 7 :=
  (Route.split 3 5 2 3 0 1 0 1 3 3 7 (Route.bc (Route.ab part457)) (Route.bc part471))
private theorem part473 : Route 5 5 6 1 13 14 1 :=
  (Route.split 5 5 3 3 0 1 6 7 8 6 1 (Route.bc (Route.ab part455)) (Route.bc (Route.ab (Route.bc part472))))
private theorem part474 : Route 5 5 11 2 23 26 0 :=
  (Route.split 5 5 5 6 1 1 10 13 12 14 0 (Route.bc (Route.ab part456)) part473)
private theorem part475 : Route 5 10 11 4 53 21 0 :=
  (Route.bc (Route.split 5 11 5 5 2 2 27 26 0 0 21 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part474))))
private theorem part476 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part351)))
private theorem part477 : Route 3 3 3 0 1 4 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 4 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part468))))
private theorem part478 : Route 3 3 5 0 1 7 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 4 5 (Route.bc (Route.ab part320)) part477)
private theorem part479 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part420)) (Route.bc (Route.ab part26))))
private theorem part480 : Route 3 3 5 0 1 8 4 :=
  (Route.split 3 3 1 4 0 0 0 1 2 6 4 (Route.bc (Route.ab part469)) part479)
private theorem part481 : Route 3 5 6 0 15 9 1 :=
  (Route.split 3 5 3 3 0 0 7 8 5 4 1 (Route.bc (Route.ab part478)) (Route.bc (Route.ab part480)))
private theorem part482 : Route 3 5 11 1 28 14 0 :=
  (Route.split 3 5 5 6 1 0 13 15 5 9 0 (Route.bc part476) part481)
private theorem part483 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part23)) (Route.bc part320))
private theorem part484 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part483)) (Route.bc part351))
private theorem part485 : Route 3 5 6 0 18 6 1 :=
  (Route.split 3 5 3 3 0 0 9 9 3 3 1 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155)))
private theorem part486 : Route 3 5 11 1 28 13 0 :=
  (Route.split 3 5 5 6 1 0 10 18 7 6 0 (Route.bc part484) part485)
private theorem part487 : Route 5 6 11 2 27 27 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 14 13 0 0 27 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part486))))
private theorem part488 : Route 2 5 5 0 13 0 5 :=
  (Route.split 2 5 2 3 0 0 5 8 0 0 5 (Route.bc part384) (Route.bc part483))
private theorem part489 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part6) (Route.bc part6)))
private theorem part490 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part139)) (Route.bc part162))
private theorem part491 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part490))))
private theorem part492 : Route 5 5 6 1 1 12 12 :=
  (Route.split 5 5 2 4 0 1 0 1 5 7 12 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part491)))
private theorem part493 : Route 5 6 11 2 27 26 0 :=
  (Route.split 5 6 5 6 1 1 12 15 12 14 0 (Route.bc (Route.ab part492)) (Route.bc part250))
private theorem part494 : Route 6 10 11 4 53 25 0 :=
  (Route.bc (Route.split 6 11 5 5 2 2 27 26 0 0 25 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 10 11 11 8 46 0 49 :=
  (Route.split 10 11 5 6 4 4 21 25 0 0 49 (Route.bc (Route.ab part475)) (Route.bc (Route.ab part494)))
private theorem part496 : Route 11 11 19 14 0 93 40 :=
  (Route.split 11 11 9 10 6 8 0 0 44 49 40 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part495)))
private theorem part497 : Route 11 19 22 27 0 80 80 :=
  (Route.split 11 19 11 11 14 13 0 0 40 40 80 (Route.bc part496) (Route.bc part429))
private theorem part498 : Route 11 19 43 52 0 156 55 :=
  (Route.split 11 19 21 22 25 27 0 0 76 80 55 part430 part497)
private theorem part499 : Route 1 4 5 0 8 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 4 4 0 0 3 (Route.bc part71) (Route.bc part71)))
private theorem part500 : Route 1 5 7 0 14 0 3 :=
  (Route.split 1 5 3 4 0 0 6 8 0 0 3 (Route.bc part72) (Route.bc part499))
private theorem part501 : Route 2 5 7 0 14 0 6 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 0 0 3 3 14 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part500)))))
private theorem part502 : Route 4 5 7 0 14 0 12 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 0 0 0 6 6 14 (Route.bc (Route.ab part501)) (Route.bc (Route.ab part501)))))
private theorem part503 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 1 2 5 4 3 (Route.bc part154) (Route.bc part236))
private theorem part504 : Route 3 5 6 0 15 3 5 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 2 3 3 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part503))))
private theorem part505 : Route 2 4 6 2 0 4 2 :=
  (Route.split 2 4 3 3 1 1 0 0 2 2 2 (Route.bc part256) (Route.bc part256))
private theorem part506 : Route 4 5 6 2 13 0 7 :=
  (Route.bc (Route.split 4 6 2 3 2 0 4 9 2 5 0 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part266))))
private theorem part507 : Route 5 6 7 2 3 12 13 :=
  (Route.split 5 6 3 4 0 2 3 0 5 7 13 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part506)))
private theorem part508 : Route 5 7 10 2 3 25 12 :=
  (Route.split 5 7 4 6 0 2 0 3 12 13 12 (Route.bc (Route.ab part502)) (Route.bc part507))
private theorem part509 : Route 5 10 14 4 6 24 23 :=
  (Route.split 5 10 7 7 2 2 3 3 12 12 23 (Route.bc part508) (Route.bc part508))
private theorem part510 : Route 5 10 21 6 9 36 21 :=
  (Route.split 5 10 7 14 2 4 3 6 12 24 21 (Route.bc part508) part509)
private theorem part511 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part46)) part49)
private theorem part512 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part154) (Route.bc part154))
private theorem part513 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part511)) (Route.bc part512)))
private theorem part514 : Route 3 5 10 1 3 17 4 :=
  (Route.split 3 5 4 6 0 1 0 3 8 9 4 (Route.bc part160) part513)
private theorem part515 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part155) (Route.bc part490))
private theorem part516 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 3 7 0 1 1 2 3 6 8 (Route.bc part155) part515)
private theorem part517 : Route 5 6 10 2 26 2 12 :=
  (Route.bc (Route.split 5 10 3 3 1 1 17 9 4 8 2 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part516))))
private theorem part518 : Route 6 10 10 4 4 24 24 :=
  (Route.split 6 10 5 5 2 2 2 2 12 12 24 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part517)))
private theorem part519 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part45) part91)
private theorem part520 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part519)))))
private theorem part521 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab part153)) (Route.bc part93))
private theorem part522 : Route 3 5 5 0 0 5 10 :=
  (Route.split 3 5 2 3 0 0 0 0 2 3 10 (Route.bc (Route.ab part520)) (Route.bc part521))
private theorem part523 : Route 5 5 6 0 15 15 0 :=
  (Route.split 5 5 3 3 0 0 5 10 10 5 0 (Route.bc (Route.ab part522)) (Route.bc (Route.ab (Route.bc part522))))
private theorem part524 : Route 5 6 10 1 27 1 14 :=
  (Route.split 5 6 5 5 1 0 12 15 1 0 14 (Route.bc part378) (Route.bc part523))
private theorem part525 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part124))))
private theorem part526 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 1 0 7 9 0 0 11 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part525)))
private theorem part527 : Route 4 6 6 2 2 9 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 5 4 4 5 2 (Route.bc (Route.ab (Route.bc part333))) (Route.bc (Route.ab part333)))))
private theorem part528 : Route 6 6 6 3 1 13 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 9 5 9 1 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part527)))))
private theorem part529 : Route 6 6 10 4 1 24 13 :=
  (Route.split 6 6 4 6 1 3 0 1 11 13 13 (Route.bc (Route.ab part526)) part528)
private theorem part530 : Route 6 10 11 5 2 27 23 :=
  (Route.split 6 10 5 6 1 4 1 1 14 13 23 (Route.bc (Route.ab part524)) (Route.bc part529))
private theorem part531 : Route 6 10 21 9 6 51 19 :=
  (Route.split 6 10 10 11 4 5 4 2 24 27 19 part518 part530)
private theorem part532 : Route 10 11 21 15 87 0 40 :=
  (Route.bc (Route.split 10 21 5 6 6 9 36 51 21 19 0 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part531))))
private theorem part533 : Route 11 19 21 25 0 77 81 :=
  (Route.bc (Route.split 11 21 9 10 10 15 0 0 41 40 77 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part532))))
private theorem part534 : Route 3 5 5 0 10 0 9 :=
  (Route.split 3 5 2 3 0 0 4 6 0 0 9 (Route.bc (Route.ab part191)) (Route.bc part94))
private theorem part535 : Route 5 5 7 0 1 20 10 :=
  (Route.split 5 5 3 4 0 0 0 1 9 11 10 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part75)))
private theorem part536 : Route 3 5 7 0 20 2 5 :=
  (Route.split 3 5 2 5 0 0 5 15 1 1 5 (Route.bc (Route.ab part369)) part305)
private theorem part537 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part5)) (Route.bc part16))
private theorem part538 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part122))))
private theorem part539 : Route 3 5 7 1 19 0 5 :=
  (Route.split 3 5 3 4 0 1 9 10 0 0 5 (Route.bc (Route.ab part94)) (Route.bc part538))
private theorem part540 : Route 5 6 7 1 2 19 10 :=
  (Route.bc (Route.split 5 7 3 3 0 1 2 0 5 5 19 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part539))))
private theorem part541 : Route 5 7 11 1 3 20 19 :=
  (Route.split 5 7 5 6 0 1 1 2 10 10 19 (Route.bc part535) (Route.bc part540))
private theorem part542 : Route 2 4 4 1 0 3 3 :=
  (Route.split 2 4 2 2 1 0 0 0 1 2 3 (Route.bc part206) (Route.bc part36))
private theorem part543 : Route 4 4 6 1 10 11 0 :=
  (Route.split 4 4 2 4 1 0 3 7 3 8 0 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part170)))
private theorem part544 : Route 4 6 7 1 19 0 11 :=
  (Route.split 4 6 3 4 0 1 9 10 0 0 11 (Route.bc (Route.ab part525)) (Route.bc part543))
private theorem part545 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part153)))
private theorem part546 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 1 0 5 8 3 (Route.bc part154) part545)
private theorem part547 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 1 0 1 0 4 8 3 (Route.bc part162) (Route.bc part137))
private theorem part548 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part546) (Route.bc part547))
private theorem part549 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 12 6 6 12 1 (Route.bc (Route.ab (Route.bc part548))) (Route.bc (Route.ab part548)))))
private theorem part550 : Route 6 7 11 3 1 29 17 :=
  (Route.split 6 7 4 7 1 2 0 1 11 18 17 (Route.bc (Route.ab part544)) part549)
private theorem part551 : Route 7 11 11 4 49 0 36 :=
  (Route.bc (Route.split 7 11 5 6 1 3 20 29 19 17 0 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part550))))
private theorem part552 : Route 4 5 6 0 15 0 10 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 5 5 15 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part386)))))
private theorem part553 : Route 5 6 11 2 3 22 13 :=
  (Route.split 5 6 4 7 0 2 0 3 10 12 13 (Route.bc (Route.ab part552)) part507)
private theorem part554 : Route 2 6 6 0 18 0 6 :=
  (Route.split 2 6 3 3 0 0 9 9 0 0 6 (Route.bc part124) (Route.bc part124))
private theorem part555 : Route 5 6 6 0 18 1 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 0 1 6 8 18 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part107)))))
private theorem part556 : Route 6 6 11 3 2 26 15 :=
  (Route.split 6 6 5 6 0 3 1 1 14 12 15 (Route.bc (Route.ab part555)) part337)
private theorem part557 : Route 6 11 11 5 48 0 28 :=
  (Route.bc (Route.split 6 11 5 6 2 3 22 26 13 15 0 (Route.bc (Route.ab part553)) (Route.bc (Route.ab part556))))
private theorem part558 : Route 11 11 12 10 0 56 43 :=
  (Route.split 11 11 6 6 5 5 0 0 28 28 43 (Route.bc (Route.ab part557)) (Route.bc (Route.ab part557)))
private theorem part559 : Route 11 11 19 14 0 92 39 :=
  (Route.split 11 11 7 12 4 10 0 0 36 56 39 (Route.bc (Route.ab part551)) part558)
private theorem part560 : Route 11 19 22 28 0 78 78 :=
  (Route.split 11 19 11 11 14 14 0 0 39 39 78 (Route.bc part559) (Route.bc part559))
private theorem part561 : Route 11 19 43 53 0 155 53 :=
  (Route.split 11 19 21 22 25 28 0 0 77 78 53 part533 part560)
private theorem part562 : Route 11 38 43 105 0 103 108 :=
  (Route.bc (Route.split 11 43 19 19 52 53 0 0 55 53 103 (Route.bc part498) (Route.bc part561)))
private theorem part563 : Route 11 11 38 27 0 186 26 :=
  (Route.split 11 11 19 19 14 13 0 0 92 94 26 part559 part429)
private theorem part564 : Route 11 22 38 54 0 159 52 :=
  (Route.bc (Route.split 11 38 11 11 27 27 0 0 26 26 159 (Route.bc part563) (Route.bc part563)))
private theorem part565 : Route 11 38 44 108 0 104 105 :=
  (Route.split 11 38 22 22 54 54 0 0 52 52 105 (Route.bc part564) (Route.bc part564))
private theorem part566 : Route 11 38 87 213 0 207 0 :=
  (Route.split 11 38 43 44 105 108 0 0 103 104 0 part562 part565)
private theorem part567 : Route 11 75 87 420 0 0 0 :=
  (Route.bc (Route.split 11 87 37 38 207 213 0 0 0 0 0 (Route.bc part348) (Route.bc part566)))
theorem route_11_75_87 : Route 11 75 87 420 0 0 0 := part567
private theorem part568 : Route 11 11 19 12 0 94 42 :=
  (Route.split 11 11 9 10 6 6 0 0 44 50 42 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part299)))
private theorem part569 : Route 11 19 22 26 0 81 80 :=
  (Route.split 11 19 11 11 14 12 0 0 39 42 80 (Route.bc part559) (Route.bc part568))
private theorem part570 : Route 11 22 38 53 0 160 54 :=
  (Route.split 11 22 19 19 27 26 0 0 80 80 54 (Route.bc part497) (Route.bc part569))
private theorem part571 : Route 11 38 44 107 0 106 106 :=
  (Route.split 11 38 22 22 54 53 0 0 52 54 106 (Route.bc part564) (Route.bc part570))
private theorem part572 : Route 5 5 11 2 22 26 0 :=
  (Route.split 5 5 5 6 1 1 10 12 12 14 0 (Route.bc (Route.ab part456)) part378)
private theorem part573 : Route 5 9 11 3 48 21 0 :=
  (Route.bc (Route.split 5 11 4 5 1 2 22 26 0 0 21 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part572))))
private theorem part574 : Route 1 1 5 0 3 3 0 :=
  (Route.split 1 1 2 3 0 0 1 2 1 2 0 part1 part318)
private theorem part575 : Route 1 2 5 0 5 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 2 0 0 3 (Route.bc part574) (Route.bc part70)))
private theorem part576 : Route 2 2 5 0 5 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 5 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part575)))))
private theorem part577 : Route 2 4 5 0 11 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 6 0 0 5 (Route.bc part384) (Route.bc (Route.ab part576))))
private theorem part578 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part399) (Route.bc part399)))
private theorem part579 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part148) (Route.bc part7))
private theorem part580 : Route 2 4 5 0 8 5 1 :=
  (Route.split 2 4 2 3 0 0 3 5 2 3 1 (Route.bc (Route.ab part133)) (Route.bc part579))
private theorem part581 : Route 4 4 5 0 8 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 6 5 0 1 8 (Route.bc (Route.ab part578)) (Route.bc (Route.ab part580)))))
private theorem part582 : Route 4 5 6 0 13 1 11 :=
  (Route.split 4 5 2 4 0 0 5 8 0 1 11 (Route.bc (Route.ab part577)) (Route.bc part581))
private theorem part583 : Route 4 6 11 1 29 22 0 :=
  (Route.split 4 6 5 6 0 1 13 16 11 11 0 (Route.bc part582) (Route.bc part526))
private theorem part584 : Route 3 5 6 0 14 9 1 :=
  (Route.split 3 5 3 3 0 0 6 8 5 4 1 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part480)))
private theorem part585 : Route 3 5 11 1 27 14 0 :=
  (Route.split 3 5 5 6 1 0 13 14 5 9 0 (Route.bc part476) part584)
private theorem part586 : Route 5 6 11 2 28 26 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 14 14 0 0 26 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part585))))
private theorem part587 : Route 6 9 11 3 48 27 0 :=
  (Route.bc (Route.split 6 11 4 5 1 2 22 26 0 0 27 (Route.bc (Route.ab part583)) (Route.bc (Route.ab part586))))
private theorem part588 : Route 9 11 11 6 48 0 45 :=
  (Route.split 9 11 5 6 3 3 21 27 0 0 45 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part587)))
private theorem part589 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part99)) (Route.bc part48))
private theorem part590 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part46)) part589)
private theorem part591 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part457))))
private theorem part592 : Route 4 5 5 1 11 1 8 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 7 4 4 1 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part591))))
private theorem part593 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part594 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part593)
private theorem part595 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part594) (Route.bc (Route.ab part225))))
private theorem part596 : Route 1 3 3 0 1 0 3 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 1 1 2 0 (Route.bc part594) (Route.bc part595)))
private theorem part597 : Route 1 3 6 0 1 0 3 :=
  (Route.split 1 3 3 3 0 0 1 0 0 0 3 part596 part89)
private theorem part598 : Route 3 5 6 0 15 1 7 :=
  (Route.bc (Route.split 3 6 1 4 0 0 0 15 3 4 1 (Route.bc (Route.ab part597)) (Route.bc part422)))
private theorem part599 : Route 5 5 6 0 1 15 12 :=
  (Route.bc (Route.split 5 6 2 3 0 0 0 1 5 7 15 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part598))))
private theorem part600 : Route 5 5 10 1 2 23 11 :=
  (Route.split 5 5 4 6 1 0 1 1 8 15 11 (Route.bc (Route.ab part592)) part599)
private theorem part601 : Route 3 5 5 0 1 7 8 :=
  (Route.split 3 5 2 3 0 0 0 1 3 4 8 (Route.bc (Route.ab part457)) (Route.bc part480))
private theorem part602 : Route 1 2 2 1 0 0 1 :=
  (Route.split 1 2 1 1 0 1 0 0 0 0 1 (Route.bc part57) (Route.bc part447))
private theorem part603 : Route 2 2 3 1 1 3 0 :=
  (Route.split 2 2 1 2 1 0 0 1 1 2 0 (Route.bc (Route.ab part602)) (Route.bc part4))
private theorem part604 : Route 2 3 3 1 2 0 3 :=
  (Route.split 2 3 1 2 0 1 1 1 0 0 3 (Route.bc (Route.ab part45)) (Route.bc part603))
private theorem part605 : Route 3 3 3 1 0 2 5 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 3 2 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part604))))
private theorem part606 : Route 3 3 5 1 0 4 5 :=
  (Route.split 3 3 2 3 0 1 0 0 2 2 5 (Route.bc (Route.ab part92)) part605)
private theorem part607 : Route 3 5 5 1 0 4 9 :=
  (Route.bc (Route.split 3 5 2 3 0 1 0 0 4 5 4 (Route.bc (Route.ab part159)) (Route.bc part606)))
private theorem part608 : Route 5 5 6 1 12 16 0 :=
  (Route.split 5 5 3 3 0 1 8 4 7 9 0 (Route.bc (Route.ab (Route.bc part601))) (Route.bc (Route.ab part607)))
private theorem part609 : Route 5 6 10 2 30 1 11 :=
  (Route.split 5 6 5 5 1 1 16 14 0 1 11 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part378)))
private theorem part610 : Route 5 10 11 3 53 22 0 :=
  (Route.split 5 10 5 6 1 2 23 30 11 11 0 (Route.bc (Route.ab part600)) (Route.bc part609))
private theorem part611 : Route 6 10 11 4 52 25 0 :=
  (Route.bc (Route.split 6 11 5 5 2 2 26 26 0 0 25 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part493))))
private theorem part612 : Route 10 11 11 7 47 0 49 :=
  (Route.split 10 11 5 6 3 4 22 25 0 0 49 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part611)))
private theorem part613 : Route 11 11 19 13 0 94 41 :=
  (Route.split 11 11 9 10 6 7 0 0 45 49 41 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part612)))
private theorem part614 : Route 11 19 22 26 0 81 81 :=
  (Route.split 11 19 11 11 13 13 0 0 41 40 81 (Route.bc part613) (Route.bc part429))
private theorem part615 : Route 11 22 38 52 0 161 55 :=
  (Route.split 11 22 19 19 26 26 0 0 80 81 55 (Route.bc part569) (Route.bc part614))
private theorem part616 : Route 11 38 44 106 0 107 107 :=
  (Route.split 11 38 22 22 54 52 0 0 52 55 107 (Route.bc part564) (Route.bc part615))
private theorem part617 : Route 11 44 76 213 0 213 0 :=
  (Route.split 11 44 38 38 107 106 0 0 106 107 0 (Route.bc part571) (Route.bc part616))
private theorem part618 : Route 11 76 88 426 0 0 0 :=
  (Route.split 11 76 44 44 213 213 0 0 0 0 0 (Route.bc part617) (Route.bc part617))
theorem route_11_76_88 : Route 11 76 88 426 0 0 0 := part618
private theorem part619 : Route 9 11 11 5 49 0 46 :=
  (Route.split 9 11 5 6 3 2 21 28 0 0 46 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part129)))
private theorem part620 : Route 11 11 19 11 0 96 43 :=
  (Route.split 11 11 9 10 5 6 0 0 46 50 43 (Route.bc (Route.ab part619)) (Route.bc (Route.ab part299)))
private theorem part621 : Route 11 19 22 24 0 83 83 :=
  (Route.split 11 19 11 11 11 13 0 0 43 40 83 (Route.bc part620) (Route.bc part429))
private theorem part622 : Route 11 22 38 50 0 163 57 :=
  (Route.split 11 22 19 19 26 24 0 0 80 83 57 (Route.bc part569) (Route.bc part621))
private theorem part623 : Route 11 38 44 104 0 109 109 :=
  (Route.split 11 38 22 22 54 50 0 0 52 57 109 (Route.bc part564) (Route.bc part622))
private theorem part624 : Route 11 19 44 54 0 159 52 :=
  (Route.split 11 19 22 22 26 28 0 0 81 78 52 part569 part560)
private theorem part625 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part6 part24)
private theorem part626 : Route 2 4 11 0 4 9 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 2 2 2 2 9 (Route.bc part625) (Route.bc part625)))
private theorem part627 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part90 part9)
private theorem part628 : Route 2 3 11 0 3 9 3 :=
  (Route.split 2 3 5 6 0 0 0 3 5 4 3 part416 part627)
private theorem part629 : Route 2 5 11 0 5 9 5 :=
  (Route.bc (Route.split 2 11 2 3 0 0 2 3 2 3 9 (Route.bc part625) (Route.bc part628)))
private theorem part630 : Route 2 9 11 0 9 9 9 :=
  (Route.bc (Route.split 2 11 4 5 0 0 4 5 4 5 9 (Route.bc part626) (Route.bc part629)))
private theorem part631 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part285))))
private theorem part632 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part9 part26)
private theorem part633 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part632)) (Route.bc (Route.ab part632))))
private theorem part634 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part16)) part236)
private theorem part635 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part16)) part634)
private theorem part636 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part632)) (Route.bc part635)))
private theorem part637 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 4 5 0 2 2 3 6 5 7 (Route.bc part633) (Route.bc part636))
private theorem part638 : Route 3 9 11 4 5 11 9 :=
  (Route.split 3 9 4 7 2 2 0 5 4 7 9 (Route.bc part631) (Route.bc part637))
private theorem part639 : Route 5 9 11 4 5 20 18 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 0 4 9 11 9 9 5 (Route.bc (Route.ab part630)) (Route.bc (Route.ab part638)))))
private theorem part640 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part6) (Route.bc part361)))
private theorem part641 : Route 2 4 11 1 4 8 3 :=
  (Route.split 2 4 5 6 1 0 2 2 3 5 3 part640 part260)
private theorem part642 : Route 4 4 11 2 3 16 6 :=
  (Route.ab (Route.bc (Route.split 4 11 2 2 1 1 8 8 3 3 3 (Route.bc (Route.ab part641)) (Route.bc (Route.ab part641)))))
private theorem part643 : Route 4 6 11 3 24 2 9 :=
  (Route.bc (Route.split 4 11 2 4 1 2 8 16 3 6 2 (Route.bc (Route.ab part641)) (Route.bc (Route.ab part642))))
private theorem part644 : Route 2 5 6 0 13 7 0 :=
  (Route.split 2 5 3 3 0 0 8 5 3 4 0 (Route.bc part457) (Route.bc part159))
private theorem part645 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part92)) part96)
private theorem part646 : Route 3 5 6 0 13 9 1 :=
  (Route.split 3 5 3 3 0 0 9 4 3 6 1 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part645)))
private theorem part647 : Route 5 5 6 0 13 16 1 :=
  (Route.ab (Route.bc (Route.split 5 6 2 3 0 0 7 9 0 1 13 (Route.bc (Route.ab part644)) (Route.bc (Route.ab part646)))))
private theorem part648 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part590) (Route.bc part590))
private theorem part649 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part406) (Route.bc part406)))
private theorem part650 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part114)))
private theorem part651 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part649)) (Route.bc (Route.ab part650))))
private theorem part652 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part648)) (Route.bc (Route.ab part651)))
private theorem part653 : Route 5 6 11 2 25 2 14 :=
  (Route.split 5 6 5 6 0 2 13 12 1 1 14 (Route.bc part647) part652)
private theorem part654 : Route 6 9 11 5 4 22 23 :=
  (Route.bc (Route.split 6 11 4 5 3 2 2 2 9 14 22 (Route.bc (Route.ab part643)) (Route.bc (Route.ab part653))))
private theorem part655 : Route 9 11 11 9 42 0 41 :=
  (Route.bc (Route.split 9 11 5 6 4 5 20 22 18 23 0 (Route.bc (Route.ab part639)) (Route.bc (Route.ab part654))))
private theorem part656 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part226)) (Route.bc part5)))
private theorem part657 : Route 2 3 6 0 2 5 3 :=
  (Route.split 2 3 3 3 0 0 0 2 3 2 3 part90 part656)
private theorem part658 : Route 2 3 11 1 2 9 2 :=
  (Route.split 2 3 5 6 1 0 0 2 4 5 2 part80 part657)
private theorem part659 : Route 3 3 11 0 3 19 3 :=
  (Route.split 3 3 5 6 0 0 1 2 9 10 3 part155 part512)
private theorem part660 : Route 3 5 11 1 28 2 5 :=
  (Route.bc (Route.split 3 11 2 3 1 0 9 19 2 3 2 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part659))))
private theorem part661 : Route 2 5 7 1 16 1 3 :=
  (Route.split 2 5 3 4 0 1 9 7 0 1 3 (Route.bc part191) (Route.bc part398))
private theorem part662 : Route 2 5 11 1 28 1 3 :=
  (Route.split 2 5 4 7 0 1 12 16 0 1 3 (Route.bc part400) part661)
private theorem part663 : Route 4 5 11 2 27 2 6 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 1 1 3 3 27 (Route.bc (Route.ab part662)) (Route.bc (Route.ab part662)))))
private theorem part664 : Route 5 7 11 3 4 26 11 :=
  (Route.bc (Route.split 5 11 3 4 1 2 2 2 5 6 26 (Route.bc (Route.ab part660)) (Route.bc (Route.ab part663))))
private theorem part665 : Route 3 5 6 0 15 8 1 :=
  (Route.split 3 5 3 3 0 0 6 9 5 3 1 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part155)))
private theorem part666 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 1 0 8 6 3 6 1 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part414)))
private theorem part667 : Route 5 6 7 1 17 2 14 :=
  (Route.split 5 6 3 4 0 1 8 9 1 1 14 (Route.bc (Route.ab part665)) (Route.bc (Route.ab part666)))
private theorem part668 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part46)) part235)
private theorem part669 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part17))))
private theorem part670 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part17)) (Route.bc part669))
private theorem part671 : Route 5 6 6 3 15 1 9 :=
  (Route.bc (Route.split 5 6 3 3 2 1 6 9 5 4 1 (Route.bc (Route.ab part670)) (Route.bc (Route.ab part513))))
private theorem part672 : Route 6 6 7 3 1 15 15 :=
  (Route.split 6 6 2 5 0 3 0 1 6 9 15 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part671)))
private theorem part673 : Route 6 7 11 4 3 29 14 :=
  (Route.split 6 7 5 6 1 3 2 1 14 15 14 (Route.bc (Route.ab part667)) (Route.bc part672))
private theorem part674 : Route 7 11 11 7 55 0 25 :=
  (Route.bc (Route.split 7 11 5 6 3 4 26 29 11 14 0 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part673))))
private theorem part675 : Route 11 11 11 10 0 41 52 :=
  (Route.split 11 11 4 7 3 7 0 0 16 25 52 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part674)))
private theorem part676 : Route 11 11 20 19 0 93 32 :=
  (Route.split 11 11 9 11 9 10 0 0 41 52 32 (Route.bc (Route.ab part655)) (Route.bc part675))
private theorem part677 : Route 11 20 22 31 0 74 81 :=
  (Route.split 11 20 11 11 12 19 0 0 42 32 81 (Route.bc part300) (Route.bc part676))
private theorem part678 : Route 11 20 44 55 0 158 57 :=
  (Route.split 11 20 22 22 24 31 0 0 84 74 57 part301 part677)
private theorem part679 : Route 11 39 44 109 0 104 109 :=
  (Route.bc (Route.split 11 44 19 20 54 55 0 0 52 57 104 (Route.bc part624) (Route.bc part678)))
private theorem part680 : Route 11 44 77 213 0 218 0 :=
  (Route.split 11 44 38 39 104 109 0 0 109 109 0 (Route.bc part623) (Route.bc part679))
private theorem part681 : Route 2 5 10 0 25 0 5 :=
  (Route.split 2 5 4 6 0 0 10 15 0 0 5 (Route.bc part385) part386)
private theorem part682 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 2 2 1 3 1 (Route.ab (Route.bc part4)) part148)
private theorem part683 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 4 0 1 4 (Route.bc (Route.ab part399)) (Route.bc part682)))
private theorem part684 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part683)) (Route.bc (Route.ab part385))))
private theorem part685 : Route 4 5 10 2 23 1 7 :=
  (Route.split 4 5 4 6 0 2 10 13 1 0 7 (Route.bc (Route.ab part684)) part506)
private theorem part686 : Route 5 6 10 2 1 23 12 :=
  (Route.bc (Route.split 5 10 2 4 0 2 0 1 5 7 23 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part685))))
private theorem part687 : Route 5 10 12 4 4 23 21 :=
  (Route.split 5 10 6 6 2 2 1 3 12 11 21 (Route.bc part686) (Route.bc part324))
private theorem part688 : Route 6 6 10 2 2 28 14 :=
  (Route.split 6 6 5 5 1 1 1 1 14 14 14 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part250)))
private theorem part689 : Route 6 10 12 4 4 28 26 :=
  (Route.split 6 10 6 6 2 2 2 2 14 14 26 (Route.bc part688) (Route.bc part688))
private theorem part690 : Route 10 11 12 8 51 0 47 :=
  (Route.bc (Route.split 10 12 5 6 4 4 23 28 21 26 0 (Route.bc (Route.ab part687)) (Route.bc (Route.ab part689))))
private theorem part691 : Route 11 12 19 13 0 93 46 :=
  (Route.split 11 12 9 10 5 8 0 0 46 47 46 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part690)))
private theorem part692 : Route 5 11 12 4 55 0 24 :=
  (Route.split 5 11 6 6 2 2 27 28 0 0 24 (Route.bc part493) (Route.bc part586))
private theorem part693 : Route 10 11 12 8 51 0 48 :=
  (Route.ab (Route.bc (Route.split 11 12 5 5 4 4 0 0 24 24 51 (Route.bc (Route.ab part692)) (Route.bc (Route.ab part692)))))
private theorem part694 : Route 11 12 19 13 0 94 46 :=
  (Route.split 11 12 9 10 5 8 0 0 46 48 46 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part693)))
private theorem part695 : Route 11 12 38 26 0 187 33 :=
  (Route.split 11 12 19 19 13 13 0 0 93 94 33 part691 part694)
private theorem part696 : Route 11 23 38 53 0 160 59 :=
  (Route.bc (Route.split 11 38 11 12 27 26 0 0 26 33 160 (Route.bc part563) (Route.bc part695)))
private theorem part697 : Route 11 38 45 107 0 111 106 :=
  (Route.split 11 38 22 23 54 53 0 0 52 59 106 (Route.bc part564) (Route.bc part696))
private theorem part698 : Route 9 11 12 6 52 0 45 :=
  (Route.split 9 11 6 6 3 3 26 26 0 0 45 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110)))
private theorem part699 : Route 5 5 10 2 2 25 8 :=
  (Route.split 5 5 5 5 0 2 1 1 14 11 8 (Route.bc part368) (Route.bc part230))
private theorem part700 : Route 5 10 11 4 51 20 0 :=
  (Route.split 5 10 5 6 2 2 25 26 8 12 0 (Route.bc (Route.ab part699)) (Route.bc part517))
private theorem part701 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part154))) (Route.bc (Route.ab part154)))
private theorem part702 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc part701) (Route.bc part257))
private theorem part703 : Route 6 6 7 2 2 18 14 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 1 7 7 18 (Route.bc (Route.ab part702)) (Route.bc (Route.ab part702))))
private theorem part704 : Route 6 7 10 3 2 25 17 :=
  (Route.split 6 7 4 6 1 2 0 2 11 14 17 (Route.bc (Route.ab part544)) (Route.bc part703))
private theorem part705 : Route 7 10 11 5 50 29 0 :=
  (Route.split 7 10 5 6 2 3 25 25 12 17 0 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part704)))
private theorem part706 : Route 10 11 12 9 49 0 46 :=
  (Route.split 10 11 5 7 4 5 20 29 0 0 46 (Route.bc (Route.ab part700)) (Route.bc (Route.ab part705)))
private theorem part707 : Route 11 12 19 15 0 91 43 :=
  (Route.split 11 12 9 10 6 9 0 0 45 46 43 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part706)))
private theorem part708 : Route 11 19 23 29 0 82 77 :=
  (Route.split 11 19 11 12 14 15 0 0 39 43 77 (Route.bc part559) (Route.bc part707))
private theorem part709 : Route 11 19 45 55 0 163 51 :=
  (Route.split 11 19 22 23 26 29 0 0 81 82 51 part569 part708)
private theorem part710 : Route 5 11 22 6 102 0 22 :=
  (Route.split 5 11 11 11 3 3 51 51 0 0 22 part298 part298)
private theorem part711 : Route 5 11 12 5 51 0 23 :=
  (Route.split 5 11 6 6 2 3 27 24 0 0 23 (Route.bc part493) (Route.bc part341))
private theorem part712 : Route 5 11 23 8 102 0 20 :=
  (Route.split 5 11 11 12 3 5 51 51 0 0 20 part298 part711)
private theorem part713 : Route 5 11 45 14 204 0 14 :=
  (Route.split 5 11 22 23 6 8 102 102 0 0 14 part710 part712)
private theorem part714 : Route 10 11 45 28 190 0 28 :=
  (Route.ab (Route.bc (Route.split 11 45 5 5 14 14 0 0 14 14 190 (Route.bc (Route.ab part713)) (Route.bc (Route.ab part713)))))
private theorem part715 : Route 11 20 45 56 0 162 56 :=
  (Route.bc (Route.split 11 45 10 10 28 28 0 0 28 28 162 (Route.bc (Route.ab part714)) (Route.bc (Route.ab part714))))
private theorem part716 : Route 11 39 45 111 0 107 107 :=
  (Route.bc (Route.split 11 45 19 20 55 56 0 0 51 56 107 (Route.bc part709) (Route.bc part715)))
private theorem part717 : Route 11 45 77 218 0 213 0 :=
  (Route.split 11 45 38 39 107 111 0 0 106 107 0 (Route.bc part697) (Route.bc part716))
private theorem part718 : Route 11 77 89 431 0 0 0 :=
  (Route.split 11 77 44 45 213 218 0 0 0 0 0 (Route.bc part680) (Route.bc part717))
theorem route_11_77_89 : Route 11 77 89 431 0 0 0 := part718
private theorem part719 : Route 10 11 22 14 93 0 43 :=
  (Route.split 10 11 11 11 8 6 46 47 0 0 43 part495 part428)
private theorem part720 : Route 5 11 11 4 49 0 24 :=
  (Route.split 5 11 5 6 2 2 22 27 0 0 24 (Route.bc part572) (Route.bc part493))
private theorem part721 : Route 5 11 22 7 100 0 21 :=
  (Route.split 5 11 11 11 4 3 49 51 0 0 21 part720 part298)
private theorem part722 : Route 10 11 22 14 93 0 42 :=
  (Route.ab (Route.bc (Route.split 11 22 5 5 7 7 0 0 21 21 93 (Route.bc (Route.ab part721)) (Route.bc (Route.ab part721)))))
private theorem part723 : Route 11 20 22 28 0 79 85 :=
  (Route.bc (Route.split 11 22 10 10 14 14 0 0 43 42 79 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part722))))
private theorem part724 : Route 11 22 39 54 0 165 53 :=
  (Route.split 11 22 19 20 26 28 0 0 80 85 53 (Route.bc part569) (Route.bc part723))
private theorem part725 : Route 11 19 23 27 0 85 79 :=
  (Route.split 11 19 11 12 12 15 0 0 42 43 79 (Route.bc part568) (Route.bc part707))
private theorem part726 : Route 5 5 6 0 1 17 10 :=
  (Route.split 5 5 3 3 0 0 1 0 8 9 10 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part534)))
private theorem part727 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part89) (Route.bc part100))
private theorem part728 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part727)) (Route.bc (Route.ab part331)))))
private theorem part729 : Route 3 5 6 0 17 3 4 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 11 2 2 3 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part728))))
private theorem part730 : Route 3 5 6 1 16 0 5 :=
  (Route.split 3 5 3 3 0 1 9 7 0 0 5 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part351)))
private theorem part731 : Route 5 6 6 1 3 9 16 :=
  (Route.split 5 6 3 3 0 1 3 0 4 5 16 (Route.bc (Route.ab part729)) (Route.bc (Route.ab part730)))
private theorem part732 : Route 5 6 11 1 4 19 16 :=
  (Route.split 5 6 5 6 0 1 1 3 10 9 16 (Route.bc part726) part731)
private theorem part733 : Route 5 10 11 2 5 18 27 :=
  (Route.bc (Route.split 5 11 4 6 1 1 1 4 11 16 18 (Route.bc (Route.ab part367)) (Route.bc part732)))
private theorem part734 : Route 10 11 11 7 45 0 50 :=
  (Route.bc (Route.split 10 11 5 6 2 5 18 27 27 23 0 (Route.bc (Route.ab part733)) (Route.bc (Route.ab part530))))
private theorem part735 : Route 3 10 11 2 55 13 0 :=
  (Route.bc (Route.split 3 11 5 5 1 1 27 28 0 0 13 (Route.bc part585) (Route.bc part482)))
private theorem part736 : Route 6 10 11 4 53 26 0 :=
  (Route.ab (Route.bc (Route.split 10 11 3 3 2 2 13 13 0 0 53 (Route.bc (Route.ab part735)) (Route.bc (Route.ab part735)))))
private theorem part737 : Route 10 11 12 8 52 0 49 :=
  (Route.split 10 11 6 6 4 4 26 26 0 0 49 (Route.bc (Route.ab part736)) (Route.bc (Route.ab part736)))
private theorem part738 : Route 10 11 23 15 97 0 42 :=
  (Route.split 10 11 11 12 7 8 45 52 0 0 42 part734 part737)
private theorem part739 : Route 5 11 12 4 54 0 24 :=
  (Route.split 5 11 6 6 2 2 27 27 0 0 24 (Route.bc part493) (Route.bc part493))
private theorem part740 : Route 5 11 23 7 105 0 21 :=
  (Route.split 5 11 11 12 3 4 51 54 0 0 21 part298 part739)
private theorem part741 : Route 10 11 23 14 98 0 42 :=
  (Route.ab (Route.bc (Route.split 11 23 5 5 7 7 0 0 21 21 98 (Route.bc (Route.ab part740)) (Route.bc (Route.ab part740)))))
private theorem part742 : Route 11 20 23 29 0 83 84 :=
  (Route.bc (Route.split 11 23 10 10 15 14 0 0 42 42 83 (Route.bc (Route.ab part738)) (Route.bc (Route.ab part741))))
private theorem part743 : Route 11 23 39 56 0 163 56 :=
  (Route.split 11 23 19 20 27 29 0 0 79 84 56 (Route.bc part725) (Route.bc part742))
private theorem part744 : Route 11 39 45 110 0 109 109 :=
  (Route.split 11 39 22 23 54 56 0 0 53 56 109 (Route.bc part724) (Route.bc part743))
private theorem part745 : Route 6 11 19 7 100 0 22 :=
  (Route.split 6 11 9 10 3 4 48 52 0 0 22 (Route.bc part110) (Route.bc part611))
private theorem part746 : Route 11 12 19 14 0 93 44 :=
  (Route.bc (Route.split 11 19 6 6 7 7 0 0 22 22 93 (Route.bc (Route.ab part745)) (Route.bc (Route.ab part745))))
private theorem part747 : Route 11 19 23 27 0 84 80 :=
  (Route.split 11 19 11 12 13 14 0 0 40 44 80 (Route.bc part429) (Route.bc part746))
private theorem part748 : Route 11 19 45 53 0 165 54 :=
  (Route.split 11 19 22 23 26 27 0 0 81 84 54 part614 part747)
private theorem part749 : Route 11 39 45 109 0 109 110 :=
  (Route.bc (Route.split 11 45 19 20 53 56 0 0 54 56 109 (Route.bc part748) (Route.bc part715)))
private theorem part750 : Route 11 39 90 219 0 218 0 :=
  (Route.split 11 39 45 45 110 109 0 0 109 109 0 part744 part749)
private theorem part751 : Route 3 5 11 1 26 14 0 :=
  (Route.split 3 5 5 6 1 0 13 13 5 9 0 (Route.bc part476) part646)
private theorem part752 : Route 3 5 5 1 11 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 7 3 3 1 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part471))))
private theorem part753 : Route 3 5 11 2 25 12 0 :=
  (Route.split 3 5 5 6 1 1 11 14 6 6 0 (Route.bc part752) part249)
private theorem part754 : Route 5 6 11 3 26 24 0 :=
  (Route.bc (Route.split 5 11 3 3 1 2 14 12 0 0 24 (Route.bc (Route.ab part751)) (Route.bc (Route.ab part753))))
private theorem part755 : Route 6 10 11 5 50 24 0 :=
  (Route.bc (Route.split 6 11 5 5 2 3 26 24 0 0 24 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part754))))
private theorem part756 : Route 10 11 11 9 44 0 46 :=
  (Route.split 10 11 5 6 4 5 20 24 0 0 46 (Route.bc (Route.ab part700)) (Route.bc (Route.ab part755)))
private theorem part757 : Route 11 11 20 15 0 97 38 :=
  (Route.split 11 11 10 10 9 6 0 0 46 51 38 (Route.bc (Route.ab part756)) (Route.bc (Route.ab part428)))
private theorem part758 : Route 11 20 22 27 0 80 85 :=
  (Route.split 11 20 11 11 15 12 0 0 38 42 85 (Route.bc part757) (Route.bc part300))
private theorem part759 : Route 11 22 39 53 0 165 54 :=
  (Route.split 11 22 19 20 26 27 0 0 80 85 54 (Route.bc part569) (Route.bc part758))
private theorem part760 : Route 9 11 18 11 90 0 32 :=
  (Route.split 9 11 9 9 6 5 44 46 0 0 32 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part86)))
private theorem part761 : Route 2 9 11 0 45 12 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 1 0 0 6 6 0 0 45 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part295)))))
private theorem part762 : Route 4 9 11 1 44 22 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 1 0 10 12 0 0 44 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part761)))))
private theorem part763 : Route 4 11 14 2 67 0 21 :=
  (Route.split 4 11 5 9 1 1 23 44 0 0 21 (Route.bc part349) (Route.bc part762))
private theorem part764 : Route 8 11 14 4 65 0 42 :=
  (Route.ab (Route.bc (Route.split 11 14 4 4 2 2 0 0 21 21 65 (Route.bc (Route.ab part763)) (Route.bc (Route.ab part763)))))
private theorem part765 : Route 4 5 5 2 9 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 4 4 9 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part276)))))
private theorem part766 : Route 3 5 6 0 15 2 6 :=
  (Route.bc (Route.split 3 6 2 3 0 0 5 10 3 3 2 (Route.bc (Route.ab part657)) (Route.bc (Route.ab part512))))
private theorem part767 : Route 5 5 6 0 2 15 11 :=
  (Route.bc (Route.split 5 6 2 3 0 0 0 2 5 6 15 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part766))))
private theorem part768 : Route 5 5 10 2 2 23 9 :=
  (Route.split 5 5 4 6 2 0 0 2 8 15 9 (Route.bc (Route.ab part765)) part767)
private theorem part769 : Route 5 7 10 2 2 23 14 :=
  (Route.bc (Route.split 5 10 2 5 0 2 0 2 5 9 23 (Route.bc (Route.ab part681)) (Route.bc part768)))
private theorem part770 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part666)))
private theorem part771 : Route 6 7 10 2 2 28 17 :=
  (Route.split 6 7 5 5 1 1 1 1 14 14 17 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part770)))
private theorem part772 : Route 7 10 11 4 51 31 0 :=
  (Route.split 7 10 5 6 2 2 23 28 14 17 0 (Route.bc (Route.ab part769)) (Route.bc (Route.ab part771)))
private theorem part773 : Route 10 11 14 9 60 0 46 :=
  (Route.split 10 11 7 7 5 4 29 31 0 0 46 (Route.bc (Route.ab part705)) (Route.bc (Route.ab part772)))
private theorem part774 : Route 11 14 18 13 0 88 56 :=
  (Route.split 11 14 8 10 4 9 0 0 42 46 56 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part773)))
private theorem part775 : Route 11 18 23 24 0 88 77 :=
  (Route.split 11 18 9 14 11 13 0 0 32 56 77 (Route.bc (Route.ab part760)) (Route.bc part774))
private theorem part776 : Route 3 10 11 1 56 14 0 :=
  (Route.bc (Route.split 3 11 5 5 1 0 26 30 0 0 14 (Route.bc part751) (Route.bc part127)))
private theorem part777 : Route 6 10 11 2 55 28 0 :=
  (Route.ab (Route.bc (Route.split 10 11 3 3 1 1 14 14 0 0 55 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part776)))))
private theorem part778 : Route 10 11 12 4 56 0 53 :=
  (Route.split 10 11 6 6 2 2 28 28 0 0 53 (Route.bc (Route.ab part777)) (Route.bc (Route.ab part777)))
private theorem part779 : Route 10 11 23 11 101 0 46 :=
  (Route.split 10 11 11 12 7 4 45 56 0 0 46 part734 part778)
private theorem part780 : Route 3 4 11 1 4 15 4 :=
  (Route.split 3 4 5 6 1 0 2 2 6 9 4 part669 part266)
private theorem part781 : Route 4 5 11 2 23 3 7 :=
  (Route.bc (Route.split 4 11 2 3 1 1 8 15 3 4 3 (Route.bc (Route.ab part641)) (Route.bc (Route.ab part780))))
private theorem part782 : Route 4 11 11 5 47 0 16 :=
  (Route.bc (Route.split 4 11 5 6 2 3 23 24 7 9 0 (Route.bc part781) (Route.bc part643)))
private theorem part783 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab part191)) (Route.bc part97))
private theorem part784 : Route 3 5 11 1 21 17 0 :=
  (Route.split 3 5 5 6 1 0 8 13 8 9 0 (Route.bc part783) part646)
private theorem part785 : Route 4 5 5 2 9 1 7 :=
  (Route.bc (Route.split 4 5 2 3 1 1 3 6 3 4 1 (Route.bc (Route.ab part640)) (Route.bc (Route.ab part669))))
private theorem part786 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part280)) (Route.bc part219))
private theorem part787 : Route 4 5 6 1 10 11 2 :=
  (Route.split 4 5 3 3 1 0 6 4 4 7 2 (Route.bc (Route.ab part669)) (Route.bc (Route.ab part786)))
private theorem part788 : Route 4 5 11 3 19 18 0 :=
  (Route.split 4 5 5 6 2 1 9 10 7 11 0 (Route.bc part785) part787)
private theorem part789 : Route 5 7 11 4 35 18 0 :=
  (Route.bc (Route.split 5 11 3 4 1 3 17 18 0 0 18 (Route.bc (Route.ab part784)) (Route.bc (Route.ab part788))))
private theorem part790 : Route 3 3 11 0 15 18 0 :=
  (Route.split 3 3 5 6 0 0 6 9 9 9 0 part94 part125)
private theorem part791 : Route 3 7 11 1 38 14 0 :=
  (Route.bc (Route.split 3 11 3 4 0 1 18 20 0 0 14 (Route.bc (Route.ab part790)) (Route.bc part121)))
private theorem part792 : Route 6 7 11 2 37 28 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 1 1 14 14 0 0 37 (Route.bc (Route.ab part791)) (Route.bc (Route.ab part791)))))
private theorem part793 : Route 7 11 11 6 46 0 33 :=
  (Route.split 7 11 5 6 4 2 18 28 0 0 33 (Route.bc (Route.ab part789)) (Route.bc (Route.ab part792)))
private theorem part794 : Route 11 11 11 11 0 41 49 :=
  (Route.bc (Route.split 11 11 4 7 5 6 0 0 16 33 41 (Route.bc (Route.ab part782)) (Route.bc (Route.ab part793))))
private theorem part795 : Route 3 3 11 1 14 14 0 :=
  (Route.split 3 3 5 6 1 0 7 7 5 9 0 (Route.ab part351) part248)
private theorem part796 : Route 3 6 11 1 32 14 0 :=
  (Route.bc (Route.split 3 11 3 3 0 1 18 14 0 0 14 (Route.bc (Route.ab part790)) (Route.bc part795)))
private theorem part797 : Route 3 11 11 2 58 0 13 :=
  (Route.split 3 11 5 6 1 1 26 32 0 0 13 (Route.bc part751) (Route.bc part796))
private theorem part798 : Route 6 11 11 4 56 0 26 :=
  (Route.ab (Route.bc (Route.split 11 11 3 3 2 2 0 0 13 13 56 (Route.bc (Route.ab part797)) (Route.bc (Route.ab part797)))))
private theorem part799 : Route 11 11 12 8 0 52 52 :=
  (Route.split 11 11 6 6 4 4 0 0 26 26 52 (Route.bc (Route.ab part798)) (Route.bc (Route.ab part798)))
private theorem part800 : Route 11 11 23 19 0 93 41 :=
  (Route.split 11 11 11 12 11 8 0 0 41 52 41 part794 part799)
private theorem part801 : Route 11 21 23 30 0 82 87 :=
  (Route.bc (Route.split 11 23 10 11 11 19 0 0 46 41 82 (Route.bc (Route.ab part779)) (Route.bc part800)))
private theorem part802 : Route 11 23 39 54 0 164 58 :=
  (Route.split 11 23 18 21 24 30 0 0 77 87 58 (Route.bc part775) (Route.bc part801))
private theorem part803 : Route 11 39 45 107 0 112 111 :=
  (Route.split 11 39 22 23 53 54 0 0 54 58 111 (Route.bc part759) (Route.bc part802))
private theorem part804 : Route 11 39 90 218 0 219 0 :=
  (Route.split 11 39 45 45 111 107 0 0 107 112 0 part716 part803)
private theorem part805 : Route 11 78 90 437 0 0 0 :=
  (Route.bc (Route.split 11 90 39 39 219 218 0 0 0 0 0 (Route.bc part750) (Route.bc part804)))
theorem route_11_78_90 : Route 11 78 90 437 0 0 0 := part805
private theorem part806 : Route 2 5 8 0 24 0 4 :=
  (Route.split 2 5 4 4 0 0 12 12 0 0 4 (Route.bc part400) (Route.bc part400))
private theorem part807 : Route 2 5 19 1 52 1 3 :=
  (Route.split 2 5 8 11 0 1 24 28 0 1 3 part806 part662)
private theorem part808 : Route 4 5 19 2 51 2 6 :=
  (Route.ab (Route.bc (Route.split 5 19 2 2 1 1 1 1 3 3 51 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part807)))))
private theorem part809 : Route 5 6 19 3 3 50 9 :=
  (Route.bc (Route.split 5 19 2 4 1 2 1 2 3 6 50 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part808))))
private theorem part810 : Route 5 10 19 5 5 48 15 :=
  (Route.bc (Route.split 5 19 4 6 2 3 2 3 6 9 48 (Route.bc (Route.ab part808)) (Route.bc part809)))
private theorem part811 : Route 5 6 9 0 26 1 15 :=
  (Route.split 5 6 4 5 0 0 11 15 1 0 15 (Route.bc (Route.ab part377)) (Route.bc part523))
private theorem part812 : Route 6 9 10 2 2 27 24 :=
  (Route.split 6 9 5 5 2 0 1 1 12 15 24 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part811)))
private theorem part813 : Route 6 10 10 3 3 25 26 :=
  (Route.bc (Route.split 6 10 5 5 1 2 1 2 14 12 25 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part517))))
private theorem part814 : Route 6 10 19 5 5 49 24 :=
  (Route.split 6 10 9 10 2 3 2 3 24 25 24 (Route.bc part812) part813)
private theorem part815 : Route 10 11 19 10 97 0 39 :=
  (Route.bc (Route.split 10 19 5 6 5 5 48 49 15 24 0 (Route.bc (Route.ab part810)) (Route.bc (Route.ab part814))))
private theorem part816 : Route 11 19 20 22 0 75 85 :=
  (Route.split 11 19 10 10 12 10 0 0 36 39 85 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part815)))
private theorem part817 : Route 9 11 20 12 85 0 38 :=
  (Route.split 9 11 9 11 5 7 39 46 0 0 38 (Route.bc part186) part383)
private theorem part818 : Route 10 11 11 8 53 0 40 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 4 4 0 0 20 20 53 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part355)))))
private theorem part819 : Route 3 4 5 0 8 8 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 3 0 1 8 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part198))))
private theorem part820 : Route 4 5 5 0 14 1 8 :=
  (Route.split 4 5 2 3 0 0 6 8 0 1 8 (Route.bc (Route.ab part578)) (Route.bc (Route.ab part819)))
private theorem part821 : Route 4 5 11 1 27 19 0 :=
  (Route.split 4 5 5 6 0 1 14 13 8 11 0 (Route.bc part820) part258)
private theorem part822 : Route 5 10 11 3 46 25 0 :=
  (Route.bc (Route.split 5 11 4 6 1 2 19 27 0 0 25 (Route.bc (Route.ab part821)) (Route.bc part493)))
private theorem part823 : Route 5 5 6 2 1 15 7 :=
  (Route.split 5 5 3 3 1 1 0 1 8 7 7 (Route.bc (Route.ab part783)) (Route.bc (Route.ab part352)))
private theorem part824 : Route 5 6 10 2 2 17 15 :=
  (Route.split 5 6 5 5 2 0 1 1 7 10 15 (Route.bc part823) (Route.bc part726))
private theorem part825 : Route 6 10 11 4 45 29 0 :=
  (Route.split 6 10 5 6 2 2 17 28 15 14 0 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part688)))
private theorem part826 : Route 10 11 11 7 54 0 42 :=
  (Route.split 10 11 5 6 3 4 25 29 0 0 42 (Route.bc (Route.ab part822)) (Route.bc (Route.ab part825)))
private theorem part827 : Route 11 11 20 15 0 82 46 :=
  (Route.split 11 11 10 10 8 7 0 0 40 42 46 (Route.bc (Route.ab part818)) (Route.bc (Route.ab part826)))
private theorem part828 : Route 11 20 20 27 0 70 84 :=
  (Route.bc (Route.split 11 20 9 11 12 15 0 0 38 46 70 (Route.bc (Route.ab part817)) (Route.bc part827)))
private theorem part829 : Route 11 20 39 49 0 169 48 :=
  (Route.split 11 20 19 20 22 27 0 0 85 84 48 (Route.bc part816) (Route.bc part828))
private theorem part830 : Route 11 39 43 103 0 106 115 :=
  (Route.split 11 39 20 23 49 54 0 0 48 58 115 (Route.bc part829) (Route.bc part802))
private theorem part831 : Route 4 5 10 1 21 2 9 :=
  (Route.split 4 5 4 6 0 1 9 12 1 1 9 (Route.bc part684) part263)
private theorem part832 : Route 5 6 10 1 3 21 14 :=
  (Route.split 5 6 4 6 0 1 0 3 10 11 14 (Route.bc (Route.ab part552)) part239)
private theorem part833 : Route 5 10 10 2 5 20 23 :=
  (Route.bc (Route.split 5 10 4 6 1 1 2 3 9 14 20 (Route.bc (Route.ab part831)) (Route.bc part832)))
private theorem part834 : Route 1 2 6 0 7 3 0 :=
  (Route.split 1 2 3 3 0 0 3 4 2 1 0 part319 part45)
private theorem part835 : Route 1 4 6 0 13 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 7 6 0 0 3 (Route.bc part834) (Route.bc part292)))
private theorem part836 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part837 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part836))))
private theorem part838 : Route 4 4 6 1 9 12 0 :=
  (Route.split 4 4 2 4 1 0 3 6 3 9 0 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part837)))
private theorem part839 : Route 4 5 6 1 12 12 0 :=
  (Route.bc (Route.split 4 6 1 4 0 1 3 9 0 0 12 (Route.bc (Route.ab part835)) (Route.bc part838)))
private theorem part840 : Route 4 6 10 2 24 0 11 :=
  (Route.split 4 6 5 5 1 1 12 12 0 0 11 (Route.bc part839) (Route.bc part839))
private theorem part841 : Route 6 6 10 3 2 23 15 :=
  (Route.split 6 6 5 5 3 0 1 1 9 14 15 (Route.bc (Route.ab part671)) (Route.bc (Route.ab part555)))
private theorem part842 : Route 6 10 10 5 2 21 26 :=
  (Route.bc (Route.split 6 10 4 6 2 3 0 2 11 15 21 (Route.bc (Route.ab part840)) (Route.bc part841)))
private theorem part843 : Route 10 10 11 7 41 49 0 :=
  (Route.split 10 10 5 6 2 5 20 21 23 26 0 (Route.bc (Route.ab part833)) (Route.bc (Route.ab part842)))
private theorem part844 : Route 10 11 21 13 89 0 43 :=
  (Route.split 10 11 10 11 7 6 41 48 0 0 43 (Route.bc part843) part299)
private theorem part845 : Route 11 20 21 26 0 76 86 :=
  (Route.bc (Route.split 11 21 10 10 13 13 0 0 43 43 76 (Route.bc (Route.ab part844)) (Route.bc (Route.ab part844))))
private theorem part846 : Route 11 20 43 53 0 156 59 :=
  (Route.split 11 20 21 22 26 27 0 0 76 80 59 part845 part758)
private theorem part847 : Route 11 40 43 106 0 103 118 :=
  (Route.bc (Route.split 11 43 20 20 53 53 0 0 59 59 103 (Route.bc part846) (Route.bc part846)))
private theorem part848 : Route 11 43 79 209 0 233 0 :=
  (Route.split 11 43 39 40 103 106 0 0 115 118 0 (Route.bc part830) (Route.bc part847))
private theorem part849 : Route 6 11 18 6 96 0 23 :=
  (Route.split 6 11 9 9 3 3 48 48 0 0 23 (Route.bc part110) (Route.bc part110))
private theorem part850 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 1 0 4 9 1 2 1 (Route.bc (Route.ab part242)) (Route.bc part265)))
private theorem part851 : Route 4 5 6 0 14 2 9 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 9 4 5 2 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part266))))
private theorem part852 : Route 5 6 6 1 3 12 13 :=
  (Route.split 5 6 2 4 1 0 1 2 3 9 13 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part851)))
private theorem part853 : Route 6 6 11 4 25 27 0 :=
  (Route.split 6 6 5 6 1 3 12 13 13 14 0 (Route.bc (Route.ab part852)) (Route.bc (Route.ab part528)))
private theorem part854 : Route 6 11 12 6 59 0 23 :=
  (Route.split 6 11 6 6 2 4 32 27 0 0 23 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part853)))
private theorem part855 : Route 6 11 21 9 107 0 20 :=
  (Route.split 6 11 9 12 3 6 48 59 0 0 20 (Route.bc part110) part854)
private theorem part856 : Route 6 11 39 15 203 0 14 :=
  (Route.split 6 11 18 21 6 9 96 107 0 0 14 part849 part855)
private theorem part857 : Route 11 12 39 30 0 188 28 :=
  (Route.bc (Route.split 11 39 6 6 15 15 0 0 14 14 188 (Route.bc (Route.ab part856)) (Route.bc (Route.ab part856))))
private theorem part858 : Route 5 5 7 1 1 13 13 :=
  (Route.split 5 5 3 4 1 0 0 1 5 8 13 (Route.bc (Route.ab part476)) (Route.bc (Route.ab part820)))
private theorem part859 : Route 5 7 9 1 1 25 13 :=
  (Route.split 5 7 4 5 0 1 0 1 12 13 13 (Route.bc (Route.ab part502)) (Route.bc part858))
private theorem part860 : Route 5 6 7 0 20 1 15 :=
  (Route.split 5 6 3 4 0 0 9 11 0 1 15 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part377)))
private theorem part861 : Route 6 7 9 1 1 26 19 :=
  (Route.split 6 7 4 5 1 0 0 1 11 15 19 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part860)))
private theorem part862 : Route 7 9 11 2 51 32 0 :=
  (Route.split 7 9 5 6 1 1 25 26 13 19 0 (Route.bc (Route.ab part859)) (Route.bc (Route.ab part861)))
private theorem part863 : Route 7 11 19 7 101 0 27 :=
  (Route.split 7 11 9 10 2 5 51 50 0 0 27 (Route.bc part862) (Route.bc part705))
private theorem part864 : Route 7 11 20 10 100 0 24 :=
  (Route.split 7 11 10 10 5 5 50 50 0 0 24 (Route.bc part705) (Route.bc part705))
private theorem part865 : Route 7 11 39 17 201 0 17 :=
  (Route.split 7 11 19 20 7 10 101 100 0 0 17 part863 part864)
private theorem part866 : Route 11 13 39 32 0 186 31 :=
  (Route.bc (Route.split 11 39 6 7 15 17 0 0 14 17 186 (Route.bc (Route.ab part856)) (Route.bc (Route.ab part865))))
private theorem part867 : Route 11 25 39 62 0 156 59 :=
  (Route.bc (Route.split 11 39 12 13 30 32 0 0 28 31 156 (Route.bc part857) (Route.bc part866)))
private theorem part868 : Route 11 39 48 116 0 117 102 :=
  (Route.split 11 39 23 25 54 62 0 0 58 59 102 (Route.bc part802) (Route.bc part867))
private theorem part869 : Route 5 11 13 4 59 0 24 :=
  (Route.split 5 11 4 9 2 2 16 43 0 0 24 (Route.bc (Route.ab part340)) (Route.bc part297))
private theorem part870 : Route 5 11 24 7 110 0 21 :=
  (Route.split 5 11 11 13 3 4 51 59 0 0 21 part298 part869)
private theorem part871 : Route 10 11 24 14 103 0 42 :=
  (Route.ab (Route.bc (Route.split 11 24 5 5 7 7 0 0 21 21 103 (Route.bc (Route.ab part870)) (Route.bc (Route.ab part870)))))
private theorem part872 : Route 11 20 24 28 0 89 84 :=
  (Route.bc (Route.split 11 24 10 10 14 14 0 0 42 42 89 (Route.bc (Route.ab part871)) (Route.bc (Route.ab part871))))
private theorem part873 : Route 11 24 40 56 0 168 61 :=
  (Route.split 11 24 20 20 28 28 0 0 84 84 61 (Route.bc part872) (Route.bc part872))
private theorem part874 : Route 6 11 11 4 58 0 25 :=
  (Route.split 6 11 5 6 2 2 26 32 0 0 25 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part109)))
private theorem part875 : Route 6 11 20 7 106 0 22 :=
  (Route.split 6 11 9 11 3 4 48 58 0 0 22 (Route.bc part110) part874)
private theorem part876 : Route 11 12 20 14 0 99 44 :=
  (Route.bc (Route.split 11 20 6 6 7 7 0 0 22 22 99 (Route.bc (Route.ab part875)) (Route.bc (Route.ab part875))))
private theorem part877 : Route 11 20 24 28 0 88 85 :=
  (Route.split 11 20 12 12 14 14 0 0 44 44 85 (Route.bc part876) (Route.bc part876))
private theorem part878 : Route 3 11 20 3 108 0 12 :=
  (Route.split 3 11 9 11 1 2 50 58 0 0 12 (Route.bc part128) part797)
private theorem part879 : Route 6 11 20 6 105 0 24 :=
  (Route.ab (Route.bc (Route.split 11 20 3 3 3 3 0 0 12 12 105 (Route.bc (Route.ab part878)) (Route.bc (Route.ab part878)))))
private theorem part880 : Route 11 12 20 12 0 99 48 :=
  (Route.bc (Route.split 11 20 6 6 6 6 0 0 24 24 99 (Route.bc (Route.ab part879)) (Route.bc (Route.ab part879))))
private theorem part881 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part80 part627)
private theorem part882 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part9)) (Route.bc part154))
private theorem part883 : Route 3 3 11 0 4 18 3 :=
  (Route.split 3 3 5 6 0 0 2 2 8 10 3 part882 part512)
private theorem part884 : Route 3 5 11 1 26 3 5 :=
  (Route.bc (Route.split 3 11 2 3 1 0 8 18 2 3 3 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part883))))
private theorem part885 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part351)))
private theorem part886 : Route 3 3 6 1 2 7 3 :=
  (Route.split 3 3 3 3 1 0 0 2 4 3 3 (Route.bc part470) part236)
private theorem part887 : Route 3 5 6 1 13 2 5 :=
  (Route.bc (Route.split 3 6 2 3 0 1 6 7 2 3 2 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part886))))
private theorem part888 : Route 3 5 11 3 24 2 3 :=
  (Route.split 3 5 5 6 2 1 11 13 0 2 3 part885 part887)
private theorem part889 : Route 5 6 11 4 5 23 8 :=
  (Route.bc (Route.split 5 11 3 3 1 3 3 2 5 3 23 (Route.bc (Route.ab part884)) (Route.bc (Route.ab part888))))
private theorem part890 : Route 5 6 6 2 12 2 13 :=
  (Route.split 5 6 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249)))
private theorem part891 : Route 3 4 6 2 10 2 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 1 1 2 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part234))))
private theorem part892 : Route 3 6 6 3 15 1 3 :=
  (Route.bc (Route.split 3 6 2 4 1 2 5 10 1 2 1 (Route.bc (Route.ab part234)) (Route.bc part891)))
private theorem part893 : Route 6 6 6 3 2 11 15 :=
  (Route.split 6 6 3 3 0 3 1 1 8 3 15 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part892)))
private theorem part894 : Route 6 6 11 5 4 28 9 :=
  (Route.split 6 6 5 6 2 3 2 2 13 15 9 (Route.bc (Route.ab part890)) (Route.bc part893))
private theorem part895 : Route 6 11 11 9 51 0 17 :=
  (Route.bc (Route.split 6 11 5 6 4 5 23 28 8 9 0 (Route.bc (Route.ab part889)) (Route.bc (Route.ab part894))))
private theorem part896 : Route 11 11 12 13 0 43 47 :=
  (Route.split 11 11 6 6 4 9 0 0 26 17 47 (Route.bc (Route.ab part798)) (Route.bc (Route.ab part895)))
private theorem part897 : Route 11 12 20 21 0 90 35 :=
  (Route.split 11 12 9 11 8 13 0 0 43 47 35 (Route.bc (Route.ab part310)) (Route.bc part896))
private theorem part898 : Route 11 20 24 33 0 83 78 :=
  (Route.split 11 20 12 12 12 21 0 0 48 35 78 (Route.bc part880) (Route.bc part897))
private theorem part899 : Route 11 24 40 61 0 163 55 :=
  (Route.split 11 24 20 20 28 33 0 0 85 78 55 (Route.bc part877) (Route.bc part898))
private theorem part900 : Route 11 40 48 117 0 116 107 :=
  (Route.split 11 40 24 24 56 61 0 0 61 55 107 (Route.bc part873) (Route.bc part899))
private theorem part901 : Route 11 48 79 233 0 209 0 :=
  (Route.split 11 48 39 40 116 117 0 0 102 107 0 (Route.bc part868) (Route.bc part900))
private theorem part902 : Route 11 79 91 442 0 0 0 :=
  (Route.split 11 79 43 48 209 233 0 0 0 0 0 (Route.bc part848) (Route.bc part901))
theorem route_11_79_91 : Route 11 79 91 442 0 0 0 := part902
private theorem part903 : Route 11 20 23 28 0 84 84 :=
  (Route.bc (Route.split 11 23 10 10 14 14 0 0 42 42 84 (Route.bc (Route.ab part741)) (Route.bc (Route.ab part741))))
private theorem part904 : Route 11 23 40 56 0 168 56 :=
  (Route.split 11 23 20 20 28 28 0 0 84 84 56 (Route.bc part903) (Route.bc part903))
private theorem part905 : Route 11 40 46 112 0 112 112 :=
  (Route.split 11 40 23 23 56 56 0 0 56 56 112 (Route.bc part904) (Route.bc part904))
private theorem part906 : Route 11 40 92 224 0 224 0 :=
  (Route.split 11 40 46 46 112 112 0 0 112 112 0 part905 part905)
private theorem part907 : Route 11 80 92 448 0 0 0 :=
  (Route.bc (Route.split 11 92 40 40 224 224 0 0 0 0 0 (Route.bc part906) (Route.bc part906)))
theorem route_11_80_92 : Route 11 80 92 448 0 0 0 := part907
private theorem part908 : Route 5 5 11 0 2 31 10 :=
  (Route.split 5 5 5 6 0 0 1 1 14 17 10 (Route.bc part368) part726)
private theorem part909 : Route 2 5 8 0 22 1 4 :=
  (Route.split 2 5 4 4 0 0 10 12 1 0 4 (Route.bc part683) (Route.bc part400))
private theorem part910 : Route 5 6 8 1 2 21 11 :=
  (Route.bc (Route.split 5 8 2 4 0 1 1 1 4 7 21 (Route.bc (Route.ab part909)) (Route.bc (Route.ab part142))))
private theorem part911 : Route 5 6 11 1 2 30 11 :=
  (Route.split 5 6 3 8 0 1 0 2 9 21 11 (Route.bc (Route.ab part232)) part910)
private theorem part912 : Route 5 11 11 1 4 21 30 :=
  (Route.split 5 11 5 6 0 1 2 2 10 11 30 (Route.bc part908) (Route.bc part911))
private theorem part913 : Route 5 6 11 1 30 1 14 :=
  (Route.split 5 6 5 6 0 1 15 15 0 1 14 (Route.bc part523) part250)
private theorem part914 : Route 5 6 6 0 18 0 15 :=
  (Route.split 5 6 3 3 0 0 9 9 0 0 15 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part126)))
private theorem part915 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 1 0 6 9 0 0 5 (Route.bc part247) (Route.bc part124))
private theorem part916 : Route 4 6 6 2 14 0 10 :=
  (Route.split 4 6 3 3 1 1 7 7 0 0 10 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part257)))
private theorem part917 : Route 6 6 6 3 0 13 15 :=
  (Route.bc (Route.split 6 6 2 4 1 2 0 0 5 10 13 (Route.bc (Route.ab part915)) (Route.bc (Route.ab part916))))
private theorem part918 : Route 6 6 11 3 0 28 15 :=
  (Route.split 6 6 5 6 0 3 0 0 15 13 15 (Route.bc (Route.ab part914)) part917)
private theorem part919 : Route 6 11 11 4 1 27 29 :=
  (Route.bc (Route.split 6 11 5 6 1 3 1 0 14 15 27 (Route.bc (Route.ab part913)) (Route.bc part918)))
private theorem part920 : Route 11 11 11 5 0 50 57 :=
  (Route.ab (Route.bc (Route.split 11 11 5 6 1 4 21 29 30 27 0 (Route.bc (Route.ab part912)) (Route.bc (Route.ab (Route.bc part919))))))
private theorem part921 : Route 11 11 23 14 0 98 48 :=
  (Route.split 11 11 11 12 5 9 0 0 50 48 48 part920 part273)
private theorem part922 : Route 11 21 23 28 0 84 90 :=
  (Route.bc (Route.split 11 23 10 11 14 14 0 0 42 48 84 (Route.bc (Route.ab part741)) (Route.bc part921)))
private theorem part923 : Route 11 23 42 58 0 177 54 :=
  (Route.split 11 23 21 21 28 30 0 0 90 87 54 (Route.bc part922) (Route.bc part801))
private theorem part924 : Route 11 23 81 112 0 341 0 :=
  (Route.split 11 23 39 42 54 58 0 0 164 177 0 part802 part923)
private theorem part925 : Route 11 46 81 224 0 229 0 :=
  (Route.bc (Route.split 11 81 23 23 112 112 0 0 0 0 229 (Route.bc part924) (Route.bc part924)))
private theorem part926 : Route 6 11 11 5 56 0 24 :=
  (Route.split 6 11 5 6 3 2 24 32 0 0 24 (Route.bc (Route.ab part754)) (Route.bc (Route.ab part109)))
private theorem part927 : Route 11 11 12 10 0 48 51 :=
  (Route.split 11 11 6 6 5 5 0 0 24 24 51 (Route.bc (Route.ab part926)) (Route.bc (Route.ab part926)))
private theorem part928 : Route 3 11 11 2 59 0 13 :=
  (Route.split 3 11 5 6 1 1 27 32 0 0 13 (Route.bc part585) (Route.bc part796))
private theorem part929 : Route 6 11 11 4 57 0 26 :=
  (Route.ab (Route.bc (Route.split 11 11 3 3 2 2 0 0 13 13 57 (Route.bc (Route.ab part928)) (Route.bc (Route.ab part928)))))
private theorem part930 : Route 11 11 12 9 0 50 52 :=
  (Route.split 11 11 6 6 5 4 0 0 24 26 52 (Route.bc (Route.ab part926)) (Route.bc (Route.ab part929)))
private theorem part931 : Route 11 11 24 19 0 98 42 :=
  (Route.split 11 11 12 12 10 9 0 0 48 50 42 part927 part930)
private theorem part932 : Route 11 21 24 33 0 84 84 :=
  (Route.bc (Route.split 11 24 10 11 14 19 0 0 42 42 84 (Route.bc (Route.ab part871)) (Route.bc part931)))
private theorem part933 : Route 11 24 41 61 0 168 56 :=
  (Route.split 11 24 20 21 28 33 0 0 84 84 56 (Route.bc part872) (Route.bc part932))
private theorem part934 : Route 11 24 81 117 0 336 0 :=
  (Route.split 11 24 40 41 56 61 0 0 168 168 0 part873 part933)
private theorem part935 : Route 11 47 81 229 0 224 0 :=
  (Route.bc (Route.split 11 81 23 24 112 117 0 0 0 0 224 (Route.bc part924) (Route.bc part934)))
private theorem part936 : Route 11 81 93 453 0 0 0 :=
  (Route.split 11 81 46 47 224 229 0 0 0 0 0 (Route.bc part925) (Route.bc part935))
theorem route_11_81_93 : Route 11 81 93 453 0 0 0 := part936
private theorem part937 : Route 5 11 47 14 215 0 14 :=
  (Route.split 5 11 23 24 7 7 105 110 0 0 14 part740 part870)
private theorem part938 : Route 10 11 47 28 201 0 28 :=
  (Route.ab (Route.bc (Route.split 11 47 5 5 14 14 0 0 14 14 201 (Route.bc (Route.ab part937)) (Route.bc (Route.ab part937)))))
private theorem part939 : Route 11 20 47 56 0 173 56 :=
  (Route.bc (Route.split 11 47 10 10 28 28 0 0 28 28 173 (Route.bc (Route.ab part938)) (Route.bc (Route.ab part938))))
private theorem part940 : Route 1 2 2 0 1 0 2 :=
  (Route.split 1 2 1 1 0 0 1 0 0 0 2 (Route.bc part446) (Route.bc part57))
private theorem part941 : Route 2 2 3 0 1 4 1 :=
  (Route.split 2 2 1 2 0 0 0 1 2 2 1 (Route.bc (Route.ab part940)) (Route.bc part4))
private theorem part942 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 2 4 2 1 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part941)))
private theorem part943 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part942))))
private theorem part944 : Route 3 4 5 0 9 1 6 :=
  (Route.split 3 4 2 3 0 0 4 5 0 1 6 (Route.bc (Route.ab part41)) (Route.bc part943))
private theorem part945 : Route 3 5 11 1 23 16 0 :=
  (Route.split 3 5 4 7 0 1 9 14 6 10 0 (Route.bc part944) part82)
private theorem part946 : Route 3 11 11 2 51 0 15 :=
  (Route.split 3 11 5 6 1 1 23 28 0 0 15 (Route.bc part945) (Route.bc part108))
private theorem part947 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part318) (Route.bc part319))
private theorem part948 : Route 1 3 7 0 11 4 0 :=
  (Route.split 1 3 3 4 0 0 5 6 2 2 0 (Route.bc part947) part43)
private theorem part949 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part950 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part44 part949)
private theorem part951 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part950) (Route.bc part950)))
private theorem part952 : Route 1 4 7 0 12 4 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 6 6 0 0 4 (Route.bc part951) (Route.bc part951)))
private theorem part953 : Route 2 4 4 1 6 0 3 :=
  (Route.split 2 4 1 3 0 1 2 4 0 0 3 (Route.bc (Route.ab part111)) (Route.bc part334))
private theorem part954 : Route 2 4 7 1 11 6 0 :=
  (Route.split 2 4 3 4 0 1 5 6 3 3 0 (Route.bc part579) (Route.bc part953))
private theorem part955 : Route 3 4 7 1 11 10 0 :=
  (Route.ab (Route.bc (Route.split 4 7 1 2 0 1 4 6 0 0 11 (Route.bc (Route.ab part952)) (Route.bc (Route.ab part954)))))
private theorem part956 : Route 3 5 7 1 15 10 0 :=
  (Route.bc (Route.split 3 7 1 4 0 1 4 11 0 0 10 (Route.bc (Route.ab part948)) (Route.bc part955)))
private theorem part957 : Route 3 5 11 1 24 16 0 :=
  (Route.split 3 5 4 7 0 1 9 15 6 10 0 (Route.bc part944) part956)
private theorem part958 : Route 3 11 11 2 52 0 15 :=
  (Route.split 3 11 5 6 1 1 24 28 0 0 15 (Route.bc part957) (Route.bc part108))
private theorem part959 : Route 3 11 22 4 103 0 13 :=
  (Route.split 3 11 11 11 2 2 51 52 0 0 13 part946 part958)
private theorem part960 : Route 6 11 22 8 99 0 26 :=
  (Route.ab (Route.bc (Route.split 11 22 3 3 4 4 0 0 13 13 99 (Route.bc (Route.ab part959)) (Route.bc (Route.ab part959)))))
private theorem part961 : Route 6 11 11 4 50 0 30 :=
  (Route.ab (Route.bc (Route.split 11 11 3 3 2 2 0 0 15 15 50 (Route.bc (Route.ab part958)) (Route.bc (Route.ab part958)))))
private theorem part962 : Route 2 3 3 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part469)))))
private theorem part963 : Route 3 3 6 0 1 10 4 :=
  (Route.split 3 3 2 4 0 0 0 1 4 6 4 (Route.bc (Route.ab part962)) part479)
private theorem part964 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part8 part8)
private theorem part965 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part964) (Route.bc part964)))
private theorem part966 : Route 1 6 8 0 24 4 0 :=
  (Route.split 1 6 4 4 0 0 12 12 2 2 0 (Route.bc part965) (Route.bc part965))
private theorem part967 : Route 2 2 4 0 4 4 0 :=
  (Route.split 2 2 2 2 0 0 2 2 2 2 0 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3)))
private theorem part968 : Route 2 2 8 0 7 9 0 :=
  (Route.split 2 2 4 4 0 0 4 3 4 5 0 part967 part59)
private theorem part969 : Route 2 4 8 1 14 6 0 :=
  (Route.split 2 4 4 4 1 0 6 8 3 3 0 (Route.bc part953) (Route.bc part104))
private theorem part970 : Route 2 6 8 1 23 6 0 :=
  (Route.bc (Route.split 2 8 2 4 0 1 9 14 0 0 6 (Route.bc (Route.ab part968)) (Route.bc part969)))
private theorem part971 : Route 3 6 8 1 23 10 0 :=
  (Route.ab (Route.bc (Route.split 6 8 1 2 0 1 4 6 0 0 23 (Route.bc (Route.ab part966)) (Route.bc (Route.ab part970)))))
private theorem part972 : Route 3 6 11 1 33 14 0 :=
  (Route.split 3 6 3 8 0 1 10 23 4 10 0 (Route.bc (Route.ab part963)) part971)
private theorem part973 : Route 5 6 11 2 32 22 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 16 16 0 0 22 (Route.bc (Route.ab part945)) (Route.bc (Route.ab part945))))
private theorem part974 : Route 6 8 11 3 36 31 0 :=
  (Route.bc (Route.split 6 11 3 5 1 2 14 22 0 0 31 (Route.bc (Route.ab part972)) (Route.bc (Route.ab part973))))
private theorem part975 : Route 6 11 14 5 63 0 29 :=
  (Route.split 6 11 6 8 2 3 27 36 0 0 29 (Route.bc part109) (Route.bc part974))
private theorem part976 : Route 6 11 25 9 113 0 25 :=
  (Route.split 6 11 11 14 4 5 50 63 0 0 25 part961 part975)
private theorem part977 : Route 6 11 47 17 212 0 17 :=
  (Route.split 6 11 22 25 8 9 99 113 0 0 17 part960 part976)
private theorem part978 : Route 11 11 47 31 0 198 31 :=
  (Route.bc (Route.split 11 47 5 6 14 17 0 0 14 17 198 (Route.bc (Route.ab part937)) (Route.bc (Route.ab part977))))
private theorem part979 : Route 11 21 47 59 0 170 59 :=
  (Route.bc (Route.split 11 47 10 11 28 31 0 0 28 31 170 (Route.bc (Route.ab part938)) (Route.bc part978)))
private theorem part980 : Route 11 41 47 115 0 114 115 :=
  (Route.bc (Route.split 11 47 20 21 56 59 0 0 56 59 114 (Route.bc part939) (Route.bc part979)))
private theorem part981 : Route 1 3 5 0 8 3 0 :=
  (Route.split 1 3 2 3 0 0 3 5 1 2 0 (Route.bc part8) (Route.bc part947))
private theorem part982 : Route 1 5 5 0 13 0 3 :=
  (Route.split 1 5 2 3 0 0 5 8 0 0 3 (Route.bc part575) (Route.bc part981))
private theorem part983 : Route 5 5 7 1 1 15 12 :=
  (Route.split 5 5 1 6 0 1 0 1 3 12 12 (Route.bc (Route.ab part982)) part492)
private theorem part984 : Route 5 7 11 2 33 26 0 :=
  (Route.split 5 7 5 6 1 1 15 18 12 14 0 (Route.bc (Route.ab part983)) (Route.bc part770))
private theorem part985 : Route 5 11 13 4 60 0 24 :=
  (Route.split 5 11 6 7 2 2 27 33 0 0 24 (Route.bc part493) (Route.bc part984))
private theorem part986 : Route 5 11 23 7 106 0 21 :=
  (Route.split 5 11 10 13 3 4 46 60 0 0 21 (Route.bc part822) part985)
private theorem part987 : Route 5 11 47 14 216 0 14 :=
  (Route.split 5 11 23 24 7 7 106 110 0 0 14 part986 part870)
private theorem part988 : Route 10 11 47 28 202 0 28 :=
  (Route.ab (Route.bc (Route.split 11 47 5 5 14 14 0 0 14 14 202 (Route.bc (Route.ab part987)) (Route.bc (Route.ab part987)))))
private theorem part989 : Route 11 20 47 56 0 174 56 :=
  (Route.bc (Route.split 11 47 10 10 28 28 0 0 28 28 174 (Route.bc (Route.ab part988)) (Route.bc (Route.ab part988))))
private theorem part990 : Route 6 11 22 8 100 0 26 :=
  (Route.split 6 11 11 11 4 4 50 50 0 0 26 part961 part961)
private theorem part991 : Route 6 11 47 17 213 0 17 :=
  (Route.split 6 11 22 25 8 9 100 113 0 0 17 part990 part976)
private theorem part992 : Route 11 11 47 31 0 199 31 :=
  (Route.bc (Route.split 11 47 5 6 14 17 0 0 14 17 199 (Route.bc (Route.ab part987)) (Route.bc (Route.ab part991))))
private theorem part993 : Route 11 21 47 59 0 171 59 :=
  (Route.bc (Route.split 11 47 10 11 28 31 0 0 28 31 171 (Route.bc (Route.ab part988)) (Route.bc part992)))
private theorem part994 : Route 11 41 47 115 0 115 115 :=
  (Route.bc (Route.split 11 47 20 21 56 59 0 0 56 59 115 (Route.bc part989) (Route.bc part993)))
private theorem part995 : Route 11 41 94 230 0 229 0 :=
  (Route.split 11 41 47 47 115 115 0 0 114 115 0 part980 part994)
private theorem part996 : Route 10 10 11 6 43 50 0 :=
  (Route.ab (Route.bc (Route.split 10 11 5 5 3 3 25 25 0 0 43 (Route.bc (Route.ab part822)) (Route.bc (Route.ab part822)))))
private theorem part997 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part23 part133)
private theorem part998 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part46)))
private theorem part999 : Route 2 3 7 0 13 1 2 :=
  (Route.split 2 3 3 4 0 0 6 7 0 1 2 part92 part998)
private theorem part1000 : Route 2 5 7 0 19 1 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 6 13 2 2 1 (Route.bc (Route.ab part997)) (Route.bc part999)))
private theorem part1001 : Route 2 6 7 1 18 0 5 :=
  (Route.split 2 6 1 6 0 1 3 15 0 0 5 (Route.bc (Route.ab part292)) part915)
private theorem part1002 : Route 2 7 11 1 37 9 0 :=
  (Route.split 2 7 5 6 0 1 19 18 4 5 0 (Route.bc part1000) (Route.bc part1001))
private theorem part1003 : Route 2 8 11 1 43 9 0 :=
  (Route.bc (Route.split 2 11 1 7 0 1 6 37 0 0 9 (Route.bc (Route.ab part290)) (Route.bc part1002)))
private theorem part1004 : Route 2 9 11 1 49 9 0 :=
  (Route.bc (Route.split 2 11 1 8 0 1 6 43 0 0 9 (Route.bc (Route.ab part290)) (Route.bc part1003)))
private theorem part1005 : Route 2 10 11 1 55 9 0 :=
  (Route.bc (Route.split 2 11 1 9 0 1 6 49 0 0 9 (Route.bc (Route.ab part290)) (Route.bc part1004)))
private theorem part1006 : Route 4 10 11 2 54 18 0 :=
  (Route.ab (Route.bc (Route.split 10 11 2 2 1 1 9 9 0 0 54 (Route.bc (Route.ab part1005)) (Route.bc (Route.ab part1005)))))
private theorem part1007 : Route 6 10 11 3 53 27 0 :=
  (Route.ab (Route.bc (Route.split 10 11 2 4 1 2 9 18 0 0 53 (Route.bc (Route.ab part1005)) (Route.bc (Route.ab part1006)))))
private theorem part1008 : Route 10 11 12 7 52 0 49 :=
  (Route.split 10 11 6 6 3 4 27 25 0 0 49 (Route.bc (Route.ab part1007)) (Route.bc (Route.ab part611)))
private theorem part1009 : Route 10 11 22 13 95 0 43 :=
  (Route.split 10 11 10 12 6 7 43 52 0 0 43 (Route.bc part996) part1008)
private theorem part1010 : Route 10 11 46 27 198 0 29 :=
  (Route.split 10 11 22 24 13 14 95 103 0 0 29 part1009 part871)
private theorem part1011 : Route 5 11 46 13 212 0 15 :=
  (Route.split 5 11 22 24 6 7 102 110 0 0 15 part710 part870)
private theorem part1012 : Route 10 11 46 26 199 0 30 :=
  (Route.ab (Route.bc (Route.split 11 46 5 5 13 13 0 0 15 15 199 (Route.bc (Route.ab part1011)) (Route.bc (Route.ab part1011)))))
private theorem part1013 : Route 11 20 46 53 0 172 59 :=
  (Route.bc (Route.split 11 46 10 10 27 26 0 0 29 30 172 (Route.bc (Route.ab part1010)) (Route.bc (Route.ab part1012))))
private theorem part1014 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part1015 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 1 9 0 1 0 1 1 7 1 (Route.bc (Route.ab part2)) part207)
private theorem part1016 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 1 10 0 1 0 1 1 8 1 (Route.bc (Route.ab part2)) part1015)
private theorem part1017 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 1 1 2 1 9 (Route.bc part25) (Route.bc part1016)))
private theorem part1018 : Route 2 4 12 1 2 10 3 :=
  (Route.split 2 4 1 11 0 1 0 2 1 9 3 (Route.bc (Route.ab part1014)) part1017)
private theorem part1019 : Route 2 4 13 1 2 11 3 :=
  (Route.split 2 4 1 12 0 1 0 2 1 10 3 (Route.bc (Route.ab part1014)) part1018)
private theorem part1020 : Route 2 4 14 1 2 12 3 :=
  (Route.split 2 4 1 13 0 1 0 2 1 11 3 (Route.bc (Route.ab part1014)) part1019)
private theorem part1021 : Route 2 4 16 1 2 14 3 :=
  (Route.split 2 4 2 14 0 1 0 2 2 12 3 (Route.bc part36) part1020)
private theorem part1022 : Route 2 4 17 1 2 15 3 :=
  (Route.split 2 4 1 16 0 1 0 2 1 14 3 (Route.bc (Route.ab part1014)) part1021)
private theorem part1023 : Route 2 4 18 1 2 16 3 :=
  (Route.split 2 4 1 17 0 1 0 2 1 15 3 (Route.bc (Route.ab part1014)) part1022)
private theorem part1024 : Route 2 4 19 1 2 17 3 :=
  (Route.split 2 4 1 18 0 1 0 2 1 16 3 (Route.bc (Route.ab part1014)) part1023)
private theorem part1025 : Route 2 4 20 1 2 18 3 :=
  (Route.split 2 4 1 19 0 1 0 2 1 17 3 (Route.bc (Route.ab part1014)) part1024)
private theorem part1026 : Route 2 4 21 1 2 19 3 :=
  (Route.split 2 4 1 20 0 1 0 2 1 18 3 (Route.bc (Route.ab part1014)) part1025)
private theorem part1027 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part227)) (Route.bc part361)))
private theorem part1028 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 1 5 0 1 0 2 1 3 2 (Route.bc (Route.ab part8)) part1027)
private theorem part1029 : Route 2 3 7 1 2 5 2 :=
  (Route.split 2 3 1 6 0 1 0 2 1 4 2 (Route.bc (Route.ab part8)) part1028)
private theorem part1030 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 1 7 0 1 0 2 1 5 2 (Route.bc (Route.ab part8)) part1029)
private theorem part1031 : Route 2 3 9 1 2 7 2 :=
  (Route.split 2 3 1 8 0 1 0 2 1 6 2 (Route.bc (Route.ab part8)) part1030)
private theorem part1032 : Route 2 5 9 1 3 7 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 1 2 2 2 7 (Route.bc part37) (Route.bc part1031)))
private theorem part1033 : Route 2 5 10 1 3 8 4 :=
  (Route.split 2 5 1 9 0 1 0 3 1 7 4 (Route.bc (Route.ab part21)) part1032)
private theorem part1034 : Route 2 5 11 1 3 9 4 :=
  (Route.split 2 5 1 10 0 1 0 3 1 8 4 (Route.bc (Route.ab part21)) part1033)
private theorem part1035 : Route 2 5 12 1 3 10 4 :=
  (Route.split 2 5 1 11 0 1 0 3 1 9 4 (Route.bc (Route.ab part21)) part1034)
private theorem part1036 : Route 2 5 13 1 3 11 4 :=
  (Route.split 2 5 1 12 0 1 0 3 1 10 4 (Route.bc (Route.ab part21)) part1035)
private theorem part1037 : Route 2 5 14 1 3 12 4 :=
  (Route.split 2 5 1 13 0 1 0 3 1 11 4 (Route.bc (Route.ab part21)) part1036)
private theorem part1038 : Route 2 5 15 1 3 13 4 :=
  (Route.split 2 5 1 14 0 1 0 3 1 12 4 (Route.bc (Route.ab part21)) part1037)
private theorem part1039 : Route 2 5 16 1 3 14 4 :=
  (Route.split 2 5 1 15 0 1 0 3 1 13 4 (Route.bc (Route.ab part21)) part1038)
private theorem part1040 : Route 2 5 17 1 3 15 4 :=
  (Route.split 2 5 1 16 0 1 0 3 1 14 4 (Route.bc (Route.ab part21)) part1039)
private theorem part1041 : Route 2 5 18 1 3 16 4 :=
  (Route.split 2 5 1 17 0 1 0 3 1 15 4 (Route.bc (Route.ab part21)) part1040)
private theorem part1042 : Route 2 5 19 1 3 17 4 :=
  (Route.split 2 5 1 18 0 1 0 3 1 16 4 (Route.bc (Route.ab part21)) part1041)
private theorem part1043 : Route 2 5 20 1 3 18 4 :=
  (Route.split 2 5 1 19 0 1 0 3 1 17 4 (Route.bc (Route.ab part21)) part1042)
private theorem part1044 : Route 2 5 21 1 3 19 4 :=
  (Route.split 2 5 1 20 0 1 0 3 1 18 4 (Route.bc (Route.ab part21)) part1043)
private theorem part1045 : Route 2 9 21 2 5 18 7 :=
  (Route.bc (Route.split 2 21 4 5 1 1 2 3 3 4 18 (Route.bc part1026) (Route.bc part1044)))
private theorem part1046 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part23 part23)
private theorem part1047 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 6 8 0 0 0 1 6 7 2 part1046 part134)
private theorem part1048 : Route 2 7 14 1 4 12 6 :=
  (Route.bc (Route.split 2 14 2 5 0 1 1 3 2 4 12 (Route.bc part1047) (Route.bc part1037)))
private theorem part1049 : Route 2 6 14 1 3 12 5 :=
  (Route.bc (Route.split 2 14 2 4 0 1 1 2 2 3 12 (Route.bc part1047) (Route.bc part1020)))
private theorem part1050 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part47 part4)
private theorem part1051 : Route 2 4 4 1 4 2 2 :=
  (Route.split 2 4 2 2 1 0 1 3 1 1 2 (Route.bc part1050) (Route.bc part103))
private theorem part1052 : Route 2 4 6 1 5 4 2 :=
  (Route.split 2 4 2 4 0 1 1 4 2 2 2 (Route.bc part133) part1051)
private theorem part1053 : Route 2 6 6 1 6 4 4 :=
  (Route.split 2 6 2 4 0 1 1 5 2 2 4 (Route.bc part24) (Route.bc part1052))
private theorem part1054 : Route 2 6 8 1 7 6 4 :=
  (Route.split 2 6 2 6 0 1 1 6 2 4 4 (Route.bc part24) part1053)
private theorem part1055 : Route 2 8 8 1 8 6 6 :=
  (Route.split 2 8 2 6 0 1 1 7 2 4 6 (Route.bc part134) (Route.bc part1054))
private theorem part1056 : Route 2 8 10 1 9 8 6 :=
  (Route.split 2 8 2 8 0 1 1 8 2 6 6 (Route.bc part134) part1055)
private theorem part1057 : Route 2 8 12 1 10 10 6 :=
  (Route.split 2 8 2 10 0 1 1 9 2 8 6 (Route.bc part134) part1056)
private theorem part1058 : Route 2 8 14 1 11 12 6 :=
  (Route.split 2 8 2 12 0 1 1 10 2 10 6 (Route.bc part134) part1057)
private theorem part1059 : Route 2 14 14 2 14 11 11 :=
  (Route.split 2 14 6 8 1 1 3 11 5 6 11 (Route.bc part1049) (Route.bc part1058))
private theorem part1060 : Route 2 14 21 3 18 17 10 :=
  (Route.split 2 14 7 14 1 2 4 14 6 11 10 (Route.bc part1048) part1059)
private theorem part1061 : Route 2 21 23 5 23 17 15 :=
  (Route.split 2 21 9 14 2 3 5 18 7 10 15 (Route.bc part1045) (Route.bc part1060))
private theorem part1062 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part26 part26)
private theorem part1063 : Route 2 3 17 1 24 0 2 :=
  (Route.split 2 3 8 9 0 1 12 12 0 0 2 part1062 part285)
private theorem part1064 : Route 2 3 19 1 27 0 2 :=
  (Route.split 2 3 2 17 0 1 3 24 0 0 2 (Route.bc part7) part1063)
private theorem part1065 : Route 2 3 21 1 30 0 2 :=
  (Route.split 2 3 2 19 0 1 3 27 0 0 2 (Route.bc part7) part1064)
private theorem part1066 : Route 2 3 23 1 33 0 2 :=
  (Route.split 2 3 2 21 0 1 3 30 0 0 2 (Route.bc part7) part1065)
private theorem part1067 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part27)) (Route.bc part266))
private theorem part1068 : Route 3 6 11 2 4 14 6 :=
  (Route.bc (Route.split 3 11 2 4 1 1 0 4 2 4 14 (Route.bc (Route.ab part30)) (Route.bc part780)))
private theorem part1069 : Route 3 6 17 2 6 23 6 :=
  (Route.split 3 6 6 11 0 2 2 4 9 14 6 (Route.bc part1067) part1068)
private theorem part1070 : Route 3 6 23 2 8 32 6 :=
  (Route.split 3 6 6 17 0 2 2 6 9 23 6 (Route.bc part1067) part1069)
private theorem part1071 : Route 3 8 23 3 8 31 8 :=
  (Route.bc (Route.split 3 23 2 6 1 2 0 8 2 6 31 (Route.bc (Route.ab part1066)) (Route.bc part1070)))
private theorem part1072 : Route 3 10 23 4 8 30 10 :=
  (Route.bc (Route.split 3 23 2 8 1 3 0 8 2 8 30 (Route.bc (Route.ab part1066)) (Route.bc part1071)))
private theorem part1073 : Route 3 9 9 3 5 9 10 :=
  (Route.split 3 9 2 7 1 2 0 5 2 7 10 (Route.bc (Route.ab part285)) (Route.bc part637))
private theorem part1074 : Route 3 9 11 3 6 13 9 :=
  (Route.split 3 9 2 9 0 3 1 5 3 10 9 (Route.bc (Route.ab part55)) (Route.bc part1073))
private theorem part1075 : Route 3 9 13 3 7 16 9 :=
  (Route.split 3 9 2 11 0 3 1 6 3 13 9 (Route.bc (Route.ab part55)) part1074)
private theorem part1076 : Route 3 9 15 3 8 19 9 :=
  (Route.split 3 9 2 13 0 3 1 7 3 16 9 (Route.bc (Route.ab part55)) part1075)
private theorem part1077 : Route 3 9 17 3 9 22 9 :=
  (Route.split 3 9 2 15 0 3 1 8 3 19 9 (Route.bc (Route.ab part55)) part1076)
private theorem part1078 : Route 3 11 17 4 9 21 11 :=
  (Route.bc (Route.split 3 17 2 9 1 3 0 9 2 9 21 (Route.bc (Route.ab part1063)) (Route.bc part1077)))
private theorem part1079 : Route 3 11 19 4 10 24 11 :=
  (Route.split 3 11 2 17 0 4 1 9 3 21 11 (Route.bc (Route.ab part28)) part1078)
private theorem part1080 : Route 3 11 21 4 11 27 11 :=
  (Route.split 3 11 2 19 0 4 1 10 3 24 11 (Route.bc (Route.ab part28)) part1079)
private theorem part1081 : Route 3 11 23 4 12 30 11 :=
  (Route.split 3 11 2 21 0 4 1 11 3 27 11 (Route.bc (Route.ab part28)) part1080)
private theorem part1082 : Route 3 21 23 8 20 26 21 :=
  (Route.bc (Route.split 3 23 10 11 4 4 8 12 10 11 26 (Route.bc part1072) (Route.bc part1081)))
private theorem part1083 : Route 5 21 23 13 15 43 36 :=
  (Route.ab (Route.bc (Route.split 21 23 2 3 5 8 17 26 15 21 15 (Route.bc (Route.ab part1061)) (Route.bc (Route.ab part1082)))))
private theorem part1084 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part236)))
private theorem part1085 : Route 3 6 6 0 14 3 8 :=
  (Route.split 3 6 3 3 0 0 6 8 2 1 8 (Route.bc part1084) (Route.bc part701))
private theorem part1086 : Route 3 6 9 0 22 4 8 :=
  (Route.split 3 6 3 6 0 0 8 14 1 3 8 (Route.bc part701) part1085)
private theorem part1087 : Route 3 6 9 3 0 10 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 0 0 2 4 10 (Route.bc (Route.ab part285)) (Route.bc part631)))
private theorem part1088 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 0 1 6 5 3 (Route.bc part93) (Route.bc part154))
private theorem part1089 : Route 3 6 6 0 2 6 11 :=
  (Route.split 3 6 3 3 0 0 1 1 3 3 11 (Route.bc part1088) (Route.bc part1088))
private theorem part1090 : Route 3 6 9 0 3 9 11 :=
  (Route.split 3 6 3 6 0 0 1 2 3 6 11 (Route.bc part1088) part1089)
private theorem part1091 : Route 6 6 9 3 0 19 17 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 0 10 9 6 11 0 (Route.bc (Route.ab part1087)) (Route.bc (Route.ab part1090)))))
private theorem part1092 : Route 6 9 9 3 4 19 25 :=
  (Route.bc (Route.split 6 9 3 6 0 3 4 0 8 17 19 (Route.bc (Route.ab part1086)) (Route.bc part1091)))
private theorem part1093 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 1 6 0 0 0 3 1 4 3 (Route.bc (Route.ab part8)) part627)
private theorem part1094 : Route 2 3 12 0 3 10 3 :=
  (Route.split 2 3 5 7 0 0 0 3 5 5 3 part416 part1093)
private theorem part1095 : Route 3 4 8 2 18 0 2 :=
  (Route.split 3 4 4 4 1 1 9 9 0 0 2 part119 part119)
private theorem part1096 : Route 3 4 12 3 27 0 1 :=
  (Route.split 3 4 4 8 1 2 9 18 0 0 1 part119 part1095)
private theorem part1097 : Route 3 6 12 3 37 0 4 :=
  (Route.bc (Route.split 3 12 2 4 0 3 10 27 3 1 0 (Route.bc (Route.ab part1094)) (Route.bc part1096)))
private theorem part1098 : Route 6 6 6 0 1 15 20 :=
  (Route.bc (Route.split 6 6 2 4 0 0 0 1 7 13 15 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part329))))
private theorem part1099 : Route 6 6 12 0 2 40 15 :=
  (Route.split 6 6 6 6 0 0 1 1 20 20 15 (Route.bc part1098) (Route.bc part1098))
private theorem part1100 : Route 6 9 12 3 2 37 19 :=
  (Route.bc (Route.split 6 12 3 6 3 0 0 2 4 15 37 (Route.bc (Route.ab part1097)) (Route.bc part1099)))
private theorem part1101 : Route 6 9 21 6 6 62 16 :=
  (Route.split 6 9 9 12 3 3 4 2 25 37 16 (Route.bc part1092) part1100)
private theorem part1102 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part16)) part479)
private theorem part1103 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part27)) (Route.bc part1102)))
private theorem part1104 : Route 5 6 6 1 14 1 15 :=
  (Route.bc (Route.split 5 6 3 3 1 0 8 6 6 9 1 (Route.bc (Route.ab part1103)) (Route.bc (Route.ab part156))))
private theorem part1105 : Route 6 6 12 3 2 35 12 :=
  (Route.split 6 6 2 10 0 3 0 2 7 28 12 (Route.bc (Route.ab part328)) part338)
private theorem part1106 : Route 6 6 14 3 2 42 12 :=
  (Route.split 6 6 2 12 0 3 0 2 7 35 12 (Route.bc (Route.ab part328)) part1105)
private theorem part1107 : Route 6 6 16 3 2 49 12 :=
  (Route.split 6 6 2 14 0 3 0 2 7 42 12 (Route.bc (Route.ab part328)) part1106)
private theorem part1108 : Route 6 6 21 4 3 64 11 :=
  (Route.split 6 6 5 16 1 3 1 2 15 49 11 (Route.bc (Route.ab part1104)) part1107)
private theorem part1109 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part997) (Route.bc part997)))
private theorem part1110 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part62)) part64)
private theorem part1111 : Route 4 6 7 1 21 1 9 :=
  (Route.bc (Route.split 4 7 2 4 0 1 6 15 4 5 1 (Route.bc (Route.ab part1109)) (Route.bc (Route.ab part1110))))
private theorem part1112 : Route 4 6 9 1 28 1 9 :=
  (Route.split 4 6 2 7 0 1 7 21 0 1 9 (Route.bc (Route.ab part649)) part1111)
private theorem part1113 : Route 6 8 9 2 2 27 18 :=
  (Route.bc (Route.split 6 9 4 4 1 1 1 1 9 9 27 (Route.bc (Route.ab part1112)) (Route.bc (Route.ab part1112))))
private theorem part1114 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 6 6 0 0 0 1 6 5 2 part1046 part24)
private theorem part1115 : Route 2 6 11 1 3 9 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 1 2 2 3 9 (Route.bc part25) (Route.bc part1017)))
private theorem part1116 : Route 2 6 12 1 3 10 5 :=
  (Route.split 2 6 1 11 0 1 0 3 1 9 5 (Route.bc (Route.ab part964)) part1115)
private theorem part1117 : Route 2 8 12 1 4 10 7 :=
  (Route.bc (Route.split 2 12 2 6 0 1 1 3 2 5 10 (Route.bc part1114) (Route.bc part1116)))
private theorem part1118 : Route 2 4 8 0 12 0 5 :=
  (Route.split 2 4 4 4 0 0 6 6 0 0 5 part62 part62)
private theorem part1119 : Route 2 4 10 0 23 1 3 :=
  (Route.split 2 4 4 6 0 0 10 13 0 1 3 part60 part105)
private theorem part1120 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part5 part5)
private theorem part1121 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 4 1 2 1 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part1120))))
private theorem part1122 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part59) part62)
private theorem part1123 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part1121)) (Route.bc (Route.ab part1122))))
private theorem part1124 : Route 4 6 6 1 1 8 13 :=
  (Route.bc (Route.split 4 6 2 4 0 1 0 1 5 8 8 (Route.bc (Route.ab part1122)) (Route.bc part1123)))
private theorem part1125 : Route 4 6 10 2 2 21 7 :=
  (Route.split 4 6 4 6 1 1 1 1 8 13 7 (Route.bc part1123) (Route.bc part1124))
private theorem part1126 : Route 4 8 10 2 3 21 10 :=
  (Route.bc (Route.split 4 10 2 6 0 2 1 2 3 7 21 (Route.bc (Route.ab part1119)) (Route.bc part1125)))
private theorem part1127 : Route 4 8 12 2 3 26 10 :=
  (Route.split 4 8 2 10 0 2 0 3 5 21 10 (Route.bc (Route.ab part1118)) part1126)
private theorem part1128 : Route 6 8 12 3 2 36 17 :=
  (Route.ab (Route.bc (Route.split 8 12 2 4 1 2 10 26 7 10 2 (Route.bc (Route.ab part1117)) (Route.bc (Route.ab part1127)))))
private theorem part1129 : Route 6 8 21 5 4 63 15 :=
  (Route.split 6 8 9 12 2 3 2 2 27 36 15 part1113 part1128)
private theorem part1130 : Route 6 14 21 9 7 59 26 :=
  (Route.bc (Route.split 6 21 6 8 4 5 3 4 11 15 59 (Route.bc part1108) (Route.bc part1129)))
private theorem part1131 : Route 6 21 23 15 13 42 53 :=
  (Route.split 6 21 9 14 6 9 6 7 16 26 53 (Route.bc part1101) (Route.bc part1130))
private theorem part1132 : Route 11 21 23 28 0 85 89 :=
  (Route.ab (Route.bc (Route.split 21 23 5 6 13 15 43 42 36 53 0 (Route.bc (Route.ab part1083)) (Route.bc (Route.ab part1131)))))
private theorem part1133 : Route 11 21 46 58 0 167 59 :=
  (Route.split 11 21 23 23 28 30 0 0 85 82 59 part1132 part801)
private theorem part1134 : Route 11 41 46 111 0 114 118 :=
  (Route.bc (Route.split 11 46 20 21 53 58 0 0 59 59 114 (Route.bc part1013) (Route.bc part1133)))
private theorem part1135 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part997)) (Route.bc (Route.ab part997))))
private theorem part1136 : Route 2 5 7 1 15 0 4 :=
  (Route.split 2 5 2 5 0 1 5 10 0 0 4 (Route.bc part384) part276)
private theorem part1137 : Route 2 7 9 1 27 8 0 :=
  (Route.split 2 7 4 5 0 1 12 15 4 4 0 (Route.bc part1135) (Route.bc part1136))
private theorem part1138 : Route 2 7 11 1 33 10 0 :=
  (Route.split 2 7 2 9 0 1 6 27 2 8 0 (Route.bc (Route.ab part997)) part1137)
private theorem part1139 : Route 4 7 11 2 32 20 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 1 1 10 10 0 0 32 (Route.bc (Route.ab part1138)) (Route.bc (Route.ab part1138)))))
private theorem part1140 : Route 6 7 11 3 31 30 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 4 1 2 10 20 0 0 31 (Route.bc (Route.ab part1138)) (Route.bc (Route.ab part1139)))))
private theorem part1141 : Route 6 11 14 6 62 0 27 :=
  (Route.split 6 11 7 7 3 3 31 31 0 0 27 (Route.bc part1140) (Route.bc part1140))
private theorem part1142 : Route 6 11 24 10 107 0 23 :=
  (Route.split 6 11 10 14 4 6 45 62 0 0 23 (Route.bc part825) part1141)
private theorem part1143 : Route 11 11 24 17 0 100 44 :=
  (Route.bc (Route.split 11 24 5 6 7 10 0 0 21 23 100 (Route.bc (Route.ab part870)) (Route.bc (Route.ab part1142))))
private theorem part1144 : Route 11 21 24 31 0 86 86 :=
  (Route.bc (Route.split 11 24 10 11 14 17 0 0 42 44 86 (Route.bc (Route.ab part871)) (Route.bc part1143)))
private theorem part1145 : Route 11 24 41 59 0 170 58 :=
  (Route.split 11 24 20 21 28 31 0 0 84 86 58 (Route.bc part872) (Route.bc part1144))
private theorem part1146 : Route 11 41 48 118 0 116 111 :=
  (Route.split 11 41 24 24 59 59 0 0 58 58 111 (Route.bc part1145) (Route.bc part1145))
private theorem part1147 : Route 11 41 94 229 0 230 0 :=
  (Route.split 11 41 46 48 111 118 0 0 114 116 0 part1134 part1146)
private theorem part1148 : Route 11 82 94 459 0 0 0 :=
  (Route.bc (Route.split 11 94 41 41 230 229 0 0 0 0 0 (Route.bc part995) (Route.bc part1147)))
theorem route_11_82_94 : Route 11 82 94 459 0 0 0 := part1148
private theorem part1149 : Route 11 19 24 26 0 92 80 :=
  (Route.split 11 19 12 12 13 13 0 0 46 46 80 (Route.bc part691) (Route.bc part691))
private theorem part1150 : Route 11 19 47 53 0 177 53 :=
  (Route.split 11 19 23 24 27 26 0 0 85 92 53 part725 part1149)
private theorem part1151 : Route 2 4 11 0 20 1 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 10 10 2 2 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25))))
private theorem part1152 : Route 3 4 5 0 10 0 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 3 3 0 (Route.bc (Route.ab part416)) (Route.bc (Route.ab part416))))
private theorem part1153 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 1 5 0 1 2 7 0 1 5 (Route.bc (Route.ab part43)) part51)
private theorem part1154 : Route 3 4 11 1 19 1 5 :=
  (Route.split 3 4 5 6 0 1 10 9 0 1 5 part1152 part1153)
private theorem part1155 : Route 4 5 11 1 2 19 9 :=
  (Route.bc (Route.split 4 11 2 3 0 1 1 1 4 5 19 (Route.bc (Route.ab part1151)) (Route.bc (Route.ab part1154))))
private theorem part1156 : Route 4 7 11 1 3 19 13 :=
  (Route.bc (Route.split 4 11 2 5 0 1 1 2 4 9 19 (Route.bc (Route.ab part1151)) (Route.bc part1155)))
private theorem part1157 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part226)) (Route.bc part48)))
private theorem part1158 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part1157))))
private theorem part1159 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 0 1 0 1 4 4 2 (Route.bc (Route.ab part153)) (Route.bc part1158))
private theorem part1160 : Route 3 3 6 0 0 12 3 :=
  (Route.split 3 3 3 3 0 0 0 0 6 6 3 (Route.bc part93) (Route.bc part93))
private theorem part1161 : Route 3 3 11 1 1 20 2 :=
  (Route.split 3 3 5 6 1 0 1 0 8 12 2 part1159 part1160)
private theorem part1162 : Route 3 4 5 0 0 10 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 2 2 10 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part520))))
private theorem part1163 : Route 3 4 11 1 1 20 3 :=
  (Route.split 3 4 5 6 0 1 0 1 10 10 3 part1162 part268)
private theorem part1164 : Route 3 7 11 2 2 19 5 :=
  (Route.bc (Route.split 3 11 3 4 1 1 1 1 2 3 19 (Route.bc part1161) (Route.bc part1163)))
private theorem part1165 : Route 7 7 11 3 1 38 18 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 2 1 19 19 5 13 1 (Route.bc (Route.ab part1164)) (Route.bc (Route.ab part1156)))))
private theorem part1166 : Route 7 11 11 4 57 0 31 :=
  (Route.bc (Route.split 7 11 4 7 1 3 19 38 13 18 0 (Route.bc (Route.ab part1156)) (Route.bc (Route.ab part1165))))
private theorem part1167 : Route 11 11 12 8 0 51 53 :=
  (Route.split 11 11 5 7 4 4 0 0 20 31 53 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part1166)))
private theorem part1168 : Route 11 12 20 13 0 99 46 :=
  (Route.split 11 12 9 11 5 8 0 0 46 53 46 (Route.bc (Route.ab part130)) (Route.bc part1167))
private theorem part1169 : Route 11 20 23 25 0 88 87 :=
  (Route.split 11 20 11 12 12 13 0 0 42 46 87 (Route.bc part300) (Route.bc part1168))
private theorem part1170 : Route 11 20 47 53 0 177 59 :=
  (Route.split 11 20 23 24 25 28 0 0 88 89 59 part1169 part872)
private theorem part1171 : Route 11 39 47 106 0 124 112 :=
  (Route.bc (Route.split 11 47 19 20 53 53 0 0 53 59 124 (Route.bc part1150) (Route.bc part1170)))
private theorem part1172 : Route 11 19 24 28 0 89 78 :=
  (Route.split 11 19 12 12 15 13 0 0 43 46 78 (Route.bc part707) (Route.bc part691))
private theorem part1173 : Route 11 24 39 56 0 162 61 :=
  (Route.split 11 24 19 20 28 28 0 0 78 84 61 (Route.bc part1172) (Route.bc part872))
private theorem part1174 : Route 11 39 48 112 0 122 106 :=
  (Route.split 11 39 24 24 56 56 0 0 61 61 106 (Route.bc part1173) (Route.bc part1173))
private theorem part1175 : Route 11 39 95 218 0 246 0 :=
  (Route.split 11 39 47 48 106 112 0 0 124 122 0 part1171 part1174)
private theorem part1176 : Route 2 5 22 1 50 1 4 :=
  (Route.split 2 5 11 11 1 0 25 25 0 1 4 part387 part29)
private theorem part1177 : Route 2 3 11 0 19 2 2 :=
  (Route.split 2 3 5 6 0 0 10 9 0 2 2 part520 part265)
private theorem part1178 : Route 1 3 6 0 12 0 1 :=
  (Route.split 1 3 3 3 0 0 6 6 0 0 1 part91 part91)
private theorem part1179 : Route 1 3 11 0 22 0 1 :=
  (Route.split 1 3 5 6 0 0 10 12 0 0 1 part519 part1178)
private theorem part1180 : Route 2 3 11 0 22 0 2 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 0 0 1 1 22 (Route.bc (Route.ab part1179)) (Route.bc (Route.ab part1179)))))
private theorem part1181 : Route 2 3 22 0 41 2 2 :=
  (Route.split 2 3 11 11 0 0 19 22 2 0 2 part1177 part1180)
private theorem part1182 : Route 2 3 22 1 30 1 2 :=
  (Route.split 2 3 11 11 1 0 15 15 0 1 2 part30 part28)
private theorem part1183 : Route 2 6 22 1 71 1 4 :=
  (Route.bc (Route.split 2 22 3 3 0 1 41 30 2 2 1 (Route.bc part1181) (Route.bc part1182)))
private theorem part1184 : Route 2 11 22 2 121 0 8 :=
  (Route.bc (Route.split 2 22 5 6 1 1 50 71 4 4 0 (Route.bc part1176) (Route.bc part1183)))
private theorem part1185 : Route 3 6 11 0 36 15 0 :=
  (Route.bc (Route.split 3 11 3 3 0 0 18 18 0 0 15 (Route.bc (Route.ab part790)) (Route.bc (Route.ab part790))))
private theorem part1186 : Route 3 11 11 1 62 0 14 :=
  (Route.split 3 11 5 6 1 0 26 36 0 0 14 (Route.bc part751) (Route.bc part1185))
private theorem part1187 : Route 3 11 22 3 120 0 12 :=
  (Route.split 3 11 11 11 1 2 62 58 0 0 12 part1186 part797)
private theorem part1188 : Route 5 11 22 5 118 0 20 :=
  (Route.ab (Route.bc (Route.split 11 22 2 3 2 3 0 0 8 12 118 (Route.bc (Route.ab part1184)) (Route.bc (Route.ab part1187)))))
private theorem part1189 : Route 6 11 22 6 117 0 24 :=
  (Route.ab (Route.bc (Route.split 11 22 3 3 3 3 0 0 12 12 117 (Route.bc (Route.ab part1187)) (Route.bc (Route.ab part1187)))))
private theorem part1190 : Route 11 11 22 11 0 112 44 :=
  (Route.bc (Route.split 11 22 5 6 5 6 0 0 20 24 112 (Route.bc (Route.ab part1188)) (Route.bc (Route.ab part1189))))
private theorem part1191 : Route 6 11 12 4 64 0 25 :=
  (Route.split 6 11 6 6 2 2 32 32 0 0 25 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part109)))
private theorem part1192 : Route 11 12 12 8 0 50 60 :=
  (Route.split 11 12 6 6 4 4 0 0 25 25 60 (Route.bc (Route.ab part1191)) (Route.bc (Route.ab part1191)))
private theorem part1193 : Route 11 12 22 17 0 106 41 :=
  (Route.split 11 12 10 12 9 8 0 0 46 60 41 (Route.bc (Route.ab part706)) (Route.bc part1192))
private theorem part1194 : Route 11 22 23 28 0 85 95 :=
  (Route.split 11 22 11 12 11 17 0 0 44 41 95 (Route.bc part1190) (Route.bc part1193))
private theorem part1195 : Route 1 3 11 0 15 6 0 :=
  (Route.split 1 3 5 6 0 0 6 9 3 3 0 part72 part101)
private theorem part1196 : Route 2 3 11 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 6 6 0 0 15 (Route.bc (Route.ab part1195)) (Route.bc (Route.ab part1195)))))
private theorem part1197 : Route 2 6 11 0 30 12 0 :=
  (Route.bc (Route.split 2 11 3 3 0 0 15 15 0 0 12 (Route.bc part1196) (Route.bc part1196)))
private theorem part1198 : Route 3 3 3 0 0 5 5 :=
  (Route.split 3 3 1 2 0 0 0 0 2 3 5 (Route.bc (Route.ab part947)) (Route.bc (Route.ab part320)))
private theorem part1199 : Route 3 3 5 0 8 8 0 :=
  (Route.split 3 3 2 3 0 0 3 5 3 5 0 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part1198)))
private theorem part1200 : Route 3 3 11 0 17 17 0 :=
  (Route.split 3 3 5 6 0 0 8 9 8 9 0 part1199 part125)
private theorem part1201 : Route 3 3 11 1 12 16 0 :=
  (Route.split 3 3 5 6 1 0 5 7 7 9 0 part351 part248)
private theorem part1202 : Route 3 6 11 1 29 16 0 :=
  (Route.bc (Route.split 3 11 3 3 0 1 17 12 0 0 16 (Route.bc part1200) (Route.bc part1201)))
private theorem part1203 : Route 5 6 11 1 29 28 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 0 1 12 16 0 0 29 (Route.bc (Route.ab part1197)) (Route.bc (Route.ab part1202)))))
private theorem part1204 : Route 6 6 11 2 28 31 0 :=
  (Route.bc (Route.split 6 11 3 3 1 1 14 14 0 0 31 (Route.bc (Route.ab part796)) (Route.bc (Route.ab part796))))
private theorem part1205 : Route 6 11 11 3 59 0 27 :=
  (Route.split 6 11 5 6 1 2 28 31 0 0 27 (Route.bc (Route.ab part1203)) (Route.bc (Route.ab part1204)))
private theorem part1206 : Route 11 11 12 7 0 52 55 :=
  (Route.split 11 11 6 6 3 4 0 0 27 25 55 (Route.bc (Route.ab part1205)) (Route.bc (Route.ab part874)))
private theorem part1207 : Route 11 12 22 15 0 108 44 :=
  (Route.split 11 12 11 11 8 7 0 0 53 55 44 (Route.bc part1167) (Route.bc part1206))
private theorem part1208 : Route 11 22 24 32 0 85 91 :=
  (Route.split 11 22 12 12 17 15 0 0 41 44 91 (Route.bc part1193) (Route.bc part1207))
private theorem part1209 : Route 11 22 47 60 0 170 63 :=
  (Route.split 11 22 23 24 28 32 0 0 85 85 63 part1194 part1208)
private theorem part1210 : Route 10 11 13 8 55 0 48 :=
  (Route.ab (Route.bc (Route.split 11 13 5 5 4 4 0 0 24 24 55 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part869)))))
private theorem part1211 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part5 part133)
private theorem part1212 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part92 part264)
private theorem part1213 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part1211)) (Route.bc part1212)))
private theorem part1214 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 2 0 4 4 15 (Route.bc (Route.ab part1213)) (Route.bc (Route.ab part1136)))))
private theorem part1215 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 2 5 0 1 3 6 0 0 2 (Route.bc part7) part17)
private theorem part1216 : Route 2 6 7 1 22 0 4 :=
  (Route.bc (Route.split 2 7 3 3 0 1 13 9 2 2 0 (Route.bc part999) (Route.bc part1215)))
private theorem part1217 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part92 part49)
private theorem part1218 : Route 2 6 7 1 22 1 3 :=
  (Route.bc (Route.split 2 7 3 3 1 0 11 11 1 2 1 (Route.bc part1217) (Route.bc part1212)))
private theorem part1219 : Route 4 6 7 2 21 1 7 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 0 1 4 3 21 (Route.bc (Route.ab part1216)) (Route.bc (Route.ab part1218)))))
private theorem part1220 : Route 4 7 11 3 36 15 0 :=
  (Route.split 4 7 5 6 1 2 15 21 8 7 0 (Route.bc part1214) (Route.bc part1219))
private theorem part1221 : Route 7 7 11 4 29 35 0 :=
  (Route.bc (Route.split 7 11 3 4 1 3 14 15 0 0 35 (Route.bc (Route.ab part791)) (Route.bc (Route.ab part1220))))
private theorem part1222 : Route 7 11 13 6 57 0 33 :=
  (Route.split 7 11 6 7 2 4 28 29 0 0 33 (Route.bc (Route.ab part792)) (Route.bc part1221))
private theorem part1223 : Route 11 12 13 10 0 53 57 :=
  (Route.bc (Route.split 11 13 5 7 4 6 0 0 24 33 53 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part1222))))
private theorem part1224 : Route 11 13 22 18 0 105 45 :=
  (Route.split 11 13 10 12 8 10 0 0 48 57 45 (Route.bc (Route.ab part1210)) (Route.bc part1223))
private theorem part1225 : Route 11 22 25 35 0 86 88 :=
  (Route.split 11 22 12 13 17 18 0 0 41 45 88 (Route.bc part1193) (Route.bc part1224))
private theorem part1226 : Route 11 22 48 63 0 171 60 :=
  (Route.split 11 22 23 25 28 35 0 0 85 86 60 part1194 part1225)
private theorem part1227 : Route 11 22 95 123 0 341 0 :=
  (Route.split 11 22 47 48 60 63 0 0 170 171 0 part1209 part1226)
private theorem part1228 : Route 11 44 95 246 0 218 0 :=
  (Route.bc (Route.split 11 95 22 22 123 123 0 0 0 0 218 (Route.bc part1227) (Route.bc part1227)))
private theorem part1229 : Route 11 83 95 464 0 0 0 :=
  (Route.bc (Route.split 11 95 39 44 218 246 0 0 0 0 0 (Route.bc part1175) (Route.bc part1228)))
theorem route_11_83_95 : Route 11 83 95 464 0 0 0 := part1229
private theorem part1230 : Route 11 12 20 14 0 98 45 :=
  (Route.split 11 12 10 10 7 7 0 0 49 49 45 (Route.bc (Route.ab part1008)) (Route.bc (Route.ab part1008)))
private theorem part1231 : Route 11 12 42 29 0 206 30 :=
  (Route.split 11 12 20 22 14 15 0 0 98 108 30 part1230 part1207)
private theorem part1232 : Route 11 24 42 58 0 177 60 :=
  (Route.bc (Route.split 11 42 12 12 29 29 0 0 30 30 177 (Route.bc part1231) (Route.bc part1231)))
private theorem part1233 : Route 11 24 42 60 0 175 57 :=
  (Route.split 11 24 20 22 28 32 0 0 84 91 57 (Route.bc part872) (Route.bc part1208))
private theorem part1234 : Route 11 42 48 118 0 117 117 :=
  (Route.split 11 42 24 24 58 60 0 0 60 57 117 (Route.bc part1232) (Route.bc part1233))
private theorem part1235 : Route 11 12 42 28 0 207 31 :=
  (Route.split 11 12 20 22 13 15 0 0 99 108 31 part1168 part1207)
private theorem part1236 : Route 11 24 42 57 0 178 61 :=
  (Route.bc (Route.split 11 42 12 12 29 28 0 0 30 31 178 (Route.bc part1231) (Route.bc part1235)))
private theorem part1237 : Route 11 42 48 117 0 118 118 :=
  (Route.split 11 42 24 24 57 60 0 0 61 57 118 (Route.bc part1236) (Route.bc part1233))
private theorem part1238 : Route 11 42 96 235 0 235 0 :=
  (Route.split 11 42 48 48 118 117 0 0 117 118 0 part1234 part1237)
private theorem part1239 : Route 11 84 96 470 0 0 0 :=
  (Route.bc (Route.split 11 96 42 42 235 235 0 0 0 0 0 (Route.bc part1238) (Route.bc part1238)))
theorem route_11_84_96 : Route 11 84 96 470 0 0 0 := part1239

end RectangularH3.SplitRoute26
