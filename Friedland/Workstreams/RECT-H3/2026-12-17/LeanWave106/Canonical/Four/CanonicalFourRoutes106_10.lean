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
private theorem part3 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part4 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part6 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part5)
private theorem part7 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part6)
private theorem part8 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part7) (Route.bc (Route.ab part2))))
private theorem part9 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part10 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part11 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part10)
private theorem part12 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part11) (Route.bc part1))
private theorem part13 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part9)))
private theorem part14 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part9)) (Route.ab part13))
private theorem part15 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part8)) (Route.bc part14)))
private theorem part16 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part15))))
private theorem part17 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part9)
private theorem part18 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part19 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part17)) (Route.bc part18))
private theorem part20 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))
private theorem part21 : Route 3 3 7 1 3 10 2 :=
  (Route.split 3 3 3 4 1 0 1 2 4 6 2 (Route.bc part16) part20)
private theorem part22 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part6))
private theorem part23 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab (Route.bc part9))))
private theorem part24 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part22)) (Route.bc part23))
private theorem part25 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part24)))
private theorem part26 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part10 part5)
private theorem part27 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part26)
private theorem part28 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part27) (Route.bc part2)))
private theorem part29 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part8)))))
private theorem part30 : Route 2 3 4 1 5 2 1 :=
  (Route.split 2 3 2 2 1 0 2 3 1 1 1 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part24)))
private theorem part31 : Route 2 3 7 1 10 3 1 :=
  (Route.split 2 3 3 4 0 1 5 5 1 2 1 part25 part30)
private theorem part32 : Route 3 4 7 2 6 9 2 :=
  (Route.bc (Route.split 3 7 2 2 1 1 3 3 1 1 9 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part33 : Route 3 7 7 3 9 4 8 :=
  (Route.split 3 7 3 4 1 2 3 6 2 2 8 (Route.bc part21) (Route.bc part32))
private theorem part34 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part35 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part34 part1)
private theorem part36 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part35) (Route.bc part35)))
private theorem part37 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part35) (Route.bc part36)))
private theorem part38 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part9)) part23)
private theorem part39 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part38) (Route.bc part14))
private theorem part40 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part39)))))
private theorem part41 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part42 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part41) (Route.bc part18))
private theorem part43 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37)))))
private theorem part44 : Route 3 4 4 0 8 3 3 :=
  (Route.split 3 4 2 2 0 0 2 6 3 0 3 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part43)))
private theorem part45 : Route 3 4 7 1 14 4 2 :=
  (Route.split 3 4 3 4 1 0 6 8 1 3 2 (Route.bc (Route.ab part40)) part44)
private theorem part46 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part23) (Route.bc part23))
private theorem part47 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 3 4 4 0 4 2 7 :=
  (Route.split 3 4 2 2 0 0 2 2 1 1 7 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47)))
private theorem part49 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part23 part23)
private theorem part50 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part23 part13)
private theorem part51 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part49) (Route.bc (Route.ab part50))))
private theorem part52 : Route 4 4 4 2 2 3 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 1 1 3 3 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51))))
private theorem part53 : Route 4 4 7 2 5 13 2 :=
  (Route.split 4 4 3 4 0 2 2 3 7 6 2 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part52)))
private theorem part54 : Route 4 7 7 3 9 4 12 :=
  (Route.split 4 7 3 4 1 2 4 5 2 2 12 (Route.bc (Route.ab part45)) (Route.bc part53))
private theorem part55 : Route 7 7 7 6 6 8 20 :=
  (Route.ab (Route.bc (Route.split 7 7 3 4 3 3 4 4 8 12 6 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part54)))))
private theorem part56 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part57 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part56))))
private theorem part58 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part3)) (Route.bc part14))
private theorem part59 : Route 3 3 4 2 2 2 2 :=
  (Route.split 3 3 2 2 1 1 1 1 1 1 2 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))
private theorem part60 : Route 3 3 7 2 4 5 2 :=
  (Route.split 3 3 3 4 0 2 2 2 3 2 2 part57 part59)
private theorem part61 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part12)
private theorem part62 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part61))))
private theorem part63 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part18) (Route.bc part62))
private theorem part64 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part3) (Route.bc part3))
private theorem part65 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64)))))
private theorem part66 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part65))))
private theorem part67 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part40) part66)
private theorem part68 : Route 3 7 7 4 8 2 7 :=
  (Route.bc (Route.split 3 7 3 4 2 2 5 3 2 5 2 (Route.bc (Route.ab part60)) (Route.bc part67)))
private theorem part69 : Route 7 7 7 7 5 6 19 :=
  (Route.ab (Route.bc (Route.split 7 7 3 4 4 3 2 4 7 12 5 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part54)))))
private theorem part70 : Route 7 7 14 13 11 14 13 :=
  (Route.split 7 7 7 7 6 7 6 5 8 6 13 part55 part69)
private theorem part71 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part72 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part71))))
private theorem part73 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part72)) part58)
private theorem part74 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part71))
private theorem part75 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part74)) (Route.bc (Route.ab (Route.bc part74))))))
private theorem part76 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part38)) part75)
private theorem part77 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part76))))
private theorem part78 : Route 3 4 7 1 6 10 2 :=
  (Route.split 3 4 2 5 0 1 2 4 3 7 2 (Route.bc (Route.ab part42)) part77)
private theorem part79 : Route 4 7 7 3 23 4 4 :=
  (Route.split 4 7 3 4 1 2 10 13 2 2 4 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part53)))
private theorem part80 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part63))))
private theorem part81 : Route 3 4 7 1 7 11 1 :=
  (Route.split 3 4 3 4 1 0 3 4 4 7 1 (Route.bc (Route.ab part80)) (Route.bc part48))
private theorem part82 : Route 2 4 7 1 7 6 1 :=
  (Route.split 2 4 3 4 0 1 3 4 3 3 1 (Route.bc part42) (Route.bc part51))
private theorem part83 : Route 4 4 7 2 6 12 2 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 6 6 1 1 6 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part82)))))
private theorem part84 : Route 4 7 7 3 23 3 5 :=
  (Route.split 4 7 3 4 1 2 11 12 1 2 5 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part83)))
private theorem part85 : Route 7 7 8 6 7 9 20 :=
  (Route.split 7 7 4 4 3 3 4 3 4 5 20 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part84)))
private theorem part86 : Route 7 7 15 13 12 15 13 :=
  (Route.split 7 7 7 8 7 6 5 7 6 9 13 part69 part85)
private theorem part87 : Route 7 7 29 26 26 26 0 :=
  (Route.split 7 7 14 15 13 13 14 12 11 15 0 (Route.ab part70) part86)
private theorem part88 : Route 7 14 29 52 52 0 0 :=
  (Route.bc (Route.split 7 29 7 7 26 26 26 26 0 0 0 (Route.bc part87) (Route.bc part87)))
private theorem part89 : Route 14 14 29 104 0 0 0 :=
  (Route.bc (Route.split 14 29 7 7 52 52 0 0 0 0 0 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88))))
theorem route_14_14_29 : Route 14 14 29 104 0 0 0 := part89
private theorem part90 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part28)))))
private theorem part91 : Route 2 2 7 1 3 7 0 :=
  (Route.split 2 2 3 4 1 0 1 2 3 4 0 part90 part46)
private theorem part92 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part5 (Route.ab part5))
private theorem part93 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part92)
private theorem part94 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part93) (Route.bc (Route.ab part2))))
private theorem part95 : Route 2 2 3 0 2 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 1 1 3 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94))))
private theorem part96 : Route 1 2 2 0 2 1 1 :=
  (Route.split 1 2 1 1 0 0 1 1 1 0 1 (Route.bc part92) (Route.bc part1))
private theorem part97 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part5)))
private theorem part98 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part97) (Route.bc part26))
private theorem part99 : Route 2 2 2 1 1 1 2 :=
  (Route.bc (Route.split 2 2 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part98))))
private theorem part100 : Route 2 2 2 0 1 2 2 :=
  (Route.ab (Route.bc (Route.split 2 2 1 1 0 0 1 1 1 1 1 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22)))))
private theorem part101 : Route 2 2 4 1 2 4 1 :=
  (Route.split 2 2 2 2 1 0 1 1 2 2 1 (Route.bc part99) part100)
private theorem part102 : Route 2 2 7 1 4 7 1 :=
  (Route.split 2 2 3 4 0 1 2 2 3 4 1 part95 part101)
private theorem part103 : Route 2 4 7 2 7 6 1 :=
  (Route.bc (Route.split 2 7 2 2 1 1 3 4 0 1 6 (Route.bc part91) (Route.bc part102)))
private theorem part104 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part22 part9)
private theorem part105 : Route 2 2 4 0 2 3 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 1 1 1 1 3 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part104))))
private theorem part106 : Route 2 4 4 1 5 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 3 2 2 1 1 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part50))))
private theorem part107 : Route 2 4 7 1 8 6 1 :=
  (Route.split 2 4 3 4 0 1 3 5 3 3 1 (Route.bc part42) (Route.bc part106))
private theorem part108 : Route 4 4 7 3 6 12 2 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 2 1 6 6 1 1 6 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part107)))))
private theorem part109 : Route 4 7 8 5 11 4 10 :=
  (Route.split 4 7 4 4 3 2 6 5 2 2 10 (Route.bc part108) (Route.bc part53))
private theorem part110 : Route 4 7 15 8 20 8 7 :=
  (Route.split 4 7 7 8 3 5 9 11 4 4 7 part54 part109)
private theorem part111 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part9))))
private theorem part112 : Route 2 2 4 1 1 3 1 :=
  (Route.split 2 2 2 2 1 0 0 1 2 1 1 (Route.bc part111) part23)
private theorem part113 : Route 2 4 4 1 7 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 3 1 1 1 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part112))))
private theorem part114 : Route 2 4 7 1 14 3 1 :=
  (Route.split 2 4 3 4 0 1 7 7 1 2 1 (Route.bc part47) (Route.bc part113))
private theorem part115 : Route 4 4 7 2 6 13 2 :=
  (Route.bc (Route.split 4 7 2 2 1 1 3 3 1 1 13 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114))))
private theorem part116 : Route 4 7 8 4 12 4 11 :=
  (Route.split 4 7 4 4 2 2 6 6 2 2 11 (Route.bc part115) (Route.bc part115))
private theorem part117 : Route 4 7 15 7 21 8 8 :=
  (Route.split 4 7 7 8 3 4 9 12 4 4 8 part54 part116)
private theorem part118 : Route 7 8 15 15 16 13 15 :=
  (Route.bc (Route.split 7 15 4 4 8 7 8 8 7 8 13 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 7 15 15 28 28 0 28 :=
  (Route.bc (Route.split 7 15 7 8 13 15 12 16 13 15 0 (Route.bc part86) (Route.bc part118)))
private theorem part120 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part17) (Route.bc part17))
private theorem part121 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part72)) (Route.bc part14))
private theorem part122 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part121))))
private theorem part123 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42))))
private theorem part124 : Route 3 4 7 1 7 4 5 :=
  (Route.split 3 4 3 4 1 0 3 4 1 3 5 (Route.bc part122) part123)
private theorem part125 : Route 2 3 8 1 6 3 2 :=
  (Route.split 2 3 4 4 0 1 3 3 2 1 2 part42 part63)
private theorem part126 : Route 3 4 8 2 6 5 4 :=
  (Route.bc (Route.split 3 8 2 2 1 1 3 3 2 2 5 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125))))
private theorem part127 : Route 3 4 15 3 13 9 3 :=
  (Route.split 3 4 7 8 1 2 7 6 4 5 3 part124 part126)
private theorem part128 : Route 2 2 7 1 3 3 1 :=
  (Route.split 2 2 3 4 1 0 1 2 1 2 1 part14 part49)
private theorem part129 : Route 2 2 8 0 4 4 2 :=
  (Route.split 2 2 4 4 0 0 2 2 2 2 2 part49 part49)
private theorem part130 : Route 2 2 15 1 7 7 1 :=
  (Route.split 2 2 7 8 1 0 3 4 3 4 1 part128 part129)
private theorem part131 : Route 2 4 15 2 14 6 2 :=
  (Route.bc (Route.split 2 15 2 2 1 1 7 7 1 1 6 (Route.bc part130) (Route.bc part130)))
private theorem part132 : Route 4 4 15 4 12 12 4 :=
  (Route.bc (Route.split 4 15 2 2 2 2 6 6 2 2 12 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part131))))
private theorem part133 : Route 4 7 15 7 21 9 7 :=
  (Route.bc (Route.split 4 15 3 4 3 4 9 12 3 4 9 (Route.bc (Route.ab part127)) (Route.bc part132)))
private theorem part134 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 0 1 1 1 3 2 2 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part15)))
private theorem part135 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part136 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part135)
private theorem part137 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part136) (Route.bc (Route.ab part7))))
private theorem part138 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part137)) (Route.bc part19))
private theorem part139 : Route 3 4 4 1 8 2 2 :=
  (Route.split 3 4 2 2 1 0 3 5 1 1 2 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part138)))
private theorem part140 : Route 3 4 7 2 13 4 1 :=
  (Route.split 3 4 3 4 1 1 5 8 2 2 1 (Route.bc (Route.ab part134)) part139)
private theorem part141 : Route 4 7 7 4 9 3 11 :=
  (Route.split 4 7 3 4 2 2 4 5 1 2 11 (Route.bc (Route.ab part140)) (Route.bc part53))
private theorem part142 : Route 4 7 8 4 11 4 11 :=
  (Route.split 4 7 4 4 2 2 5 6 2 2 11 (Route.bc part53) (Route.bc part115))
private theorem part143 : Route 4 7 15 8 20 7 7 :=
  (Route.split 4 7 7 8 4 4 9 11 3 4 7 part141 part142)
private theorem part144 : Route 7 8 15 15 16 13 14 :=
  (Route.bc (Route.split 7 15 4 4 7 8 9 7 7 7 13 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part143))))
private theorem part145 : Route 7 15 15 28 28 0 27 :=
  (Route.bc (Route.split 7 15 7 8 13 15 12 16 13 14 0 (Route.bc part86) (Route.bc part144)))
private theorem part146 : Route 14 15 15 56 0 0 55 :=
  (Route.ab (Route.bc (Route.split 15 15 7 7 28 28 0 0 28 27 0 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part145)))))
private theorem part147 : Route 3 3 7 1 6 9 1 :=
  (Route.split 3 3 3 4 0 1 3 3 4 5 1 (Route.bc (Route.ab part57)) part122)
private theorem part148 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part39))))
private theorem part149 : Route 3 4 7 2 11 5 1 :=
  (Route.split 3 4 3 4 1 1 6 5 1 4 1 (Route.bc (Route.ab part40)) (Route.bc part148))
private theorem part150 : Route 3 7 7 3 20 2 4 :=
  (Route.split 3 7 3 4 1 2 9 11 1 1 4 (Route.bc (Route.ab part147)) (Route.bc part149))
private theorem part151 : Route 3 7 8 4 22 2 3 :=
  (Route.split 3 7 4 4 2 2 11 11 1 1 3 (Route.bc part149) (Route.bc part149))
private theorem part152 : Route 3 7 15 7 42 4 0 :=
  (Route.split 3 7 7 8 3 4 20 22 2 2 0 part150 part151)
private theorem part153 : Route 3 3 7 1 5 10 1 :=
  (Route.split 3 3 3 4 0 1 3 2 4 6 1 (Route.bc (Route.ab part57)) part40)
private theorem part154 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part39)))
private theorem part155 : Route 3 4 7 1 15 5 1 :=
  (Route.split 3 4 3 4 0 1 6 9 3 2 1 (Route.bc (Route.ab part20)) (Route.bc part154))
private theorem part156 : Route 3 7 7 2 25 2 4 :=
  (Route.split 3 7 3 4 1 1 10 15 1 1 4 (Route.bc (Route.ab part153)) (Route.bc part155))
private theorem part157 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part75)))
private theorem part158 : Route 3 3 7 1 3 12 1 :=
  (Route.split 3 3 3 4 0 1 1 2 6 6 1 (Route.bc part157) part40)
private theorem part159 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part34 part2)
private theorem part160 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part159) (Route.bc part159)))
private theorem part161 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part159) (Route.bc part160)))
private theorem part162 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part161)))))
private theorem part163 : Route 3 3 5 0 3 12 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 4 8 0 0 3 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part162)))))
private theorem part164 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))
private theorem part165 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part122)))
private theorem part166 : Route 3 5 7 1 21 3 2 :=
  (Route.split 3 5 3 4 0 1 12 9 0 3 2 (Route.bc (Route.ab part163)) (Route.bc part165))
private theorem part167 : Route 3 7 8 2 33 3 2 :=
  (Route.split 3 7 3 5 1 1 12 21 1 2 2 (Route.bc (Route.ab part158)) (Route.bc part166))
private theorem part168 : Route 3 7 15 4 58 7 0 :=
  (Route.split 3 7 7 8 2 2 25 33 4 3 0 (Route.bc part156) part167)
private theorem part169 : Route 3 14 15 11 100 0 0 :=
  (Route.bc (Route.split 3 15 7 7 7 4 42 58 0 0 0 (Route.bc part152) (Route.bc part168)))
private theorem part170 : Route 6 14 15 22 89 0 0 :=
  (Route.ab (Route.bc (Route.split 14 15 3 3 11 11 0 0 0 0 89 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part61)) (Route.bc part18))
private theorem part172 : Route 2 3 6 1 9 3 0 :=
  (Route.split 2 3 3 3 0 1 6 3 1 2 0 part75 (Route.bc part171))
private theorem part173 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))))
private theorem part174 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part173 part58)
private theorem part175 : Route 3 4 6 2 4 8 1 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 1 0 1 8 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part174))))
private theorem part176 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part41) part19)
private theorem part177 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part47)) (Route.bc part40))
private theorem part178 : Route 3 5 6 1 7 9 2 :=
  (Route.split 3 5 2 4 0 1 3 4 3 6 2 (Route.bc (Route.ab part176)) (Route.bc part177))
private theorem part179 : Route 3 6 9 3 11 3 7 :=
  (Route.split 3 6 4 5 2 1 4 7 1 2 7 (Route.bc part175) (Route.bc part178))
private theorem part180 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part62) part19)
private theorem part181 : Route 2 3 9 1 6 4 2 :=
  (Route.split 2 3 4 5 0 1 3 3 2 2 2 part42 part180)
private theorem part182 : Route 3 4 9 2 8 5 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 4 4 2 2 5 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part181))))
private theorem part183 : Route 4 6 9 4 10 6 8 :=
  (Route.bc (Route.split 4 9 3 3 2 2 5 5 4 4 6 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part182))))
private theorem part184 : Route 6 7 9 7 9 7 15 :=
  (Route.bc (Route.split 6 9 3 4 3 4 3 6 7 8 7 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part23 part14)
private theorem part186 : Route 2 2 9 1 4 4 1 :=
  (Route.split 2 2 4 5 0 1 2 2 2 2 1 part49 part185)
private theorem part187 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part23 part38)
private theorem part188 : Route 2 2 9 0 4 5 2 :=
  (Route.split 2 2 4 5 0 0 2 2 2 3 2 part49 part187)
private theorem part189 : Route 2 4 9 1 8 4 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 4 4 1 2 4 (Route.bc part186) (Route.bc part188)))
private theorem part190 : Route 2 7 9 2 14 3 5 :=
  (Route.bc (Route.split 2 9 3 4 1 1 6 8 2 3 3 (Route.bc part181) (Route.bc part189)))
private theorem part191 : Route 4 7 9 4 12 6 10 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 2 2 3 3 5 5 12 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part187) (Route.bc part185)))
private theorem part193 : Route 4 4 5 2 3 4 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 2 2 3 3 3 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part192)))))
private theorem part194 : Route 4 5 7 3 6 12 2 :=
  (Route.split 4 5 3 4 1 2 2 4 6 6 2 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part193)))
private theorem part195 : Route 4 7 9 5 11 4 10 :=
  (Route.split 4 7 4 5 2 3 5 6 2 2 10 (Route.bc part53) (Route.bc part194))
private theorem part196 : Route 7 8 9 9 10 7 20 :=
  (Route.bc (Route.split 7 9 4 4 4 5 6 4 10 10 7 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part195))))
private theorem part197 : Route 7 9 14 16 17 35 0 :=
  (Route.split 7 9 6 8 7 9 7 10 15 20 0 (Route.bc (Route.ab part184)) (Route.bc part196))
private theorem part198 : Route 4 6 7 2 8 13 4 :=
  (Route.bc (Route.split 4 7 3 3 1 1 4 4 2 2 13 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part45))))
private theorem part199 : Route 4 7 9 3 12 6 12 :=
  (Route.split 4 7 3 6 1 2 4 8 2 4 12 (Route.bc (Route.ab part45)) (Route.bc part198))
private theorem part200 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36)))))
private theorem part201 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part50)))
private theorem part202 : Route 2 4 7 1 15 2 1 :=
  (Route.split 2 4 3 4 0 1 7 8 1 1 1 (Route.bc part47) part201)
private theorem part203 : Route 4 4 7 2 4 14 2 :=
  (Route.bc (Route.split 4 7 2 2 1 1 2 2 1 1 14 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part202))))
private theorem part204 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part121)) (Route.bc part20))
private theorem part205 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part200)))
private theorem part206 : Route 4 4 5 1 3 3 9 :=
  (Route.split 4 4 2 3 0 1 2 1 1 2 9 (Route.bc (Route.ab (Route.bc part205))) (Route.bc (Route.ab part154)))
private theorem part207 : Route 4 5 7 2 7 14 2 :=
  (Route.split 4 5 3 4 1 1 4 3 5 9 2 (Route.bc (Route.ab part204)) (Route.bc part206))
private theorem part208 : Route 4 7 9 4 11 4 12 :=
  (Route.split 4 7 4 5 2 2 4 7 2 2 12 (Route.bc part203) (Route.bc part207))
private theorem part209 : Route 7 8 9 7 10 8 24 :=
  (Route.bc (Route.split 7 9 4 4 3 4 6 4 12 12 8 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part208))))
private theorem part210 : Route 3 4 9 2 5 5 5 :=
  (Route.split 3 4 4 5 1 1 1 4 3 2 5 part66 part177)
private theorem part211 : Route 3 8 9 4 13 3 9 :=
  (Route.bc (Route.split 3 9 4 4 2 2 5 8 5 4 3 (Route.bc part210) (Route.bc part182)))
private theorem part212 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part23) (Route.ab (Route.bc part23)))
private theorem part213 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part34) (Route.bc part34))
private theorem part214 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part213)) part18)
private theorem part215 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part212) (Route.bc (Route.ab part214)))
private theorem part216 : Route 2 4 4 0 8 2 2 :=
  (Route.split 2 4 2 2 0 0 4 4 1 1 2 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))
private theorem part217 : Route 4 4 4 0 3 5 8 :=
  (Route.split 4 4 2 2 0 0 1 2 3 2 8 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part216)))
private theorem part218 : Route 4 4 8 2 5 14 3 :=
  (Route.split 4 4 4 4 0 2 3 2 8 6 3 (Route.bc part217) (Route.bc part52))
private theorem part219 : Route 4 5 8 4 6 12 2 :=
  (Route.split 4 5 4 4 2 2 3 3 6 6 2 (Route.bc part193) (Route.bc part193))
private theorem part220 : Route 4 8 9 6 11 5 10 :=
  (Route.split 4 8 4 5 2 4 5 6 3 2 10 (Route.bc part218) (Route.bc part219))
private theorem part221 : Route 7 8 9 10 7 8 19 :=
  (Route.ab (Route.bc (Route.split 8 9 3 4 4 6 3 5 9 10 7 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part220)))))
private theorem part222 : Route 8 9 14 17 16 43 0 :=
  (Route.split 8 9 7 7 7 10 8 8 24 19 0 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part221)))
private theorem part223 : Route 9 14 15 33 78 0 0 :=
  (Route.split 9 14 7 8 16 17 35 43 0 0 0 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part222)))
private theorem part224 : Route 14 15 15 55 0 0 56 :=
  (Route.split 14 15 6 9 22 33 0 0 0 0 56 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part223)))
private theorem part225 : Route 14 15 30 111 0 0 0 :=
  (Route.split 14 15 15 15 56 55 0 0 0 0 0 part146 part224)
theorem route_14_15_30 : Route 14 15 30 111 0 0 0 := part225
private theorem part226 : Route 2 3 7 1 5 3 2 :=
  (Route.split 2 3 3 4 1 0 2 3 1 2 2 part15 part42)
private theorem part227 : Route 2 3 7 0 6 3 3 :=
  (Route.split 2 3 3 4 0 0 3 3 1 2 3 part19 part42)
private theorem part228 : Route 3 4 7 1 6 5 5 :=
  (Route.bc (Route.split 3 7 2 2 1 0 3 3 2 3 5 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part227))))
private theorem part229 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part38 part49)
private theorem part230 : Route 2 4 7 1 6 3 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 3 3 1 2 3 (Route.bc part128) (Route.bc part229)))
private theorem part231 : Route 4 4 7 2 5 6 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 3 3 3 3 5 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part230)))))
private theorem part232 : Route 4 7 7 3 11 4 11 :=
  (Route.bc (Route.split 4 7 3 4 1 2 5 6 5 6 4 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part231))))
private theorem part233 : Route 4 7 14 7 20 22 0 :=
  (Route.split 4 7 7 7 3 4 11 9 11 11 0 (Route.bc part232) (Route.bc part141))
private theorem part234 : Route 4 4 14 4 11 25 0 :=
  (Route.split 4 4 7 7 2 2 6 5 12 13 0 part83 part53)
private theorem part235 : Route 4 8 14 8 22 21 0 :=
  (Route.bc (Route.split 4 14 4 4 4 4 11 11 0 0 21 (Route.bc part234) (Route.bc part234)))
private theorem part236 : Route 4 14 15 15 42 0 14 :=
  (Route.split 4 14 7 8 7 8 20 22 0 0 14 (Route.bc part233) (Route.bc part235))
private theorem part237 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part72)))
private theorem part238 : Route 3 4 4 0 3 3 7 :=
  (Route.split 3 4 2 2 0 0 1 2 2 1 7 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part47)))
private theorem part239 : Route 3 4 7 1 5 4 6 :=
  (Route.split 3 4 3 4 1 0 2 3 1 3 6 (Route.bc part40) part238)
private theorem part240 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part38 part50)
private theorem part241 : Route 2 4 7 1 8 2 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 4 4 2 1 2 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 4 4 7 2 4 7 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 2 2 3 3 7 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part241))))
private theorem part243 : Route 4 7 7 3 11 3 12 :=
  (Route.bc (Route.split 4 7 3 4 1 2 4 7 6 6 3 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part242))))
private theorem part244 : Route 4 7 15 7 22 7 8 :=
  (Route.split 4 7 7 8 3 4 11 11 3 4 8 part243 part142)
private theorem part245 : Route 4 7 8 4 10 4 11 :=
  (Route.split 4 7 4 4 2 2 5 5 2 2 11 (Route.bc part53) (Route.bc part53))
private theorem part246 : Route 4 7 15 7 21 7 8 :=
  (Route.split 4 7 7 8 3 4 11 10 3 4 8 part243 part245)
private theorem part247 : Route 4 14 15 14 43 0 16 :=
  (Route.bc (Route.split 4 15 7 7 7 7 22 21 8 8 0 (Route.bc part244) (Route.bc part246)))
private theorem part248 : Route 8 14 15 29 28 0 30 :=
  (Route.ab (Route.bc (Route.split 14 15 4 4 15 14 0 0 14 16 28 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part247)))))
private theorem part249 : Route 4 4 14 4 12 24 0 :=
  (Route.split 4 4 7 7 2 2 6 6 12 12 0 part83 part83)
private theorem part250 : Route 1 2 6 0 4 4 0 :=
  (Route.split 1 2 3 3 0 0 2 2 2 2 0 part3 part3)
private theorem part251 : Route 2 2 6 0 4 8 0 :=
  (Route.ab (Route.bc (Route.split 2 6 1 1 0 0 4 4 0 0 4 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part250)))))
private theorem part252 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part23) part212)
private theorem part253 : Route 2 4 6 0 13 4 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 8 5 0 1 4 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 2 4 6 1 12 2 1 :=
  (Route.split 2 4 3 3 0 1 7 5 1 1 1 (Route.bc part47) (Route.bc part121))
private theorem part255 : Route 4 4 6 1 6 12 2 :=
  (Route.bc (Route.split 4 6 2 2 0 1 4 2 1 1 12 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part254))))
private theorem part256 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part23) (Route.bc (Route.ab part13)))
private theorem part257 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part256)))
private theorem part258 : Route 4 4 4 2 1 3 7 :=
  (Route.split 4 4 2 2 1 1 0 1 2 1 7 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part201)))
private theorem part259 : Route 2 4 4 0 4 0 6 :=
  (Route.split 2 4 2 2 0 0 2 2 0 0 6 (Route.bc part200) (Route.bc part200))
private theorem part260 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part36) (Route.bc part36))
private theorem part261 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part260))) (Route.bc (Route.ab part260)))))
private theorem part262 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part261))))
private theorem part263 : Route 4 4 8 2 7 16 1 :=
  (Route.split 4 4 4 4 2 0 3 4 7 9 1 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part262)))
private theorem part264 : Route 4 4 14 3 13 28 0 :=
  (Route.split 4 4 6 8 1 2 6 7 12 16 0 part255 part263)
private theorem part265 : Route 4 8 14 7 52 9 0 :=
  (Route.bc (Route.split 4 14 4 4 4 3 24 28 0 0 9 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part264))))
private theorem part266 : Route 8 8 14 14 18 45 0 :=
  (Route.bc (Route.split 8 14 4 4 7 7 9 9 0 0 45 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part265))))
private theorem part267 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part71) (Route.bc part61))
private theorem part268 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part267)))))
private theorem part269 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part268)))
private theorem part270 : Route 3 4 8 2 6 11 1 :=
  (Route.split 3 4 4 4 0 2 4 2 6 5 1 (Route.bc part123) (Route.bc part269))
private theorem part271 : Route 3 8 8 4 12 2 9 :=
  (Route.split 3 8 4 4 2 2 6 6 1 1 9 (Route.bc part270) (Route.bc part270))
private theorem part272 : Route 2 4 4 0 4 2 4 :=
  (Route.split 2 4 2 2 0 0 2 2 1 1 4 (Route.bc part46) (Route.bc part46))
private theorem part273 : Route 2 4 8 1 8 3 3 :=
  (Route.split 2 4 4 4 1 0 4 4 1 2 3 part51 part272)
private theorem part274 : Route 4 4 8 2 6 7 6 :=
  (Route.bc (Route.split 4 8 2 2 1 1 3 3 3 3 7 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part273))))
private theorem part275 : Route 4 8 8 4 12 5 12 :=
  (Route.bc (Route.split 4 8 4 4 2 2 6 6 6 6 5 (Route.bc part274) (Route.bc part274)))
private theorem part276 : Route 7 8 8 8 8 7 21 :=
  (Route.ab (Route.bc (Route.split 8 8 3 4 4 4 2 5 9 12 8 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part275)))))
private theorem part277 : Route 7 8 8 8 8 6 22 :=
  (Route.bc (Route.split 7 8 4 4 4 4 4 4 11 11 6 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part245))))
private theorem part278 : Route 8 8 14 16 13 43 0 :=
  (Route.split 8 8 7 7 8 8 7 6 21 22 0 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part277)))
private theorem part279 : Route 8 14 16 30 31 0 29 :=
  (Route.split 8 14 8 8 14 16 18 13 0 0 29 (Route.bc part266) (Route.bc part278))
private theorem part280 : Route 8 14 31 59 59 0 0 :=
  (Route.split 8 14 15 16 29 30 28 31 0 0 0 part248 part279)
private theorem part281 : Route 14 16 31 118 0 0 0 :=
  (Route.bc (Route.split 14 31 8 8 59 59 0 0 0 0 0 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part280))))
theorem route_14_16_31 : Route 14 16 31 118 0 0 0 := part281
private theorem part282 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part20) (Route.bc part122))
private theorem part283 : Route 3 6 8 2 10 10 3 :=
  (Route.split 3 6 4 4 1 1 5 5 5 5 3 (Route.bc part282) (Route.bc part282))
private theorem part284 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 1 0 1 1 1 2 1 part14 part38)
private theorem part285 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part38 (Route.ab part38))
private theorem part286 : Route 2 4 6 1 6 2 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 3 1 2 2 (Route.bc (Route.ab part284)) (Route.bc part285)))
private theorem part287 : Route 4 4 6 2 4 5 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 2 2 3 3 5 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286))))
private theorem part288 : Route 4 4 6 1 4 5 8 :=
  (Route.split 4 4 2 4 1 0 1 3 1 4 8 (Route.bc (Route.ab part201)) part262)
private theorem part289 : Route 4 6 8 3 9 14 3 :=
  (Route.split 4 6 4 4 2 1 5 4 6 8 3 (Route.bc (Route.ab part287)) (Route.bc part288))
private theorem part290 : Route 6 7 8 5 24 7 6 :=
  (Route.bc (Route.split 6 8 3 4 2 3 10 14 3 3 7 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part289))))
private theorem part291 : Route 4 6 7 3 9 11 3 :=
  (Route.split 4 6 3 4 1 2 4 5 5 6 3 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part287)))
private theorem part292 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part26)) (Route.bc part1))
private theorem part293 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part9 part292)
private theorem part294 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part293)) (Route.bc part214)))
private theorem part295 : Route 3 4 4 1 8 1 3 :=
  (Route.split 3 4 2 2 0 1 4 4 1 0 3 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part294)))
private theorem part296 : Route 3 4 7 1 14 6 1 :=
  (Route.split 3 4 3 4 0 1 6 8 3 3 1 (Route.bc (Route.ab part20)) (Route.bc part295))
private theorem part297 : Route 4 6 7 2 10 13 3 :=
  (Route.bc (Route.split 4 7 3 3 1 1 4 6 2 1 13 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part296))))
private theorem part298 : Route 6 7 8 5 24 6 7 :=
  (Route.split 6 7 4 4 3 2 11 13 3 3 7 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part297)))
private theorem part299 : Route 7 8 12 10 13 13 19 :=
  (Route.split 7 8 6 6 5 5 7 6 6 7 19 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part298)))
private theorem part300 : Route 4 7 12 6 17 5 9 :=
  (Route.split 4 7 5 7 3 3 6 11 2 3 9 (Route.bc part194) part243)
private theorem part301 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part46)) (Route.bc part47))
private theorem part302 : Route 2 5 7 1 18 3 1 :=
  (Route.split 2 5 3 4 1 0 7 11 1 2 1 (Route.bc part73) (Route.bc part301))
private theorem part303 : Route 4 5 7 2 17 6 2 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 3 3 1 1 17 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302)))))
private theorem part304 : Route 5 6 7 3 9 16 3 :=
  (Route.bc (Route.split 5 7 2 4 1 2 3 6 1 2 16 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 3 5 6 2 5 3 6 :=
  (Route.split 3 5 2 4 1 1 1 4 1 2 6 (Route.bc (Route.ab part73)) (Route.bc part77))
private theorem part306 : Route 3 4 5 0 11 3 3 :=
  (Route.bc (Route.split 3 5 2 2 0 0 8 3 0 3 3 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part176))))
private theorem part307 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part40)))
private theorem part308 : Route 4 5 6 2 5 4 9 :=
  (Route.split 4 5 3 3 0 2 3 2 3 1 9 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part307)))
private theorem part309 : Route 5 6 7 4 7 15 3 :=
  (Route.split 5 6 3 4 2 2 3 4 6 9 3 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part308)))
private theorem part310 : Route 5 7 12 7 16 6 12 :=
  (Route.split 5 7 6 6 3 4 9 7 3 3 12 (Route.bc part304) (Route.bc part309))
private theorem part311 : Route 7 9 12 13 11 10 21 :=
  (Route.bc (Route.split 7 12 4 5 6 7 5 6 9 12 10 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part310))))
private theorem part312 : Route 7 12 17 23 24 40 0 :=
  (Route.split 7 12 8 9 10 13 13 11 19 21 0 (Route.bc part299) (Route.bc part311))
private theorem part313 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))
private theorem part314 : Route 3 4 6 3 3 3 3 :=
  (Route.split 3 4 2 4 1 2 1 2 1 2 3 (Route.bc (Route.ab part121)) part313)
private theorem part315 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part19 part19)
private theorem part316 : Route 3 4 6 0 4 6 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 3 3 6 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part315))))
private theorem part317 : Route 3 6 8 3 7 9 3 :=
  (Route.split 3 6 4 4 3 0 3 4 3 6 3 (Route.bc part314) (Route.bc part316))
private theorem part318 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part257)) part262)
private theorem part319 : Route 4 6 8 3 7 14 4 :=
  (Route.split 4 6 4 4 2 1 4 3 6 8 4 (Route.bc part287) (Route.bc part318))
private theorem part320 : Route 6 7 8 6 23 4 7 :=
  (Route.bc (Route.split 6 8 3 4 3 3 9 14 3 4 4 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part319))))
private theorem part321 : Route 7 8 12 11 11 13 18 :=
  (Route.split 7 8 6 6 6 5 4 7 7 6 18 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part290)))
private theorem part322 : Route 3 3 5 1 3 6 2 :=
  (Route.split 3 3 2 3 1 0 1 2 2 4 2 (Route.bc (Route.ab part15)) (Route.bc part57))
private theorem part323 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part97)))
private theorem part324 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part323)
private theorem part325 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part324))))
private theorem part326 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part71)) (Route.bc part325))
private theorem part327 : Route 2 3 5 0 4 6 1 :=
  (Route.split 2 3 2 3 0 0 2 2 2 4 1 (Route.bc (Route.ab part38)) (Route.bc part326))
private theorem part328 : Route 2 3 5 1 3 4 1 :=
  (Route.split 2 3 2 3 0 1 1 2 2 2 1 (Route.bc part38) (Route.bc part15))
private theorem part329 : Route 3 4 5 1 10 3 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 6 4 1 1 3 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part328))))
private theorem part330 : Route 3 5 7 2 16 4 2 :=
  (Route.split 3 5 3 4 1 1 6 10 2 2 2 (Route.bc (Route.ab part322)) (Route.bc part329))
private theorem part331 : Route 3 7 9 4 29 3 2 :=
  (Route.split 3 7 4 5 2 2 13 16 1 2 2 (Route.bc part140) (Route.bc part330))
private theorem part332 : Route 2 3 7 1 5 5 1 :=
  (Route.split 2 3 3 4 0 1 3 2 2 3 1 part56 part39)
private theorem part333 : Route 3 5 7 2 15 4 2 :=
  (Route.bc (Route.split 3 7 2 3 1 1 5 10 1 1 4 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part153))))
private theorem part334 : Route 3 7 9 3 30 3 3 :=
  (Route.split 3 7 4 5 1 2 15 15 1 2 3 (Route.bc part155) (Route.bc part333))
private theorem part335 : Route 6 7 9 7 26 6 5 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 4 3 3 3 2 3 26 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part334)))))
private theorem part336 : Route 6 7 9 6 27 6 6 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 3 3 3 3 3 3 27 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part334)))))
private theorem part337 : Route 7 9 12 13 12 11 20 :=
  (Route.split 7 9 6 6 7 6 6 6 5 6 20 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part336)))
private theorem part338 : Route 7 12 17 24 23 38 0 :=
  (Route.split 7 12 8 9 11 13 11 12 18 20 0 (Route.bc part321) (Route.bc part337))
private theorem part339 : Route 12 14 17 47 78 0 0 :=
  (Route.bc (Route.split 12 17 7 7 23 24 40 38 0 0 0 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part338))))
private theorem part340 : Route 2 5 6 2 6 4 1 :=
  (Route.split 2 5 3 3 1 1 3 3 2 2 1 (Route.bc part180) (Route.bc part180))
private theorem part341 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part13 part38)
private theorem part342 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part187))))
private theorem part343 : Route 2 5 6 1 9 5 1 :=
  (Route.split 2 5 2 4 0 1 3 6 2 3 1 (Route.bc (Route.ab part187)) (Route.bc part342))
private theorem part344 : Route 2 6 10 3 15 2 3 :=
  (Route.split 2 6 5 5 2 1 6 9 1 1 3 (Route.bc part340) (Route.bc part343))
private theorem part345 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part72)) part56)
private theorem part346 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part38) part56)
private theorem part347 : Route 2 3 10 0 11 6 2 :=
  (Route.split 2 3 5 5 0 0 7 4 2 4 2 part345 part346)
private theorem part348 : Route 2 3 10 1 6 5 2 :=
  (Route.split 2 3 5 5 1 0 3 3 2 3 2 part180 part176)
private theorem part349 : Route 2 6 10 1 17 5 4 :=
  (Route.bc (Route.split 2 10 3 3 0 1 11 6 2 2 5 (Route.bc part347) (Route.bc part348)))
private theorem part350 : Route 4 6 10 4 14 7 7 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 3 1 2 5 3 4 14 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part349)))))
private theorem part351 : Route 3 4 10 2 6 8 4 :=
  (Route.split 3 4 5 5 1 1 3 3 4 4 4 part204 part204)
private theorem part352 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part3) part4)
private theorem part353 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part352)))))
private theorem part354 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part62) part171)
private theorem part355 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part354))))
private theorem part356 : Route 3 4 10 3 5 5 4 :=
  (Route.split 3 4 5 5 1 2 4 1 2 3 4 part177 part355)
private theorem part357 : Route 4 6 10 5 13 3 8 :=
  (Route.bc (Route.split 4 10 3 3 2 3 8 5 4 4 3 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part356))))
private theorem part358 : Route 6 8 10 9 10 9 15 :=
  (Route.bc (Route.split 6 10 4 4 4 5 7 3 7 8 9 (Route.bc (Route.ab part350)) (Route.bc (Route.ab part357))))
private theorem part359 : Route 2 4 8 1 16 3 1 :=
  (Route.split 2 4 4 4 1 0 8 8 1 2 1 part201 part216)
private theorem part360 : Route 2 8 8 2 32 2 2 :=
  (Route.split 2 8 4 4 1 1 16 16 1 1 2 (Route.bc part359) (Route.bc part359))
private theorem part361 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35))))
private theorem part362 : Route 1 4 4 0 12 0 1 :=
  (Route.split 1 4 2 2 0 0 6 6 0 0 1 (Route.bc part361) (Route.bc part361))
private theorem part363 : Route 2 4 4 0 12 1 1 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 1 1 0 12 (Route.bc (Route.ab part362)) (Route.bc (Route.ab (Route.bc part362))))))
private theorem part364 : Route 3 4 4 0 12 1 2 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 1 1 12 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part363)))))
private theorem part365 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part9 part12)
private theorem part366 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part365) (Route.bc part361))
private theorem part367 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part214)))
private theorem part368 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part367)))))
private theorem part369 : Route 3 4 8 1 21 5 0 :=
  (Route.split 3 4 4 4 0 1 12 9 2 3 0 (Route.bc part364) (Route.bc part368))
private theorem part370 : Route 3 4 8 2 10 4 3 :=
  (Route.split 3 4 4 4 1 1 5 5 2 2 3 part148 part148)
private theorem part371 : Route 3 8 8 3 31 3 3 :=
  (Route.split 3 8 4 4 1 2 21 10 0 3 3 (Route.bc part369) (Route.bc part370))
private theorem part372 : Route 5 8 8 5 29 5 5 :=
  (Route.ab (Route.bc (Route.split 8 8 2 3 2 3 2 3 2 3 29 (Route.bc (Route.ab part360)) (Route.bc (Route.ab part371)))))
private theorem part373 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part58)) part57)
private theorem part374 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part173)) part157)
private theorem part375 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part180)) (Route.bc part374)))
private theorem part376 : Route 3 5 8 2 7 11 2 :=
  (Route.split 3 5 3 5 1 1 4 3 3 8 2 (Route.bc (Route.ab part373)) (Route.bc part375))
private theorem part377 : Route 2 4 5 0 4 3 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 2 2 2 2 3 (Route.bc part187) (Route.bc part187)))
private theorem part378 : Route 2 5 8 1 8 7 2 :=
  (Route.split 2 5 4 4 0 1 4 4 4 3 2 (Route.bc part377) (Route.bc part192))
private theorem part379 : Route 5 5 8 3 6 18 4 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 1 2 7 11 2 2 6 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part376)))))
private theorem part380 : Route 5 8 8 5 29 4 6 :=
  (Route.bc (Route.split 5 8 3 5 2 3 11 18 2 4 4 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part379))))
private theorem part381 : Route 8 8 10 10 9 11 24 :=
  (Route.split 8 8 5 5 5 5 5 4 5 6 24 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part380)))
private theorem part382 : Route 8 10 14 19 20 39 0 :=
  (Route.split 8 10 6 8 9 10 9 11 15 24 0 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part381)))
private theorem part383 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part171)) part57)
private theorem part384 : Route 3 5 6 2 4 6 4 :=
  (Route.split 3 5 3 3 1 1 2 2 3 3 4 (Route.bc part383) (Route.bc part383))
private theorem part385 : Route 3 5 9 3 6 9 3 :=
  (Route.split 3 5 3 6 1 2 2 4 3 6 3 (Route.bc part383) part384)
private theorem part386 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part160) (Route.bc part161))
private theorem part387 : Route 2 5 5 0 5 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 4 4 5 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part386)))))
private theorem part388 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part386)) (Route.bc (Route.ab (Route.bc part386))))))
private theorem part389 : Route 4 5 5 0 5 4 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 4 8 4 5 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part388)))))
private theorem part390 : Route 4 5 9 1 8 21 3 :=
  (Route.split 4 5 4 5 1 0 3 5 9 12 3 (Route.bc part206) (Route.bc part389))
private theorem part391 : Route 5 7 9 4 30 5 6 :=
  (Route.bc (Route.split 5 9 3 4 3 1 9 21 3 3 5 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part390))))
private theorem part392 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part19))))
private theorem part393 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part25))) part392)
private theorem part394 : Route 3 5 5 1 5 3 7 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 3 2 5 3 (Route.bc (Route.ab part180)) (Route.bc part393)))
private theorem part395 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part177))))
private theorem part396 : Route 5 5 7 3 6 16 3 :=
  (Route.split 5 5 3 4 1 2 3 3 7 9 3 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part395)))
private theorem part397 : Route 5 7 9 6 28 5 3 :=
  (Route.split 5 7 4 5 3 3 12 16 2 3 3 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part396)))
private theorem part398 : Route 7 9 10 10 10 9 24 :=
  (Route.split 7 9 5 5 4 6 5 5 6 3 24 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part397)))
private theorem part399 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part50))))
private theorem part400 : Route 2 4 7 1 13 3 1 :=
  (Route.split 2 4 3 4 0 1 7 6 1 2 1 (Route.bc part47) (Route.bc part399))
private theorem part401 : Route 2 7 9 2 31 2 2 :=
  (Route.split 2 7 4 5 1 1 13 18 1 1 2 (Route.bc part400) (Route.bc part302))
private theorem part402 : Route 5 7 9 5 28 5 5 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 2 3 2 3 2 3 28 (Route.bc (Route.ab part401)) (Route.bc (Route.ab part334)))))
private theorem part403 : Route 7 9 10 10 10 10 23 :=
  (Route.split 7 9 5 5 5 5 5 5 5 5 23 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part402)))
private theorem part404 : Route 9 10 14 20 19 47 0 :=
  (Route.split 9 10 7 7 10 10 9 10 24 23 0 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part403)))
private theorem part405 : Route 10 14 17 39 86 0 0 :=
  (Route.split 10 14 8 9 19 20 39 47 0 0 0 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part404)))
private theorem part406 : Route 14 17 20 78 0 0 47 :=
  (Route.split 14 17 10 10 39 39 0 0 0 0 47 (Route.bc (Route.ab part405)) (Route.bc (Route.ab part405)))
private theorem part407 : Route 14 17 32 125 0 0 0 :=
  (Route.split 14 17 12 20 47 78 0 0 0 0 0 (Route.bc (Route.ab part339)) part406)
theorem route_14_17_32 : Route 14 17 32 125 0 0 0 := part407

end RectangularH3.SplitRoute26
