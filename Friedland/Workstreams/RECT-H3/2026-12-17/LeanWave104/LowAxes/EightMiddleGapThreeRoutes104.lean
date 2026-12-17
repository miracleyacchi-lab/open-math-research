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
private theorem part3 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part4 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part3)
private theorem part5 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part6 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part7 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part6)
private theorem part8 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part7) (Route.bc part1))
private theorem part9 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part8)
private theorem part10 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part9))))
private theorem part11 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part10)))
private theorem part12 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part5) (Route.bc part5))
private theorem part13 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part14 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part13)))
private theorem part15 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part14)))
private theorem part16 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part15)
private theorem part17 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part18 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part19 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 1 0 4 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part18))))
private theorem part20 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 2 4 2 1 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part19)))
private theorem part21 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 3 4 5 1 9 1 4 :=
  (Route.split 3 4 2 3 1 0 3 6 0 1 4 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part21)))
private theorem part23 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part24 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part23 part3)
private theorem part25 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24))))
private theorem part26 : Route 2 3 4 0 6 4 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))))
private theorem part27 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18))))
private theorem part28 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 1 0 0 1 0 1 1 (Route.bc (Route.ab part8)) part3)
private theorem part29 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part27)) (Route.bc part28))
private theorem part30 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part29)))
private theorem part31 : Route 4 4 5 1 2 9 5 :=
  (Route.split 4 4 2 3 0 1 1 1 4 5 5 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part30)))
private theorem part32 : Route 4 5 7 2 3 9 8 :=
  (Route.split 4 5 3 4 1 1 1 2 4 5 8 (Route.bc (Route.ab part22)) (Route.bc part31))
private theorem part33 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part10 part24)
private theorem part34 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part13)
private theorem part35 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part34))
private theorem part36 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part35 part2)
private theorem part37 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part5 part36)
private theorem part38 : Route 2 3 7 1 2 5 2 :=
  (Route.bc (Route.split 2 7 1 2 0 1 1 1 1 1 5 (Route.bc (Route.ab part37)) (Route.bc part33)))
private theorem part39 : Route 2 5 7 2 3 4 3 :=
  (Route.bc (Route.split 2 7 2 3 1 1 1 2 1 2 4 (Route.bc part33) (Route.bc part38)))
private theorem part40 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part16)) (Route.bc part19))
private theorem part41 : Route 2 3 5 0 2 6 2 :=
  (Route.split 2 3 2 3 0 0 1 1 2 4 2 (Route.bc part4) (Route.bc part40))
private theorem part42 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part6 part13)
private theorem part43 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part42)
private theorem part44 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part43))))
private theorem part45 : Route 2 2 3 1 0 3 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 2 3 4 1 1 2 3 :=
  (Route.split 2 3 2 2 0 1 1 0 1 1 3 (Route.bc part19) (Route.bc part45))
private theorem part47 : Route 2 4 5 1 2 5 2 :=
  (Route.split 2 4 2 3 0 1 1 1 2 3 2 (Route.bc part24) (Route.bc part46))
private theorem part48 : Route 2 5 7 1 4 4 5 :=
  (Route.split 2 5 3 4 0 1 2 2 2 2 5 (Route.bc part41) (Route.bc part47))
private theorem part49 : Route 4 5 7 3 2 8 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 1 4 4 3 5 2 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part48)))))
private theorem part50 : Route 4 7 10 5 5 16 6 :=
  (Route.split 4 7 5 5 2 3 3 2 8 8 6 (Route.bc part32) (Route.bc part49))
private theorem part51 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part2)))
private theorem part52 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part51 part3)
private theorem part53 : Route 2 2 8 1 2 5 1 :=
  (Route.split 2 2 4 4 1 0 1 1 2 3 1 part52 part24)
private theorem part54 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part55 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part56 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part54) (Route.bc part55))
private theorem part57 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part54) (Route.bc part10))
private theorem part58 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 0 1 3 0 2 3 2 part56 part57)
private theorem part59 : Route 2 5 8 2 5 4 3 :=
  (Route.bc (Route.split 2 8 2 3 1 1 2 3 1 2 4 (Route.bc part53) (Route.bc part58)))
private theorem part60 : Route 4 5 8 4 3 8 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 2 2 4 4 3 3 3 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part59)))))
private theorem part61 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part62 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part61) (Route.bc part61))
private theorem part63 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part62)) part55)
private theorem part64 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part63) (Route.bc part63))
private theorem part65 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part30)))
private theorem part66 : Route 4 5 8 2 2 10 9 :=
  (Route.split 4 5 4 4 1 1 1 1 5 5 9 (Route.bc part65) (Route.bc part65))
private theorem part67 : Route 4 8 10 6 5 15 6 :=
  (Route.split 4 8 5 5 4 2 3 2 6 9 6 (Route.bc part60) (Route.bc part66))
private theorem part68 : Route 4 10 15 11 10 12 10 :=
  (Route.split 4 10 7 8 5 6 5 5 6 6 10 (Route.bc part50) (Route.bc part67))
private theorem part69 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part5)) (Route.bc part10))
private theorem part70 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part69 part56)
private theorem part71 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part61)
private theorem part72 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part71) (Route.bc part71)))
private theorem part73 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part71) (Route.bc part72))
private theorem part74 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part73)) (Route.bc (Route.ab (Route.bc part73))))))
private theorem part75 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part74 part56)
private theorem part76 : Route 2 6 7 1 6 4 5 :=
  (Route.bc (Route.split 2 7 3 3 1 0 3 3 2 3 4 (Route.bc part70) (Route.bc part75)))
private theorem part77 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part43) (Route.bc part17)))
private theorem part78 : Route 1 2 3 0 2 1 1 :=
  (Route.split 1 2 1 2 0 0 1 1 0 1 1 (Route.bc part1) part35)
private theorem part79 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part78)))))
private theorem part80 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part5)) (Route.bc part79))
private theorem part81 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part36)) (Route.bc part24)))
private theorem part82 : Route 2 3 7 1 3 5 2 :=
  (Route.split 2 3 3 4 1 0 1 2 2 3 2 part80 part81)
private theorem part83 : Route 2 6 7 2 5 4 4 :=
  (Route.bc (Route.split 2 7 3 3 1 1 3 2 2 2 4 (Route.bc part82) (Route.bc part38)))
private theorem part84 : Route 4 6 7 3 4 8 9 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 2 4 4 5 4 4 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part83)))))
private theorem part85 : Route 4 7 11 6 6 17 5 :=
  (Route.split 4 7 5 6 3 3 2 4 8 9 5 (Route.bc part49) (Route.bc part84))
private theorem part86 : Route 4 4 6 2 2 10 4 :=
  (Route.split 4 4 3 3 1 1 1 1 5 5 4 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part87 : Route 4 4 11 3 3 20 3 :=
  (Route.split 4 4 5 6 1 2 1 2 10 10 3 part65 part86)
private theorem part88 : Route 4 8 11 6 6 17 6 :=
  (Route.bc (Route.split 4 11 4 4 3 3 3 3 3 3 17 (Route.bc part87) (Route.bc part87)))
private theorem part89 : Route 4 11 15 12 12 11 11 :=
  (Route.split 4 11 7 8 6 6 6 6 5 6 11 (Route.bc part85) (Route.bc part88))
private theorem part90 : Route 4 15 21 23 22 21 0 :=
  (Route.split 4 15 10 11 11 12 10 12 10 11 0 (Route.bc part68) (Route.bc part89))
private theorem part91 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part4 part24)
private theorem part92 : Route 2 5 7 1 5 4 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 3 2 2 4 (Route.bc part91) (Route.bc part70)))
private theorem part93 : Route 4 5 7 2 4 8 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 4 4 4 4 4 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))))
private theorem part94 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part42)) (Route.bc part1))
private theorem part95 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 1 0 2 2 0 0 0 part94 part2)
private theorem part96 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part95)) (Route.bc part63)))
private theorem part97 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part29))))
private theorem part98 : Route 3 4 5 2 9 1 2 :=
  (Route.split 3 4 2 3 1 1 4 5 0 1 2 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part97)))
private theorem part99 : Route 4 5 7 3 2 7 8 :=
  (Route.split 4 5 3 4 2 1 1 1 2 5 8 (Route.bc (Route.ab part98)) (Route.bc part65))
private theorem part100 : Route 4 7 10 5 6 16 5 :=
  (Route.split 4 7 5 5 2 3 4 2 8 8 5 (Route.bc part93) (Route.bc part99))
private theorem part101 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))
private theorem part102 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part97)))
private theorem part103 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part8)
private theorem part104 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part61 part1)
private theorem part105 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part104))))
private theorem part106 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part103) (Route.bc part105))
private theorem part107 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part108 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part107)))))
private theorem part109 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part101)) part108)
private theorem part110 : Route 3 4 11 2 22 3 2 :=
  (Route.split 3 4 5 6 1 1 9 13 2 1 2 part102 part109)
private theorem part111 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part52) (Route.bc part24)))
private theorem part112 : Route 4 4 4 2 1 4 6 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 2 2 3 3 1 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part111)))))
private theorem part113 : Route 4 4 6 2 1 11 4 :=
  (Route.split 4 4 2 4 0 2 0 1 5 6 4 (Route.bc (Route.ab part64)) (Route.bc part112))
private theorem part114 : Route 4 4 11 3 2 21 3 :=
  (Route.split 4 4 5 6 1 2 1 1 10 11 3 part65 part113)
private theorem part115 : Route 4 7 11 5 5 19 5 :=
  (Route.bc (Route.split 4 11 3 4 2 3 3 2 2 3 19 (Route.bc (Route.ab part110)) (Route.bc part114)))
private theorem part116 : Route 4 7 21 10 11 35 0 :=
  (Route.split 4 7 10 11 5 5 6 5 16 19 0 part100 part115)
private theorem part117 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part3) (Route.bc part3))
private theorem part118 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part52))))
private theorem part119 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part63)) part118)
private theorem part120 : Route 2 4 10 1 21 1 2 :=
  (Route.split 2 4 4 6 0 1 10 11 0 1 2 part107 part119)
private theorem part121 : Route 2 2 5 1 1 4 1 :=
  (Route.split 2 2 2 3 0 1 0 1 2 2 1 part23 part79)
private theorem part122 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part3) part19)
private theorem part123 : Route 2 4 5 1 10 1 2 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 6 1 1 1 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 2 4 11 2 21 2 1 :=
  (Route.split 2 4 5 6 1 1 10 11 1 1 1 part123 part119)
private theorem part125 : Route 2 4 21 3 42 3 0 :=
  (Route.split 2 4 10 11 1 2 21 21 1 2 0 part120 part124)
private theorem part126 : Route 4 4 21 6 6 39 0 :=
  (Route.bc (Route.split 4 21 2 2 3 3 3 3 0 0 39 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125))))
private theorem part127 : Route 4 8 21 12 12 33 0 :=
  (Route.bc (Route.split 4 21 4 4 6 6 6 6 0 0 33 (Route.bc part126) (Route.bc part126)))
private theorem part128 : Route 4 15 21 22 23 23 0 :=
  (Route.bc (Route.split 4 21 7 8 10 12 11 12 0 0 23 (Route.bc part116) (Route.bc part127)))
private theorem part129 : Route 8 15 21 45 0 44 0 :=
  (Route.ab (Route.bc (Route.split 15 21 4 4 23 22 21 23 0 0 0 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part128)))))
private theorem part130 : Route 4 10 15 11 11 11 10 :=
  (Route.split 4 10 7 8 5 6 6 5 5 6 10 (Route.bc part100) (Route.bc part67))
private theorem part131 : Route 8 10 15 22 0 22 20 :=
  (Route.ab (Route.bc (Route.split 10 15 4 4 11 11 11 11 10 10 0 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part130)))))
private theorem part132 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part24 part24)
private theorem part133 : Route 2 2 15 1 3 11 1 :=
  (Route.split 2 2 7 8 1 0 1 2 5 6 1 part33 part132)
private theorem part134 : Route 2 4 15 2 22 2 2 :=
  (Route.bc (Route.split 2 15 2 2 1 1 11 11 1 1 2 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))
private theorem part136 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part135) part30)
private theorem part137 : Route 3 4 8 2 10 2 4 :=
  (Route.bc (Route.split 3 8 2 2 1 1 5 5 2 2 2 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58))))
private theorem part138 : Route 3 4 15 3 21 3 3 :=
  (Route.split 3 4 7 8 1 2 11 10 1 2 3 part136 part137)
private theorem part139 : Route 4 5 15 5 5 19 5 :=
  (Route.bc (Route.split 4 15 2 3 2 3 2 3 2 3 19 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part138))))
private theorem part140 : Route 4 6 15 6 6 18 6 :=
  (Route.bc (Route.split 4 15 3 3 3 3 3 3 3 3 18 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part138))))
private theorem part141 : Route 4 11 15 11 11 13 11 :=
  (Route.bc (Route.split 4 15 5 6 5 6 5 6 5 6 13 (Route.bc part139) (Route.bc part140)))
private theorem part142 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part4) (Route.bc part28))
private theorem part143 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part104) (Route.bc part104)))
private theorem part144 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part104) (Route.bc part143)))
private theorem part145 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part142)))))
private theorem part146 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 4 5 7 3 3 6 8 :=
  (Route.split 4 5 3 4 2 1 2 1 1 5 8 (Route.bc (Route.ab part146)) (Route.bc part65))
private theorem part148 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part3) (Route.bc (Route.ab part51)))
private theorem part149 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 2 4 6 1 13 0 2 :=
  (Route.split 2 4 2 4 0 1 5 8 0 0 2 (Route.bc (Route.ab part63)) part149)
private theorem part151 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part117))))
private theorem part152 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part151) (Route.bc part151))
private theorem part153 : Route 4 4 6 1 2 13 4 :=
  (Route.bc (Route.split 4 6 2 2 1 0 0 2 2 2 13 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part152))))
private theorem part154 : Route 4 6 7 2 3 7 12 :=
  (Route.split 4 6 3 4 1 1 1 2 3 4 12 (Route.bc (Route.ab part109)) (Route.bc part153))
private theorem part155 : Route 4 7 11 5 6 20 4 :=
  (Route.split 4 7 5 6 3 2 3 3 8 12 4 (Route.bc part147) (Route.bc part154))
private theorem part156 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part3 part3)
private theorem part157 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 2 2 1 2 1 (Route.bc (Route.ab part52)) (Route.bc part156)))
private theorem part158 : Route 2 3 4 1 6 2 0 :=
  (Route.split 2 3 2 2 0 1 4 2 1 1 0 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part10)))
private theorem part159 : Route 3 4 4 1 4 1 6 :=
  (Route.split 3 4 2 2 0 1 2 2 1 0 6 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part158)))
private theorem part160 : Route 4 4 5 2 2 9 3 :=
  (Route.split 4 4 2 3 1 1 1 1 3 6 3 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part159)))
private theorem part161 : Route 4 5 8 3 3 8 8 :=
  (Route.split 4 5 4 4 2 1 2 1 3 5 8 (Route.bc part160) (Route.bc part65))
private theorem part162 : Route 4 5 6 2 1 12 5 :=
  (Route.bc (Route.split 4 6 2 3 1 1 0 1 2 3 12 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part109))))
private theorem part163 : Route 4 6 8 3 2 8 11 :=
  (Route.split 4 6 3 5 1 2 1 1 3 5 11 (Route.bc (Route.ab part109)) (Route.bc part162))
private theorem part164 : Route 4 8 11 6 5 19 5 :=
  (Route.split 4 8 5 6 3 3 3 2 8 11 5 (Route.bc part161) (Route.bc part163))
private theorem part165 : Route 4 11 15 11 11 9 14 :=
  (Route.split 4 11 7 8 5 6 6 5 4 5 14 (Route.bc part155) (Route.bc part164))
private theorem part166 : Route 8 11 15 22 0 22 25 :=
  (Route.ab (Route.bc (Route.split 11 15 4 4 11 11 13 9 11 14 0 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part165)))))
private theorem part167 : Route 8 15 21 44 0 45 0 :=
  (Route.split 8 15 10 11 22 22 0 0 20 25 0 (Route.bc part131) (Route.bc part166))
private theorem part168 : Route 8 21 30 89 0 0 0 :=
  (Route.split 8 21 15 15 45 44 0 0 0 0 0 (Route.bc part129) (Route.bc part167))
theorem route_8_21_30 : Route 8 21 30 89 0 0 0 := part168
private theorem part169 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part170 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part169)
private theorem part171 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part34)
private theorem part172 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part170) (Route.bc (Route.ab part171))))
private theorem part173 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part172) (Route.bc part5))
private theorem part174 : Route 3 3 4 0 4 7 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 4 0 1 4 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part101)))))
private theorem part175 : Route 3 4 6 1 12 2 3 :=
  (Route.split 3 4 3 3 0 1 7 5 1 1 3 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part97)))
private theorem part176 : Route 4 6 7 3 3 7 10 :=
  (Route.split 4 6 3 4 1 2 2 1 3 4 10 (Route.bc (Route.ab part175)) (Route.bc part113))
private theorem part177 : Route 4 7 11 5 7 18 5 :=
  (Route.split 4 7 5 6 2 3 4 3 8 10 5 (Route.bc part93) (Route.bc part176))
private theorem part178 : Route 4 11 15 11 13 11 12 :=
  (Route.split 4 11 7 8 5 6 7 6 5 6 12 (Route.bc part177) (Route.bc part88))
private theorem part179 : Route 2 2 6 0 2 8 1 :=
  (Route.split 2 2 3 3 0 0 1 1 4 4 1 part19 part19)
private theorem part180 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part10 part4)
private theorem part181 : Route 2 4 6 1 12 1 2 :=
  (Route.bc (Route.split 2 6 2 2 0 1 8 4 1 1 1 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part180))))
private theorem part182 : Route 4 4 6 2 2 11 4 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 2 2 11 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part181))))
private theorem part183 : Route 4 4 11 3 3 21 3 :=
  (Route.split 4 4 5 6 1 2 1 2 10 11 3 part65 part182)
private theorem part184 : Route 4 8 11 6 5 18 6 :=
  (Route.bc (Route.split 4 11 4 4 3 3 3 2 3 3 18 (Route.bc part183) (Route.bc part114)))
private theorem part185 : Route 4 11 15 11 10 11 13 :=
  (Route.split 4 11 7 8 5 6 5 5 5 6 13 (Route.bc part115) (Route.bc part184))
private theorem part186 : Route 4 15 22 22 23 25 0 :=
  (Route.split 4 15 11 11 11 11 13 10 12 13 0 (Route.bc part178) (Route.bc part185))
private theorem part187 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 5 5 1 2 1 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part91))))
private theorem part188 : Route 4 4 7 2 2 9 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 1 1 3 3 9 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part187))))
private theorem part189 : Route 4 6 7 3 3 8 9 :=
  (Route.bc (Route.split 4 7 2 4 1 2 1 2 3 6 8 (Route.bc (Route.ab part187)) (Route.bc part188)))
private theorem part190 : Route 3 3 4 1 4 6 0 :=
  (Route.split 3 3 2 2 1 0 2 2 2 4 0 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part40)))
private theorem part191 : Route 3 4 6 1 12 1 4 :=
  (Route.split 3 4 3 3 0 1 6 6 1 0 4 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part190)))
private theorem part192 : Route 4 6 7 3 2 8 10 :=
  (Route.split 4 6 3 4 1 2 1 1 4 4 10 (Route.bc (Route.ab part191)) (Route.bc part113))
private theorem part193 : Route 4 7 12 6 5 19 5 :=
  (Route.split 4 7 6 6 3 3 3 2 9 10 5 (Route.bc part189) (Route.bc part192))
private theorem part194 : Route 4 6 8 4 4 8 8 :=
  (Route.bc (Route.split 4 8 3 3 2 2 2 2 4 4 8 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137))))
private theorem part195 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part3) (Route.ab (Route.bc part3)))
private theorem part196 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part195) (Route.bc (Route.ab part63)))
private theorem part197 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part63)) part196)
private theorem part198 : Route 4 4 6 0 2 13 6 :=
  (Route.bc (Route.split 4 6 2 2 0 0 1 1 3 3 13 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 4 6 8 2 3 10 11 :=
  (Route.split 4 6 4 4 2 0 1 2 4 6 11 (Route.bc part113) (Route.bc part198))
private theorem part200 : Route 4 8 12 6 7 19 6 :=
  (Route.split 4 8 6 6 4 2 4 3 8 11 6 (Route.bc part194) (Route.bc part199))
private theorem part201 : Route 4 12 15 12 12 11 13 :=
  (Route.split 4 12 7 8 6 6 5 7 5 6 13 (Route.bc part193) (Route.bc part200))
private theorem part202 : Route 4 15 22 23 22 23 0 :=
  (Route.split 4 15 10 12 11 12 10 12 10 13 0 (Route.bc part68) (Route.bc part201))
private theorem part203 : Route 8 15 22 45 0 48 0 :=
  (Route.ab (Route.bc (Route.split 15 22 4 4 22 23 25 23 0 0 0 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part202)))))
private theorem part204 : Route 2 4 8 1 16 5 0 :=
  (Route.split 2 4 4 4 1 0 8 8 2 3 0 (Route.bc part149) (Route.bc part196))
private theorem part205 : Route 2 4 7 1 14 1 2 :=
  (Route.split 2 4 3 4 1 0 6 8 0 1 2 (Route.bc part158) part196)
private theorem part206 : Route 2 7 8 2 28 4 0 :=
  (Route.split 2 7 4 4 1 1 14 14 2 2 0 (Route.bc part205) (Route.bc part205))
private theorem part207 : Route 2 8 11 3 44 0 3 :=
  (Route.split 2 8 4 7 1 2 16 28 0 0 3 (Route.bc part204) (Route.bc part206))
private theorem part208 : Route 2 3 8 1 11 5 0 :=
  (Route.split 2 3 4 4 0 1 7 4 2 3 0 part151 part11)
private theorem part209 : Route 2 7 8 2 27 4 0 :=
  (Route.bc (Route.split 2 8 3 4 1 1 11 16 0 0 4 (Route.bc part208) (Route.bc part204)))
private theorem part210 : Route 2 8 11 3 43 0 3 :=
  (Route.split 2 8 4 7 1 2 16 27 0 0 3 (Route.bc part204) (Route.bc part209))
private theorem part211 : Route 2 8 22 6 87 0 0 :=
  (Route.split 2 8 11 11 3 3 44 43 0 0 0 part207 part210)
private theorem part212 : Route 4 8 22 12 81 0 0 :=
  (Route.ab (Route.bc (Route.split 8 22 2 2 6 6 0 0 0 0 81 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part211)))))
private theorem part213 : Route 8 8 22 24 0 69 0 :=
  (Route.bc (Route.split 8 22 4 4 12 12 0 0 0 0 69 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part212))))
private theorem part214 : Route 8 16 22 48 0 45 0 :=
  (Route.bc (Route.split 8 22 8 8 24 24 0 0 0 0 45 (Route.bc part213) (Route.bc part213)))
private theorem part215 : Route 8 22 31 93 0 0 0 :=
  (Route.split 8 22 15 16 45 48 0 0 0 0 0 (Route.bc part203) (Route.bc part214))
theorem route_8_22_31 : Route 8 22 31 93 0 0 0 := part215
private theorem part216 : Route 2 2 8 0 6 10 0 :=
  (Route.split 2 2 4 4 0 0 3 3 5 5 0 part63 part63)
private theorem part217 : Route 2 5 8 1 21 5 0 :=
  (Route.bc (Route.split 2 8 2 3 0 1 10 11 0 0 5 (Route.bc (Route.ab part216)) (Route.bc part208)))
private theorem part218 : Route 2 8 12 3 48 0 3 :=
  (Route.split 2 8 5 7 1 2 21 27 0 0 3 (Route.bc part217) (Route.bc part209))
private theorem part219 : Route 2 8 23 6 91 0 0 :=
  (Route.split 2 8 11 12 3 3 43 48 0 0 0 part210 part218)
private theorem part220 : Route 4 8 23 12 85 0 0 :=
  (Route.ab (Route.bc (Route.split 8 23 2 2 6 6 0 0 0 0 85 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part219)))))
private theorem part221 : Route 8 8 23 24 0 73 0 :=
  (Route.bc (Route.split 8 23 4 4 12 12 0 0 0 0 73 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part220))))
private theorem part222 : Route 8 16 23 48 0 49 0 :=
  (Route.bc (Route.split 8 23 8 8 24 24 0 0 0 0 49 (Route.bc part221) (Route.bc part221)))
private theorem part223 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part5)
private theorem part224 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part13) part13)
private theorem part225 : Route 1 1 3 0 1 2 1 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 1 part13 part224)
private theorem part226 : Route 1 2 3 0 4 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 1 1 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part225))))
private theorem part227 : Route 1 2 5 0 6 1 1 :=
  (Route.split 1 2 2 3 0 0 2 4 0 1 1 part2 part226)
private theorem part228 : Route 1 2 10 0 11 1 1 :=
  (Route.split 1 2 5 5 0 0 5 6 0 1 1 part223 part227)
private theorem part229 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part5 part5)
private theorem part230 : Route 1 1 4 1 1 1 0 :=
  (Route.split 1 1 2 2 1 0 0 1 0 1 0 part7 part224)
private theorem part231 : Route 1 1 7 1 1 2 0 :=
  (Route.split 1 1 3 4 0 1 0 1 1 1 0 part171 part230)
private theorem part232 : Route 1 1 7 0 2 5 0 :=
  (Route.split 1 1 3 4 0 0 1 1 2 3 0 part17 part104)
private theorem part233 : Route 1 2 7 1 7 1 0 :=
  (Route.bc (Route.split 1 7 1 1 1 0 2 5 0 0 1 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part232))))
private theorem part234 : Route 1 2 13 1 13 1 0 :=
  (Route.split 1 2 6 7 0 1 6 7 0 1 0 part229 part233)
private theorem part235 : Route 1 2 23 1 24 2 0 :=
  (Route.split 1 2 10 13 0 1 11 13 1 1 0 part228 part234)
private theorem part236 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part224)
private theorem part237 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part236) (Route.bc (Route.ab part17))))
private theorem part238 : Route 1 2 5 0 5 1 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 1 1 part2 part237)
private theorem part239 : Route 1 2 10 0 11 2 1 :=
  (Route.split 1 2 5 5 0 0 5 6 1 1 1 part238 part227)
private theorem part240 : Route 1 2 23 1 24 3 0 :=
  (Route.split 1 2 10 13 0 1 11 13 2 1 0 part239 part234)
private theorem part241 : Route 2 2 23 2 5 23 0 :=
  (Route.bc (Route.split 2 23 1 1 1 1 2 3 0 0 23 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 1 2 10 0 10 1 1 :=
  (Route.split 1 2 5 5 0 0 5 5 0 1 1 part223 part238)
private theorem part243 : Route 1 2 23 1 23 2 0 :=
  (Route.split 1 2 10 13 0 1 10 13 1 1 0 part242 part234)
private theorem part244 : Route 1 2 6 0 6 1 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 1 1 part5 part237)
private theorem part245 : Route 1 2 13 1 13 2 0 :=
  (Route.split 1 2 6 7 0 1 6 7 1 1 0 part244 part233)
private theorem part246 : Route 1 2 23 1 23 3 0 :=
  (Route.split 1 2 10 13 0 1 10 13 1 2 0 part242 part245)
private theorem part247 : Route 2 2 23 2 5 22 0 :=
  (Route.bc (Route.split 2 23 1 1 1 1 2 3 0 0 22 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part246))))
private theorem part248 : Route 2 4 23 4 45 3 0 :=
  (Route.bc (Route.split 2 23 2 2 2 2 23 22 0 0 3 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part247))))
private theorem part249 : Route 2 4 12 1 24 2 2 :=
  (Route.split 2 4 6 6 1 0 11 13 1 1 2 part119 part197)
private theorem part250 : Route 2 4 23 3 45 4 0 :=
  (Route.split 2 4 11 12 2 1 21 24 2 2 0 part124 part249)
private theorem part251 : Route 2 8 23 7 90 0 0 :=
  (Route.bc (Route.split 2 23 4 4 4 3 45 45 0 0 0 (Route.bc part248) (Route.bc part250)))
private theorem part252 : Route 4 8 23 13 84 0 0 :=
  (Route.ab (Route.bc (Route.split 8 23 2 2 7 6 0 0 0 0 84 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part219)))))
private theorem part253 : Route 8 8 23 25 0 72 0 :=
  (Route.bc (Route.split 8 23 4 4 12 13 0 0 0 0 72 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 8 16 23 49 0 48 0 :=
  (Route.bc (Route.split 8 23 8 8 24 25 0 0 0 0 48 (Route.bc part221) (Route.bc part253)))
private theorem part255 : Route 8 23 32 97 0 0 0 :=
  (Route.split 8 23 16 16 48 49 0 0 0 0 0 (Route.bc part222) (Route.bc part254))
theorem route_8_23_32 : Route 8 23 32 97 0 0 0 := part255
private theorem part256 : Route 4 4 6 1 2 12 5 :=
  (Route.bc (Route.split 4 6 2 2 0 1 1 1 3 2 12 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part181))))
private theorem part257 : Route 4 4 12 3 3 23 3 :=
  (Route.split 4 4 6 6 1 2 2 1 12 11 3 part256 part113)
private theorem part258 : Route 4 8 12 6 6 20 6 :=
  (Route.bc (Route.split 4 12 4 4 3 3 3 3 3 3 20 (Route.bc part257) (Route.bc part257)))
private theorem part259 : Route 4 8 24 12 13 39 0 :=
  (Route.split 4 8 12 12 6 6 6 7 20 19 0 part258 part200)
private theorem part260 : Route 2 4 12 2 24 1 1 :=
  (Route.split 2 4 6 6 1 1 11 13 1 0 1 part119 part150)
private theorem part261 : Route 2 4 24 3 48 3 0 :=
  (Route.split 2 4 12 12 2 1 24 24 1 2 0 part260 part249)
private theorem part262 : Route 4 4 24 6 6 45 0 :=
  (Route.bc (Route.split 4 24 2 2 3 3 3 3 0 0 45 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part261))))
private theorem part263 : Route 4 8 24 12 12 39 0 :=
  (Route.bc (Route.split 4 24 4 4 6 6 6 6 0 0 39 (Route.bc part262) (Route.bc part262)))
private theorem part264 : Route 4 16 24 24 25 27 0 :=
  (Route.bc (Route.split 4 24 8 8 12 12 13 12 0 0 27 (Route.bc part259) (Route.bc part263)))
private theorem part265 : Route 2 2 3 0 1 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 1 1 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part237))))
private theorem part266 : Route 2 3 4 1 6 3 0 :=
  (Route.split 2 3 2 2 0 1 3 3 2 1 0 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part45)))
private theorem part267 : Route 2 4 6 1 12 0 3 :=
  (Route.split 2 4 3 3 1 0 6 6 0 0 3 (Route.bc part266) (Route.bc part26))
private theorem part268 : Route 4 4 6 1 1 12 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 0 1 3 3 12 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part197))))
private theorem part269 : Route 4 6 8 3 2 10 10 :=
  (Route.split 4 6 4 4 2 1 1 1 4 6 10 (Route.bc part113) (Route.bc part268))
private theorem part270 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part54 part54)
private theorem part271 : Route 2 4 6 0 12 0 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 2 2 0 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270))))
private theorem part272 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part271))))
private theorem part273 : Route 4 6 8 3 3 10 9 :=
  (Route.split 4 6 4 4 2 1 2 1 4 6 9 (Route.bc part86) (Route.bc part272))
private theorem part274 : Route 4 8 12 6 5 19 7 :=
  (Route.split 4 8 6 6 3 3 2 3 10 9 7 (Route.bc part269) (Route.bc part273))
private theorem part275 : Route 4 12 16 12 12 13 13 :=
  (Route.split 4 12 8 8 6 6 7 5 6 7 13 (Route.bc part200) (Route.bc part274))
private theorem part276 : Route 2 2 3 0 0 4 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16))))
private theorem part277 : Route 2 3 4 0 1 3 4 :=
  (Route.split 2 3 2 2 0 0 0 1 2 1 4 (Route.bc part276) (Route.bc part19))
private theorem part278 : Route 2 4 6 1 2 7 2 :=
  (Route.split 2 4 3 3 1 0 1 1 3 4 2 (Route.bc part46) (Route.bc part277))
private theorem part279 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part4 part54)
private theorem part280 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part279) (Route.bc part180)))
private theorem part281 : Route 4 4 6 2 1 11 5 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 7 4 2 3 1 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part280)))))
private theorem part282 : Route 4 6 8 4 2 9 9 :=
  (Route.split 4 6 4 4 2 2 1 1 4 5 9 (Route.bc part113) (Route.bc part281))
private theorem part283 : Route 4 8 12 7 5 18 6 :=
  (Route.split 4 8 6 6 3 4 3 2 9 9 6 (Route.bc part273) (Route.bc part282))
private theorem part284 : Route 4 12 16 13 12 12 12 :=
  (Route.split 4 12 8 8 7 6 5 7 6 6 12 (Route.bc part283) (Route.bc part200))
private theorem part285 : Route 4 16 24 25 24 25 0 :=
  (Route.split 4 16 12 12 12 13 12 12 13 12 0 (Route.bc part275) (Route.bc part284))
private theorem part286 : Route 8 16 24 49 0 52 0 :=
  (Route.ab (Route.bc (Route.split 16 24 4 4 24 25 27 25 0 0 0 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part285)))))
private theorem part287 : Route 4 6 8 4 2 8 9 :=
  (Route.split 4 6 4 4 2 2 1 1 4 4 9 (Route.bc part113) (Route.bc part113))
private theorem part288 : Route 4 8 12 6 5 20 6 :=
  (Route.split 4 8 6 6 2 4 3 2 11 9 6 (Route.bc part199) (Route.bc part287))
private theorem part289 : Route 4 4 6 2 0 12 4 :=
  (Route.bc (Route.split 4 6 2 2 1 1 0 0 2 2 12 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150))))
private theorem part290 : Route 4 6 9 4 1 9 10 :=
  (Route.split 4 6 4 5 2 2 0 1 4 5 10 (Route.bc part289) (Route.bc part162))
private theorem part291 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part3 part4)
private theorem part292 : Route 2 2 9 0 3 6 2 :=
  (Route.split 2 2 4 5 0 0 1 2 3 3 2 part24 part291)
private theorem part293 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part51 part4)
private theorem part294 : Route 2 2 9 1 2 6 1 :=
  (Route.split 2 2 4 5 0 1 1 1 3 3 1 part24 part293)
private theorem part295 : Route 2 4 9 1 12 2 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 6 6 2 1 2 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part294))))
private theorem part296 : Route 4 4 9 2 4 11 6 :=
  (Route.bc (Route.split 4 9 2 2 1 1 2 2 3 3 11 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part295))))
private theorem part297 : Route 4 6 9 3 6 10 9 :=
  (Route.bc (Route.split 4 9 2 4 1 2 2 4 3 6 10 (Route.bc (Route.ab part295)) (Route.bc part296)))
private theorem part298 : Route 4 9 12 7 7 19 6 :=
  (Route.split 4 9 6 6 4 3 1 6 10 9 6 (Route.bc part290) (Route.bc part297))
private theorem part299 : Route 4 12 17 13 12 12 13 :=
  (Route.split 4 12 8 9 6 7 5 7 6 6 13 (Route.bc part288) (Route.bc part298))
private theorem part300 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part5)) (Route.bc part55))
private theorem part301 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part54) part300)
private theorem part302 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 4 5 1 0 0 3 3 3 2 part57 part301)
private theorem part303 : Route 3 4 9 2 12 2 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 6 6 2 2 2 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302))))
private theorem part304 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part78)
private theorem part305 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part23 part4)
private theorem part306 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part304)) (Route.bc part305)))
private theorem part307 : Route 2 3 9 0 4 7 3 :=
  (Route.split 2 3 4 5 0 0 2 2 3 4 3 part81 part306)
private theorem part308 : Route 3 4 9 1 13 3 5 :=
  (Route.bc (Route.split 3 9 2 2 1 0 6 7 2 3 3 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part307))))
private theorem part309 : Route 4 6 9 3 5 11 9 :=
  (Route.bc (Route.split 4 9 3 3 2 1 2 3 4 5 11 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part308))))
private theorem part310 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part4 part4)
private theorem part311 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 4 1 2 1 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part310))))
private theorem part312 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part63) part64)
private theorem part313 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part312))))
private theorem part314 : Route 4 6 6 2 2 7 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 1 1 3 8 7 (Route.bc (Route.ab part311)) (Route.bc part313)))
private theorem part315 : Route 4 6 9 3 3 11 10 :=
  (Route.split 4 6 3 6 1 2 1 2 4 7 10 (Route.bc (Route.ab part191)) part314)
private theorem part316 : Route 4 9 12 6 8 19 8 :=
  (Route.split 4 9 6 6 3 3 5 3 9 10 8 (Route.bc part309) (Route.bc part315))
private theorem part317 : Route 4 12 17 12 13 15 13 :=
  (Route.split 4 12 8 9 6 6 5 8 7 8 13 (Route.bc part274) (Route.bc part316))
private theorem part318 : Route 8 12 17 25 0 27 26 :=
  (Route.ab (Route.bc (Route.split 12 17 4 4 13 12 12 15 13 13 0 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part317)))))
private theorem part319 : Route 4 6 9 4 4 10 8 :=
  (Route.bc (Route.split 4 9 3 3 2 2 2 2 4 4 10 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303))))
private theorem part320 : Route 4 9 12 7 7 18 7 :=
  (Route.split 4 9 6 6 4 3 4 3 8 10 7 (Route.bc part319) (Route.bc part315))
private theorem part321 : Route 4 12 17 13 14 13 12 :=
  (Route.split 4 12 8 9 6 7 7 7 6 7 12 (Route.bc part200) (Route.bc part320))
private theorem part322 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part323 : Route 1 1 4 0 2 3 0 :=
  (Route.split 1 1 2 2 0 0 1 1 2 1 0 part14 part1)
private theorem part324 : Route 1 2 4 0 5 2 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 3 0 0 2 (Route.bc part322) (Route.bc (Route.ab part323))))
private theorem part325 : Route 2 3 4 0 5 5 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 2 3 0 0 5 (Route.bc (Route.ab part324)) (Route.bc part63)))
private theorem part326 : Route 2 4 5 0 8 0 5 :=
  (Route.split 2 4 2 3 0 0 3 5 0 0 5 (Route.bc part63) (Route.bc part325))
private theorem part327 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part293) (Route.bc part305)))
private theorem part328 : Route 4 4 5 2 1 6 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 3 3 3 3 1 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part327)))))
private theorem part329 : Route 4 5 6 2 1 11 6 :=
  (Route.split 4 5 2 4 0 2 0 1 5 6 6 (Route.bc (Route.ab part326)) (Route.bc part328))
private theorem part330 : Route 4 6 9 4 2 10 9 :=
  (Route.split 4 6 4 5 2 2 1 1 4 6 9 (Route.bc part113) (Route.bc part329))
private theorem part331 : Route 4 9 12 8 6 17 6 :=
  (Route.split 4 9 6 6 4 4 2 4 9 8 6 (Route.bc part330) (Route.bc part319))
private theorem part332 : Route 4 12 17 14 13 12 11 :=
  (Route.split 4 12 8 9 6 8 7 6 6 6 11 (Route.bc part200) (Route.bc part331))
private theorem part333 : Route 8 12 17 27 0 25 23 :=
  (Route.ab (Route.bc (Route.split 12 17 4 4 13 14 13 12 12 11 0 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part332)))))
private theorem part334 : Route 8 17 24 52 0 49 0 :=
  (Route.split 8 17 12 12 25 27 0 0 26 23 0 (Route.bc part318) (Route.bc part333))
private theorem part335 : Route 8 24 33 101 0 0 0 :=
  (Route.split 8 24 16 17 49 52 0 0 0 0 0 (Route.bc part286) (Route.bc part334))
theorem route_8_24_33 : Route 8 24 33 101 0 0 0 := part335
private theorem part336 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part23 part51)
private theorem part337 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part24 part336)
private theorem part338 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part339 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part338))))
private theorem part340 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part339 part24)
private theorem part341 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 0 1 1 1 2 1 6 (Route.bc part340) (Route.bc part337)))
private theorem part342 : Route 2 6 8 2 3 5 4 :=
  (Route.bc (Route.split 2 8 2 4 1 1 1 2 1 3 5 (Route.bc part337) (Route.bc part341)))
private theorem part343 : Route 2 6 15 3 9 9 3 :=
  (Route.split 2 6 7 8 1 2 6 3 4 5 3 part76 part342)
private theorem part344 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part54 part24)
private theorem part345 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part344) (Route.bc part33)))
private theorem part346 : Route 2 6 7 1 3 5 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 1 2 2 3 5 (Route.bc part344) (Route.bc part345)))
private theorem part347 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part54) (Route.bc part54))
private theorem part348 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part347 part56)
private theorem part349 : Route 2 6 8 1 6 5 5 :=
  (Route.bc (Route.split 2 8 3 3 1 0 3 3 2 3 5 (Route.bc part58) (Route.bc part348)))
private theorem part350 : Route 2 6 15 2 9 10 4 :=
  (Route.split 2 6 7 8 1 1 3 6 5 5 4 part346 part349)
private theorem part351 : Route 2 12 15 5 18 7 7 :=
  (Route.bc (Route.split 2 15 6 6 3 2 9 9 3 4 7 (Route.bc part343) (Route.bc part350)))
private theorem part352 : Route 4 12 15 10 13 14 14 :=
  (Route.ab (Route.bc (Route.split 12 15 2 2 5 5 7 7 7 7 13 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part351)))))
private theorem part353 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part4) part142)
private theorem part354 : Route 3 4 6 2 10 2 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 1 1 2 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part353))))
private theorem part355 : Route 3 4 12 3 23 3 1 :=
  (Route.split 3 4 6 6 2 1 10 13 2 1 1 part354 part109)
private theorem part356 : Route 4 4 12 4 2 22 2 :=
  (Route.split 4 4 6 6 2 2 1 1 11 11 2 part113 part113)
private theorem part357 : Route 4 7 12 7 5 19 3 :=
  (Route.bc (Route.split 4 12 3 4 3 4 3 2 1 2 19 (Route.bc (Route.ab part355)) (Route.bc part356)))
private theorem part358 : Route 4 12 15 13 10 9 13 :=
  (Route.split 4 12 7 8 7 6 5 5 3 6 13 (Route.bc part357) (Route.bc part288))
private theorem part359 : Route 8 12 15 23 0 23 27 :=
  (Route.ab (Route.bc (Route.split 12 15 4 4 10 13 14 9 14 13 0 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part358)))))
private theorem part360 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part25))))
private theorem part361 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part64)) (Route.bc part360))
private theorem part362 : Route 4 6 7 1 2 9 13 :=
  (Route.split 4 6 3 4 1 0 1 1 3 6 13 (Route.bc (Route.ab part109)) (Route.bc part361))
private theorem part363 : Route 4 6 15 4 4 17 10 :=
  (Route.split 4 6 7 8 1 3 2 2 9 8 10 part362 part163)
private theorem part364 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part10) part300)
private theorem part365 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part17) (Route.bc part17)))
private theorem part366 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part17) (Route.bc part365))
private theorem part367 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part366)) (Route.bc (Route.ab (Route.bc part366))))))
private theorem part368 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part4) part367)
private theorem part369 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 2 2 3 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part368))))
private theorem part370 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part108)))
private theorem part371 : Route 4 5 7 2 3 13 5 :=
  (Route.split 4 5 3 4 1 1 3 0 4 9 5 (Route.bc (Route.ab part369)) (Route.bc part370))
private theorem part372 : Route 4 7 10 4 6 10 11 :=
  (Route.split 4 7 5 5 2 2 3 3 5 5 11 (Route.bc part371) (Route.bc part371))
private theorem part373 : Route 4 7 15 6 9 15 9 :=
  (Route.split 4 7 5 10 2 4 3 6 5 10 9 (Route.bc part371) part372)
private theorem part374 : Route 4 13 15 10 13 11 19 :=
  (Route.bc (Route.split 4 15 6 7 4 6 4 9 10 9 11 (Route.bc part363) (Route.bc part373)))
private theorem part375 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc part338) (Route.bc part338)))
private theorem part376 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part196)))))
private theorem part377 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part11)) part376)
private theorem part378 : Route 4 6 6 2 2 8 10 :=
  (Route.split 4 6 3 3 1 1 1 1 4 4 10 (Route.bc (Route.ab part377)) (Route.bc (Route.ab part377)))
private theorem part379 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part135) (Route.bc part97))
private theorem part380 : Route 4 4 6 2 1 8 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 4 4 3 3 1 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part280)))))
private theorem part381 : Route 4 6 7 3 2 11 7 :=
  (Route.split 4 6 3 4 1 2 1 1 5 6 7 (Route.bc (Route.ab part379)) (Route.bc part380))
private theorem part382 : Route 4 6 13 5 4 21 5 :=
  (Route.split 4 6 6 7 2 3 2 2 10 11 5 (Route.bc part378) part381)
private theorem part383 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part23 part10)
private theorem part384 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 1 0 3 4 1 part24 part383)
private theorem part385 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part24 part305)
private theorem part386 : Route 2 4 9 1 14 1 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 7 7 1 2 1 (Route.bc (Route.ab part384)) (Route.bc (Route.ab part385))))
private theorem part387 : Route 4 4 9 2 2 13 6 :=
  (Route.bc (Route.split 4 9 2 2 1 1 1 1 3 3 13 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part386))))
private theorem part388 : Route 4 6 9 3 3 12 9 :=
  (Route.bc (Route.split 4 9 2 4 1 2 1 2 3 6 12 (Route.bc (Route.ab part386)) (Route.bc part387)))
private theorem part389 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part24))))
private theorem part390 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part223))))
private theorem part391 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part390))))
private theorem part392 : Route 2 4 5 1 9 1 2 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 6 1 1 1 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part122))))
private theorem part393 : Route 4 4 5 1 1 9 6 :=
  (Route.bc (Route.split 4 5 2 2 0 1 0 1 4 2 9 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part392))))
private theorem part394 : Route 4 4 7 2 1 12 5 :=
  (Route.split 4 4 2 5 1 1 0 1 3 9 5 (Route.bc (Route.ab part389)) part393)
private theorem part395 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part26)) (Route.bc part97))
private theorem part396 : Route 4 5 7 3 2 11 5 :=
  (Route.split 4 5 3 4 1 2 1 1 5 6 5 (Route.bc (Route.ab part395)) (Route.bc part328))
private theorem part397 : Route 4 7 9 5 3 10 9 :=
  (Route.split 4 7 4 5 2 3 1 2 5 5 9 (Route.bc part394) (Route.bc part396))
private theorem part398 : Route 4 9 13 8 6 18 7 :=
  (Route.split 4 9 6 7 3 5 3 3 9 9 7 (Route.bc part388) (Route.bc part397))
private theorem part399 : Route 4 13 15 13 10 12 13 :=
  (Route.split 4 13 6 9 5 8 4 6 5 7 13 (Route.bc part382) (Route.bc part398))
private theorem part400 : Route 8 13 15 23 0 23 32 :=
  (Route.ab (Route.bc (Route.split 13 15 4 4 10 13 11 12 19 13 0 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part399)))))
private theorem part401 : Route 8 15 25 46 0 59 0 :=
  (Route.split 8 15 12 13 23 23 0 0 27 32 0 (Route.bc part359) (Route.bc part400))
private theorem part402 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 3 4 1 0 1 1 5 9 5 (Route.bc (Route.ab part30)) (Route.bc part360))
private theorem part403 : Route 3 4 4 1 8 0 4 :=
  (Route.split 3 4 2 2 0 1 5 3 0 0 4 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part11)))
private theorem part404 : Route 4 4 5 2 0 6 7 :=
  (Route.split 4 4 2 3 1 1 0 0 2 4 7 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part403)))
private theorem part405 : Route 4 5 7 3 1 12 5 :=
  (Route.split 4 5 3 4 1 2 1 0 5 7 5 (Route.bc (Route.ab part395)) (Route.bc part404))
private theorem part406 : Route 4 7 9 4 3 10 11 :=
  (Route.split 4 7 4 5 1 3 2 1 5 5 11 (Route.bc part402) (Route.bc part405))
private theorem part407 : Route 4 9 13 7 6 21 7 :=
  (Route.split 4 9 6 7 3 4 3 3 10 11 7 (Route.bc part315) (Route.bc part406))
private theorem part408 : Route 4 9 25 14 13 39 0 :=
  (Route.split 4 9 12 13 7 7 7 6 18 21 0 part320 part407)
private theorem part409 : Route 4 6 10 4 3 11 9 :=
  (Route.split 4 6 4 6 2 2 1 2 4 7 9 (Route.bc part113) part314)
private theorem part410 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part4) (Route.bc part4))
private theorem part411 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part4) part410)
private theorem part412 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part411)) (Route.bc (Route.ab part411))))
private theorem part413 : Route 4 5 6 1 4 11 6 :=
  (Route.bc (Route.split 4 6 2 3 1 0 1 3 2 4 11 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part412))))
private theorem part414 : Route 4 5 6 2 2 10 6 :=
  (Route.split 4 5 3 3 1 1 1 1 5 5 6 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part395)))
private theorem part415 : Route 4 6 10 3 6 12 9 :=
  (Route.split 4 6 5 5 1 2 4 2 6 6 9 (Route.bc part413) (Route.bc part414))
private theorem part416 : Route 4 10 12 7 9 18 8 :=
  (Route.split 4 10 6 6 4 3 3 6 9 9 8 (Route.bc part409) (Route.bc part415))
private theorem part417 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part305))))
private theorem part418 : Route 1 2 3 1 2 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 1 0 1 0 (Route.bc (Route.ab part43)) (Route.bc part236)))
private theorem part419 : Route 2 2 3 1 0 2 2 :=
  (Route.bc (Route.split 2 3 1 1 1 0 0 0 1 1 2 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part5))))
private theorem part420 : Route 2 3 4 1 4 4 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 2 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part419)))
private theorem part421 : Route 2 4 5 1 7 0 4 :=
  (Route.split 2 4 2 3 0 1 3 4 0 0 4 (Route.bc part63) (Route.bc part420))
private theorem part422 : Route 4 4 5 1 1 7 8 :=
  (Route.bc (Route.split 4 5 2 2 0 1 1 0 4 4 7 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part421))))
private theorem part423 : Route 4 5 7 2 2 13 6 :=
  (Route.split 4 5 3 4 1 1 1 1 5 8 6 (Route.bc (Route.ab part395)) (Route.bc part422))
private theorem part424 : Route 4 7 10 4 5 11 11 :=
  (Route.split 4 7 5 5 2 2 2 3 6 5 11 (Route.bc part423) (Route.bc part371))
private theorem part425 : Route 4 10 13 8 8 20 7 :=
  (Route.split 4 10 6 7 4 4 3 5 9 11 7 (Route.bc part409) (Route.bc part424))
private theorem part426 : Route 4 10 25 15 17 38 0 :=
  (Route.split 4 10 12 13 7 8 9 8 18 20 0 part416 part425)
private theorem part427 : Route 4 19 25 29 30 24 0 :=
  (Route.bc (Route.split 4 25 9 10 14 15 13 17 0 0 24 (Route.bc part408) (Route.bc part426)))
private theorem part428 : Route 4 4 13 3 4 24 3 :=
  (Route.split 4 4 6 7 2 1 2 2 10 14 3 part86 part402)
private theorem part429 : Route 4 4 5 0 2 8 8 :=
  (Route.bc (Route.split 4 5 2 2 0 0 1 1 4 4 8 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part417))))
private theorem part430 : Route 4 5 7 1 3 13 7 :=
  (Route.split 4 5 3 4 1 0 1 2 5 8 7 (Route.bc (Route.ab part395)) (Route.bc part429))
private theorem part431 : Route 4 5 13 3 4 24 5 :=
  (Route.split 4 5 6 7 2 1 1 3 11 13 5 part329 part430)
private theorem part432 : Route 4 9 13 6 8 21 8 :=
  (Route.bc (Route.split 4 13 4 5 3 3 4 4 3 5 21 (Route.bc part428) (Route.bc part431)))
private theorem part433 : Route 4 9 25 14 14 38 0 :=
  (Route.split 4 9 12 13 8 6 6 8 17 21 0 part331 part432)
private theorem part434 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part305) (Route.bc part327))
private theorem part435 : Route 2 5 12 2 6 10 2 :=
  (Route.split 2 5 6 6 1 1 3 3 5 5 2 part434 part434)
private theorem part436 : Route 2 3 5 1 1 3 3 :=
  (Route.split 2 3 2 3 1 0 0 1 1 2 3 (Route.bc part45) part40)
private theorem part437 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part305) (Route.bc part305)))
private theorem part438 : Route 2 5 7 1 3 7 3 :=
  (Route.split 2 5 3 4 1 0 1 2 3 4 3 (Route.bc part436) (Route.bc part437))
private theorem part439 : Route 2 5 13 2 6 12 2 :=
  (Route.split 2 5 6 7 1 1 3 3 5 7 2 part434 part438)
private theorem part440 : Route 2 5 25 4 12 22 0 :=
  (Route.split 2 5 12 13 2 2 6 6 10 12 0 part435 part439)
private theorem part441 : Route 4 5 25 8 8 44 0 :=
  (Route.ab (Route.bc (Route.split 5 25 2 2 4 4 22 22 0 0 8 (Route.bc (Route.ab part440)) (Route.bc (Route.ab part440)))))
private theorem part442 : Route 4 5 5 2 1 6 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 0 1 4 5 6 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part395))))
private theorem part443 : Route 4 5 11 4 3 19 4 :=
  (Route.split 4 5 5 6 2 2 1 2 9 10 4 (Route.bc part442) part414)
private theorem part444 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 1 0 2 2 3 4 3 (Route.bc part327) (Route.bc part437))
private theorem part445 : Route 4 5 8 2 3 14 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 7 7 3 3 3 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part444)))))
private theorem part446 : Route 4 5 14 4 4 25 4 :=
  (Route.split 4 5 6 8 2 2 1 3 11 14 4 part329 part445)
private theorem part447 : Route 4 5 25 8 7 44 0 :=
  (Route.split 4 5 11 14 4 4 3 4 19 25 0 part443 part446)
private theorem part448 : Route 4 10 25 16 15 36 0 :=
  (Route.bc (Route.split 4 25 5 5 8 8 8 7 0 0 36 (Route.bc part441) (Route.bc part447)))
private theorem part449 : Route 4 19 25 30 29 22 0 :=
  (Route.bc (Route.split 4 25 9 10 14 16 14 15 0 0 22 (Route.bc part433) (Route.bc part448)))
private theorem part450 : Route 8 19 25 59 0 46 0 :=
  (Route.ab (Route.bc (Route.split 19 25 4 4 29 30 24 22 0 0 0 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part449)))))
private theorem part451 : Route 8 25 34 105 0 0 0 :=
  (Route.split 8 25 15 19 46 59 0 0 0 0 0 (Route.bc part401) (Route.bc part450))
theorem route_8_25_34 : Route 8 25 34 105 0 0 0 := part451
private theorem part452 : Route 2 4 8 1 16 1 2 :=
  (Route.split 2 4 4 4 0 1 8 8 1 0 2 part196 part149)
private theorem part453 : Route 4 4 8 2 2 15 4 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 1 2 2 15 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 4 4 13 3 3 25 3 :=
  (Route.split 4 4 5 8 1 2 1 2 10 15 3 part65 part453)
private theorem part455 : Route 4 8 13 6 6 22 6 :=
  (Route.bc (Route.split 4 13 4 4 3 3 3 3 3 3 22 (Route.bc part454) (Route.bc part454)))
private theorem part456 : Route 4 5 6 1 3 12 6 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 2 3 3 12 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part175))))
private theorem part457 : Route 4 6 9 3 4 10 10 :=
  (Route.split 4 6 4 5 2 1 1 3 4 6 10 (Route.bc part113) (Route.bc part456))
private theorem part458 : Route 4 7 9 3 5 10 12 :=
  (Route.split 4 7 4 5 1 2 2 3 5 5 12 (Route.bc part402) (Route.bc part371))
private theorem part459 : Route 4 9 13 6 9 22 7 :=
  (Route.split 4 9 6 7 3 3 4 5 10 12 7 (Route.bc part457) (Route.bc part458))
private theorem part460 : Route 4 13 17 12 15 13 16 :=
  (Route.split 4 13 8 9 6 6 6 9 6 7 16 (Route.bc part455) (Route.bc part459))
private theorem part461 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part279) (Route.bc part280)))
private theorem part462 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part54) part69)
private theorem part463 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part74 part300)
private theorem part464 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part462 part463)
private theorem part465 : Route 2 6 11 2 6 7 4 :=
  (Route.bc (Route.split 2 11 3 3 1 1 3 3 2 2 7 (Route.bc part464) (Route.bc part464)))
private theorem part466 : Route 2 6 17 3 9 11 3 :=
  (Route.split 2 6 6 11 1 2 3 6 4 7 3 part461 part465)
private theorem part467 : Route 4 6 17 6 6 22 6 :=
  (Route.ab (Route.bc (Route.split 6 17 2 2 3 3 11 11 3 3 6 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part466)))))
private theorem part468 : Route 2 2 11 1 2 8 1 :=
  (Route.split 2 2 5 6 0 1 1 1 4 4 1 part305 part180)
private theorem part469 : Route 2 4 11 2 4 7 2 :=
  (Route.bc (Route.split 2 11 2 2 1 1 2 2 1 1 7 (Route.bc part468) (Route.bc part468)))
private theorem part470 : Route 2 7 11 3 7 6 4 :=
  (Route.bc (Route.split 2 11 3 4 1 2 3 4 2 2 6 (Route.bc part464) (Route.bc part469)))
private theorem part471 : Route 4 7 11 6 4 12 8 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 3 3 6 6 4 4 4 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part470)))))
private theorem part472 : Route 4 7 17 9 6 19 5 :=
  (Route.split 4 7 6 11 3 6 2 4 7 12 5 (Route.bc part381) part471)
private theorem part473 : Route 4 13 17 15 12 13 11 :=
  (Route.bc (Route.split 4 17 6 7 6 9 6 6 6 5 13 (Route.bc part467) (Route.bc part472)))
private theorem part474 : Route 8 13 17 27 0 26 27 :=
  (Route.ab (Route.bc (Route.split 13 17 4 4 12 15 13 13 16 11 0 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part473)))))
private theorem part475 : Route 4 4 4 2 0 4 7 :=
  (Route.split 4 4 2 2 1 1 0 0 2 2 7 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part149)))
private theorem part476 : Route 4 4 7 3 1 12 3 :=
  (Route.split 4 4 3 4 1 2 1 0 5 7 3 (Route.bc (Route.ab part30)) (Route.bc part475))
private theorem part477 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part5 part338)
private theorem part478 : Route 1 2 4 0 5 0 1 :=
  (Route.split 1 2 2 2 0 0 3 2 0 0 1 part15 part2)
private theorem part479 : Route 1 2 7 0 8 0 1 :=
  (Route.split 1 2 3 4 0 0 3 5 0 0 1 part5 part478)
private theorem part480 : Route 1 4 7 0 15 0 2 :=
  (Route.bc (Route.split 1 7 2 2 0 0 7 8 1 1 0 (Route.bc part477) (Route.bc part479)))
private theorem part481 : Route 2 4 7 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 4 7 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part480)) (Route.bc (Route.ab part480)))))
private theorem part482 : Route 4 4 7 1 1 14 6 :=
  (Route.bc (Route.split 4 7 2 2 0 1 0 1 4 2 14 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part205))))
private theorem part483 : Route 4 7 8 4 2 9 11 :=
  (Route.split 4 7 4 4 3 1 1 1 3 6 11 (Route.bc part476) (Route.bc part482))
private theorem part484 : Route 4 8 13 7 5 20 6 :=
  (Route.split 4 8 6 7 3 4 3 2 9 11 6 (Route.bc part273) (Route.bc part483))
private theorem part485 : Route 4 13 17 13 13 14 14 :=
  (Route.split 4 13 8 9 7 6 5 8 6 8 14 (Route.bc part484) (Route.bc part432))
private theorem part486 : Route 4 4 7 2 2 13 4 :=
  (Route.bc (Route.split 4 7 2 2 1 1 1 1 2 2 13 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part205))))
private theorem part487 : Route 4 7 9 4 4 10 11 :=
  (Route.split 4 7 4 5 2 2 2 2 4 6 11 (Route.bc part486) (Route.bc part423))
private theorem part488 : Route 4 9 13 7 7 21 7 :=
  (Route.split 4 9 6 7 3 4 3 4 10 11 7 (Route.bc part315) (Route.bc part487))
private theorem part489 : Route 4 13 17 13 13 13 15 :=
  (Route.split 4 13 8 9 6 7 6 7 6 7 15 (Route.bc part455) (Route.bc part488))
private theorem part490 : Route 8 13 17 26 0 27 29 :=
  (Route.ab (Route.bc (Route.split 13 17 4 4 13 13 14 13 14 15 0 (Route.bc (Route.ab part485)) (Route.bc (Route.ab part489)))))
private theorem part491 : Route 8 17 26 53 0 56 0 :=
  (Route.split 8 17 13 13 27 26 0 0 27 29 0 (Route.bc part474) (Route.bc part490))
private theorem part492 : Route 4 9 13 7 6 22 6 :=
  (Route.split 4 9 6 7 4 3 1 5 10 12 6 (Route.bc part290) (Route.bc part458))
private theorem part493 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part347 part301)
private theorem part494 : Route 2 3 9 1 2 7 2 :=
  (Route.split 2 3 4 5 1 0 0 2 3 4 2 part57 part306)
private theorem part495 : Route 3 4 9 1 14 2 5 :=
  (Route.bc (Route.split 3 9 2 2 0 1 7 7 3 2 2 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part494))))
private theorem part496 : Route 4 7 9 3 4 12 11 :=
  (Route.bc (Route.split 4 9 3 4 1 2 2 2 5 6 12 (Route.bc (Route.ab part495)) (Route.bc part387)))
private theorem part497 : Route 4 9 13 6 7 20 9 :=
  (Route.split 4 9 6 7 3 3 3 4 9 11 9 (Route.bc part388) (Route.bc part496))
private theorem part498 : Route 8 9 13 13 0 42 15 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 7 6 22 20 6 9 0 (Route.bc (Route.ab part492)) (Route.bc (Route.ab part497)))))
private theorem part499 : Route 4 9 13 7 8 20 7 :=
  (Route.split 4 9 6 7 3 4 5 3 9 11 7 (Route.bc part309) (Route.bc part406))
private theorem part500 : Route 4 9 13 8 7 19 6 :=
  (Route.split 4 9 6 7 4 4 4 3 8 11 6 (Route.bc part319) (Route.bc part406))
private theorem part501 : Route 8 9 13 15 0 39 13 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 7 8 20 19 7 6 0 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part500)))))
private theorem part502 : Route 8 9 26 28 0 81 0 :=
  (Route.split 8 9 13 13 13 15 0 0 42 39 0 part498 part501)
private theorem part503 : Route 8 18 26 56 0 53 0 :=
  (Route.bc (Route.split 8 26 9 9 28 28 0 0 0 0 53 (Route.bc part502) (Route.bc part502)))
private theorem part504 : Route 8 26 35 109 0 0 0 :=
  (Route.split 8 26 17 18 53 56 0 0 0 0 0 (Route.bc part491) (Route.bc part503))
theorem route_8_26_35 : Route 8 26 35 109 0 0 0 := part504
private theorem part505 : Route 4 6 8 3 21 10 0 :=
  (Route.split 4 6 4 4 1 2 13 8 4 6 0 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part380)))
private theorem part506 : Route 4 6 8 4 20 8 0 :=
  (Route.split 4 6 4 4 2 2 10 10 4 4 0 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part86)))
private theorem part507 : Route 6 8 8 7 18 0 17 :=
  (Route.split 6 8 4 4 3 4 10 8 0 0 17 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part506)))
private theorem part508 : Route 4 7 8 4 3 8 11 :=
  (Route.split 4 7 4 4 3 1 1 2 3 5 11 (Route.bc part476) (Route.bc part402))
private theorem part509 : Route 4 4 4 0 2 6 8 :=
  (Route.split 4 4 2 2 0 0 1 1 3 3 8 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196)))
private theorem part510 : Route 4 4 7 1 3 13 5 :=
  (Route.split 4 4 3 4 1 0 1 2 5 8 5 (Route.bc (Route.ab part30)) (Route.bc part509))
private theorem part511 : Route 4 7 8 3 4 10 11 :=
  (Route.split 4 7 4 4 2 1 1 3 5 5 11 (Route.bc part394) (Route.bc part510))
private theorem part512 : Route 7 8 8 7 18 0 22 :=
  (Route.bc (Route.split 7 8 4 4 4 3 8 10 11 11 0 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part511))))
private theorem part513 : Route 8 8 13 14 0 39 11 :=
  (Route.split 8 8 6 7 7 7 0 0 17 22 11 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part512)))
private theorem part514 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part63)) part107)
private theorem part515 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part104)) (Route.bc part105)))
private theorem part516 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515)))))
private theorem part517 : Route 2 4 6 1 14 1 1 :=
  (Route.split 2 4 3 3 0 1 9 5 0 1 1 (Route.bc part516) (Route.bc part29))
private theorem part518 : Route 4 4 6 1 1 14 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 3 1 14 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part517))))
private theorem part519 : Route 4 6 8 2 2 8 13 :=
  (Route.split 4 6 4 4 1 1 1 1 4 4 13 (Route.bc part518) (Route.bc part518))
private theorem part520 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143)))))
private theorem part521 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part520)))
private theorem part522 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part521)))
private theorem part523 : Route 4 4 8 0 2 10 10 :=
  (Route.split 4 4 4 4 0 0 1 1 5 5 10 part522 part522)
private theorem part524 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part52)))
private theorem part525 : Route 4 4 4 2 2 2 7 :=
  (Route.split 4 4 2 2 1 1 1 1 1 1 7 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part524)))
private theorem part526 : Route 4 4 8 2 3 8 7 :=
  (Route.split 4 4 4 4 0 2 1 2 6 2 7 part360 part525)
private theorem part527 : Route 4 8 8 2 5 8 17 :=
  (Route.bc (Route.split 4 8 4 4 0 2 2 3 10 7 8 (Route.bc part523) (Route.bc part526)))
private theorem part528 : Route 4 8 14 4 7 30 6 :=
  (Route.split 4 8 6 8 2 2 2 5 13 17 6 (Route.bc part519) (Route.bc part527))
private theorem part529 : Route 2 8 8 2 4 5 6 :=
  (Route.bc (Route.split 2 8 4 4 1 1 2 2 3 3 5 (Route.bc part341) (Route.bc part341)))
private theorem part530 : Route 2 8 14 4 7 10 3 :=
  (Route.split 2 8 6 8 2 2 3 4 4 6 3 (Route.bc part342) (Route.bc part529))
private theorem part531 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part344) (Route.bc part344)))
private theorem part532 : Route 2 7 8 1 4 7 5 :=
  (Route.split 2 7 4 4 0 1 2 2 4 3 5 (Route.bc part531) (Route.bc part345))
private theorem part533 : Route 2 7 8 2 4 6 4 :=
  (Route.split 2 7 4 4 1 1 2 2 3 3 4 (Route.bc part345) (Route.bc part345))
private theorem part534 : Route 2 8 14 3 8 9 5 :=
  (Route.split 2 8 7 7 1 2 4 4 5 4 5 (Route.bc part532) (Route.bc part533))
private theorem part535 : Route 4 8 14 7 4 19 8 :=
  (Route.ab (Route.bc (Route.split 8 14 2 2 4 3 10 9 3 5 4 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part534)))))
private theorem part536 : Route 8 8 14 11 0 49 14 :=
  (Route.ab (Route.bc (Route.split 8 14 4 4 4 7 30 19 6 8 0 (Route.bc (Route.ab part528)) (Route.bc (Route.ab part535)))))
private theorem part537 : Route 8 8 27 25 0 88 0 :=
  (Route.split 8 8 13 14 14 11 0 0 39 49 0 part513 part536)
private theorem part538 : Route 8 16 27 50 0 63 0 :=
  (Route.bc (Route.split 8 27 8 8 25 25 0 0 0 0 63 (Route.bc part537) (Route.bc part537)))
private theorem part539 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part78)) (Route.bc part4)))
private theorem part540 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 3 3 0 1 2 0 2 2 2 part539 part69)
private theorem part541 : Route 3 4 6 1 8 2 5 :=
  (Route.bc (Route.split 3 6 2 2 0 1 4 4 3 2 2 (Route.bc (Route.ab part463)) (Route.bc (Route.ab part540))))
private theorem part542 : Route 4 6 7 2 3 13 7 :=
  (Route.split 4 6 3 4 1 1 2 1 5 8 7 (Route.bc (Route.ab part541)) (Route.bc part313))
private theorem part543 : Route 4 7 10 3 5 12 12 :=
  (Route.split 4 7 4 6 1 2 2 3 5 7 12 (Route.bc part402) (Route.bc part542))
private theorem part544 : Route 4 4 6 2 2 7 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 3 3 7 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part311))))
private theorem part545 : Route 4 6 8 3 3 14 6 :=
  (Route.split 4 6 4 4 2 1 2 1 6 8 6 (Route.bc part544) (Route.bc part313))
private theorem part546 : Route 4 8 10 5 5 10 12 :=
  (Route.split 4 8 4 6 2 3 2 3 4 6 12 (Route.bc part453) (Route.bc part545))
private theorem part547 : Route 4 10 15 8 10 24 7 :=
  (Route.split 4 10 7 8 3 5 5 5 12 12 7 (Route.bc part543) (Route.bc part546))
private theorem part548 : Route 4 10 27 15 19 42 0 :=
  (Route.split 4 10 12 15 7 8 9 10 18 24 0 part416 part547)
private theorem part549 : Route 4 5 13 5 3 22 3 :=
  (Route.split 4 5 6 7 2 3 1 2 11 11 3 part329 part396)
private theorem part550 : Route 4 10 13 8 7 19 8 :=
  (Route.bc (Route.split 4 13 5 5 3 5 4 3 5 3 19 (Route.bc part431) (Route.bc part549)))
private theorem part551 : Route 3 4 8 1 16 1 4 :=
  (Route.split 3 4 4 4 0 1 8 8 1 0 4 part376 part403)
private theorem part552 : Route 4 5 8 2 2 15 6 :=
  (Route.bc (Route.split 4 8 2 3 1 1 1 1 2 4 15 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part551))))
private theorem part553 : Route 4 5 14 4 3 26 4 :=
  (Route.split 4 5 6 8 2 2 1 2 11 15 4 part329 part552)
private theorem part554 : Route 4 10 14 8 6 22 8 :=
  (Route.bc (Route.split 4 14 5 5 4 4 3 3 4 4 22 (Route.bc part553) (Route.bc part553)))
private theorem part555 : Route 4 10 27 16 13 41 0 :=
  (Route.split 4 10 13 14 8 8 7 6 19 22 0 part550 part554)
private theorem part556 : Route 4 20 27 31 32 26 0 :=
  (Route.bc (Route.split 4 27 10 10 15 16 19 13 0 0 26 (Route.bc part548) (Route.bc part555)))
private theorem part557 : Route 4 5 13 4 4 23 4 :=
  (Route.split 4 5 6 7 2 2 2 2 10 13 4 part414 part423)
private theorem part558 : Route 4 5 27 8 8 48 0 :=
  (Route.split 4 5 13 14 4 4 4 4 23 25 0 part557 part446)
private theorem part559 : Route 4 10 27 16 16 40 0 :=
  (Route.bc (Route.split 4 27 5 5 8 8 8 8 0 0 40 (Route.bc part558) (Route.bc part558)))
private theorem part560 : Route 4 10 14 8 8 21 8 :=
  (Route.bc (Route.split 4 14 5 5 4 4 4 4 4 4 21 (Route.bc part446) (Route.bc part446)))
private theorem part561 : Route 4 10 27 16 15 40 0 :=
  (Route.split 4 10 13 14 8 8 7 8 19 21 0 part550 part560)
private theorem part562 : Route 4 20 27 32 31 24 0 :=
  (Route.bc (Route.split 4 27 10 10 16 16 16 15 0 0 24 (Route.bc part559) (Route.bc part561)))
private theorem part563 : Route 8 20 27 63 0 50 0 :=
  (Route.ab (Route.bc (Route.split 20 27 4 4 31 32 26 24 0 0 0 (Route.bc (Route.ab part556)) (Route.bc (Route.ab part562)))))
private theorem part564 : Route 8 27 36 113 0 0 0 :=
  (Route.split 8 27 16 20 50 63 0 0 0 0 0 (Route.bc part538) (Route.bc part563))
theorem route_8_27_36 : Route 8 27 36 113 0 0 0 := part564
private theorem part565 : Route 3 4 14 2 27 2 3 :=
  (Route.split 3 4 6 8 1 1 11 16 1 1 3 part377 part551)
private theorem part566 : Route 4 8 14 6 6 23 7 :=
  (Route.bc (Route.split 4 14 3 5 2 4 2 4 3 4 23 (Route.bc (Route.ab part565)) (Route.bc part446)))
private theorem part567 : Route 4 14 18 14 14 15 15 :=
  (Route.split 4 14 8 10 6 8 6 8 7 8 15 (Route.bc part566) (Route.bc part560))
private theorem part568 : Route 4 7 9 3 4 11 12 :=
  (Route.split 4 7 4 5 1 2 2 2 5 6 12 (Route.bc part402) (Route.bc part423))
private theorem part569 : Route 4 7 18 7 7 21 8 :=
  (Route.split 4 7 9 9 3 4 4 3 11 10 8 part568 part406)
private theorem part570 : Route 4 14 18 14 14 14 16 :=
  (Route.bc (Route.split 4 18 7 7 7 7 7 7 8 8 14 (Route.bc part569) (Route.bc part569)))
private theorem part571 : Route 8 14 18 28 0 29 31 :=
  (Route.ab (Route.bc (Route.split 14 18 4 4 14 14 15 14 15 16 0 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part570)))))
private theorem part572 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part339 part305)
private theorem part573 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 1 1 2 1 7 (Route.bc part572) (Route.bc part384)))
private theorem part574 : Route 2 6 9 2 3 6 4 :=
  (Route.bc (Route.split 2 9 2 4 1 1 1 2 1 3 6 (Route.bc part384) (Route.bc part573)))
private theorem part575 : Route 2 8 9 2 4 6 6 :=
  (Route.bc (Route.split 2 9 4 4 1 1 2 2 3 3 6 (Route.bc part573) (Route.bc part573)))
private theorem part576 : Route 2 9 14 4 7 10 4 :=
  (Route.split 2 9 6 8 2 2 3 4 4 6 4 (Route.bc part574) (Route.bc part575))
private theorem part577 : Route 2 4 9 1 4 6 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 2 2 1 2 6 (Route.bc part294) (Route.bc part385)))
private theorem part578 : Route 2 7 9 2 7 5 5 :=
  (Route.bc (Route.split 2 9 3 4 1 1 3 4 2 3 5 (Route.bc part302) (Route.bc part577)))
private theorem part579 : Route 2 9 14 4 14 10 3 :=
  (Route.split 2 9 7 7 2 2 7 7 5 5 3 (Route.bc part578) (Route.bc part578))
private theorem part580 : Route 2 14 18 8 21 7 6 :=
  (Route.split 2 14 9 9 4 4 7 14 4 3 6 (Route.bc part576) (Route.bc part579))
private theorem part581 : Route 4 14 18 16 13 14 12 :=
  (Route.ab (Route.bc (Route.split 14 18 2 2 8 8 7 7 6 6 13 (Route.bc (Route.ab part580)) (Route.bc (Route.ab part580)))))
private theorem part582 : Route 4 8 8 4 4 8 13 :=
  (Route.split 4 8 4 4 2 2 2 2 4 4 13 (Route.bc part453) (Route.bc part453))
private theorem part583 : Route 4 8 14 6 7 24 6 :=
  (Route.split 4 8 6 8 2 4 3 4 11 13 6 (Route.bc part199) (Route.bc part582))
private theorem part584 : Route 4 6 10 2 4 13 11 :=
  (Route.split 4 6 4 6 0 2 2 2 6 7 11 (Route.bc part198) part314)
private theorem part585 : Route 4 10 14 7 9 23 8 :=
  (Route.split 4 10 6 8 2 5 4 5 11 12 8 (Route.bc part584) (Route.bc part546))
private theorem part586 : Route 4 14 18 13 16 14 17 :=
  (Route.split 4 14 8 10 6 7 7 9 6 8 17 (Route.bc part583) (Route.bc part585))
private theorem part587 : Route 8 14 18 29 0 28 29 :=
  (Route.ab (Route.bc (Route.split 14 18 4 4 16 13 14 14 12 17 0 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part586)))))
private theorem part588 : Route 8 18 28 57 0 60 0 :=
  (Route.split 8 18 14 14 28 29 0 0 31 29 0 (Route.bc part571) (Route.bc part587))
private theorem part589 : Route 7 8 9 7 21 0 23 :=
  (Route.bc (Route.split 7 9 4 4 3 4 11 10 12 11 0 (Route.bc (Route.ab part568)) (Route.bc (Route.ab part406))))
private theorem part590 : Route 3 5 8 2 14 10 0 :=
  (Route.split 3 5 4 4 1 1 7 7 5 5 0 (Route.bc part395) (Route.bc part395))
private theorem part591 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part339))))
private theorem part592 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part376)))
private theorem part593 : Route 4 5 8 1 15 17 0 :=
  (Route.split 4 5 4 4 0 1 9 6 8 9 0 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part370)))
private theorem part594 : Route 5 7 8 3 27 13 0 :=
  (Route.bc (Route.split 5 8 3 4 2 1 10 17 0 0 13 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part593))))
private theorem part595 : Route 7 8 10 6 26 0 24 :=
  (Route.split 7 8 5 5 3 3 13 13 0 0 24 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part594)))
private theorem part596 : Route 7 8 19 13 47 0 17 :=
  (Route.split 7 8 9 10 7 6 21 26 0 0 17 part589 part595)
private theorem part597 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part305 part279)
private theorem part598 : Route 2 4 11 1 4 8 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 2 2 2 1 8 (Route.bc part597) (Route.bc part468)))
private theorem part599 : Route 2 7 11 2 7 7 5 :=
  (Route.bc (Route.split 2 11 3 4 1 1 3 4 2 3 7 (Route.bc part464) (Route.bc part598)))
private theorem part600 : Route 4 7 11 4 5 14 10 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 7 7 5 5 5 (Route.bc (Route.ab part599)) (Route.bc (Route.ab part599)))))
private theorem part601 : Route 4 7 11 5 4 12 10 :=
  (Route.split 4 7 5 6 3 2 1 3 5 7 10 (Route.bc part405) (Route.bc part542))
private theorem part602 : Route 7 8 11 9 26 0 20 :=
  (Route.bc (Route.split 7 11 4 4 4 5 14 12 10 10 0 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part601))))
private theorem part603 : Route 7 8 19 16 44 0 13 :=
  (Route.split 7 8 8 11 7 9 18 26 0 0 13 part512 part602)
private theorem part604 : Route 8 14 19 29 0 31 30 :=
  (Route.bc (Route.split 8 19 7 7 13 16 0 0 17 13 31 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part603))))
private theorem part605 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part64)) part65)
private theorem part606 : Route 2 4 7 1 15 2 1 :=
  (Route.split 2 4 3 4 0 1 7 8 1 1 1 (Route.bc part151) part524)
private theorem part607 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part97)) part108)
private theorem part608 : Route 4 5 7 3 3 13 3 :=
  (Route.bc (Route.split 4 7 2 3 1 2 2 1 1 2 13 (Route.bc (Route.ab part606)) (Route.bc (Route.ab part607))))
private theorem part609 : Route 4 7 9 4 4 8 12 :=
  (Route.split 4 7 4 5 1 3 1 3 5 3 12 (Route.bc part605) (Route.bc part608))
private theorem part610 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 1 0 0 3 2 1 2 part69 part300)
private theorem part611 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part610))))
private theorem part612 : Route 4 4 6 0 1 8 10 :=
  (Route.split 4 4 2 4 0 0 0 1 3 5 10 (Route.bc (Route.ab part107)) part522)
private theorem part613 : Route 4 6 7 2 3 14 6 :=
  (Route.split 4 6 3 4 2 0 2 1 4 10 6 (Route.bc (Route.ab part611)) (Route.bc part612))
private theorem part614 : Route 4 7 10 3 4 11 13 :=
  (Route.split 4 7 4 6 1 2 1 3 5 6 13 (Route.bc part605) (Route.bc part613))
private theorem part615 : Route 4 7 19 7 8 19 9 :=
  (Route.split 4 7 9 10 4 3 4 4 8 11 9 part609 part614)
private theorem part616 : Route 4 7 7 3 2 7 13 :=
  (Route.split 4 7 3 4 2 1 1 1 2 5 13 (Route.bc (Route.ab part607)) (Route.bc part605))
private theorem part617 : Route 4 7 10 5 3 9 11 :=
  (Route.split 4 7 3 7 2 3 1 2 2 7 11 (Route.bc (Route.ab part607)) part616)
private theorem part618 : Route 4 7 19 9 7 17 7 :=
  (Route.split 4 7 9 10 4 5 4 3 8 9 7 part609 part617)
private theorem part619 : Route 4 14 19 16 15 10 16 :=
  (Route.bc (Route.split 4 19 7 7 7 9 8 7 9 7 10 (Route.bc part615) (Route.bc part618)))
private theorem part620 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part24) (Route.bc part24)))
private theorem part621 : Route 2 4 8 1 4 7 2 :=
  (Route.split 2 4 4 4 0 1 2 2 4 3 2 (Route.bc part620) (Route.bc part111))
private theorem part622 : Route 2 4 8 1 4 5 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 2 2 1 2 5 (Route.bc part53) (Route.bc part132)))
private theorem part623 : Route 4 4 8 2 3 12 5 :=
  (Route.ab (Route.bc (Route.split 4 8 2 2 1 1 7 5 2 3 3 (Route.bc (Route.ab part621)) (Route.bc (Route.ab part622)))))
private theorem part624 : Route 4 4 14 3 4 23 4 :=
  (Route.split 4 4 6 8 1 2 1 3 11 12 4 part272 part623)
private theorem part625 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 1 0 0 0 2 4 1 part10 part339)
private theorem part626 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 6 6 1 2 0 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part344))))
private theorem part627 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part71 part104)
private theorem part628 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part627) (Route.bc part627)))
private theorem part629 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part627) (Route.bc part628)))
private theorem part630 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part300))))
private theorem part631 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part365) (Route.bc part365))
private theorem part632 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part10) (Route.bc part55))
private theorem part633 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part632))))
private theorem part634 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part630 part633)
private theorem part635 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part629)) (Route.bc (Route.ab part634))))
private theorem part636 : Route 4 5 7 2 2 11 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 0 2 3 4 11 (Route.bc (Route.ab part626)) (Route.bc (Route.ab part635))))
private theorem part637 : Route 4 5 14 4 4 22 5 :=
  (Route.split 4 5 7 7 2 2 2 2 11 11 5 part636 part636)
private theorem part638 : Route 4 9 14 7 8 19 9 :=
  (Route.bc (Route.split 4 14 4 5 3 4 4 4 4 5 19 (Route.bc part624) (Route.bc part637)))
private theorem part639 : Route 4 10 14 8 8 18 10 :=
  (Route.bc (Route.split 4 14 5 5 4 4 4 4 5 5 18 (Route.bc part637) (Route.bc part637)))
private theorem part640 : Route 4 14 19 15 16 19 11 :=
  (Route.split 4 14 9 10 7 8 8 8 9 10 11 (Route.bc part638) (Route.bc part639))
private theorem part641 : Route 8 14 19 31 0 29 27 :=
  (Route.ab (Route.bc (Route.split 14 19 4 4 16 15 10 19 16 11 0 (Route.bc (Route.ab part619)) (Route.bc (Route.ab part640)))))
private theorem part642 : Route 8 19 28 60 0 57 0 :=
  (Route.split 8 19 14 14 29 31 0 0 30 27 0 (Route.bc part604) (Route.bc part641))
private theorem part643 : Route 8 28 37 117 0 0 0 :=
  (Route.split 8 28 18 19 57 60 0 0 0 0 0 (Route.bc part588) (Route.bc part642))
theorem route_8_28_37 : Route 8 28 37 117 0 0 0 := part643
private theorem part644 : Route 3 4 4 0 8 2 4 :=
  (Route.split 3 4 2 2 0 0 4 4 1 1 4 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))
private theorem part645 : Route 3 4 8 1 17 2 3 :=
  (Route.split 3 4 4 4 1 0 9 8 0 2 3 part108 part644)
private theorem part646 : Route 3 4 14 2 30 3 2 :=
  (Route.split 3 4 6 8 1 1 13 17 1 2 2 part109 part645)
private theorem part647 : Route 2 4 8 0 18 1 3 :=
  (Route.split 2 4 4 4 0 0 8 10 1 0 3 part196 part107)
private theorem part648 : Route 4 5 8 1 3 17 6 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 2 3 3 17 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part645))))
private theorem part649 : Route 4 5 14 3 4 29 4 :=
  (Route.split 4 5 6 8 2 1 1 3 12 17 4 part162 part648)
private theorem part650 : Route 4 8 14 5 7 27 6 :=
  (Route.bc (Route.split 4 14 3 5 2 3 3 4 2 4 27 (Route.bc (Route.ab part646)) (Route.bc part649)))
private theorem part651 : Route 3 4 5 0 6 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 3 3 3 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part301))))
private theorem part652 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part108)))
private theorem part653 : Route 4 5 7 1 4 15 5 :=
  (Route.split 4 5 3 4 0 1 3 1 6 9 5 (Route.bc (Route.ab part651)) (Route.bc part652))
private theorem part654 : Route 4 7 9 2 5 10 14 :=
  (Route.split 4 7 4 5 1 1 1 4 5 5 14 (Route.bc part605) (Route.bc part653))
private theorem part655 : Route 4 9 14 6 9 26 6 :=
  (Route.split 4 9 7 7 4 2 4 5 12 14 6 (Route.bc part609) (Route.bc part654))
private theorem part656 : Route 4 14 17 11 16 12 21 :=
  (Route.split 4 14 8 9 5 6 7 9 6 6 21 (Route.bc part650) (Route.bc part655))
private theorem part657 : Route 2 4 6 2 2 3 2 :=
  (Route.bc (Route.split 2 6 2 2 1 1 1 1 1 1 3 (Route.bc part180) (Route.bc part180)))
private theorem part658 : Route 2 4 6 1 3 5 2 :=
  (Route.split 2 4 2 4 0 1 1 2 2 3 2 (Route.bc part24) (Route.bc part111))
private theorem part659 : Route 4 4 6 3 1 8 4 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 2 1 3 5 2 2 1 (Route.bc (Route.ab part657)) (Route.bc (Route.ab part658)))))
private theorem part660 : Route 2 4 8 1 14 2 2 :=
  (Route.split 2 4 4 4 1 0 6 8 1 1 2 part118 part196)
private theorem part661 : Route 2 4 8 1 14 0 3 :=
  (Route.split 2 4 4 4 0 1 8 6 0 0 3 part591 part389)
private theorem part662 : Route 4 4 8 2 2 13 5 :=
  (Route.bc (Route.split 4 8 2 2 1 1 2 0 2 3 13 (Route.bc (Route.ab part660)) (Route.bc (Route.ab part661))))
private theorem part663 : Route 4 4 14 5 3 21 2 :=
  (Route.split 4 4 6 8 3 2 1 2 8 13 2 part659 part662)
private theorem part664 : Route 4 9 14 9 7 17 7 :=
  (Route.bc (Route.split 4 14 4 5 5 4 3 4 2 5 17 (Route.bc part663) (Route.bc part637)))
private theorem part665 : Route 4 14 17 16 11 15 10 :=
  (Route.split 4 14 8 9 7 9 4 7 8 7 10 (Route.bc part535) (Route.bc part664))
private theorem part666 : Route 8 14 17 27 0 27 31 :=
  (Route.ab (Route.bc (Route.split 14 17 4 4 11 16 12 15 21 10 0 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part665)))))
private theorem part667 : Route 4 7 8 4 2 10 10 :=
  (Route.split 4 7 4 4 2 2 1 1 5 5 10 (Route.bc part394) (Route.bc part394))
private theorem part668 : Route 4 7 17 7 6 22 7 :=
  (Route.split 4 7 8 9 4 3 2 4 10 12 7 part667 part496)
private theorem part669 : Route 4 4 8 2 1 12 6 :=
  (Route.ab (Route.bc (Route.split 4 8 2 2 1 1 6 6 3 3 1 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part341)))))
private theorem part670 : Route 4 4 17 4 3 25 4 :=
  (Route.split 4 4 8 9 2 2 1 2 12 13 4 part669 part387)
private theorem part671 : Route 4 8 17 8 6 21 8 :=
  (Route.bc (Route.split 4 17 4 4 4 4 3 3 4 4 21 (Route.bc part670) (Route.bc part670)))
private theorem part672 : Route 4 15 17 15 12 14 15 :=
  (Route.bc (Route.split 4 17 7 8 7 8 6 6 7 8 14 (Route.bc part668) (Route.bc part671)))
private theorem part673 : Route 4 4 15 3 3 30 3 :=
  (Route.split 4 4 7 8 1 2 1 2 15 15 3 part605 part453)
private theorem part674 : Route 4 8 15 6 6 27 6 :=
  (Route.bc (Route.split 4 15 4 4 3 3 3 3 3 3 27 (Route.bc part673) (Route.bc part673)))
private theorem part675 : Route 4 4 8 2 1 16 4 :=
  (Route.split 4 4 4 4 2 0 0 1 7 9 4 (Route.bc part475) (Route.bc part360))
private theorem part676 : Route 4 8 9 3 4 10 15 :=
  (Route.split 4 8 4 5 2 1 1 3 4 6 15 (Route.bc part675) (Route.bc part648))
private theorem part677 : Route 4 9 15 6 9 27 7 :=
  (Route.split 4 9 7 8 3 3 5 4 12 15 7 (Route.bc part458) (Route.bc part676))
private theorem part678 : Route 4 15 17 12 15 13 21 :=
  (Route.split 4 15 8 9 6 6 6 9 6 7 21 (Route.bc part674) (Route.bc part677))
private theorem part679 : Route 8 15 17 27 0 27 36 :=
  (Route.ab (Route.bc (Route.split 15 17 4 4 15 12 14 13 15 21 0 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part678)))))
private theorem part680 : Route 8 17 29 54 0 67 0 :=
  (Route.split 8 17 14 15 27 27 0 0 31 36 0 (Route.bc part666) (Route.bc part679))
private theorem part681 : Route 5 8 14 8 50 0 8 :=
  (Route.bc (Route.split 5 14 4 4 4 4 25 25 4 4 0 (Route.bc (Route.ab part446)) (Route.bc (Route.ab part446))))
private theorem part682 : Route 4 5 8 3 2 14 5 :=
  (Route.split 4 5 4 4 2 1 1 1 6 8 5 (Route.bc part328) (Route.bc part422))
private theorem part683 : Route 5 8 8 5 28 0 11 :=
  (Route.bc (Route.split 5 8 4 4 3 2 14 14 5 6 0 (Route.bc (Route.ab part682)) (Route.bc (Route.ab part445))))
private theorem part684 : Route 5 8 15 8 55 0 8 :=
  (Route.split 5 8 7 8 3 5 27 28 0 0 8 (Route.bc part594) part683)
private theorem part685 : Route 5 8 29 16 105 0 0 :=
  (Route.split 5 8 14 15 8 8 50 55 0 0 0 part681 part684)
private theorem part686 : Route 8 10 29 32 0 89 0 :=
  (Route.bc (Route.split 8 29 5 5 16 16 0 0 0 0 89 (Route.bc (Route.ab part685)) (Route.bc (Route.ab part685))))
private theorem part687 : Route 4 6 7 2 2 10 10 :=
  (Route.bc (Route.split 4 7 3 3 1 1 1 1 5 5 10 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136))))
private theorem part688 : Route 2 4 7 1 17 1 1 :=
  (Route.split 2 4 3 4 0 1 9 8 0 1 1 (Route.bc part516) part524)
private theorem part689 : Route 1 2 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 2 0 0 3 (Route.bc part104) (Route.bc part323)))
private theorem part690 : Route 2 3 4 0 8 3 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 5 0 0 3 (Route.bc (Route.ab part689)) (Route.bc (Route.ab part63))))
private theorem part691 : Route 2 4 7 0 18 0 3 :=
  (Route.split 2 4 3 4 0 0 8 10 0 0 3 (Route.bc part690) part107)
private theorem part692 : Route 4 4 7 1 1 17 4 :=
  (Route.bc (Route.split 4 7 2 2 0 1 0 1 3 1 17 (Route.bc (Route.ab part691)) (Route.bc (Route.ab part688))))
private theorem part693 : Route 4 6 7 2 2 16 5 :=
  (Route.bc (Route.split 4 7 2 4 1 1 1 1 1 4 16 (Route.bc (Route.ab part688)) (Route.bc part692)))
private theorem part694 : Route 6 7 8 4 26 15 0 :=
  (Route.split 6 7 4 4 2 2 10 16 10 5 0 (Route.bc (Route.ab part687)) (Route.bc (Route.ab part693)))
private theorem part695 : Route 7 8 11 7 28 0 23 :=
  (Route.split 7 8 5 6 3 4 13 15 0 0 23 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part694)))
private theorem part696 : Route 8 11 14 16 0 43 19 :=
  (Route.split 8 11 7 7 9 7 0 0 20 23 19 (Route.bc (Route.ab part602)) (Route.bc (Route.ab part695)))
private theorem part697 : Route 2 2 11 0 3 8 2 :=
  (Route.split 2 2 4 7 0 0 1 2 3 5 2 part24 part91)
private theorem part698 : Route 2 4 11 1 16 2 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 8 8 2 1 2 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part468))))
private theorem part699 : Route 2 4 11 2 16 1 2 :=
  (Route.bc (Route.split 2 11 2 2 1 1 8 8 1 1 1 (Route.bc (Route.ab part468)) (Route.bc (Route.ab part468))))
private theorem part700 : Route 2 8 11 3 32 0 5 :=
  (Route.bc (Route.split 2 11 4 4 1 2 16 16 3 2 0 (Route.bc part698) (Route.bc part699)))
private theorem part701 : Route 4 8 11 6 29 0 10 :=
  (Route.ab (Route.bc (Route.split 8 11 2 2 3 3 0 0 5 5 29 (Route.bc (Route.ab part700)) (Route.bc (Route.ab part700)))))
private theorem part702 : Route 8 8 11 12 0 23 20 :=
  (Route.bc (Route.split 8 11 4 4 6 6 0 0 10 10 23 (Route.bc (Route.ab part701)) (Route.bc (Route.ab part701))))
private theorem part703 : Route 8 11 15 19 0 43 16 :=
  (Route.split 8 11 7 8 7 12 0 0 23 20 16 (Route.bc (Route.ab part695)) (Route.bc part702))
private theorem part704 : Route 8 11 29 35 0 86 0 :=
  (Route.split 8 11 14 15 16 19 0 0 43 43 0 part696 part703)
private theorem part705 : Route 8 21 29 67 0 54 0 :=
  (Route.bc (Route.split 8 29 10 11 32 35 0 0 0 0 54 (Route.bc part686) (Route.bc part704)))
private theorem part706 : Route 8 29 38 121 0 0 0 :=
  (Route.split 8 29 17 21 54 67 0 0 0 0 0 (Route.bc part680) (Route.bc part705))
theorem route_8_29_38 : Route 8 29 38 121 0 0 0 := part706
private theorem part707 : Route 4 7 9 4 2 11 11 :=
  (Route.split 4 7 4 5 1 3 1 1 6 5 11 (Route.bc part482) (Route.bc part405))
private theorem part708 : Route 4 8 9 4 4 11 12 :=
  (Route.bc (Route.split 4 9 4 4 2 2 2 2 6 6 11 (Route.bc part387) (Route.bc part387)))
private theorem part709 : Route 4 9 15 8 6 23 7 :=
  (Route.split 4 9 7 8 4 4 2 4 11 12 7 (Route.bc part707) (Route.bc part708))
private theorem part710 : Route 4 4 5 0 1 8 9 :=
  (Route.bc (Route.split 4 5 2 2 0 0 1 0 4 5 8 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part326))))
private theorem part711 : Route 4 5 7 1 2 14 7 :=
  (Route.split 4 5 3 4 1 0 1 1 5 9 7 (Route.bc (Route.ab part395)) (Route.bc part710))
private theorem part712 : Route 4 7 9 2 4 12 13 :=
  (Route.split 4 7 4 5 1 1 2 2 5 7 13 (Route.bc part402) (Route.bc part711))
private theorem part713 : Route 4 8 9 4 4 10 13 :=
  (Route.split 4 8 4 5 2 2 2 2 4 6 13 (Route.bc part453) (Route.bc part552))
private theorem part714 : Route 4 9 15 6 8 26 8 :=
  (Route.split 4 9 7 8 2 4 4 4 13 13 8 (Route.bc part712) (Route.bc part713))
private theorem part715 : Route 8 9 15 14 0 49 15 :=
  (Route.ab (Route.bc (Route.split 9 15 4 4 8 6 23 26 7 8 0 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part714)))))
private theorem part716 : Route 4 4 15 4 3 25 3 :=
  (Route.split 4 4 7 8 2 2 1 2 12 13 3 part394 part662)
private theorem part717 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part305))))
private theorem part718 : Route 4 4 5 2 0 7 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 0 0 3 3 7 (Route.bc (Route.ab part717)) (Route.bc (Route.ab part717))))
private theorem part719 : Route 2 4 5 1 1 4 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 0 1 2 1 4 (Route.bc part390) (Route.bc part121)))
private theorem part720 : Route 4 4 5 1 1 8 7 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 4 4 4 3 1 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part719)))))
private theorem part721 : Route 4 5 8 3 1 13 6 :=
  (Route.split 4 5 4 4 2 1 0 1 6 7 6 (Route.bc part718) (Route.bc part720))
private theorem part722 : Route 4 5 15 5 3 24 4 :=
  (Route.split 4 5 7 8 2 3 2 1 11 13 4 part636 part721)
private theorem part723 : Route 4 9 15 9 6 20 7 :=
  (Route.bc (Route.split 4 15 4 5 4 5 3 3 3 4 20 (Route.bc part716) (Route.bc part722)))
private theorem part724 : Route 8 9 15 15 0 47 14 :=
  (Route.ab (Route.bc (Route.split 9 15 4 4 6 9 27 20 7 7 0 (Route.bc (Route.ab part677)) (Route.bc (Route.ab part723)))))
private theorem part725 : Route 8 9 30 29 0 96 0 :=
  (Route.split 8 9 15 15 14 15 0 0 49 47 0 part715 part724)
private theorem part726 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part304)) (Route.bc part293)))
private theorem part727 : Route 3 4 5 1 6 2 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 2 3 2 (Route.bc (Route.ab part726)) (Route.bc (Route.ab part301))))
private theorem part728 : Route 4 5 7 2 2 14 5 :=
  (Route.split 4 5 3 4 1 1 2 0 5 9 5 (Route.bc (Route.ab part727)) (Route.bc part370))
private theorem part729 : Route 5 7 8 4 25 12 0 :=
  (Route.split 5 7 4 4 2 2 11 14 7 5 0 (Route.bc (Route.ab part636)) (Route.bc (Route.ab part728)))
private theorem part730 : Route 5 8 14 7 52 0 9 :=
  (Route.split 5 8 7 7 3 4 27 25 0 0 9 (Route.bc part594) (Route.bc part729))
private theorem part731 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part61 part17)
private theorem part732 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part731) (Route.bc part731)))
private theorem part733 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part731) (Route.bc part732)))
private theorem part734 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part365) part366)
private theorem part735 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part9)) (Route.bc part55))
private theorem part736 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part10) part735)
private theorem part737 : Route 3 3 5 2 1 3 3 :=
  (Route.bc (Route.split 3 5 1 2 0 2 0 1 2 1 3 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part736))))
private theorem part738 : Route 3 4 5 2 7 1 3 :=
  (Route.bc (Route.split 3 5 1 3 0 2 4 3 0 3 1 (Route.bc (Route.ab part733)) (Route.bc (Route.ab part737))))
private theorem part739 : Route 4 5 5 3 1 6 6 :=
  (Route.split 4 5 2 3 1 2 0 1 3 3 6 (Route.bc (Route.ab part717)) (Route.bc (Route.ab part738)))
private theorem part740 : Route 4 5 9 3 2 14 6 :=
  (Route.split 4 5 4 5 0 3 1 1 8 6 6 (Route.bc part592) part739)
private theorem part741 : Route 4 5 16 5 4 25 4 :=
  (Route.split 4 5 7 9 2 3 2 2 11 14 4 part636 part740)
private theorem part742 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 3 3 2 1 1 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part293))))
private theorem part743 : Route 4 4 5 2 2 5 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 1 1 3 3 5 (Route.bc (Route.ab part742)) (Route.bc (Route.ab part742))))
private theorem part744 : Route 4 5 8 3 2 15 4 :=
  (Route.split 4 5 4 4 1 2 0 2 9 6 4 (Route.bc part370) (Route.bc part743))
private theorem part745 : Route 4 5 16 4 5 32 3 :=
  (Route.split 4 5 8 8 1 3 3 2 17 15 3 part648 part744)
private theorem part746 : Route 5 8 16 9 57 0 7 :=
  (Route.bc (Route.split 5 16 4 4 5 4 25 32 4 3 0 (Route.bc (Route.ab part741)) (Route.bc (Route.ab part745))))
private theorem part747 : Route 5 8 30 16 109 0 0 :=
  (Route.split 5 8 14 16 7 9 52 57 0 0 0 part730 part746)
private theorem part748 : Route 8 10 30 32 0 93 0 :=
  (Route.bc (Route.split 8 30 5 5 16 16 0 0 0 0 93 (Route.bc (Route.ab part747)) (Route.bc (Route.ab part747))))
private theorem part749 : Route 8 19 30 61 0 64 0 :=
  (Route.bc (Route.split 8 30 9 10 29 32 0 0 0 0 64 (Route.bc part725) (Route.bc part748)))
private theorem part750 : Route 8 20 30 64 0 61 0 :=
  (Route.bc (Route.split 8 30 10 10 32 32 0 0 0 0 61 (Route.bc part748) (Route.bc part748)))
private theorem part751 : Route 8 30 39 125 0 0 0 :=
  (Route.split 8 30 19 20 61 64 0 0 0 0 0 (Route.bc part749) (Route.bc part750))
theorem route_8_30_39 : Route 8 30 39 125 0 0 0 := part751
private theorem part752 : Route 4 6 9 2 2 11 12 :=
  (Route.split 4 6 4 5 0 2 1 1 6 5 12 (Route.bc part361) (Route.bc part162))
private theorem part753 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26)))
private theorem part754 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 4 5 0 1 8 7 0 1 5 part753 part395)
private theorem part755 : Route 4 6 9 2 2 14 10 :=
  (Route.bc (Route.split 4 9 3 3 1 1 1 1 5 5 14 (Route.bc (Route.ab part754)) (Route.bc (Route.ab part754))))
private theorem part756 : Route 6 8 9 4 25 0 22 :=
  (Route.bc (Route.split 6 9 4 4 2 2 11 14 12 10 0 (Route.bc (Route.ab part752)) (Route.bc (Route.ab part755))))
private theorem part757 : Route 3 4 9 2 18 2 2 :=
  (Route.split 3 4 4 5 1 1 9 9 0 2 2 part108 part102)
private theorem part758 : Route 3 4 9 2 15 2 3 :=
  (Route.split 3 4 4 5 0 2 8 7 1 1 3 part376 part738)
private theorem part759 : Route 3 8 9 4 33 0 5 :=
  (Route.bc (Route.split 3 9 4 4 2 2 18 15 2 3 0 (Route.bc part757) (Route.bc part758)))
private theorem part760 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part117)) (Route.bc part151))
private theorem part761 : Route 4 5 6 1 3 7 10 :=
  (Route.split 4 5 2 4 0 1 2 1 2 5 10 (Route.bc (Route.ab part760)) (Route.bc part65))
private theorem part762 : Route 4 6 9 1 4 20 7 :=
  (Route.split 4 6 4 5 0 1 1 3 10 10 7 (Route.bc part612) (Route.bc part761))
private theorem part763 : Route 4 6 9 4 1 12 8 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 2 2 6 6 4 4 1 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part574)))))
private theorem part764 : Route 6 8 9 5 32 0 15 :=
  (Route.bc (Route.split 6 9 4 4 1 4 20 12 7 8 0 (Route.bc (Route.ab part762)) (Route.bc (Route.ab part763))))
private theorem part765 : Route 8 9 9 9 0 20 28 :=
  (Route.split 8 9 3 6 4 5 0 0 5 15 28 (Route.bc (Route.ab part759)) (Route.bc (Route.ab part764)))
private theorem part766 : Route 8 9 15 13 0 50 16 :=
  (Route.split 8 9 6 9 4 9 0 0 22 28 16 (Route.bc (Route.ab part756)) (Route.bc part765))
private theorem part767 : Route 8 8 9 8 0 21 25 :=
  (Route.ab (Route.bc (Route.split 8 9 4 4 4 4 11 10 12 13 0 (Route.bc (Route.ab part708)) (Route.bc (Route.ab part713)))))
private theorem part768 : Route 8 9 16 16 0 50 13 :=
  (Route.split 8 9 8 8 8 8 0 0 25 25 13 (Route.bc part767) (Route.bc part767))
private theorem part769 : Route 8 9 31 29 0 100 0 :=
  (Route.split 8 9 15 16 13 16 0 0 50 50 0 part766 part768)
private theorem part770 : Route 8 18 31 58 0 71 0 :=
  (Route.bc (Route.split 8 31 9 9 29 29 0 0 0 0 71 (Route.bc part769) (Route.bc part769)))
private theorem part771 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part69 part74)
private theorem part772 : Route 2 3 13 1 3 10 2 :=
  (Route.split 2 3 6 7 1 0 0 3 5 5 2 part771 part75)
private theorem part773 : Route 2 2 13 1 2 10 1 :=
  (Route.split 2 2 6 7 0 1 1 1 5 5 1 part279 part33)
private theorem part774 : Route 2 4 13 2 4 9 2 :=
  (Route.bc (Route.split 2 13 2 2 1 1 2 2 1 1 9 (Route.bc part773) (Route.bc part773)))
private theorem part775 : Route 2 7 13 3 7 8 4 :=
  (Route.bc (Route.split 2 13 3 4 1 2 3 4 2 2 8 (Route.bc part772) (Route.bc part774)))
private theorem part776 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part279) (Route.bc part279)))
private theorem part777 : Route 2 4 13 1 4 10 3 :=
  (Route.split 2 4 6 7 0 1 2 2 5 5 3 part776 part345)
private theorem part778 : Route 2 8 13 3 8 8 5 :=
  (Route.bc (Route.split 2 13 4 4 2 1 4 4 2 3 8 (Route.bc part774) (Route.bc part777)))
private theorem part779 : Route 2 13 15 6 15 9 5 :=
  (Route.split 2 13 7 8 3 3 7 8 4 5 5 (Route.bc part775) (Route.bc part778))
private theorem part780 : Route 4 13 15 12 9 18 10 :=
  (Route.ab (Route.bc (Route.split 13 15 2 2 6 6 9 9 5 5 9 (Route.bc (Route.ab part779)) (Route.bc (Route.ab part779)))))
private theorem part781 : Route 4 5 15 3 4 29 5 :=
  (Route.split 4 5 7 8 1 2 2 2 14 15 5 part711 part552)
private theorem part782 : Route 4 4 15 3 4 29 3 :=
  (Route.split 4 4 7 8 1 2 2 2 14 15 3 part402 part453)
private theorem part783 : Route 4 8 15 6 8 26 6 :=
  (Route.bc (Route.split 4 15 4 4 3 3 4 4 3 3 26 (Route.bc part782) (Route.bc part782)))
private theorem part784 : Route 4 13 15 9 12 23 11 :=
  (Route.bc (Route.split 4 15 5 8 3 6 4 8 5 6 23 (Route.bc part781) (Route.bc part783)))
private theorem part785 : Route 8 13 15 21 0 41 21 :=
  (Route.ab (Route.bc (Route.split 13 15 4 4 12 9 18 23 10 11 0 (Route.bc (Route.ab part780)) (Route.bc (Route.ab part784)))))
private theorem part786 : Route 2 4 7 0 11 0 5 :=
  (Route.split 2 4 3 4 0 0 5 6 0 0 5 (Route.bc part325) part64)
private theorem part787 : Route 4 4 7 1 1 10 8 :=
  (Route.bc (Route.split 4 7 2 2 0 1 0 1 5 3 10 (Route.bc (Route.ab part786)) (Route.bc (Route.ab part187))))
private theorem part788 : Route 4 7 8 3 3 14 8 :=
  (Route.split 4 7 4 4 2 1 2 1 6 8 8 (Route.bc part188) (Route.bc part787))
private theorem part789 : Route 4 8 13 6 6 14 11 :=
  (Route.split 4 8 6 7 3 3 3 3 6 8 11 (Route.bc part545) (Route.bc part788))
private theorem part790 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 1 0 2 2 3 4 4 (Route.bc part280) (Route.bc part776))
private theorem part791 : Route 1 2 7 1 5 1 0 :=
  (Route.split 1 2 3 4 1 0 2 3 0 1 0 part9 part36)
private theorem part792 : Route 2 2 7 1 2 5 1 :=
  (Route.bc (Route.split 2 7 1 1 0 1 1 1 1 0 5 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part791))))
private theorem part793 : Route 2 4 7 1 3 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 2 2 1 5 (Route.bc part344) (Route.bc part792)))
private theorem part794 : Route 2 7 8 2 5 6 4 :=
  (Route.split 2 7 4 4 1 1 2 3 3 3 4 (Route.bc part345) (Route.bc part793))
private theorem part795 : Route 2 8 13 3 9 8 5 :=
  (Route.split 2 8 6 7 1 2 4 5 4 4 5 (Route.bc part790) (Route.bc part794))
private theorem part796 : Route 4 8 13 6 6 16 10 :=
  (Route.ab (Route.bc (Route.split 8 13 2 2 3 3 8 8 5 5 6 (Route.bc (Route.ab part795)) (Route.bc (Route.ab part795)))))
private theorem part797 : Route 8 8 13 12 0 30 21 :=
  (Route.ab (Route.bc (Route.split 8 13 4 4 6 6 14 16 11 10 0 (Route.bc (Route.ab part789)) (Route.bc (Route.ab part796)))))
private theorem part798 : Route 4 5 8 2 1 14 7 :=
  (Route.split 4 5 4 4 2 0 0 1 6 8 7 (Route.bc part718) (Route.bc part592))
private theorem part799 : Route 4 8 8 4 2 10 12 :=
  (Route.bc (Route.split 4 8 4 4 2 2 1 1 6 6 10 (Route.bc part669) (Route.bc part669)))
private theorem part800 : Route 4 8 13 6 3 17 10 :=
  (Route.split 4 8 5 8 2 4 1 2 7 10 10 (Route.bc part798) part799)
private theorem part801 : Route 4 6 8 2 2 16 7 :=
  (Route.split 4 6 4 4 1 1 1 1 8 8 7 (Route.bc part313) (Route.bc part313))
private theorem part802 : Route 4 4 8 0 2 18 6 :=
  (Route.split 4 4 4 4 0 0 1 1 9 9 6 (Route.bc part360) (Route.bc part360))
private theorem part803 : Route 4 7 8 1 4 17 9 :=
  (Route.bc (Route.split 4 8 3 4 1 0 2 2 3 6 17 (Route.bc (Route.ab part645)) (Route.bc part802)))
private theorem part804 : Route 4 8 13 3 6 16 15 :=
  (Route.split 4 8 6 7 2 1 2 4 7 9 15 (Route.bc part801) (Route.bc part803))
private theorem part805 : Route 8 8 13 9 0 33 25 :=
  (Route.ab (Route.bc (Route.split 8 13 4 4 6 3 17 16 10 15 0 (Route.bc (Route.ab part800)) (Route.bc (Route.ab part804)))))
private theorem part806 : Route 8 13 16 21 0 46 21 :=
  (Route.split 8 13 8 8 12 9 0 0 21 25 21 (Route.bc part797) (Route.bc part805))
private theorem part807 : Route 8 13 31 42 0 87 0 :=
  (Route.split 8 13 15 16 21 21 0 0 41 46 0 part785 part806)
private theorem part808 : Route 8 22 31 71 0 58 0 :=
  (Route.bc (Route.split 8 31 9 13 29 42 0 0 0 0 58 (Route.bc part769) (Route.bc part807)))
private theorem part809 : Route 8 31 40 129 0 0 0 :=
  (Route.split 8 31 18 22 58 71 0 0 0 0 0 (Route.bc part770) (Route.bc part808))
theorem route_8_31_40 : Route 8 31 40 129 0 0 0 := part809
private theorem part810 : Route 4 4 6 0 3 9 8 :=
  (Route.split 4 4 3 3 0 0 1 2 5 4 8 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part644)))
private theorem part811 : Route 4 6 8 1 4 16 8 :=
  (Route.split 4 6 4 4 0 1 3 1 8 8 8 (Route.bc part810) (Route.bc part313))
private theorem part812 : Route 4 8 11 3 6 14 14 :=
  (Route.split 4 8 5 6 2 1 2 4 6 8 14 (Route.bc part552) (Route.bc part811))
private theorem part813 : Route 4 4 4 2 0 5 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 0 0 3 3 5 (Route.bc (Route.ab part389)) (Route.bc (Route.ab part389))))
private theorem part814 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part196)))
private theorem part815 : Route 4 4 8 2 1 14 5 :=
  (Route.split 4 4 4 4 2 0 0 1 6 8 5 (Route.bc part813) (Route.bc part814))
private theorem part816 : Route 4 7 8 4 2 12 8 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 2 2 6 6 4 4 2 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part533)))))
private theorem part817 : Route 4 8 11 6 3 13 10 :=
  (Route.split 4 8 4 7 2 4 1 2 5 8 10 (Route.bc part815) (Route.bc part816))
private theorem part818 : Route 8 8 11 9 0 27 24 :=
  (Route.ab (Route.bc (Route.split 8 11 4 4 3 6 14 13 14 10 0 (Route.bc (Route.ab part812)) (Route.bc (Route.ab part817)))))
private theorem part819 : Route 8 8 20 17 0 48 16 :=
  (Route.split 8 8 9 11 8 9 0 0 21 27 16 part767 part818)
private theorem part820 : Route 8 16 20 34 0 31 32 :=
  (Route.bc (Route.split 8 20 8 8 17 17 0 0 16 16 31 (Route.bc part819) (Route.bc part819)))
private theorem part821 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part383 part305)
private theorem part822 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 0 1 5 4 2 part390 part305)
private theorem part823 : Route 2 4 10 1 2 8 3 :=
  (Route.bc (Route.split 2 10 2 2 1 0 1 1 1 2 8 (Route.bc part821) (Route.bc part822)))
private theorem part824 : Route 4 4 10 2 1 16 6 :=
  (Route.ab (Route.bc (Route.split 4 10 2 2 1 1 8 8 3 3 1 (Route.bc (Route.ab part823)) (Route.bc (Route.ab part823)))))
private theorem part825 : Route 4 4 10 1 2 14 8 :=
  (Route.split 4 4 4 6 0 1 1 1 6 8 8 part360 part313)
private theorem part826 : Route 4 8 10 3 30 0 14 :=
  (Route.bc (Route.split 4 10 4 4 2 1 16 14 6 8 0 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part825))))
private theorem part827 : Route 4 5 8 2 14 15 0 :=
  (Route.split 4 5 4 4 1 1 5 9 9 6 0 (Route.bc (Route.ab part652)) (Route.bc (Route.ab part393)))
private theorem part828 : Route 4 8 10 4 28 0 13 :=
  (Route.split 4 8 5 5 2 2 14 14 0 0 13 (Route.bc part827) (Route.bc part827))
private theorem part829 : Route 4 8 20 7 58 0 10 :=
  (Route.split 4 8 10 10 3 4 30 28 0 0 10 part826 part828)
private theorem part830 : Route 8 8 20 14 0 51 20 :=
  (Route.bc (Route.split 8 20 4 4 7 7 0 0 10 10 51 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part829))))
private theorem part831 : Route 8 16 20 31 0 34 36 :=
  (Route.bc (Route.split 8 20 8 8 17 14 0 0 16 20 34 (Route.bc part819) (Route.bc part830)))
private theorem part832 : Route 8 20 32 65 0 68 0 :=
  (Route.split 8 20 16 16 34 31 0 0 32 36 0 (Route.bc part820) (Route.bc part831))
private theorem part833 : Route 4 12 15 9 9 24 9 :=
  (Route.bc (Route.split 4 15 4 8 3 6 3 6 3 6 24 (Route.bc part673) (Route.bc part674)))
private theorem part834 : Route 4 15 21 15 18 16 18 :=
  (Route.split 4 15 9 12 6 9 9 9 7 9 18 (Route.bc part677) (Route.bc part833))
private theorem part835 : Route 4 5 15 4 3 25 5 :=
  (Route.split 4 5 7 8 2 2 2 1 11 14 5 part636 part798)
private theorem part836 : Route 4 10 15 8 6 21 10 :=
  (Route.bc (Route.split 4 15 5 5 4 4 3 3 5 5 21 (Route.bc part835) (Route.bc part835)))
private theorem part837 : Route 2 8 11 2 8 7 6 :=
  (Route.bc (Route.split 2 11 4 4 1 1 4 4 3 3 7 (Route.bc part598) (Route.bc part598)))
private theorem part838 : Route 2 11 15 4 15 11 5 :=
  (Route.split 2 11 7 8 2 2 7 8 5 6 5 (Route.bc part599) (Route.bc part837))
private theorem part839 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 5 6 1 0 0 1 4 5 1 part383 part279)
private theorem part840 : Route 2 4 11 2 2 8 2 :=
  (Route.bc (Route.split 2 11 2 2 1 1 1 1 1 1 8 (Route.bc part839) (Route.bc part839)))
private theorem part841 : Route 2 6 11 3 3 7 3 :=
  (Route.bc (Route.split 2 11 2 4 1 2 1 2 1 2 7 (Route.bc part839) (Route.bc part840)))
private theorem part842 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part732) (Route.bc part733))
private theorem part843 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part842)) (Route.bc (Route.ab (Route.bc part842))))))
private theorem part844 : Route 2 5 9 1 7 7 3 :=
  (Route.split 2 5 4 5 1 0 2 5 3 4 3 (Route.bc part327) part843)
private theorem part845 : Route 2 9 11 3 10 7 5 :=
  (Route.split 2 9 5 6 1 2 7 3 3 4 5 (Route.bc part844) (Route.bc part574))
private theorem part846 : Route 2 11 15 6 13 8 4 :=
  (Route.split 2 11 6 9 3 3 3 10 3 5 4 (Route.bc part841) (Route.bc part845))
private theorem part847 : Route 4 11 15 10 9 19 9 :=
  (Route.ab (Route.bc (Route.split 11 15 2 2 4 6 11 8 5 4 9 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part846)))))
private theorem part848 : Route 4 15 21 18 15 19 11 :=
  (Route.split 4 15 10 11 8 10 6 9 10 9 11 (Route.bc part836) (Route.bc part847))
private theorem part849 : Route 8 15 21 33 0 35 29 :=
  (Route.ab (Route.bc (Route.split 15 21 4 4 15 18 16 19 18 11 0 (Route.bc (Route.ab part834)) (Route.bc (Route.ab part848)))))
private theorem part850 : Route 2 4 10 1 14 2 3 :=
  (Route.split 2 4 5 5 0 1 8 6 1 1 3 part417 part742)
private theorem part851 : Route 4 4 10 2 4 13 6 :=
  (Route.bc (Route.split 4 10 2 2 1 1 2 2 3 3 13 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part850))))
private theorem part852 : Route 4 8 10 3 6 12 14 :=
  (Route.bc (Route.split 4 10 4 4 2 1 4 2 6 8 12 (Route.bc part851) (Route.bc part825)))
private theorem part853 : Route 2 6 8 2 4 6 3 :=
  (Route.split 2 6 4 4 1 1 2 2 3 3 3 (Route.bc part280) (Route.bc part280))
private theorem part854 : Route 4 6 8 4 2 12 6 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 2 2 6 6 3 3 2 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part853)))))
private theorem part855 : Route 4 8 10 6 3 11 10 :=
  (Route.split 4 8 4 6 2 4 1 2 5 6 10 (Route.bc part815) (Route.bc part854))
private theorem part856 : Route 8 8 10 9 0 23 24 :=
  (Route.ab (Route.bc (Route.split 8 10 4 4 3 6 12 11 14 10 0 (Route.bc (Route.ab part852)) (Route.bc (Route.ab part855)))))
private theorem part857 : Route 8 8 21 18 0 50 15 :=
  (Route.split 8 8 10 11 9 9 0 0 23 27 15 part856 part818)
private theorem part858 : Route 1 3 8 0 12 4 0 :=
  (Route.split 1 3 4 4 0 0 6 6 2 2 0 part12 part12)
private theorem part859 : Route 3 3 8 1 9 11 0 :=
  (Route.bc (Route.split 3 8 1 2 0 1 4 5 0 0 11 (Route.bc (Route.ab part858)) (Route.bc (Route.ab part208))))
private theorem part860 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part17)) (Route.bc part18))
private theorem part861 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part860)) (Route.bc (Route.ab (Route.bc part860))))))
private theorem part862 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part861)))
private theorem part863 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part860)))))
private theorem part864 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part863)))
private theorem part865 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 1 0 2 3 6 part862 part864)
private theorem part866 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part731)) (Route.bc (Route.ab part731))))
private theorem part867 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part731)) (Route.bc part866)))
private theorem part868 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part17)) (Route.bc part9))
private theorem part869 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part18) part868)
private theorem part870 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 0 1 12 8 0 0 0 (Route.bc part867) (Route.bc part869))
private theorem part871 : Route 1 2 2 0 4 0 0 :=
  (Route.split 1 2 1 1 0 0 2 2 0 0 0 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part61)))
private theorem part872 : Route 2 2 2 0 0 0 4 :=
  (Route.split 2 2 1 1 0 0 0 0 0 0 4 (Route.bc (Route.ab part871)) (Route.bc (Route.ab part871)))
private theorem part873 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part872) part55)
private theorem part874 : Route 2 4 5 0 14 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 7 7 0 0 3 (Route.bc (Route.ab part873)) (Route.bc (Route.ab part873))))
private theorem part875 : Route 2 5 6 0 21 0 3 :=
  (Route.split 2 5 2 4 0 0 7 14 0 0 3 (Route.bc (Route.ab part873)) (Route.bc part874))
private theorem part876 : Route 3 5 6 1 20 0 3 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 1 0 0 0 0 3 20 (Route.bc (Route.ab part870)) (Route.bc (Route.ab part875)))))
private theorem part877 : Route 3 6 8 1 25 9 0 :=
  (Route.split 3 6 3 5 0 1 5 20 6 3 0 (Route.bc (Route.ab part865)) (Route.bc part876))
private theorem part878 : Route 3 8 9 2 36 0 8 :=
  (Route.split 3 8 3 6 1 1 11 25 0 0 8 (Route.bc (Route.ab part859)) (Route.bc part877))
private theorem part879 : Route 6 8 9 4 34 0 16 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 2 2 0 0 8 8 34 (Route.bc (Route.ab part878)) (Route.bc (Route.ab part878)))))
private theorem part880 : Route 8 9 9 6 0 24 32 :=
  (Route.split 8 9 3 6 2 4 0 0 8 16 32 (Route.bc (Route.ab part878)) (Route.bc (Route.ab part879)))
private theorem part881 : Route 2 4 6 2 8 0 2 :=
  (Route.bc (Route.split 2 6 2 2 1 1 4 4 1 1 0 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part180))))
private theorem part882 : Route 4 5 6 3 1 7 7 :=
  (Route.bc (Route.split 4 6 2 3 2 1 0 1 2 5 7 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part379))))
private theorem part883 : Route 4 6 9 5 2 13 5 :=
  (Route.split 4 6 4 5 2 3 1 1 6 7 5 (Route.bc part380) (Route.bc part882))
private theorem part884 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part524)) part360)
private theorem part885 : Route 4 6 9 2 5 18 6 :=
  (Route.split 4 6 4 5 1 1 2 3 8 10 6 (Route.bc part884) (Route.bc part761))
private theorem part886 : Route 6 8 9 7 31 0 11 :=
  (Route.bc (Route.split 6 9 4 4 5 2 13 18 5 6 0 (Route.bc (Route.ab part883)) (Route.bc (Route.ab part885))))
private theorem part887 : Route 8 9 12 11 0 27 27 :=
  (Route.split 8 9 6 6 7 4 0 0 11 16 27 (Route.bc (Route.ab part886)) (Route.bc (Route.ab part879)))
private theorem part888 : Route 8 9 21 17 0 51 21 :=
  (Route.split 8 9 9 12 6 11 0 0 24 27 21 part880 part887)
private theorem part889 : Route 8 17 21 35 0 33 36 :=
  (Route.bc (Route.split 8 21 8 9 18 17 0 0 15 21 33 (Route.bc part857) (Route.bc part888)))
private theorem part890 : Route 8 21 32 68 0 65 0 :=
  (Route.split 8 21 15 17 33 35 0 0 29 36 0 (Route.bc part849) (Route.bc part889))
private theorem part891 : Route 8 32 41 133 0 0 0 :=
  (Route.split 8 32 20 21 65 68 0 0 0 0 0 (Route.bc part832) (Route.bc part890))
theorem route_8_32_41 : Route 8 32 41 133 0 0 0 := part891
private theorem part892 : Route 8 8 9 8 0 22 24 :=
  (Route.ab (Route.bc (Route.split 8 9 4 4 4 4 11 11 12 12 0 (Route.bc (Route.ab part708)) (Route.bc (Route.ab part708)))))
private theorem part893 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107)))
private theorem part894 : Route 4 4 9 1 0 12 9 :=
  (Route.split 4 4 4 5 0 1 0 0 6 6 9 part893 part370)
private theorem part895 : Route 4 4 5 0 0 10 8 :=
  (Route.bc (Route.split 4 5 2 2 0 0 0 0 4 4 10 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part391))))
private theorem part896 : Route 4 4 9 0 1 17 8 :=
  (Route.split 4 4 4 5 0 0 1 0 7 10 8 part814 part895)
private theorem part897 : Route 4 8 9 1 29 0 17 :=
  (Route.bc (Route.split 4 9 4 4 1 0 12 17 9 8 0 (Route.bc (Route.ab part894)) (Route.bc (Route.ab part896))))
private theorem part898 : Route 4 8 9 4 26 0 12 :=
  (Route.bc (Route.split 4 9 4 4 2 2 13 13 6 6 0 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387))))
private theorem part899 : Route 8 8 9 5 0 25 29 :=
  (Route.bc (Route.split 8 9 4 4 1 4 0 0 17 12 25 (Route.bc (Route.ab part897)) (Route.bc (Route.ab part898))))
private theorem part900 : Route 8 9 16 13 0 53 17 :=
  (Route.split 8 9 8 8 8 5 0 0 24 29 17 (Route.bc part892) (Route.bc part899))
private theorem part901 : Route 8 10 16 18 0 48 14 :=
  (Route.bc (Route.split 8 16 5 5 9 9 0 0 7 7 48 (Route.bc (Route.ab part746)) (Route.bc (Route.ab part746))))
private theorem part902 : Route 8 16 19 31 0 31 35 :=
  (Route.split 8 16 9 10 13 18 0 0 17 14 35 (Route.bc part900) (Route.bc part901))
private theorem part903 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part55) (Route.bc part55))
private theorem part904 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part55) part300)
private theorem part905 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part903 part904)
private theorem part906 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part905)) (Route.bc (Route.ab part905))))
private theorem part907 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part55) part735)
private theorem part908 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part907)) (Route.bc (Route.ab part907))))
private theorem part909 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part367))))
private theorem part910 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part735)) part909)
private theorem part911 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part904)) (Route.bc part910)))
private theorem part912 : Route 3 5 9 3 3 9 4 :=
  (Route.split 3 5 4 5 2 1 0 3 4 5 4 (Route.bc part908) part911)
private theorem part913 : Route 3 9 9 3 5 9 10 :=
  (Route.bc (Route.split 3 9 4 5 0 3 2 3 6 4 9 (Route.bc part906) (Route.bc part912)))
private theorem part914 : Route 1 2 3 0 2 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 1 0 2 (Route.bc part225) (Route.bc part17)))
private theorem part915 : Route 2 2 3 0 2 4 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 1 0 2 (Route.bc (Route.ab part914)) (Route.bc (Route.ab part365)))))
private theorem part916 : Route 2 3 4 0 4 1 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 1 4 (Route.bc part27) (Route.bc part915))
private theorem part917 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part631)))))
private theorem part918 : Route 3 4 4 0 1 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 1 0 4 4 4 (Route.bc (Route.ab part916)) (Route.bc (Route.ab part917))))
private theorem part919 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part917)) (Route.bc part633))
private theorem part920 : Route 3 4 9 1 2 16 3 :=
  (Route.split 3 4 4 5 0 1 1 1 8 8 3 (Route.bc part918) part919)
private theorem part921 : Route 4 5 9 2 23 1 6 :=
  (Route.bc (Route.split 4 9 2 3 1 1 7 16 3 3 1 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part920))))
private theorem part922 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part4)) part861)
private theorem part923 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part17)
private theorem part924 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part923) (Route.bc part923)))
private theorem part925 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part923) (Route.bc part924)))
private theorem part926 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part4)) (Route.bc part735))
private theorem part927 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part925)) (Route.bc (Route.ab part926)))))
private theorem part928 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part922)) (Route.bc part927))
private theorem part929 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part5) (Route.bc part860))
private theorem part930 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part929)) (Route.bc (Route.ab part929)))))
private theorem part931 : Route 3 3 5 1 4 8 0 :=
  (Route.split 3 3 2 3 1 0 2 2 2 6 0 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part862)))
private theorem part932 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab part930)) (Route.bc part931))
private theorem part933 : Route 5 5 6 2 1 15 7 :=
  (Route.split 5 5 3 3 1 1 0 1 8 7 7 (Route.bc (Route.ab part932)) (Route.bc (Route.ab part928)))
private theorem part934 : Route 5 5 9 3 2 22 6 :=
  (Route.split 5 5 3 6 1 2 1 1 7 15 6 (Route.bc (Route.ab part928)) part933)
private theorem part935 : Route 5 9 9 5 3 12 20 :=
  (Route.split 5 9 4 5 2 3 1 2 6 6 20 (Route.bc (Route.ab part921)) (Route.bc part934))
private theorem part936 : Route 8 9 9 8 0 21 30 :=
  (Route.ab (Route.bc (Route.split 9 9 3 5 3 5 9 12 10 20 0 (Route.bc (Route.ab part913)) (Route.bc (Route.ab part935)))))
private theorem part937 : Route 8 9 17 16 0 55 13 :=
  (Route.split 8 9 8 9 8 8 0 0 25 30 13 (Route.bc part767) (Route.bc part936))
private theorem part938 : Route 4 8 10 4 3 11 14 :=
  (Route.split 4 8 4 6 2 2 1 2 4 7 14 (Route.bc part675) (Route.bc part801))
private theorem part939 : Route 4 4 9 1 2 19 5 :=
  (Route.split 4 4 4 5 0 1 1 1 9 10 5 (Route.bc part360) part65)
private theorem part940 : Route 2 4 5 0 11 1 3 :=
  (Route.split 2 4 2 3 0 0 5 6 0 1 3 (Route.bc (Route.ab part63)) (Route.bc part20))
private theorem part941 : Route 4 5 6 1 2 8 10 :=
  (Route.split 4 5 2 4 0 1 1 1 3 5 10 (Route.bc (Route.ab part940)) (Route.bc part65))
private theorem part942 : Route 4 6 9 2 3 18 7 :=
  (Route.split 4 6 4 5 1 1 1 2 8 10 7 (Route.bc part313) (Route.bc part941))
private theorem part943 : Route 4 9 10 3 5 12 17 :=
  (Route.split 4 9 4 6 1 2 2 3 5 7 17 (Route.bc part939) (Route.bc part942))
private theorem part944 : Route 4 10 17 7 8 31 8 :=
  (Route.split 4 10 8 9 4 3 3 5 14 17 8 (Route.bc part938) (Route.bc part943))
private theorem part945 : Route 4 8 10 4 2 14 12 :=
  (Route.bc (Route.split 4 10 4 4 2 2 1 1 6 6 14 (Route.bc part824) (Route.bc part824)))
private theorem part946 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part339 part383)
private theorem part947 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part572)) (Route.bc (Route.ab part946))))
private theorem part948 : Route 1 2 3 0 0 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 1 1 0 (Route.bc part170) (Route.bc part170)))
private theorem part949 : Route 1 3 4 0 0 4 0 :=
  (Route.split 1 3 2 2 0 0 0 0 2 2 0 (Route.bc part948) (Route.bc part948))
private theorem part950 : Route 1 3 9 0 3 8 0 :=
  (Route.split 1 3 4 5 0 0 0 3 4 4 0 part949 part733)
private theorem part951 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part630 part630)
private theorem part952 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part630 part951)
private theorem part953 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part950)) (Route.bc (Route.ab part952))))
private theorem part954 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part947)) (Route.bc (Route.ab part953))))
private theorem part955 : Route 4 9 10 4 5 14 13 :=
  (Route.split 4 9 5 5 1 3 3 2 8 6 13 (Route.bc part954) (Route.bc part740))
private theorem part956 : Route 4 10 17 8 7 25 10 :=
  (Route.split 4 10 8 9 4 4 2 5 12 13 10 (Route.bc part945) (Route.bc part955))
private theorem part957 : Route 8 10 17 15 0 56 18 :=
  (Route.ab (Route.bc (Route.split 10 17 4 4 7 8 31 25 8 10 0 (Route.bc (Route.ab part944)) (Route.bc (Route.ab part956)))))
private theorem part958 : Route 8 17 19 31 0 31 40 :=
  (Route.split 8 17 9 10 16 15 0 0 13 18 40 (Route.bc part937) (Route.bc part957))
private theorem part959 : Route 8 19 33 62 0 75 0 :=
  (Route.split 8 19 16 17 31 31 0 0 35 40 0 (Route.bc part902) (Route.bc part958))
private theorem part960 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part279))))
private theorem part961 : Route 2 4 12 1 18 2 3 :=
  (Route.split 2 4 6 6 0 1 10 8 1 1 3 part960 part311)
private theorem part962 : Route 2 2 12 1 2 9 1 :=
  (Route.split 2 2 6 6 0 1 1 1 5 4 1 part279 part180)
private theorem part963 : Route 2 4 12 2 18 1 2 :=
  (Route.bc (Route.split 2 12 2 2 1 1 9 9 1 1 1 (Route.bc (Route.ab part962)) (Route.bc (Route.ab part962))))
private theorem part964 : Route 2 8 12 3 36 0 5 :=
  (Route.bc (Route.split 2 12 4 4 1 2 18 18 3 2 0 (Route.bc part961) (Route.bc part963)))
private theorem part965 : Route 4 8 12 6 33 0 10 :=
  (Route.ab (Route.bc (Route.split 8 12 2 2 3 3 0 0 5 5 33 (Route.bc (Route.ab part964)) (Route.bc (Route.ab part964)))))
private theorem part966 : Route 4 4 12 2 2 16 7 :=
  (Route.split 4 4 6 6 1 1 1 1 8 8 7 part313 part313)
private theorem part967 : Route 2 2 12 0 2 10 2 :=
  (Route.split 2 2 6 6 0 0 1 1 5 5 2 part279 part279)
private theorem part968 : Route 2 2 6 1 0 5 1 :=
  (Route.split 2 2 3 3 1 0 0 0 2 3 1 part10 part54)
private theorem part969 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 1 0 0 1 5 5 1 part968 part279)
private theorem part970 : Route 2 4 12 1 20 1 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 10 10 2 1 1 (Route.bc (Route.ab part967)) (Route.bc (Route.ab part969))))
private theorem part971 : Route 4 4 12 2 2 19 6 :=
  (Route.bc (Route.split 4 12 2 2 1 1 1 1 3 3 19 (Route.bc (Route.ab part970)) (Route.bc (Route.ab part970))))
private theorem part972 : Route 4 8 12 4 35 0 13 :=
  (Route.bc (Route.split 4 12 4 4 2 2 16 19 7 6 0 (Route.bc (Route.ab part966)) (Route.bc (Route.ab part971))))
private theorem part973 : Route 8 8 12 10 0 29 23 :=
  (Route.bc (Route.split 8 12 4 4 6 4 0 0 10 13 29 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part972))))
private theorem part974 : Route 8 8 23 19 0 56 14 :=
  (Route.split 8 8 11 12 9 10 0 0 27 29 14 part818 part973)
private theorem part975 : Route 8 16 23 38 0 37 28 :=
  (Route.bc (Route.split 8 23 8 8 19 19 0 0 14 14 37 (Route.bc part974) (Route.bc part974)))
private theorem part976 : Route 2 4 9 0 21 1 3 :=
  (Route.split 2 4 4 5 0 0 10 11 0 1 3 part107 part940)
private theorem part977 : Route 2 8 9 1 37 0 6 :=
  (Route.bc (Route.split 2 9 4 4 1 0 16 21 3 3 0 (Route.bc part947) (Route.bc part976)))
private theorem part978 : Route 5 8 9 3 35 0 14 :=
  (Route.ab (Route.bc (Route.split 8 9 2 3 1 2 0 0 6 8 35 (Route.bc (Route.ab part977)) (Route.bc (Route.ab part878)))))
private theorem part979 : Route 8 9 11 7 0 30 31 :=
  (Route.split 8 9 5 6 3 4 0 0 14 16 31 (Route.bc (Route.ab part978)) (Route.bc (Route.ab part879)))
private theorem part980 : Route 8 9 23 18 0 57 20 :=
  (Route.split 8 9 11 12 7 11 0 0 30 27 20 part979 part887)
private theorem part981 : Route 8 17 23 37 0 38 34 :=
  (Route.bc (Route.split 8 23 8 9 19 18 0 0 14 20 38 (Route.bc part974) (Route.bc part980)))
private theorem part982 : Route 8 23 33 75 0 62 0 :=
  (Route.split 8 23 16 17 38 37 0 0 28 34 0 (Route.bc part975) (Route.bc part981))
private theorem part983 : Route 8 33 42 137 0 0 0 :=
  (Route.split 8 33 19 23 62 75 0 0 0 0 0 (Route.bc part959) (Route.bc part982))
theorem route_8_33_42 : Route 8 33 42 137 0 0 0 := part983
private theorem part984 : Route 2 4 8 1 12 1 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 6 6 1 2 1 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part132))))
private theorem part985 : Route 4 4 8 2 2 11 6 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 1 3 3 11 (Route.bc (Route.ab part984)) (Route.bc (Route.ab part984))))
private theorem part986 : Route 4 8 8 4 4 9 12 :=
  (Route.bc (Route.split 4 8 4 4 2 2 2 2 6 6 9 (Route.bc part985) (Route.bc part985)))
private theorem part987 : Route 8 8 8 8 0 18 24 :=
  (Route.ab (Route.bc (Route.split 8 8 4 4 4 4 9 9 12 12 0 (Route.bc (Route.ab part986)) (Route.bc (Route.ab part986)))))
private theorem part988 : Route 4 4 9 1 1 20 5 :=
  (Route.split 4 4 4 5 0 1 0 1 10 10 5 (Route.bc part893) part65)
private theorem part989 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9))))
private theorem part990 : Route 2 3 4 3 0 1 0 :=
  (Route.split 2 3 2 2 1 2 0 0 1 0 0 (Route.bc part10) (Route.bc part989))
private theorem part991 : Route 3 4 4 3 3 0 3 :=
  (Route.bc (Route.split 3 4 2 2 3 0 1 2 0 3 0 (Route.bc (Route.ab part990)) (Route.bc (Route.ab part56))))
private theorem part992 : Route 4 4 5 3 0 8 3 :=
  (Route.split 4 4 2 3 0 3 0 0 5 3 3 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part991)))
private theorem part993 : Route 4 4 9 3 0 18 3 :=
  (Route.split 4 4 4 5 0 3 0 0 10 8 3 (Route.bc part893) part992)
private theorem part994 : Route 4 8 9 4 1 17 8 :=
  (Route.bc (Route.split 4 9 4 4 1 3 1 0 5 3 17 (Route.bc part988) (Route.bc part993)))
private theorem part995 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part340))))
private theorem part996 : Route 4 4 8 0 2 14 8 :=
  (Route.bc (Route.split 4 8 2 2 0 0 1 1 4 4 14 (Route.bc (Route.ab part995)) (Route.bc (Route.ab part995))))
private theorem part997 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part753 part30)
private theorem part998 : Route 4 5 8 1 2 13 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 1 4 5 13 (Route.bc (Route.ab part995)) (Route.bc (Route.ab part997))))
private theorem part999 : Route 4 8 9 1 4 17 13 :=
  (Route.split 4 8 4 5 0 1 2 2 8 9 13 (Route.bc part996) (Route.bc part998))
private theorem part1000 : Route 8 8 9 5 0 34 21 :=
  (Route.ab (Route.bc (Route.split 8 9 4 4 4 1 17 17 8 13 0 (Route.bc (Route.ab part994)) (Route.bc (Route.ab part999)))))
private theorem part1001 : Route 8 8 17 13 0 58 13 :=
  (Route.split 8 8 8 9 8 5 0 0 24 34 13 (Route.bc part987) part1000)
private theorem part1002 : Route 8 17 18 28 0 31 43 :=
  (Route.split 8 17 8 10 13 15 0 0 13 18 43 (Route.bc part1001) (Route.bc part957))
private theorem part1003 : Route 8 9 17 14 0 56 16 :=
  (Route.split 8 9 8 9 8 6 0 0 24 32 16 (Route.bc part892) (Route.bc part880))
private theorem part1004 : Route 8 9 17 17 0 53 12 :=
  (Route.split 8 9 8 9 8 9 0 0 25 28 12 (Route.bc part767) (Route.bc part765))
private theorem part1005 : Route 8 17 18 31 0 28 39 :=
  (Route.split 8 17 9 9 14 17 0 0 16 12 39 (Route.bc part1003) (Route.bc part1004))
private theorem part1006 : Route 8 18 34 59 0 82 0 :=
  (Route.split 8 18 17 17 28 31 0 0 43 39 0 (Route.bc part1002) (Route.bc part1005))
private theorem part1007 : Route 2 8 13 2 8 9 6 :=
  (Route.bc (Route.split 2 13 4 4 1 1 4 4 3 3 9 (Route.bc part777) (Route.bc part777)))
private theorem part1008 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part340) (Route.bc part341)))
private theorem part1009 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 4 4 1 0 0 2 3 3 2 part57 part81)
private theorem part1010 : Route 2 7 8 2 4 5 5 :=
  (Route.bc (Route.split 2 8 3 4 1 1 2 2 2 3 5 (Route.bc part1009) (Route.bc part341)))
private theorem part1011 : Route 2 8 13 3 7 10 4 :=
  (Route.split 2 8 6 7 1 2 3 4 5 5 4 (Route.bc part1008) (Route.bc part1010))
private theorem part1012 : Route 4 8 13 5 5 19 10 :=
  (Route.ab (Route.bc (Route.split 8 13 2 2 2 3 9 10 6 4 5 (Route.bc (Route.ab part1007)) (Route.bc (Route.ab part1011)))))
private theorem part1013 : Route 4 7 8 3 3 15 7 :=
  (Route.bc (Route.split 4 8 3 4 1 2 2 1 3 4 15 (Route.bc (Route.ab part645)) (Route.bc part675)))
private theorem part1014 : Route 4 8 13 5 5 14 13 :=
  (Route.split 4 8 6 7 2 3 2 3 7 7 13 (Route.bc part801) (Route.bc part1013))
private theorem part1015 : Route 8 8 13 10 0 33 23 :=
  (Route.ab (Route.bc (Route.split 8 13 4 4 5 5 19 14 10 13 0 (Route.bc (Route.ab part1012)) (Route.bc (Route.ab part1014)))))
private theorem part1016 : Route 8 8 25 20 0 62 13 :=
  (Route.split 8 8 12 13 10 10 0 0 29 33 13 part973 part1015)
private theorem part1017 : Route 8 9 12 10 0 30 27 :=
  (Route.split 8 9 6 6 5 5 0 0 15 15 27 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part764)))
private theorem part1018 : Route 4 4 9 3 1 17 3 :=
  (Route.split 4 4 4 5 2 1 0 1 7 10 3 (Route.bc part475) part65)
private theorem part1019 : Route 4 7 9 5 3 15 5 :=
  (Route.bc (Route.split 4 9 3 4 2 3 2 1 2 3 15 (Route.bc (Route.ab part757)) (Route.bc part1018)))
private theorem part1020 : Route 2 4 7 1 4 6 2 :=
  (Route.split 2 4 3 4 0 1 2 2 3 3 2 (Route.bc part81) (Route.bc part111))
private theorem part1021 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part4 part52)
private theorem part1022 : Route 2 4 7 1 4 4 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 2 2 1 2 4 (Route.bc part1021) (Route.bc part91)))
private theorem part1023 : Route 4 4 7 2 3 10 5 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 6 4 2 3 3 (Route.bc (Route.ab part1020)) (Route.bc (Route.ab part1022)))))
private theorem part1024 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part344))))
private theorem part1025 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part1024)) (Route.bc (Route.ab part136))))
private theorem part1026 : Route 4 7 9 3 5 14 9 :=
  (Route.split 4 7 4 5 2 1 3 2 5 9 9 (Route.bc part1023) (Route.bc part1025))
private theorem part1027 : Route 7 8 9 8 29 0 14 :=
  (Route.bc (Route.split 7 9 4 4 5 3 15 14 5 9 0 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1026))))
private theorem part1028 : Route 8 9 13 13 0 29 24 :=
  (Route.split 8 9 6 7 5 8 0 0 15 14 24 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part1027)))
private theorem part1029 : Route 8 9 25 23 0 59 14 :=
  (Route.split 8 9 12 13 10 13 0 0 30 29 14 part1017 part1028)
private theorem part1030 : Route 8 17 25 43 0 39 27 :=
  (Route.bc (Route.split 8 25 8 9 20 23 0 0 13 14 39 (Route.bc part1016) (Route.bc part1029)))
private theorem part1031 : Route 4 8 9 2 36 0 12 :=
  (Route.ab (Route.bc (Route.split 8 9 2 2 1 1 0 0 6 6 36 (Route.bc (Route.ab part977)) (Route.bc (Route.ab part977)))))
private theorem part1032 : Route 7 8 9 4 34 0 20 :=
  (Route.ab (Route.bc (Route.split 8 9 3 4 2 2 0 0 8 12 34 (Route.bc (Route.ab part878)) (Route.bc (Route.ab part1031)))))
private theorem part1033 : Route 8 9 13 8 0 36 30 :=
  (Route.split 8 9 6 7 4 4 0 0 16 20 30 (Route.bc (Route.ab part879)) (Route.bc (Route.ab part1032)))
private theorem part1034 : Route 8 9 25 19 0 63 19 :=
  (Route.split 8 9 12 13 11 8 0 0 27 36 19 part887 part1033)
private theorem part1035 : Route 8 17 25 39 0 43 32 :=
  (Route.bc (Route.split 8 25 8 9 20 19 0 0 13 19 43 (Route.bc part1016) (Route.bc part1034)))
private theorem part1036 : Route 8 25 34 82 0 59 0 :=
  (Route.split 8 25 17 17 43 39 0 0 27 32 0 (Route.bc part1030) (Route.bc part1035))
private theorem part1037 : Route 8 34 43 141 0 0 0 :=
  (Route.split 8 34 18 25 59 82 0 0 0 0 0 (Route.bc part1006) (Route.bc part1036))
theorem route_8_34_43 : Route 8 34 43 141 0 0 0 := part1037
private theorem part1038 : Route 2 7 10 1 5 9 5 :=
  (Route.split 2 7 4 6 0 1 2 3 4 5 5 (Route.bc part531) (Route.bc part346))
private theorem part1039 : Route 2 7 12 2 6 10 4 :=
  (Route.split 2 7 6 6 1 1 3 3 5 5 4 (Route.bc part346) (Route.bc part346))
private theorem part1040 : Route 2 7 22 3 11 19 3 :=
  (Route.split 2 7 10 12 1 2 5 6 9 10 3 part1038 part1039)
private theorem part1041 : Route 2 3 6 0 2 5 3 :=
  (Route.split 2 3 3 3 0 0 0 2 3 2 3 part74 part539)
private theorem part1042 : Route 2 3 11 1 2 9 2 :=
  (Route.split 2 3 5 6 1 0 0 2 4 5 2 part462 part1041)
private theorem part1043 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part390 part279)
private theorem part1044 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 1 0 1 1 1 2 9 (Route.bc part839) (Route.bc part1043)))
private theorem part1045 : Route 2 7 11 2 4 8 5 :=
  (Route.bc (Route.split 2 11 3 4 1 1 2 2 2 3 8 (Route.bc part1042) (Route.bc part1044)))
private theorem part1046 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part54) part74)
private theorem part1047 : Route 2 3 11 0 3 9 3 :=
  (Route.split 2 3 5 6 0 0 0 3 5 4 3 part1046 part463)
private theorem part1048 : Route 2 7 11 1 7 8 6 :=
  (Route.bc (Route.split 2 11 3 4 0 1 3 4 3 3 8 (Route.bc part1047) (Route.bc part598)))
private theorem part1049 : Route 2 7 22 3 11 16 4 :=
  (Route.split 2 7 11 11 2 1 4 7 8 8 4 part1045 part1048)
private theorem part1050 : Route 4 7 22 6 8 35 7 :=
  (Route.ab (Route.bc (Route.split 7 22 2 2 3 3 19 16 3 4 8 (Route.bc (Route.ab part1040)) (Route.bc (Route.ab part1049)))))
private theorem part1051 : Route 4 7 11 4 3 12 12 :=
  (Route.split 4 7 4 7 1 3 1 2 5 7 12 (Route.bc part605) part616)
private theorem part1052 : Route 4 7 22 8 6 24 8 :=
  (Route.split 4 7 11 11 4 4 3 3 12 12 8 part1051 part1051)
private theorem part1053 : Route 7 8 22 14 59 0 15 :=
  (Route.bc (Route.split 7 22 4 4 6 8 35 24 7 8 0 (Route.bc (Route.ab part1050)) (Route.bc (Route.ab part1052))))
private theorem part1054 : Route 2 7 10 2 5 8 4 :=
  (Route.split 2 7 4 6 1 1 2 3 3 5 4 (Route.bc part345) (Route.bc part346))
private theorem part1055 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 3 0 3 5 3 part301 part1046)
private theorem part1056 : Route 2 4 10 0 4 8 4 :=
  (Route.split 2 4 5 5 0 0 2 2 4 4 4 part437 part437)
private theorem part1057 : Route 2 7 10 0 7 8 7 :=
  (Route.bc (Route.split 2 10 3 4 0 0 3 4 3 4 8 (Route.bc part1055) (Route.bc part1056)))
private theorem part1058 : Route 4 7 10 2 5 16 11 :=
  (Route.ab (Route.bc (Route.split 7 10 2 2 2 0 8 8 4 7 5 (Route.bc (Route.ab part1054)) (Route.bc (Route.ab part1057)))))
private theorem part1059 : Route 2 3 12 0 3 10 3 :=
  (Route.split 2 3 5 7 0 0 0 3 5 5 3 part1046 part75)
private theorem part1060 : Route 2 4 12 1 4 9 3 :=
  (Route.split 2 4 6 6 0 1 2 2 5 4 3 part776 part280)
private theorem part1061 : Route 2 7 12 1 7 9 6 :=
  (Route.bc (Route.split 2 12 3 4 0 1 3 4 3 3 9 (Route.bc part1059) (Route.bc part1060)))
private theorem part1062 : Route 4 7 12 3 5 19 10 :=
  (Route.ab (Route.bc (Route.split 7 12 2 2 1 2 9 10 6 4 5 (Route.bc (Route.ab part1061)) (Route.bc (Route.ab part1039)))))
private theorem part1063 : Route 4 7 22 5 10 35 8 :=
  (Route.split 4 7 10 12 2 3 5 5 16 19 8 part1058 part1062)
private theorem part1064 : Route 4 4 7 3 0 13 3 :=
  (Route.split 4 4 2 5 0 3 0 0 5 8 3 (Route.bc (Route.ab part64)) part992)
private theorem part1065 : Route 4 7 7 5 1 5 11 :=
  (Route.split 4 7 3 4 2 3 1 0 2 3 11 (Route.bc (Route.ab part607)) (Route.bc part1064))
private theorem part1066 : Route 4 7 11 6 2 10 10 :=
  (Route.split 4 7 4 7 1 5 1 1 5 5 10 (Route.bc part605) part1065)
private theorem part1067 : Route 4 7 22 10 5 22 6 :=
  (Route.split 4 7 11 11 6 4 2 3 10 12 6 part1066 part1051)
private theorem part1068 : Route 7 8 22 15 57 0 14 :=
  (Route.bc (Route.split 7 22 4 4 5 10 35 22 8 6 0 (Route.bc (Route.ab part1063)) (Route.bc (Route.ab part1067))))
private theorem part1069 : Route 7 8 44 29 116 0 0 :=
  (Route.split 7 8 22 22 14 15 59 57 0 0 0 part1053 part1068)
private theorem part1070 : Route 8 14 44 58 0 87 0 :=
  (Route.bc (Route.split 8 44 7 7 29 29 0 0 0 0 87 (Route.bc (Route.ab part1069)) (Route.bc (Route.ab part1069))))
private theorem part1071 : Route 4 5 8 2 19 11 0 :=
  (Route.split 4 5 4 4 1 1 10 9 5 6 0 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part393)))
private theorem part1072 : Route 2 3 8 1 8 7 0 :=
  (Route.split 2 3 4 4 0 1 4 4 4 3 0 part101 part11)
private theorem part1073 : Route 3 3 8 1 8 12 0 :=
  (Route.split 3 3 3 5 0 1 3 5 5 7 0 (Route.bc (Route.ab part630)) part927)
private theorem part1074 : Route 3 5 8 2 19 7 0 :=
  (Route.bc (Route.split 3 8 2 3 1 1 7 12 0 0 7 (Route.bc (Route.ab part1072)) (Route.bc (Route.ab part1073))))
private theorem part1075 : Route 2 2 4 0 4 4 0 :=
  (Route.split 2 2 2 2 0 0 2 2 2 2 0 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))
private theorem part1076 : Route 2 2 8 0 7 9 0 :=
  (Route.split 2 2 4 4 0 0 3 4 5 4 0 part63 part1075)
private theorem part1077 : Route 2 4 8 0 14 9 0 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 0 0 9 (Route.bc part1076) (Route.bc part1076)))
private theorem part1078 : Route 2 3 8 0 12 8 0 :=
  (Route.split 2 3 4 4 0 0 6 6 4 4 0 part26 part26)
private theorem part1079 : Route 3 4 8 1 13 11 0 :=
  (Route.bc (Route.split 3 8 2 2 1 0 5 8 0 0 11 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part1078))))
private theorem part1080 : Route 4 5 8 1 20 13 0 :=
  (Route.bc (Route.split 4 8 2 3 0 1 9 11 0 0 13 (Route.bc (Route.ab part1077)) (Route.bc (Route.ab part1079))))
private theorem part1081 : Route 5 7 8 3 20 18 0 :=
  (Route.bc (Route.split 5 8 3 4 2 1 7 13 0 0 18 (Route.bc (Route.ab part1074)) (Route.bc (Route.ab part1080))))
private theorem part1082 : Route 5 8 11 5 31 0 16 :=
  (Route.split 5 8 4 7 2 3 11 20 0 0 16 (Route.bc (Route.ab part1071)) (Route.bc part1081))
private theorem part1083 : Route 8 10 11 10 0 26 32 :=
  (Route.bc (Route.split 8 11 5 5 5 5 0 0 16 16 26 (Route.bc (Route.ab part1082)) (Route.bc (Route.ab part1082))))
private theorem part1084 : Route 4 6 11 4 4 14 8 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 2 2 7 7 4 4 4 (Route.bc (Route.ab part465)) (Route.bc (Route.ab part465)))))
private theorem part1085 : Route 6 8 11 8 28 0 16 :=
  (Route.bc (Route.split 6 11 4 4 4 4 14 14 8 8 0 (Route.bc (Route.ab part1084)) (Route.bc (Route.ab part1084))))
private theorem part1086 : Route 8 11 11 13 0 23 32 :=
  (Route.bc (Route.split 8 11 5 6 5 8 0 0 16 16 23 (Route.bc (Route.ab part1082)) (Route.bc (Route.ab part1085))))
private theorem part1087 : Route 8 11 21 23 0 64 13 :=
  (Route.split 8 11 10 11 10 13 0 0 32 32 13 (Route.bc part1083) (Route.bc part1086))
private theorem part1088 : Route 5 8 11 4 33 0 17 :=
  (Route.split 5 8 4 7 1 3 13 20 0 0 17 (Route.bc (Route.ab part1080)) (Route.bc part1081))
private theorem part1089 : Route 8 10 11 8 0 29 34 :=
  (Route.bc (Route.split 8 11 5 5 4 4 0 0 17 17 29 (Route.bc (Route.ab part1088)) (Route.bc (Route.ab part1088))))
private theorem part1090 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part377))))
private theorem part1091 : Route 2 6 6 2 3 3 4 :=
  (Route.bc (Route.split 2 6 2 4 1 1 1 2 1 3 3 (Route.bc part180) (Route.bc part280)))
private theorem part1092 : Route 4 6 6 4 1 6 8 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 2 2 3 3 4 4 1 (Route.bc (Route.ab part1091)) (Route.bc (Route.ab part1091)))))
private theorem part1093 : Route 4 6 11 5 2 14 7 :=
  (Route.split 4 6 5 6 1 4 1 1 8 6 7 (Route.bc part1090) part1092)
private theorem part1094 : Route 2 6 11 1 6 8 5 :=
  (Route.bc (Route.split 2 11 3 3 1 0 3 3 2 3 8 (Route.bc part464) (Route.bc part1047)))
private theorem part1095 : Route 4 6 11 2 5 16 10 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 1 1 8 8 5 5 5 (Route.bc (Route.ab part1094)) (Route.bc (Route.ab part1094)))))
private theorem part1096 : Route 6 8 11 7 30 0 17 :=
  (Route.bc (Route.split 6 11 4 4 5 2 14 16 7 10 0 (Route.bc (Route.ab part1093)) (Route.bc (Route.ab part1095))))
private theorem part1097 : Route 8 11 11 11 0 26 34 :=
  (Route.bc (Route.split 8 11 5 6 4 7 0 0 17 17 26 (Route.bc (Route.ab part1088)) (Route.bc (Route.ab part1096))))
private theorem part1098 : Route 8 11 21 19 0 68 18 :=
  (Route.split 8 11 10 11 8 11 0 0 34 34 18 (Route.bc part1089) (Route.bc part1097))
private theorem part1099 : Route 8 21 22 42 0 31 45 :=
  (Route.split 8 21 11 11 23 19 0 0 13 18 45 (Route.bc part1087) (Route.bc part1098))
private theorem part1100 : Route 4 4 10 2 2 20 4 :=
  (Route.split 4 4 5 5 1 1 1 1 10 10 4 part65 part65)
private theorem part1101 : Route 4 6 10 3 3 19 6 :=
  (Route.split 4 6 4 6 1 2 1 2 8 11 6 (Route.bc part313) (Route.bc part314))
private theorem part1102 : Route 4 10 10 5 5 10 17 :=
  (Route.split 4 10 4 6 2 3 2 3 4 6 17 (Route.bc part1100) (Route.bc part1101))
private theorem part1103 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part305 part305)
private theorem part1104 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 5 5 0 1 3 0 3 4 2 part301 part462)
private theorem part1105 : Route 2 5 10 1 5 7 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 2 3 2 2 7 (Route.bc part1103) (Route.bc part1104)))
private theorem part1106 : Route 2 5 10 1 5 9 3 :=
  (Route.split 2 5 4 6 0 1 2 3 4 5 3 (Route.bc part437) part434)
private theorem part1107 : Route 4 5 10 2 4 16 7 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 7 9 4 3 4 (Route.bc (Route.ab part1105)) (Route.bc (Route.ab part1106)))))
private theorem part1108 : Route 2 4 10 2 16 0 2 :=
  (Route.split 2 4 5 5 1 1 8 8 0 0 2 part717 part717)
private theorem part1109 : Route 3 4 10 1 17 1 5 :=
  (Route.split 3 4 4 6 0 1 8 9 0 1 5 part753 part379)
private theorem part1110 : Route 4 5 10 3 1 15 7 :=
  (Route.bc (Route.split 4 10 2 3 2 1 0 1 2 5 15 (Route.bc (Route.ab part1108)) (Route.bc (Route.ab part1109))))
private theorem part1111 : Route 4 10 10 5 5 13 14 :=
  (Route.bc (Route.split 4 10 5 5 2 3 4 1 7 7 13 (Route.bc part1107) (Route.bc part1110)))
private theorem part1112 : Route 8 10 10 10 0 23 31 :=
  (Route.ab (Route.bc (Route.split 10 10 4 4 5 5 10 13 17 14 0 (Route.bc (Route.ab part1102)) (Route.bc (Route.ab part1111)))))
private theorem part1113 : Route 4 6 6 0 3 9 13 :=
  (Route.split 4 6 2 4 0 0 1 2 3 6 13 (Route.bc (Route.ab part197)) (Route.bc part198))
private theorem part1114 : Route 2 4 6 1 10 0 3 :=
  (Route.split 2 4 3 3 0 1 6 4 0 0 3 (Route.bc part26) (Route.bc part11))
private theorem part1115 : Route 4 4 6 2 0 9 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 0 0 3 3 9 (Route.bc (Route.ab part1114)) (Route.bc (Route.ab part1114))))
private theorem part1116 : Route 4 6 6 3 0 8 9 :=
  (Route.bc (Route.split 4 6 2 4 1 2 0 0 3 6 8 (Route.bc (Route.ab part1114)) (Route.bc part1115)))
private theorem part1117 : Route 6 6 8 3 17 22 0 :=
  (Route.split 6 6 4 4 0 3 9 8 13 9 0 (Route.bc (Route.ab part1113)) (Route.bc (Route.ab part1116)))
private theorem part1118 : Route 6 6 8 4 15 21 0 :=
  (Route.split 6 6 4 4 2 2 7 8 11 10 0 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part378)))
private theorem part1119 : Route 6 8 12 7 32 0 18 :=
  (Route.split 6 8 6 6 3 4 17 15 0 0 18 (Route.bc part1117) (Route.bc part1118))
private theorem part1120 : Route 8 10 12 13 0 26 28 :=
  (Route.bc (Route.split 8 12 4 6 6 7 0 0 10 18 26 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part1119))))
private theorem part1121 : Route 8 10 22 23 0 49 18 :=
  (Route.split 8 10 10 12 10 13 0 0 23 26 18 part1112 part1120)
private theorem part1122 : Route 4 8 11 6 40 0 6 :=
  (Route.bc (Route.split 4 11 4 4 3 3 20 20 3 3 0 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87))))
private theorem part1123 : Route 4 4 7 1 0 9 9 :=
  (Route.split 4 4 3 4 1 0 0 0 3 6 9 (Route.bc (Route.ab part108)) part893)
private theorem part1124 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75))))
private theorem part1125 : Route 4 7 7 1 3 9 15 :=
  (Route.bc (Route.split 4 7 3 4 0 1 3 0 6 9 9 (Route.bc (Route.ab part1124)) (Route.bc part1123)))
private theorem part1126 : Route 4 7 11 2 3 24 8 :=
  (Route.split 4 7 4 7 1 1 0 3 9 15 8 (Route.bc part1123) (Route.bc part1125))
private theorem part1127 : Route 3 4 11 1 19 1 5 :=
  (Route.split 3 4 4 7 0 1 8 11 0 1 5 part753 part136)
private theorem part1128 : Route 4 4 11 2 1 18 6 :=
  (Route.ab (Route.bc (Route.split 4 11 2 2 1 1 9 9 3 3 1 (Route.bc (Route.ab part1044)) (Route.bc (Route.ab part1044)))))
private theorem part1129 : Route 4 7 11 3 2 17 11 :=
  (Route.bc (Route.split 4 11 3 4 1 2 1 1 5 6 17 (Route.bc (Route.ab part1127)) (Route.bc part1128)))
private theorem part1130 : Route 7 8 11 5 41 0 19 :=
  (Route.bc (Route.split 7 11 4 4 2 3 24 17 8 11 0 (Route.bc (Route.ab part1126)) (Route.bc (Route.ab part1129))))
private theorem part1131 : Route 8 11 11 11 0 25 35 :=
  (Route.split 8 11 4 7 6 5 0 0 6 19 35 (Route.bc (Route.ab part1122)) (Route.bc (Route.ab part1130)))
private theorem part1132 : Route 8 11 22 22 0 50 24 :=
  (Route.split 8 11 11 11 11 11 0 0 25 25 24 part1131 part1131)
private theorem part1133 : Route 8 21 22 45 0 27 42 :=
  (Route.bc (Route.split 8 22 10 11 23 22 0 0 18 24 27 (Route.bc part1121) (Route.bc part1132)))
private theorem part1134 : Route 8 21 44 87 0 58 0 :=
  (Route.split 8 21 22 22 42 45 0 0 31 27 0 part1099 part1133)
private theorem part1135 : Route 8 35 44 145 0 0 0 :=
  (Route.bc (Route.split 8 44 14 21 58 87 0 0 0 0 0 (Route.bc part1070) (Route.bc part1134)))
theorem route_8_35_44 : Route 8 35 44 145 0 0 0 := part1135
private theorem part1136 : Route 4 4 9 2 1 14 6 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 1 1 7 7 3 3 1 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part573)))))
private theorem part1137 : Route 4 7 9 3 2 13 11 :=
  (Route.bc (Route.split 4 9 3 4 1 2 1 1 5 6 13 (Route.bc (Route.ab part754)) (Route.bc part1136)))
private theorem part1138 : Route 3 4 9 1 20 2 3 :=
  (Route.split 3 4 3 6 0 1 7 13 1 1 3 (Route.bc (Route.ab part174)) part109)
private theorem part1139 : Route 4 7 9 2 3 19 8 :=
  (Route.bc (Route.split 4 9 3 4 1 1 2 1 3 5 19 (Route.bc (Route.ab part1138)) (Route.bc part988)))
private theorem part1140 : Route 7 8 9 5 32 0 19 :=
  (Route.bc (Route.split 7 9 4 4 3 2 13 19 11 8 0 (Route.bc (Route.ab part1137)) (Route.bc (Route.ab part1139))))
private theorem part1141 : Route 8 9 16 14 0 39 23 :=
  (Route.split 8 9 7 9 5 9 0 0 19 20 23 (Route.bc (Route.ab part1140)) part765)
private theorem part1142 : Route 8 16 18 28 0 46 25 :=
  (Route.split 8 16 9 9 14 14 0 0 23 23 25 (Route.bc part1141) (Route.bc part1141))
private theorem part1143 : Route 4 8 9 2 2 19 10 :=
  (Route.bc (Route.split 4 9 4 4 1 1 1 1 5 5 19 (Route.bc part988) (Route.bc part988)))
private theorem part1144 : Route 4 4 8 2 1 10 7 :=
  (Route.split 4 4 4 4 2 0 0 1 4 6 7 part475 part360)
private theorem part1145 : Route 4 8 9 4 3 16 8 :=
  (Route.split 4 8 4 5 2 2 1 2 7 9 8 (Route.bc part1144) (Route.bc part66))
private theorem part1146 : Route 4 8 18 6 5 35 6 :=
  (Route.split 4 8 9 9 2 4 2 3 19 16 6 part1143 part1145)
private theorem part1147 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part572) (Route.bc part572)))
private theorem part1148 : Route 2 8 9 1 4 7 7 :=
  (Route.bc (Route.split 2 9 4 4 1 0 2 2 3 4 7 (Route.bc part573) (Route.bc part1147)))
private theorem part1149 : Route 2 8 18 3 8 13 5 :=
  (Route.split 2 8 9 9 2 1 4 4 6 7 5 part575 part1148)
private theorem part1150 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part340) (Route.bc part340)))
private theorem part1151 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 0 1 2 2 4 3 6 (Route.bc part1150) (Route.bc part341)))
private theorem part1152 : Route 2 8 10 1 5 9 6 :=
  (Route.split 2 8 4 6 0 1 2 3 4 5 6 (Route.bc part1150) (Route.bc part1008))
private theorem part1153 : Route 2 8 18 2 9 16 5 :=
  (Route.split 2 8 8 10 1 1 4 5 7 9 5 (Route.bc part1151) part1152)
private theorem part1154 : Route 4 8 18 5 6 29 10 :=
  (Route.ab (Route.bc (Route.split 8 18 2 2 3 2 13 16 5 5 6 (Route.bc (Route.ab part1149)) (Route.bc (Route.ab part1153)))))
private theorem part1155 : Route 8 8 18 11 0 64 16 :=
  (Route.ab (Route.bc (Route.split 8 18 4 4 6 5 35 29 6 10 0 (Route.bc (Route.ab part1146)) (Route.bc (Route.ab part1154)))))
private theorem part1156 : Route 4 4 18 4 3 36 2 :=
  (Route.split 4 4 8 10 2 2 1 2 16 20 2 part675 part1100)
private theorem part1157 : Route 4 4 10 1 2 19 6 :=
  (Route.split 4 4 4 6 0 1 1 1 8 11 6 (Route.bc part814) part272)
private theorem part1158 : Route 4 4 18 3 4 32 4 :=
  (Route.split 4 4 8 10 2 1 2 2 13 19 4 part662 part1157)
private theorem part1159 : Route 4 8 18 7 68 0 6 :=
  (Route.bc (Route.split 4 18 4 4 4 3 36 32 2 4 0 (Route.bc (Route.ab part1156)) (Route.bc (Route.ab part1158))))
private theorem part1160 : Route 8 8 18 14 0 61 12 :=
  (Route.bc (Route.split 8 18 4 4 7 7 0 0 6 6 61 (Route.bc (Route.ab part1159)) (Route.bc (Route.ab part1159))))
private theorem part1161 : Route 8 16 18 25 0 50 28 :=
  (Route.bc (Route.split 8 18 8 8 11 14 0 0 16 12 50 (Route.bc part1155) (Route.bc part1160)))
private theorem part1162 : Route 8 16 36 53 0 96 0 :=
  (Route.split 8 16 18 18 28 25 0 0 46 50 0 part1142 part1161)
private theorem part1163 : Route 4 6 9 3 3 15 7 :=
  (Route.split 4 6 3 6 1 2 1 2 5 10 7 (Route.bc (Route.ab part379)) (Route.bc part378))
private theorem part1164 : Route 6 8 9 6 30 0 14 :=
  (Route.bc (Route.split 6 9 4 4 3 3 15 15 7 7 0 (Route.bc (Route.ab part1163)) (Route.bc (Route.ab part1163))))
private theorem part1165 : Route 4 7 8 4 18 12 0 :=
  (Route.split 4 7 4 4 2 2 9 9 6 6 0 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part188)))
private theorem part1166 : Route 2 7 8 2 20 6 0 :=
  (Route.split 2 7 4 4 1 1 10 10 3 3 0 (Route.bc part187) (Route.bc part187))
private theorem part1167 : Route 3 4 8 2 10 10 0 :=
  (Route.split 3 4 4 4 1 1 5 5 5 5 0 (Route.bc part30) (Route.bc part30))
private theorem part1168 : Route 3 7 8 3 19 9 0 :=
  (Route.bc (Route.split 3 8 3 4 1 2 9 10 0 0 9 (Route.bc part859) (Route.bc part1167)))
private theorem part1169 : Route 5 7 8 5 17 15 0 :=
  (Route.ab (Route.bc (Route.split 7 8 2 3 2 3 6 9 0 0 17 (Route.bc (Route.ab part1166)) (Route.bc (Route.ab part1168)))))
private theorem part1170 : Route 7 8 9 9 27 0 13 :=
  (Route.split 7 8 4 5 4 5 12 15 0 0 13 (Route.bc (Route.ab part1165)) (Route.bc (Route.ab part1169)))
private theorem part1171 : Route 8 9 13 15 0 27 21 :=
  (Route.split 8 9 6 7 6 9 0 0 14 13 21 (Route.bc (Route.ab part1164)) (Route.bc (Route.ab part1170)))
private theorem part1172 : Route 8 13 17 24 0 46 18 :=
  (Route.split 8 13 8 9 9 15 0 0 25 21 18 (Route.bc part805) (Route.bc part1171))
private theorem part1173 : Route 4 7 10 2 2 22 8 :=
  (Route.split 4 7 4 6 1 1 0 2 9 13 8 (Route.bc part1123) (Route.bc part362))
private theorem part1174 : Route 4 7 17 5 4 35 5 :=
  (Route.split 4 7 7 10 3 2 2 2 13 22 5 (Route.bc part616) part1173)
private theorem part1175 : Route 2 3 8 1 0 7 2 :=
  (Route.split 2 3 4 4 1 0 0 0 3 4 2 part57 part347)
private theorem part1176 : Route 2 3 17 1 3 14 2 :=
  (Route.split 2 3 8 9 1 0 0 3 7 7 2 part1175 part493)
private theorem part1177 : Route 2 4 17 1 4 14 3 :=
  (Route.split 2 4 8 9 0 1 2 2 7 7 3 part1150 part573)
private theorem part1178 : Route 2 7 17 2 7 13 5 :=
  (Route.bc (Route.split 2 17 3 4 1 1 3 4 2 3 13 (Route.bc part1176) (Route.bc part1177)))
private theorem part1179 : Route 4 7 17 4 5 26 10 :=
  (Route.ab (Route.bc (Route.split 7 17 2 2 2 2 13 13 5 5 5 (Route.bc (Route.ab part1178)) (Route.bc (Route.ab part1178)))))
private theorem part1180 : Route 7 8 17 9 61 0 15 :=
  (Route.bc (Route.split 7 17 4 4 5 4 35 26 5 10 0 (Route.bc (Route.ab part1174)) (Route.bc (Route.ab part1179))))
private theorem part1181 : Route 8 16 17 23 0 47 31 :=
  (Route.bc (Route.split 8 17 7 9 9 14 0 0 15 16 47 (Route.bc (Route.ab part1180)) (Route.bc part1003)))
private theorem part1182 : Route 8 17 29 47 0 49 23 :=
  (Route.split 8 17 13 16 24 23 0 0 18 31 23 (Route.bc part1172) (Route.bc part1181))
private theorem part1183 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 1 0 5 6 1 part279 part625)
private theorem part1184 : Route 2 4 13 2 2 10 2 :=
  (Route.bc (Route.split 2 13 2 2 1 1 1 1 1 1 10 (Route.bc part1183) (Route.bc part1183)))
private theorem part1185 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 0 1 6 6 2 part270 part344)
private theorem part1186 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 0 1 1 1 2 1 11 (Route.bc part1185) (Route.bc part1183)))
private theorem part1187 : Route 2 8 13 3 4 9 5 :=
  (Route.bc (Route.split 2 13 4 4 2 1 2 2 2 3 9 (Route.bc part1184) (Route.bc part1186)))
private theorem part1188 : Route 2 5 6 1 0 5 4 :=
  (Route.split 2 5 3 3 0 1 0 0 3 2 4 (Route.bc part1046) (Route.bc part462))
private theorem part1189 : Route 2 6 11 2 3 8 4 :=
  (Route.split 2 6 5 6 1 1 0 3 4 4 4 (Route.bc part1188) part461)
private theorem part1190 : Route 2 5 7 0 6 6 4 :=
  (Route.split 2 5 3 4 0 0 4 2 2 4 4 (Route.bc part368) (Route.bc part437))
private theorem part1191 : Route 2 7 11 1 9 9 5 :=
  (Route.split 2 7 5 6 0 1 6 3 4 5 5 (Route.bc part1190) (Route.bc part346))
private theorem part1192 : Route 2 11 13 3 12 9 7 :=
  (Route.split 2 11 6 7 2 1 3 9 4 5 7 (Route.bc part1189) (Route.bc part1191))
private theorem part1193 : Route 2 13 19 6 16 12 6 :=
  (Route.split 2 13 8 11 3 3 4 12 5 7 6 (Route.bc part1187) (Route.bc part1192))
private theorem part1194 : Route 4 13 19 12 10 24 12 :=
  (Route.ab (Route.bc (Route.split 13 19 2 2 6 6 12 12 6 6 10 (Route.bc (Route.ab part1193)) (Route.bc (Route.ab part1193)))))
private theorem part1195 : Route 4 4 11 1 2 24 5 :=
  (Route.split 4 4 5 6 1 0 1 1 10 14 5 part65 part361)
private theorem part1196 : Route 4 5 11 3 3 22 4 :=
  (Route.split 4 5 4 7 1 2 0 3 9 13 4 (Route.bc part370) part371)
private theorem part1197 : Route 4 9 11 4 5 21 9 :=
  (Route.bc (Route.split 4 11 4 5 1 3 2 3 5 4 21 (Route.bc part1195) (Route.bc part1196)))
private theorem part1198 : Route 4 11 13 5 7 14 20 :=
  (Route.split 4 11 4 9 1 4 2 5 5 9 20 (Route.bc part1195) (Route.bc part1197))
private theorem part1199 : Route 4 13 19 10 12 33 9 :=
  (Route.split 4 13 8 11 5 5 5 7 13 20 9 (Route.bc part1014) (Route.bc part1198))
private theorem part1200 : Route 8 13 19 22 0 57 21 :=
  (Route.ab (Route.bc (Route.split 13 19 4 4 12 10 24 33 12 9 0 (Route.bc (Route.ab part1194)) (Route.bc (Route.ab part1199)))))
private theorem part1201 : Route 7 8 10 6 36 0 17 :=
  (Route.split 7 8 5 5 3 3 18 18 0 0 17 (Route.bc (Route.ab part1081)) (Route.bc (Route.ab part1081)))
private theorem part1202 : Route 4 9 10 5 2 13 13 :=
  (Route.bc (Route.split 4 10 4 5 2 3 1 1 6 7 13 (Route.bc part824) (Route.bc part1110)))
private theorem part1203 : Route 4 4 9 1 1 11 9 :=
  (Route.split 4 4 4 5 0 1 1 0 5 6 9 part522 part370)
private theorem part1204 : Route 4 5 6 1 3 13 5 :=
  (Route.bc (Route.split 4 6 2 3 0 1 2 1 2 3 13 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part109))))
private theorem part1205 : Route 4 6 9 1 4 11 13 :=
  (Route.split 4 6 4 5 0 1 1 3 6 5 13 (Route.bc part361) (Route.bc part1204))
private theorem part1206 : Route 4 9 10 2 5 22 10 :=
  (Route.split 4 9 4 6 1 1 1 4 9 13 10 (Route.bc part1203) (Route.bc part1205))
private theorem part1207 : Route 8 9 10 7 0 35 23 :=
  (Route.ab (Route.bc (Route.split 9 10 4 4 5 2 13 22 13 10 0 (Route.bc (Route.ab part1202)) (Route.bc (Route.ab part1206)))))
private theorem part1208 : Route 8 10 16 13 0 40 29 :=
  (Route.split 8 10 7 9 6 7 0 0 17 23 29 (Route.bc (Route.ab part1201)) (Route.bc part1207))
private theorem part1209 : Route 8 16 19 27 0 52 26 :=
  (Route.split 8 16 9 10 14 13 0 0 23 29 26 (Route.bc part1141) (Route.bc part1208))
private theorem part1210 : Route 8 19 29 49 0 47 30 :=
  (Route.split 8 19 13 16 22 27 0 0 21 26 30 (Route.bc part1200) (Route.bc part1209))
private theorem part1211 : Route 8 29 36 96 0 53 0 :=
  (Route.split 8 29 17 19 47 49 0 0 23 30 0 (Route.bc part1182) (Route.bc part1210))
private theorem part1212 : Route 8 36 45 149 0 0 0 :=
  (Route.split 8 36 16 29 53 96 0 0 0 0 0 (Route.bc part1162) (Route.bc part1211))
theorem route_8_36_45 : Route 8 36 45 149 0 0 0 := part1212
private theorem part1213 : Route 3 6 8 2 22 8 0 :=
  (Route.bc (Route.split 3 8 3 3 1 1 11 11 0 0 8 (Route.bc (Route.ab part859)) (Route.bc (Route.ab part859))))
private theorem part1214 : Route 3 8 9 3 33 0 7 :=
  (Route.split 3 8 3 6 1 2 11 22 0 0 7 (Route.bc (Route.ab part859)) (Route.bc part1213))
private theorem part1215 : Route 3 8 18 5 69 0 5 :=
  (Route.split 3 8 9 9 2 3 36 33 0 0 5 part878 part1214)
private theorem part1216 : Route 3 4 10 2 19 1 3 :=
  (Route.split 3 4 4 6 1 1 8 11 0 1 3 part403 part377)
private theorem part1217 : Route 3 4 10 1 19 2 4 :=
  (Route.split 3 4 4 6 0 1 8 11 1 1 4 part376 part377)
private theorem part1218 : Route 3 8 10 3 38 0 7 :=
  (Route.bc (Route.split 3 10 4 4 2 1 19 19 3 4 0 (Route.bc part1216) (Route.bc part1217)))
private theorem part1219 : Route 3 8 19 5 74 0 5 :=
  (Route.split 3 8 9 10 2 3 36 38 0 0 5 part878 part1218)
private theorem part1220 : Route 3 8 37 10 143 0 0 :=
  (Route.split 3 8 18 19 5 5 69 74 0 0 0 part1215 part1219)
private theorem part1221 : Route 8 11 16 15 0 51 22 :=
  (Route.split 8 11 6 10 7 8 0 0 17 34 22 (Route.bc (Route.ab part1096)) (Route.bc part1089))
private theorem part1222 : Route 8 16 21 33 0 36 33 :=
  (Route.split 8 16 10 11 18 15 0 0 14 22 33 (Route.bc part901) (Route.bc part1221))
private theorem part1223 : Route 8 16 22 30 0 44 36 :=
  (Route.split 8 16 11 11 15 15 0 0 22 22 36 (Route.bc part1221) (Route.bc part1221))
private theorem part1224 : Route 8 16 43 63 0 80 3 :=
  (Route.split 8 16 21 22 33 30 0 0 36 44 3 part1222 part1223)
private theorem part1225 : Route 2 2 21 1 2 18 1 :=
  (Route.split 2 2 10 11 0 1 1 1 9 9 1 part822 part839)
private theorem part1226 : Route 2 3 9 1 0 8 2 :=
  (Route.split 2 3 4 5 0 1 0 0 4 4 2 part347 part462)
private theorem part1227 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 0 1 3 0 4 5 2 part463 part771)
private theorem part1228 : Route 2 3 21 2 3 17 1 :=
  (Route.split 2 3 9 12 1 1 0 3 8 9 1 part1226 part1227)
private theorem part1229 : Route 2 5 21 3 5 16 2 :=
  (Route.bc (Route.split 2 21 2 3 1 2 2 3 1 1 16 (Route.bc part1225) (Route.bc part1228)))
private theorem part1230 : Route 1 5 6 0 12 0 3 :=
  (Route.split 1 5 3 3 0 0 6 6 0 0 3 (Route.bc part925) (Route.bc part925))
private theorem part1231 : Route 2 2 20 0 2 18 2 :=
  (Route.split 2 2 10 10 0 0 1 1 9 9 2 part822 part822)
private theorem part1232 : Route 2 3 10 0 0 10 3 :=
  (Route.split 2 3 5 5 0 0 0 0 5 5 3 part1046 part1046)
private theorem part1233 : Route 2 3 20 0 3 18 3 :=
  (Route.split 2 3 10 10 0 0 0 3 10 8 3 part1232 part1055)
private theorem part1234 : Route 2 5 20 0 5 18 5 :=
  (Route.bc (Route.split 2 20 2 3 0 0 2 3 2 3 18 (Route.bc part1231) (Route.bc part1233)))
private theorem part1235 : Route 4 5 8 2 0 18 5 :=
  (Route.split 4 5 4 4 1 1 0 0 9 9 5 (Route.bc part370) (Route.bc part370))
private theorem part1236 : Route 4 5 12 3 0 27 4 :=
  (Route.split 4 5 4 8 1 2 0 0 9 18 4 (Route.bc part370) part1235)
private theorem part1237 : Route 4 5 20 5 0 45 2 :=
  (Route.split 4 5 8 12 2 3 0 0 18 27 2 part1235 part1236)
private theorem part1238 : Route 5 6 20 5 63 0 7 :=
  (Route.bc (Route.split 5 20 2 4 0 5 18 45 5 2 0 (Route.bc (Route.ab part1234)) (Route.bc (Route.ab part1237))))
private theorem part1239 : Route 5 6 21 5 63 3 7 :=
  (Route.split 5 6 1 20 0 5 0 63 3 0 7 (Route.bc (Route.ab part1230)) part1238)
private theorem part1240 : Route 5 8 21 8 79 0 9 :=
  (Route.bc (Route.split 5 21 2 6 3 5 16 63 2 7 0 (Route.bc (Route.ab part1229)) (Route.bc part1239)))
private theorem part1241 : Route 8 10 21 16 0 71 18 :=
  (Route.bc (Route.split 8 21 5 5 8 8 0 0 9 9 71 (Route.bc (Route.ab part1240)) (Route.bc (Route.ab part1240))))
private theorem part1242 : Route 8 21 21 35 0 36 52 :=
  (Route.split 8 21 10 11 16 19 0 0 18 18 52 (Route.bc part1241) (Route.bc part1098))
private theorem part1243 : Route 8 21 43 80 0 63 7 :=
  (Route.split 8 21 21 22 35 45 0 0 36 27 7 part1242 part1133)
private theorem part1244 : Route 8 37 43 143 0 0 10 :=
  (Route.bc (Route.split 8 43 16 21 63 80 0 0 3 7 0 (Route.bc part1224) (Route.bc part1243)))
private theorem part1245 : Route 8 37 46 153 0 0 0 :=
  (Route.split 8 37 3 43 10 143 0 0 0 0 0 (Route.bc (Route.ab part1220)) part1244)
theorem route_8_37_46 : Route 8 37 46 153 0 0 0 := part1245

end RectangularH3.SplitRoute26
