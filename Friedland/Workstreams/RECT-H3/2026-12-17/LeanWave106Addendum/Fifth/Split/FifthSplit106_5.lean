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
private theorem part3 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part4 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part5 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part6 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part7 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part8 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part7)
private theorem part9 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part8) (Route.bc part1))
private theorem part10 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part6)))
private theorem part11 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part6)) (Route.ab part10))
private theorem part12 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part5)) (Route.bc part11))
private theorem part13 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part4)) part12)
private theorem part14 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part15 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part16 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part15)) part1)
private theorem part17 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part16) (Route.bc part2)))
private theorem part18 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part17)) (Route.bc part14))
private theorem part19 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part14) part18)
private theorem part20 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part19))))
private theorem part21 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part14) (Route.bc part14))
private theorem part22 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part14) part21)
private theorem part23 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part5))
private theorem part24 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part23)) (Route.bc (Route.ab (Route.bc part23))))))
private theorem part25 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part3))
private theorem part26 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part27 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part24 part26)
private theorem part28 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part27))))
private theorem part29 : Route 3 4 11 1 3 16 4 :=
  (Route.split 3 4 5 6 1 0 1 2 7 9 4 part20 part28)
private theorem part30 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part4)) (Route.bc part11))
private theorem part31 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part30)))
private theorem part32 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part31) part28)
private theorem part33 : Route 3 4 16 1 5 23 4 :=
  (Route.split 3 4 6 10 0 1 2 3 9 14 4 part28 part32)
private theorem part34 : Route 3 4 27 2 8 39 3 :=
  (Route.split 3 4 11 16 1 1 3 5 16 23 3 part29 part33)
private theorem part35 : Route 2 3 6 0 10 0 3 :=
  (Route.split 2 3 3 3 0 0 5 5 0 0 3 part18 part18)
private theorem part36 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part4)) part30)
private theorem part37 : Route 3 4 6 1 1 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 1 0 1 3 1 9 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part36))))
private theorem part38 : Route 3 4 12 1 3 18 4 :=
  (Route.split 3 4 6 6 0 1 2 1 9 9 4 part28 part37)
private theorem part39 : Route 2 3 7 0 11 0 3 :=
  (Route.split 2 3 3 4 0 0 5 6 0 0 3 part18 part21)
private theorem part40 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab (Route.bc part6))))
private theorem part41 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part6)) part40)
private theorem part42 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part41) (Route.bc (Route.ab part4)))
private theorem part43 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part26 part42)
private theorem part44 : Route 3 4 7 0 2 11 5 :=
  (Route.bc (Route.split 3 7 2 2 0 0 0 2 3 2 11 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part43))))
private theorem part45 : Route 3 4 8 2 2 10 3 :=
  (Route.split 3 4 4 4 1 1 1 1 5 5 3 (Route.bc part31) (Route.bc part31))
private theorem part46 : Route 3 4 15 2 4 21 3 :=
  (Route.split 3 4 7 8 0 2 2 2 11 10 3 part44 part45)
private theorem part47 : Route 3 4 27 3 7 39 2 :=
  (Route.split 3 4 12 15 1 2 3 4 18 21 2 part38 part46)
private theorem part48 : Route 4 6 27 5 78 5 5 :=
  (Route.bc (Route.split 4 27 3 3 2 3 39 39 3 2 5 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part47))))
private theorem part49 : Route 6 8 27 10 10 73 10 :=
  (Route.bc (Route.split 6 27 4 4 5 5 5 5 5 5 73 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48))))
private theorem part50 : Route 6 16 27 20 20 63 20 :=
  (Route.bc (Route.split 6 27 8 8 10 10 10 10 10 10 63 (Route.bc part49) (Route.bc part49)))
private theorem part51 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part6)
private theorem part52 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part51)) (Route.bc part14))
private theorem part53 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part14) part52)
private theorem part54 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53))))
private theorem part55 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part5) (Route.bc part5))
private theorem part56 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55)))))
private theorem part57 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part9)
private theorem part58 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part58) (Route.bc part14))
private theorem part60 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part59))))
private theorem part61 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part56)) (Route.bc part60))
private theorem part62 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 0 1 6 8 6 3 1 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part61)))
private theorem part63 : Route 5 6 8 2 18 2 13 :=
  (Route.split 5 6 4 4 1 1 9 9 1 1 13 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62)))
private theorem part64 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 2 3 4 3 0 part4 part14)
private theorem part65 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part40) (Route.ab (Route.bc part40)))
private theorem part66 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part40) part65)
private theorem part67 : Route 2 4 6 0 11 5 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 4 0 1 5 (Route.bc (Route.ab part64)) (Route.bc part66)))
private theorem part68 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 0 1 5 3 2 2 1 (Route.bc part42) (Route.bc part59))
private theorem part69 : Route 2 6 8 1 19 2 4 :=
  (Route.split 2 6 4 4 0 1 11 8 1 1 4 (Route.bc part67) (Route.bc part68))
private theorem part70 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part64) (Route.bc part64)))
private theorem part71 : Route 2 6 8 0 20 0 7 :=
  (Route.split 2 6 4 4 0 0 10 10 0 0 7 (Route.bc part70) (Route.bc part70))
private theorem part72 : Route 4 6 8 1 19 2 11 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 0 2 0 4 7 19 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part71)))))
private theorem part73 : Route 2 2 6 0 6 6 0 :=
  (Route.split 2 2 3 3 0 0 3 3 3 3 0 part14 part14)
private theorem part74 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab part10)) (Route.bc part40))
private theorem part75 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part40) part74)
private theorem part76 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc part73) (Route.bc part75)))
private theorem part77 : Route 4 4 6 1 9 12 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 7 5 0 0 9 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part76)))))
private theorem part78 : Route 4 6 8 2 18 0 11 :=
  (Route.split 4 6 4 4 1 1 9 9 0 0 11 (Route.bc part77) (Route.bc part77))
private theorem part79 : Route 6 8 8 3 2 17 22 :=
  (Route.bc (Route.split 6 8 4 4 1 2 2 0 11 11 17 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part78))))
private theorem part80 : Route 6 8 13 5 4 35 15 :=
  (Route.split 6 8 5 8 2 3 2 2 13 22 15 (Route.bc (Route.ab part63)) (Route.bc part79))
private theorem part81 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51))))
private theorem part82 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part41 part81)
private theorem part83 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part82) (Route.bc part82)))
private theorem part84 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))
private theorem part85 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part84 part40)
private theorem part86 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part81 part85)
private theorem part87 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part58 part85)
private theorem part88 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part86) (Route.bc part87)))
private theorem part89 : Route 2 4 13 1 4 10 3 :=
  (Route.split 2 4 6 7 0 1 2 2 5 5 3 part83 part88)
private theorem part90 : Route 2 2 13 0 2 11 2 :=
  (Route.split 2 2 6 7 0 0 1 1 5 6 2 part82 part86)
private theorem part91 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part51)) (Route.bc part58))
private theorem part92 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part93 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part92)
private theorem part94 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part93) (Route.bc part93)))
private theorem part95 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part93) (Route.bc part94))
private theorem part96 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part95)) (Route.bc (Route.ab (Route.bc part95))))))
private theorem part97 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part91 part96)
private theorem part98 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part81) (Route.bc part14))
private theorem part99 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part96 part98)
private theorem part100 : Route 2 3 13 1 3 10 2 :=
  (Route.split 2 3 6 7 1 0 0 3 5 5 2 part97 part99)
private theorem part101 : Route 2 5 13 1 5 10 4 :=
  (Route.bc (Route.split 2 13 2 3 0 1 2 3 2 2 10 (Route.bc part90) (Route.bc part100)))
private theorem part102 : Route 2 9 13 2 9 9 7 :=
  (Route.bc (Route.split 2 13 4 5 1 1 4 5 3 4 9 (Route.bc part89) (Route.bc part101)))
private theorem part103 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part92) (Route.bc part92))
private theorem part104 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part103)) part14)
private theorem part105 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part104) (Route.bc part104))
private theorem part106 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85))))
private theorem part107 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part106))))
private theorem part108 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part105)) (Route.bc part107))
private theorem part109 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part81)))
private theorem part110 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part30)))
private theorem part111 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 3 4 1 0 1 1 5 9 5 (Route.bc (Route.ab part110)) (Route.bc part107))
private theorem part112 : Route 4 4 13 1 3 28 5 :=
  (Route.split 4 4 6 7 0 1 1 2 14 14 5 part108 part111)
private theorem part113 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part104)))
private theorem part114 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part6 part9)
private theorem part115 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part92 part1)
private theorem part116 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part115))))
private theorem part117 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part114) (Route.bc part116))
private theorem part118 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part113)))))
private theorem part119 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part118)))
private theorem part120 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part92 part2)
private theorem part121 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part120) (Route.bc part120)))
private theorem part122 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part120) (Route.bc part121)))
private theorem part123 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part121) (Route.bc part122))
private theorem part124 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part123)) (Route.bc (Route.ab (Route.bc part123))))))
private theorem part125 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part40 part41)
private theorem part126 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part81) part52)
private theorem part127 : Route 2 5 5 0 5 3 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 2 3 2 3 3 (Route.bc part125) (Route.bc part126)))
private theorem part128 : Route 4 5 5 0 5 7 9 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 4 3 4 5 5 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 4 5 9 1 5 18 6 :=
  (Route.split 4 5 4 5 1 0 0 5 9 9 6 (Route.bc part119) (Route.bc part128))
private theorem part130 : Route 4 5 13 2 5 27 5 :=
  (Route.split 4 5 4 9 1 1 0 5 9 18 5 (Route.bc part119) part129)
private theorem part131 : Route 4 9 13 3 8 26 10 :=
  (Route.bc (Route.split 4 13 4 5 1 2 3 5 5 5 26 (Route.bc part112) (Route.bc part130)))
private theorem part132 : Route 6 9 13 5 6 35 17 :=
  (Route.ab (Route.bc (Route.split 9 13 2 4 2 3 9 26 7 10 6 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part131)))))
private theorem part133 : Route 6 13 17 10 10 32 30 :=
  (Route.split 6 13 8 9 5 5 4 6 15 17 30 (Route.bc part80) (Route.bc part132))
private theorem part134 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part52))))
private theorem part135 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part134) (Route.bc part134))
private theorem part136 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part36)) (Route.bc part135)))
private theorem part137 : Route 3 6 8 1 5 7 9 :=
  (Route.split 3 6 3 5 0 1 2 3 3 4 9 (Route.bc part135) (Route.bc part136))
private theorem part138 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part21)) part31)
private theorem part139 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part42)) (Route.bc part31))
private theorem part140 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part138) (Route.bc part139))
private theorem part141 : Route 6 6 8 3 3 16 15 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 1 2 7 9 9 6 3 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part140)))))
private theorem part142 : Route 3 4 8 0 4 11 5 :=
  (Route.split 3 4 2 6 0 0 2 2 2 9 5 (Route.bc (Route.ab part42)) part28)
private theorem part143 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21)))
private theorem part144 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part143 part31)
private theorem part145 : Route 3 8 8 1 5 10 10 :=
  (Route.split 3 8 4 4 0 1 4 1 5 5 10 (Route.bc part142) (Route.bc part144))
private theorem part146 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))))
private theorem part147 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part52)))
private theorem part148 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part147 part147)
private theorem part149 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))
private theorem part150 : Route 2 3 8 1 13 1 1 :=
  (Route.split 2 3 4 4 0 1 8 5 0 1 1 part149 part30)
private theorem part151 : Route 3 5 8 1 3 13 4 :=
  (Route.bc (Route.split 3 8 2 3 1 0 1 2 1 3 13 (Route.bc (Route.ab part150)) (Route.bc part148)))
private theorem part152 : Route 3 8 8 1 5 7 13 :=
  (Route.split 3 8 3 5 0 1 2 3 3 4 13 (Route.bc part148) (Route.bc part151))
private theorem part153 : Route 6 8 8 2 4 17 23 :=
  (Route.ab (Route.bc (Route.split 8 8 3 3 1 1 10 7 10 13 4 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part152)))))
private theorem part154 : Route 6 8 14 5 7 38 14 :=
  (Route.split 6 8 6 8 3 2 3 4 15 23 14 (Route.bc part141) (Route.bc part153))
private theorem part155 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26)))
private theorem part156 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part56))))
private theorem part157 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part155) (Route.bc part156))
private theorem part158 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part52 part21)
private theorem part159 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part158))))
private theorem part160 : Route 4 6 7 1 21 1 9 :=
  (Route.bc (Route.split 4 7 3 3 1 0 12 9 3 6 1 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part146)) (Route.bc part134))
private theorem part162 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part25)) (Route.bc (Route.ab (Route.bc part25))))))
private theorem part163 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part162)))
private theorem part164 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part26)) part163)
private theorem part165 : Route 3 5 6 0 13 9 1 :=
  (Route.split 3 5 3 3 0 0 9 4 3 6 1 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part164)))
private theorem part166 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part5) part23)
private theorem part167 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part166)))))
private theorem part168 : Route 2 5 6 0 13 7 0 :=
  (Route.split 2 5 3 3 0 0 8 5 3 4 0 (Route.bc part19) (Route.bc part167))
private theorem part169 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part57)) (Route.bc part14))
private theorem part170 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part14) part169)
private theorem part171 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 1 0 6 6 2 3 0 (Route.bc part170) (Route.bc part53))
private theorem part172 : Route 4 5 6 1 12 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 1 7 5 0 0 12 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part171)))))
private theorem part173 : Route 5 6 7 1 21 1 12 :=
  (Route.split 5 6 3 4 0 1 9 12 1 0 12 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part172)))
private theorem part174 : Route 6 7 9 2 2 21 20 :=
  (Route.split 6 7 4 5 1 1 1 1 9 12 20 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part173)))
private theorem part175 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))
private theorem part176 : Route 3 4 6 1 9 7 1 :=
  (Route.split 3 4 3 3 0 1 6 3 3 4 1 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part60)))
private theorem part177 : Route 4 6 7 2 19 1 8 :=
  (Route.split 4 6 3 4 1 1 7 12 1 0 8 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part77)))
private theorem part178 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part3) part25)
private theorem part179 : Route 1 5 6 0 15 3 0 :=
  (Route.split 1 5 3 3 0 0 10 5 1 2 0 (Route.bc part178) (Route.bc part166))
private theorem part180 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part179)))))
private theorem part181 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part52) (Route.bc part169))
private theorem part182 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part134))) (Route.bc (Route.ab part163)))
private theorem part183 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part182))))
private theorem part184 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 6 6 0 1 14 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 5 6 7 2 19 1 11 :=
  (Route.split 5 6 2 5 1 1 5 14 0 1 11 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part184)))
private theorem part186 : Route 6 7 9 4 2 19 17 :=
  (Route.split 6 7 4 5 2 2 1 1 8 11 17 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part185)))
private theorem part187 : Route 6 9 14 6 4 37 17 :=
  (Route.split 6 9 7 7 2 4 2 2 20 17 17 (Route.bc part174) (Route.bc part186))
private theorem part188 : Route 6 14 17 11 11 31 32 :=
  (Route.split 6 14 8 9 5 6 7 4 14 17 32 (Route.bc part154) (Route.bc part187))
private theorem part189 : Route 6 17 27 21 21 62 21 :=
  (Route.split 6 17 13 14 10 11 10 11 30 32 21 (Route.bc part133) (Route.bc part188))
private theorem part190 : Route 6 27 33 41 41 41 42 :=
  (Route.split 6 27 16 17 20 21 20 21 20 21 42 (Route.bc part50) (Route.bc part189))
private theorem part191 : Route 6 27 34 42 42 42 41 :=
  (Route.split 6 27 17 17 21 21 21 21 21 21 41 (Route.bc part189) (Route.bc part189))
private theorem part192 : Route 6 27 67 83 83 83 0 :=
  (Route.split 6 27 33 34 41 42 41 42 41 42 0 part190 part191)
private theorem part193 : Route 6 54 67 166 166 0 0 :=
  (Route.bc (Route.split 6 67 27 27 83 83 83 83 0 0 0 (Route.bc part192) (Route.bc part192)))
private theorem part194 : Route 12 54 67 332 0 0 0 :=
  (Route.ab (Route.bc (Route.split 54 67 6 6 166 166 0 0 0 0 0 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part193)))))
theorem route_12_54_67 : Route 12 54 67 332 0 0 0 := part194
private theorem part195 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 1 5 0 1 0 1 2 8 3 (Route.bc (Route.ab part55)) part61)
private theorem part196 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 10 5 3 1 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part195))))
private theorem part197 : Route 6 6 8 2 2 16 18 :=
  (Route.split 6 6 4 4 1 1 1 1 8 8 18 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196)))
private theorem part198 : Route 4 6 6 1 19 0 9 :=
  (Route.split 4 6 2 4 0 1 7 12 0 0 9 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part77)))
private theorem part199 : Route 6 6 8 2 1 17 18 :=
  (Route.split 6 6 4 4 1 1 0 1 9 8 18 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part196)))
private theorem part200 : Route 6 6 16 4 3 33 16 :=
  (Route.split 6 6 8 8 2 2 2 1 16 17 16 part197 part199)
private theorem part201 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part24))))
private theorem part202 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part169)) part201)
private theorem part203 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part53)) (Route.bc part202)))
private theorem part204 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 2 5 0 1 1 3 3 6 5 (Route.bc (Route.ab part53)) (Route.bc part203))
private theorem part205 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part15)
private theorem part206 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part205))
private theorem part207 : Route 1 2 3 0 2 1 1 :=
  (Route.split 1 2 1 2 0 0 1 1 0 1 1 (Route.bc part1) part206)
private theorem part208 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part3) (Route.bc part207))
private theorem part209 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part21))))
private theorem part210 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part169)) part209)
private theorem part211 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part22)) (Route.bc part210)))
private theorem part212 : Route 3 6 7 1 1 9 8 :=
  (Route.split 3 6 2 5 0 1 0 1 3 6 8 (Route.bc (Route.ab part22)) (Route.bc part211))
private theorem part213 : Route 3 7 11 2 5 13 8 :=
  (Route.split 3 7 5 6 1 1 4 1 5 8 8 (Route.bc part204) (Route.bc part212))
private theorem part214 : Route 3 7 16 3 9 18 7 :=
  (Route.split 3 7 5 11 1 2 4 5 5 13 7 (Route.bc part204) part213)
private theorem part215 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part134) part147)
private theorem part216 : Route 3 5 7 1 3 11 4 :=
  (Route.split 3 5 1 6 0 1 0 3 2 9 4 (Route.bc (Route.ab part166)) part136)
private theorem part217 : Route 3 7 8 1 5 7 11 :=
  (Route.split 3 7 3 5 0 1 2 3 3 4 11 (Route.bc part215) (Route.bc part216))
private theorem part218 : Route 3 7 16 2 10 14 10 :=
  (Route.split 3 7 8 8 1 1 5 5 7 7 10 part217 part217)
private theorem part219 : Route 6 7 16 5 7 32 17 :=
  (Route.ab (Route.bc (Route.split 7 16 3 3 3 2 18 14 7 10 7 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part218)))))
private theorem part220 : Route 6 13 16 9 10 28 33 :=
  (Route.bc (Route.split 6 16 6 7 4 5 3 7 16 17 28 (Route.bc part200) (Route.bc part219)))
private theorem part221 : Route 3 5 7 2 3 7 5 :=
  (Route.split 3 5 2 5 1 1 0 3 2 5 5 (Route.bc (Route.ab part170)) part203)
private theorem part222 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part158)) (Route.bc part221)))
private theorem part223 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 2 7 0 2 1 4 3 8 7 (Route.bc (Route.ab part158)) (Route.bc part222))
private theorem part224 : Route 3 7 11 2 6 14 7 :=
  (Route.split 3 7 2 9 0 2 1 5 3 11 7 (Route.bc (Route.ab part158)) part223)
private theorem part225 : Route 3 7 13 2 7 17 7 :=
  (Route.split 3 7 2 11 0 2 1 6 3 14 7 (Route.bc (Route.ab part158)) part224)
private theorem part226 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part21 part53)
private theorem part227 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 2 5 0 1 3 6 0 0 2 (Route.bc part14) part170)
private theorem part228 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 2 7 0 1 3 9 0 0 2 (Route.bc part14) part227)
private theorem part229 : Route 3 9 9 3 5 9 10 :=
  (Route.split 3 9 2 7 1 2 0 5 2 7 10 (Route.bc (Route.ab part228)) (Route.bc part223))
private theorem part230 : Route 3 9 11 3 6 13 9 :=
  (Route.split 3 9 2 9 0 3 1 5 3 10 9 (Route.bc (Route.ab part226)) (Route.bc part229))
private theorem part231 : Route 3 9 13 3 7 16 9 :=
  (Route.split 3 9 2 11 0 3 1 6 3 13 9 (Route.bc (Route.ab part226)) part230)
private theorem part232 : Route 3 13 16 5 14 16 14 :=
  (Route.split 3 13 7 9 2 3 7 7 7 9 14 (Route.bc part225) (Route.bc part231))
private theorem part233 : Route 6 13 16 10 9 32 28 :=
  (Route.ab (Route.bc (Route.split 13 16 3 3 5 5 16 16 14 14 9 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part232)))))
private theorem part234 : Route 12 13 16 19 0 60 61 :=
  (Route.ab (Route.bc (Route.split 13 16 6 6 9 10 28 32 33 28 0 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part233)))))
private theorem part235 : Route 1 3 4 0 5 0 2 :=
  (Route.split 1 3 2 2 0 0 3 2 0 0 2 (Route.bc part17) (Route.bc part5))
private theorem part236 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part17))
private theorem part237 : Route 1 3 5 0 6 0 2 :=
  (Route.split 1 3 2 3 0 0 2 4 0 0 2 (Route.bc part5) part236)
private theorem part238 : Route 1 3 9 0 11 0 2 :=
  (Route.split 1 3 4 5 0 0 5 6 0 0 2 part235 part237)
private theorem part239 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part31 part54)
private theorem part240 : Route 3 5 9 1 3 10 7 :=
  (Route.bc (Route.split 3 9 1 4 0 1 0 3 2 5 10 (Route.bc (Route.ab part238)) (Route.bc part239)))
private theorem part241 : Route 2 3 4 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235)))))
private theorem part242 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part206)) (Route.bc part40))
private theorem part243 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part242) (Route.bc part14))
private theorem part244 : Route 3 4 4 0 1 5 7 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 1 4 3 5 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part243))))
private theorem part245 : Route 3 4 8 1 2 12 4 :=
  (Route.split 3 4 4 4 1 0 1 1 5 7 4 (Route.bc part31) (Route.bc part244))
private theorem part246 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part18)) part134)
private theorem part247 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 1 4 0 1 2 3 0 1 2 (Route.bc (Route.ab part17)) part59)
private theorem part248 : Route 3 3 5 1 1 5 4 :=
  (Route.bc (Route.split 3 5 1 2 0 1 0 1 2 2 5 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part247))))
private theorem part249 : Route 3 5 5 1 2 5 7 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 1 3 4 5 (Route.bc (Route.ab part53)) (Route.bc part248)))
private theorem part250 : Route 3 5 8 1 3 12 5 :=
  (Route.split 3 5 3 5 0 1 1 2 5 7 5 (Route.bc part246) (Route.bc part249))
private theorem part251 : Route 3 8 9 2 5 9 11 :=
  (Route.split 3 8 4 5 1 1 2 3 4 5 11 (Route.bc part245) (Route.bc part250))
private theorem part252 : Route 3 9 13 3 8 18 8 :=
  (Route.split 3 9 5 8 1 2 3 5 7 11 8 (Route.bc part240) (Route.bc part251))
private theorem part253 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part52 part169)
private theorem part254 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 2 6 0 1 3 6 0 1 2 (Route.bc part14) part253)
private theorem part255 : Route 2 3 9 1 11 1 2 :=
  (Route.split 2 3 1 8 0 1 2 9 0 1 2 (Route.bc (Route.ab part17)) part254)
private theorem part256 : Route 3 4 9 1 2 11 5 :=
  (Route.bc (Route.split 3 9 2 2 0 1 1 1 3 2 11 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part255))))
private theorem part257 : Route 3 3 9 1 3 11 3 :=
  (Route.split 3 3 4 5 0 1 1 2 6 5 3 part209 part202)
private theorem part258 : Route 3 5 9 1 4 11 6 :=
  (Route.bc (Route.split 3 9 2 3 0 1 1 3 3 3 11 (Route.bc (Route.ab part226)) (Route.bc part257)))
private theorem part259 : Route 3 9 9 2 6 10 11 :=
  (Route.bc (Route.split 3 9 4 5 1 1 2 4 5 6 10 (Route.bc part256) (Route.bc part258)))
private theorem part260 : Route 3 9 13 3 8 16 9 :=
  (Route.split 3 9 4 9 1 2 2 6 5 11 9 (Route.bc part256) (Route.bc part259))
private theorem part261 : Route 6 9 13 6 5 34 17 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 3 3 18 16 8 9 5 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part260)))))
private theorem part262 : Route 9 12 13 11 69 0 34 :=
  (Route.bc (Route.split 9 13 6 6 5 6 35 34 17 17 0 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part261))))
private theorem part263 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part81 part81)
private theorem part264 : Route 2 5 6 0 15 0 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 6 9 2 3 0 (Route.bc (Route.ab part263)) (Route.bc part22)))
private theorem part265 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part266 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part265) (Route.bc part265)))
private theorem part267 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part265) (Route.bc part266)))
private theorem part268 : Route 1 4 5 0 8 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 4 4 0 0 3 (Route.bc part266) (Route.bc part266)))
private theorem part269 : Route 1 5 7 0 14 0 3 :=
  (Route.split 1 5 3 4 0 0 6 8 0 0 3 (Route.bc part267) (Route.bc part268))
private theorem part270 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part41 part85)
private theorem part271 : Route 2 5 7 0 5 5 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 2 3 2 3 5 (Route.bc part270) (Route.bc part99)))
private theorem part272 : Route 5 5 7 2 3 12 10 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 0 2 5 7 5 5 3 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part221)))))
private theorem part273 : Route 5 6 7 2 3 12 13 :=
  (Route.bc (Route.split 5 7 1 5 0 2 0 3 3 10 12 (Route.bc (Route.ab part269)) (Route.bc part272)))
private theorem part274 : Route 5 6 9 2 3 17 13 :=
  (Route.split 5 6 2 7 0 2 0 3 5 12 13 (Route.bc (Route.ab part264)) part273)
private theorem part275 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part51) (Route.bc part236))
private theorem part276 : Route 1 5 5 0 11 0 3 :=
  (Route.split 1 5 2 3 0 0 4 7 0 0 3 (Route.bc part266) (Route.bc part275))
private theorem part277 : Route 1 5 9 0 19 0 3 :=
  (Route.split 1 5 4 5 0 0 8 11 0 0 3 (Route.bc part268) part276)
private theorem part278 : Route 5 7 9 2 3 17 16 :=
  (Route.bc (Route.split 5 9 1 6 0 2 0 3 3 13 17 (Route.bc (Route.ab part277)) (Route.bc part274)))
private theorem part279 : Route 5 9 13 4 6 29 15 :=
  (Route.split 5 9 6 7 2 2 3 3 13 16 15 (Route.bc part274) (Route.bc part278))
private theorem part280 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part162)))
private theorem part281 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part282 : Route 1 2 4 0 4 2 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 2 0 0 2 (Route.bc part281) (Route.bc part281)))
private theorem part283 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part282) (Route.bc part282))
private theorem part284 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part65) (Route.bc (Route.ab part104)))
private theorem part285 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part284)))))
private theorem part286 : Route 3 4 7 0 11 11 1 :=
  (Route.split 3 4 3 4 0 0 3 8 6 5 1 (Route.bc (Route.ab part280)) (Route.bc part285))
private theorem part287 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part2 part281)
private theorem part288 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part287) (Route.bc part287)))
private theorem part289 : Route 1 3 7 0 9 4 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 3 6 0 0 4 (Route.bc part287) (Route.bc part288)))
private theorem part290 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part288) (Route.bc part289)))
private theorem part291 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part84 part41)
private theorem part292 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part84)) part14)
private theorem part293 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part41)) (Route.bc part169))
private theorem part294 : Route 2 5 5 1 10 0 4 :=
  (Route.split 2 5 2 3 0 1 5 5 0 0 4 (Route.bc part292) (Route.bc part293))
private theorem part295 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 2 5 0 1 4 10 2 4 0 (Route.bc (Route.ab part291)) (Route.bc part294))
private theorem part296 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part295)))))
private theorem part297 : Route 3 7 9 1 25 1 10 :=
  (Route.split 3 7 4 5 0 1 11 14 1 0 10 (Route.bc part286) (Route.bc part296))
private theorem part298 : Route 6 7 9 2 24 2 20 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 1 1 10 10 24 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part297)))))
private theorem part299 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 1 7 0 1 0 1 1 5 1 (Route.bc (Route.ab part6)) part87)
private theorem part300 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 1 8 0 1 0 1 1 6 1 (Route.bc (Route.ab part6)) part299)
private theorem part301 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part85 part291)
private theorem part302 : Route 2 4 9 1 14 1 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 7 7 1 2 1 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part301))))
private theorem part303 : Route 4 4 9 2 2 13 6 :=
  (Route.bc (Route.split 4 9 2 2 1 1 1 1 3 3 13 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302))))
private theorem part304 : Route 4 7 9 3 23 1 11 :=
  (Route.bc (Route.split 4 9 3 4 1 2 10 13 5 6 1 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 7 7 9 4 2 22 21 :=
  (Route.bc (Route.split 7 9 3 4 1 3 1 1 10 11 22 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part304))))
private theorem part306 : Route 7 9 13 6 4 41 20 :=
  (Route.split 7 9 6 7 2 4 2 2 20 21 20 (Route.bc (Route.ab part298)) (Route.bc part305))
private theorem part307 : Route 9 12 13 10 70 0 35 :=
  (Route.bc (Route.split 9 13 5 7 4 6 29 41 15 20 0 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part306))))
private theorem part308 : Route 12 13 18 21 0 69 59 :=
  (Route.split 12 13 9 9 11 10 0 0 34 35 59 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part307)))
private theorem part309 : Route 12 13 34 40 0 129 40 :=
  (Route.split 12 13 16 18 19 21 0 0 60 69 40 part234 part308)
private theorem part310 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part86) (Route.bc part86)))
private theorem part311 : Route 2 7 8 1 4 7 5 :=
  (Route.split 2 7 4 4 0 1 2 2 4 3 5 (Route.bc part310) (Route.bc part88))
private theorem part312 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part206 part6)
private theorem part313 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part51 part312)
private theorem part314 : Route 2 7 9 1 5 8 5 :=
  (Route.split 2 7 1 8 0 1 1 4 1 7 5 (Route.bc (Route.ab part313)) part311)
private theorem part315 : Route 2 7 17 2 9 15 4 :=
  (Route.split 2 7 8 9 1 1 4 5 7 8 4 part311 part314)
private theorem part316 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part110)))
private theorem part317 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part105)) part316)
private theorem part318 : Route 4 7 8 2 2 10 14 :=
  (Route.split 4 7 4 4 1 1 1 1 5 5 14 (Route.bc part317) (Route.bc part317))
private theorem part319 : Route 3 4 5 0 6 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 3 3 3 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part126))))
private theorem part320 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part40) (Route.bc part40))
private theorem part321 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part115) (Route.bc part115)))
private theorem part322 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part321)))))
private theorem part323 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part322)))
private theorem part324 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part118)))
private theorem part325 : Route 4 5 7 1 4 15 5 :=
  (Route.split 4 5 3 4 0 1 3 1 6 9 5 (Route.bc (Route.ab part319)) (Route.bc part324))
private theorem part326 : Route 4 7 9 2 5 10 14 :=
  (Route.split 4 7 4 5 1 1 1 4 5 5 14 (Route.bc part317) (Route.bc part325))
private theorem part327 : Route 4 7 17 4 7 20 12 :=
  (Route.split 4 7 8 9 2 2 2 5 10 10 12 part318 part326)
private theorem part328 : Route 6 7 17 6 5 35 16 :=
  (Route.ab (Route.bc (Route.split 7 17 2 4 2 4 15 20 4 12 5 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part327)))))
private theorem part329 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part2 (Route.ab part2))
private theorem part330 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part329) (Route.bc part329)))
private theorem part331 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 1 5 0 1 3 12 0 0 5 (Route.bc (Route.ab part330)) (Route.bc part171))
private theorem part332 : Route 2 6 7 1 18 0 5 :=
  (Route.split 2 6 1 6 0 1 3 15 0 0 5 (Route.bc (Route.ab part330)) part331)
private theorem part333 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 1 5 0 1 3 12 0 1 14 (Route.bc (Route.ab part179)) (Route.bc part184))
private theorem part334 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 1 6 0 1 3 15 0 1 14 (Route.bc (Route.ab part179)) part333)
private theorem part335 : Route 6 7 7 2 1 17 19 :=
  (Route.bc (Route.split 6 7 2 5 1 1 0 1 5 14 17 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part334))))
private theorem part336 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part291 part291)
private theorem part337 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 1 4 0 1 0 3 1 1 2 (Route.bc (Route.ab part51)) part59)
private theorem part338 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 1 5 0 1 0 3 1 2 2 (Route.bc (Route.ab part51)) part337)
private theorem part339 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 1 6 0 1 0 3 1 3 2 (Route.bc (Route.ab part51)) part338)
private theorem part340 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 1 7 0 1 0 3 1 4 2 (Route.bc (Route.ab part51)) part339)
private theorem part341 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 1 8 0 1 0 3 1 5 2 (Route.bc (Route.ab part51)) part340)
private theorem part342 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 1 9 0 1 0 3 1 6 2 (Route.bc (Route.ab part51)) part341)
private theorem part343 : Route 2 5 10 1 5 7 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 2 3 2 2 7 (Route.bc part336) (Route.bc part342)))
private theorem part344 : Route 2 7 10 1 7 7 6 :=
  (Route.bc (Route.split 2 10 2 5 0 1 2 5 2 4 7 (Route.bc part336) (Route.bc part343)))
private theorem part345 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part291))))
private theorem part346 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part51) (Route.bc part51))
private theorem part347 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 1 4 0 1 2 5 0 1 5 (Route.bc (Route.ab part346)) part110)
private theorem part348 : Route 4 5 5 1 2 7 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 1 1 4 5 7 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part347))))
private theorem part349 : Route 4 5 7 1 3 13 7 :=
  (Route.split 4 5 2 5 0 1 1 2 4 9 7 (Route.bc (Route.ab part345)) (Route.bc part348))
private theorem part350 : Route 4 7 10 2 6 14 12 :=
  (Route.split 4 7 5 5 1 1 3 3 7 7 12 (Route.bc part349) (Route.bc part349))
private theorem part351 : Route 6 7 10 3 5 21 18 :=
  (Route.ab (Route.bc (Route.split 7 10 2 4 1 2 7 14 6 12 5 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part350)))))
private theorem part352 : Route 6 7 17 5 6 38 16 :=
  (Route.split 6 7 7 10 2 3 1 5 17 21 16 part335 part351)
private theorem part353 : Route 7 12 17 11 73 0 32 :=
  (Route.bc (Route.split 7 17 6 6 6 5 35 38 16 16 0 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part352))))
private theorem part354 : Route 12 14 17 22 0 62 64 :=
  (Route.bc (Route.split 12 17 7 7 11 11 0 0 32 32 62 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part353))))
private theorem part355 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part134))) (Route.bc (Route.ab part134)))
private theorem part356 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part330) (Route.bc part330)))
private theorem part357 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part40) (Route.ab part74))
private theorem part358 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part64)) (Route.bc part357)))
private theorem part359 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part358)))))
private theorem part360 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc part355) (Route.bc part359))
private theorem part361 : Route 3 3 7 1 1 10 3 :=
  (Route.split 3 3 1 6 0 1 0 1 2 8 3 (Route.bc (Route.ab part236)) part210)
private theorem part362 : Route 3 6 7 1 22 1 6 :=
  (Route.bc (Route.split 3 7 3 3 1 0 10 12 3 3 1 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part215))))
private theorem part363 : Route 3 7 12 2 41 13 0 :=
  (Route.split 3 7 6 6 1 1 19 22 7 6 0 (Route.bc part360) (Route.bc part362))
private theorem part364 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part266) (Route.bc part267))
private theorem part365 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part291)) (Route.bc part53)))
private theorem part366 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part365)))))
private theorem part367 : Route 3 5 12 1 24 18 0 :=
  (Route.split 3 5 5 7 0 1 10 14 8 10 0 (Route.bc part366) part296)
private theorem part368 : Route 2 5 8 1 16 7 0 :=
  (Route.split 2 5 3 5 0 1 6 10 3 4 0 (Route.bc part53) (Route.bc part294))
private theorem part369 : Route 2 5 12 1 24 11 0 :=
  (Route.split 2 5 4 8 0 1 8 16 4 7 0 (Route.bc part345) part368)
private theorem part370 : Route 4 5 12 2 23 22 0 :=
  (Route.ab (Route.bc (Route.split 5 12 2 2 1 1 11 11 0 0 23 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part369)))))
private theorem part371 : Route 5 7 12 3 40 22 0 :=
  (Route.bc (Route.split 5 12 3 4 1 2 18 22 0 0 22 (Route.bc (Route.ab part367)) (Route.bc (Route.ab part370))))
private theorem part372 : Route 7 8 12 5 35 38 0 :=
  (Route.bc (Route.split 7 12 3 5 2 3 13 22 0 0 38 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part371))))
private theorem part373 : Route 8 12 14 10 76 0 30 :=
  (Route.split 8 12 7 7 5 5 38 38 0 0 30 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part372)))
private theorem part374 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part85) (Route.bc part85)))
private theorem part375 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part31)))
private theorem part376 : Route 4 5 5 1 12 1 7 :=
  (Route.split 4 5 1 4 0 1 3 9 0 1 7 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part375)))
private theorem part377 : Route 4 5 6 1 15 1 7 :=
  (Route.split 4 5 1 5 0 1 3 12 0 1 7 (Route.bc (Route.ab part268)) part376)
private theorem part378 : Route 4 5 7 1 18 1 7 :=
  (Route.split 4 5 1 6 0 1 3 15 0 1 7 (Route.bc (Route.ab part268)) part377)
private theorem part379 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part41)) part162)
private theorem part380 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part81)) (Route.bc part18))
private theorem part381 : Route 3 4 5 0 8 8 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 5 1 0 8 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part380))))
private theorem part382 : Route 4 5 7 1 17 2 7 :=
  (Route.split 4 5 3 4 0 1 8 9 1 1 7 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part375)))
private theorem part383 : Route 4 5 14 2 35 3 6 :=
  (Route.split 4 5 7 7 1 1 18 17 1 2 6 part378 part382)
private theorem part384 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part51 part51)
private theorem part385 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part384) (Route.bc part384)))
private theorem part386 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part10 part40)
private theorem part387 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part386))))
private theorem part388 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part104)) part387)
private theorem part389 : Route 3 4 6 1 11 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 0 1 2 2 11 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part388)))))
private theorem part390 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 1 3 0 1 0 1 2 4 11 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part389))))
private theorem part391 : Route 4 6 7 1 20 11 1 :=
  (Route.split 4 6 3 4 0 1 9 11 5 6 1 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part390)))
private theorem part392 : Route 1 4 7 0 12 4 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 6 6 0 0 4 (Route.bc part288) (Route.bc part288)))
private theorem part393 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part58)))
private theorem part394 : Route 2 4 4 1 6 0 3 :=
  (Route.split 2 4 1 3 0 1 2 4 0 0 3 (Route.bc (Route.ab part282)) (Route.bc part393))
private theorem part395 : Route 2 4 7 1 11 6 0 :=
  (Route.split 2 4 3 4 0 1 5 6 3 3 0 (Route.bc part243) (Route.bc part394))
private theorem part396 : Route 3 4 7 1 11 10 0 :=
  (Route.ab (Route.bc (Route.split 4 7 1 2 0 1 4 6 0 0 11 (Route.bc (Route.ab part392)) (Route.bc (Route.ab part395)))))
private theorem part397 : Route 4 4 7 1 11 14 0 :=
  (Route.ab (Route.bc (Route.split 4 7 1 3 0 1 4 10 0 0 11 (Route.bc (Route.ab part392)) (Route.bc (Route.ab part396)))))
private theorem part398 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 4 1 (Route.bc (Route.ab part374)) (Route.bc (Route.ab (Route.bc part31))))
private theorem part399 : Route 4 4 7 1 11 12 1 :=
  (Route.split 4 4 2 5 0 1 3 8 4 8 1 (Route.bc (Route.ab part374)) part398)
private theorem part400 : Route 4 7 8 2 26 1 10 :=
  (Route.split 4 7 4 4 1 1 14 12 0 1 10 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part399)))
private theorem part401 : Route 4 7 14 3 46 2 9 :=
  (Route.split 4 7 6 8 1 2 20 26 1 1 9 (Route.bc part391) part400)
private theorem part402 : Route 4 12 14 5 81 0 15 :=
  (Route.bc (Route.split 4 14 5 7 2 3 35 46 6 9 0 (Route.bc part383) (Route.bc part401)))
private theorem part403 : Route 5 12 14 6 80 0 19 :=
  (Route.split 5 12 7 7 3 3 40 40 0 0 19 (Route.bc part371) (Route.bc part371))
private theorem part404 : Route 9 12 14 11 75 0 34 :=
  (Route.ab (Route.bc (Route.split 12 14 4 5 5 6 0 0 15 19 75 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part403)))))
private theorem part405 : Route 12 14 17 21 0 64 65 :=
  (Route.split 12 14 8 9 10 11 0 0 30 34 65 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part404)))
private theorem part406 : Route 12 14 34 43 0 126 43 :=
  (Route.split 12 14 17 17 22 21 0 0 62 64 43 part354 part405)
private theorem part407 : Route 12 27 34 83 0 86 83 :=
  (Route.bc (Route.split 12 34 13 14 40 43 0 0 40 43 86 (Route.bc part309) (Route.bc part406)))
private theorem part408 : Route 12 28 34 86 0 83 86 :=
  (Route.bc (Route.split 12 34 14 14 43 43 0 0 43 43 83 (Route.bc part406) (Route.bc part406)))
private theorem part409 : Route 12 34 55 169 0 169 0 :=
  (Route.split 12 34 27 28 83 86 0 0 83 86 0 (Route.bc part407) (Route.bc part408))
private theorem part410 : Route 12 55 68 338 0 0 0 :=
  (Route.split 12 55 34 34 169 169 0 0 0 0 0 (Route.bc part409) (Route.bc part409))
theorem route_12_55_68 : Route 12 55 68 338 0 0 0 := part410
private theorem part411 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part280)))
private theorem part412 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 2 4 0 0 3 6 1 2 0 (Route.bc part51) part346)
private theorem part413 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part412)))))
private theorem part414 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part242)))
private theorem part415 : Route 2 3 6 1 8 4 0 :=
  (Route.split 2 3 3 3 0 1 5 3 2 2 0 (Route.bc part414) (Route.bc part169))
private theorem part416 : Route 3 4 6 1 10 8 0 :=
  (Route.bc (Route.split 3 6 2 2 0 1 6 4 0 0 8 (Route.bc (Route.ab part413)) (Route.bc (Route.ab part415))))
private theorem part417 : Route 3 6 8 1 20 1 8 :=
  (Route.split 3 6 4 4 0 1 10 10 1 0 8 (Route.bc part411) (Route.bc part416))
private theorem part418 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part84 part84)
private theorem part419 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part418 part85)
private theorem part420 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part419)) (Route.bc (Route.ab part419))))
private theorem part421 : Route 2 6 8 0 21 1 6 :=
  (Route.bc (Route.split 2 8 2 4 0 0 7 14 2 4 1 (Route.bc (Route.ab part419)) (Route.bc part420)))
private theorem part422 : Route 4 6 8 0 21 2 12 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 0 0 1 1 6 6 21 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part421)))))
private theorem part423 : Route 6 7 8 1 3 20 20 :=
  (Route.bc (Route.split 6 8 3 4 1 0 1 2 8 12 20 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part422))))
private theorem part424 : Route 6 7 17 5 5 39 16 :=
  (Route.split 6 7 8 9 1 4 3 2 20 19 16 part423 part186)
private theorem part425 : Route 6 7 8 2 2 18 20 :=
  (Route.split 6 7 4 4 1 1 1 1 9 9 20 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part160)))
private theorem part426 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part247))))
private theorem part427 : Route 3 5 7 1 3 10 5 :=
  (Route.split 3 5 3 4 0 1 1 2 5 5 5 (Route.bc part246) (Route.bc part426))
private theorem part428 : Route 5 6 7 2 20 2 10 :=
  (Route.bc (Route.split 5 7 3 3 1 1 10 10 5 5 2 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part427))))
private theorem part429 : Route 6 7 9 3 3 19 19 :=
  (Route.split 6 7 4 5 1 2 1 2 9 10 19 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part428)))
private theorem part430 : Route 6 7 17 5 5 37 17 :=
  (Route.split 6 7 8 9 2 3 2 3 18 19 17 part425 part429)
private theorem part431 : Route 7 12 17 10 76 0 33 :=
  (Route.bc (Route.split 7 17 6 6 5 5 39 37 16 17 0 (Route.bc (Route.ab part424)) (Route.bc (Route.ab part430))))
private theorem part432 : Route 7 12 34 21 149 0 22 :=
  (Route.split 7 12 17 17 11 10 73 76 0 0 22 part353 part431)
private theorem part433 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part7 part15)
private theorem part434 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part433)
private theorem part435 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part434) (Route.bc part2)))
private theorem part436 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part435)))))
private theorem part437 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part436)))
private theorem part438 : Route 3 3 5 1 1 3 5 :=
  (Route.split 3 3 2 3 1 0 0 1 1 2 5 (Route.bc (Route.ab part437)) part163)
private theorem part439 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part320))))
private theorem part440 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part439)) (Route.bc part147))
private theorem part441 : Route 3 5 7 1 4 12 3 :=
  (Route.split 3 5 3 4 1 0 1 3 5 7 3 (Route.bc part438) (Route.bc part440))
private theorem part442 : Route 3 7 9 2 5 6 11 :=
  (Route.split 3 7 4 5 1 1 1 4 3 3 11 (Route.bc part157) (Route.bc part441))
private theorem part443 : Route 6 7 9 4 3 17 18 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 2 6 11 11 7 3 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part223)))))
private theorem part444 : Route 6 7 18 6 5 38 16 :=
  (Route.split 6 7 9 9 4 2 3 2 17 21 16 part443 part174)
private theorem part445 : Route 3 6 9 0 23 2 9 :=
  (Route.split 3 6 4 5 0 0 10 13 1 1 9 (Route.bc part411) (Route.bc part165))
private theorem part446 : Route 2 4 6 0 12 6 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 0 0 6 (Route.bc part73) (Route.bc part73)))
private theorem part447 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 4 6 0 0 11 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part446))))
private theorem part448 : Route 2 5 6 0 12 6 1 :=
  (Route.split 2 5 3 3 0 0 6 6 3 3 1 (Route.bc part53) (Route.bc part53))
private theorem part449 : Route 4 5 6 0 12 12 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 1 1 12 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part448)))))
private theorem part450 : Route 4 6 9 1 22 2 11 :=
  (Route.split 4 6 4 5 1 0 10 12 0 2 11 (Route.bc part447) (Route.bc part449))
private theorem part451 : Route 6 7 9 1 4 22 20 :=
  (Route.bc (Route.split 6 9 3 4 0 1 2 2 9 11 22 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part450))))
private theorem part452 : Route 6 7 18 5 6 41 16 :=
  (Route.split 6 7 9 9 1 4 4 2 22 19 16 part451 part186)
private theorem part453 : Route 7 12 18 11 79 0 32 :=
  (Route.bc (Route.split 7 18 6 6 6 5 38 41 16 16 0 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 7 12 35 22 152 0 21 :=
  (Route.split 7 12 17 18 11 11 73 79 0 0 21 part353 part453)
private theorem part455 : Route 7 12 69 43 301 0 0 :=
  (Route.split 7 12 34 35 21 22 149 152 0 0 0 part432 part454)
private theorem part456 : Route 12 14 69 86 0 258 0 :=
  (Route.bc (Route.split 12 69 7 7 43 43 0 0 0 0 258 (Route.bc (Route.ab part455)) (Route.bc (Route.ab part455))))
private theorem part457 : Route 12 28 69 172 0 172 0 :=
  (Route.bc (Route.split 12 69 14 14 86 86 0 0 0 0 172 (Route.bc part456) (Route.bc part456)))
private theorem part458 : Route 12 56 69 344 0 0 0 :=
  (Route.bc (Route.split 12 69 28 28 172 172 0 0 0 0 0 (Route.bc part457) (Route.bc part457)))
theorem route_12_56_69 : Route 12 56 69 344 0 0 0 := part458
private theorem part459 : Route 5 6 7 2 21 3 8 :=
  (Route.bc (Route.split 5 7 3 3 1 1 9 12 5 3 3 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part441))))
private theorem part460 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part41) part24)
private theorem part461 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 2 2 3 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part337))))
private theorem part462 : Route 4 5 7 2 3 13 5 :=
  (Route.split 4 5 3 4 1 1 3 0 4 9 5 (Route.bc (Route.ab part461)) (Route.bc part119))
private theorem part463 : Route 5 7 7 3 22 2 10 :=
  (Route.bc (Route.split 5 7 3 4 1 2 9 13 5 5 2 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part462))))
private theorem part464 : Route 5 7 13 5 43 18 0 :=
  (Route.split 5 7 6 7 2 3 21 22 8 10 0 (Route.bc part459) (Route.bc part463))
private theorem part465 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 1 4 0 1 0 1 1 2 1 (Route.bc (Route.ab part6)) part386)
private theorem part466 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 3 3 2 1 1 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part465))))
private theorem part467 : Route 2 5 6 1 9 5 1 :=
  (Route.split 2 5 2 4 0 1 3 6 2 3 1 (Route.bc (Route.ab part125)) (Route.bc part466))
private theorem part468 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part12)) part201)
private theorem part469 : Route 3 4 5 1 3 4 5 :=
  (Route.bc (Route.split 3 5 1 3 0 1 0 3 2 3 4 (Route.bc (Route.ab part166)) (Route.bc part468)))
private theorem part470 : Route 3 5 5 1 3 4 7 :=
  (Route.bc (Route.split 3 5 1 4 0 1 0 3 2 5 4 (Route.bc (Route.ab part166)) (Route.bc part469)))
private theorem part471 : Route 5 5 6 2 8 14 2 :=
  (Route.split 5 5 3 3 1 1 4 4 7 7 2 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part470)))
private theorem part472 : Route 5 6 7 3 19 3 7 :=
  (Route.split 5 6 2 5 1 2 5 14 1 2 7 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part471)))
private theorem part473 : Route 3 3 5 0 2 5 5 :=
  (Route.split 3 3 2 3 0 0 1 1 2 3 5 (Route.bc (Route.ab part414)) part134)
private theorem part474 : Route 3 5 7 1 5 10 4 :=
  (Route.split 3 5 3 4 0 1 2 3 5 5 4 (Route.bc part473) (Route.bc part469))
private theorem part475 : Route 2 4 5 0 4 3 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 2 2 2 2 3 (Route.bc part125) (Route.bc part125)))
private theorem part476 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part58) (Route.bc part242))
private theorem part477 : Route 2 4 5 1 3 4 2 :=
  (Route.split 2 4 2 3 0 1 1 2 2 2 2 (Route.bc part85) (Route.bc part476))
private theorem part478 : Route 4 4 5 1 3 7 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 3 4 4 2 3 (Route.bc (Route.ab part475)) (Route.bc (Route.ab part477)))))
private theorem part479 : Route 4 5 7 2 4 11 6 :=
  (Route.split 4 5 3 4 1 1 1 3 5 6 6 (Route.bc (Route.ab part347)) (Route.bc part478))
private theorem part480 : Route 5 7 7 3 21 3 10 :=
  (Route.bc (Route.split 5 7 3 4 1 2 10 11 4 6 3 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part479))))
private theorem part481 : Route 5 7 13 6 40 17 0 :=
  (Route.split 5 7 6 7 3 3 19 21 7 10 0 (Route.bc part472) (Route.bc part480))
private theorem part482 : Route 5 13 14 11 83 0 12 :=
  (Route.split 5 13 7 7 5 6 43 40 0 0 12 (Route.bc part464) (Route.bc part481))
private theorem part483 : Route 2 3 7 0 10 5 1 :=
  (Route.split 2 3 3 4 0 0 3 7 3 2 1 (Route.bc part52) part439)
private theorem part484 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part30))))
private theorem part485 : Route 3 3 7 1 6 9 1 :=
  (Route.split 3 3 3 4 0 1 3 3 4 5 1 (Route.bc (Route.ab part201)) part484)
private theorem part486 : Route 3 5 7 1 11 9 2 :=
  (Route.bc (Route.split 3 7 2 3 0 1 5 6 1 1 9 (Route.bc (Route.ab part483)) (Route.bc part485)))
private theorem part487 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 1 4 0 0 2 5 0 2 2 (Route.bc (Route.ab part5)) part42)
private theorem part488 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part170))))
private theorem part489 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part115) (Route.bc part321)))
private theorem part490 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part489)))))
private theorem part491 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part41) (Route.bc part11))
private theorem part492 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part491)))
private theorem part493 : Route 4 4 5 1 2 4 9 :=
  (Route.split 4 4 2 3 0 1 1 1 2 2 9 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part492)))
private theorem part494 : Route 4 5 7 2 10 13 1 :=
  (Route.split 4 5 3 4 1 1 6 4 4 9 1 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part493)))
private theorem part495 : Route 5 7 7 3 22 3 9 :=
  (Route.split 5 7 3 4 1 2 9 13 2 1 9 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part494)))
private theorem part496 : Route 5 7 13 6 41 16 0 :=
  (Route.split 5 7 6 7 3 3 19 22 7 9 0 (Route.bc part472) (Route.bc part495))
private theorem part497 : Route 5 13 14 12 82 0 10 :=
  (Route.split 5 13 7 7 6 6 41 41 0 0 10 (Route.bc part496) (Route.bc part496))
private theorem part498 : Route 10 13 14 23 71 0 22 :=
  (Route.ab (Route.bc (Route.split 13 14 5 5 11 12 0 0 12 10 71 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part497)))))
private theorem part499 : Route 5 6 14 5 40 6 5 :=
  (Route.split 5 6 7 7 3 2 19 21 3 3 5 part472 part459)
private theorem part500 : Route 6 10 14 10 12 35 10 :=
  (Route.bc (Route.split 6 14 5 5 5 5 6 6 5 5 35 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part499))))
private theorem part501 : Route 7 7 10 6 5 19 19 :=
  (Route.split 7 7 5 5 3 3 3 2 9 10 19 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part463)))
private theorem part502 : Route 7 10 14 12 10 38 13 :=
  (Route.split 7 10 7 7 6 6 5 5 19 19 13 (Route.bc part501) (Route.bc part501))
private theorem part503 : Route 10 13 14 22 73 0 23 :=
  (Route.bc (Route.split 10 14 6 7 10 12 35 38 10 13 0 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part502))))
private theorem part504 : Route 10 13 28 45 144 0 0 :=
  (Route.split 10 13 14 14 23 22 71 73 0 0 0 part498 part503)
private theorem part505 : Route 13 20 28 90 0 99 0 :=
  (Route.bc (Route.split 13 28 10 10 45 45 0 0 0 0 99 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part504))))
private theorem part506 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part487)) (Route.bc part488))
private theorem part507 : Route 3 6 7 2 5 8 5 :=
  (Route.split 3 6 2 5 1 1 1 4 2 6 5 (Route.bc (Route.ab part253)) (Route.bc part506))
private theorem part508 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part163) part484)
private theorem part509 : Route 3 6 7 1 6 11 4 :=
  (Route.bc (Route.split 3 7 3 3 1 0 4 2 1 3 11 (Route.bc part508) (Route.bc part215)))
private theorem part510 : Route 6 6 7 3 4 19 9 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 1 8 11 5 4 4 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part509)))))
private theorem part511 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part435))
private theorem part512 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part511)) (Route.bc (Route.ab part23)))))
private theorem part513 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part512)) (Route.bc (Route.ab part52)))
private theorem part514 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part134) part513)
private theorem part515 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part93 part115)
private theorem part516 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part515) (Route.bc part515)))
private theorem part517 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part515) (Route.bc part516)))
private theorem part518 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part134 part60)
private theorem part519 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part518))))
private theorem part520 : Route 3 7 7 2 23 1 6 :=
  (Route.bc (Route.split 3 7 3 4 1 1 11 12 2 4 1 (Route.bc (Route.ab part514)) (Route.bc part519)))
private theorem part521 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part207)) (Route.bc part11)))
private theorem part522 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 1 0 1 1 2 3 2 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part52)))
private theorem part523 : Route 3 3 7 1 3 10 2 :=
  (Route.split 3 3 3 4 0 1 1 2 5 5 2 (Route.bc part134) part522)
private theorem part524 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))
private theorem part525 : Route 3 4 4 0 8 2 4 :=
  (Route.split 3 4 2 2 0 0 4 4 1 1 4 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part524)))
private theorem part526 : Route 3 4 7 1 13 3 3 :=
  (Route.split 3 4 3 4 1 0 5 8 1 2 3 (Route.bc (Route.ab part484)) part525)
private theorem part527 : Route 3 7 7 2 23 2 5 :=
  (Route.bc (Route.split 3 7 3 4 1 1 10 13 2 3 2 (Route.bc (Route.ab part523)) (Route.bc part526)))
private theorem part528 : Route 6 7 7 4 21 3 11 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 1 2 6 5 21 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part527)))))
private theorem part529 : Route 6 7 13 7 40 20 0 :=
  (Route.split 6 7 6 7 3 4 19 21 9 11 0 (Route.bc (Route.ab part510)) (Route.bc part528))
private theorem part530 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 1 5 0 0 0 3 1 3 3 (Route.bc (Route.ab part51)) part126)
private theorem part531 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part41 part41)
private theorem part532 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 0 1 1 1 2 1 1 part41 part11)
private theorem part533 : Route 2 4 6 1 4 3 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 2 2 2 1 3 (Route.bc part531) (Route.bc part532)))
private theorem part534 : Route 2 6 7 1 7 6 3 :=
  (Route.split 2 6 3 4 0 1 3 4 3 3 3 (Route.bc part530) (Route.bc part533))
private theorem part535 : Route 4 6 7 2 6 12 6 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 6 6 3 3 6 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part534)))))
private theorem part536 : Route 6 6 7 3 5 18 9 :=
  (Route.ab (Route.bc (Route.split 6 7 2 4 1 2 6 12 3 6 5 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part535)))))
private theorem part537 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part207))
private theorem part538 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part169)))
private theorem part539 : Route 3 3 6 1 3 6 3 :=
  (Route.split 3 3 3 3 0 1 2 1 3 3 3 part201 part538)
private theorem part540 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part253))))
private theorem part541 : Route 3 6 7 3 5 7 4 :=
  (Route.split 3 6 3 4 1 2 3 2 3 4 4 (Route.bc part539) (Route.bc part540))
private theorem part542 : Route 6 7 7 5 19 3 10 :=
  (Route.bc (Route.split 6 7 3 4 3 2 7 12 4 6 3 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part535))))
private theorem part543 : Route 6 7 13 8 37 19 0 :=
  (Route.split 6 7 6 7 3 5 18 19 9 10 0 (Route.bc (Route.ab part536)) (Route.bc part542))
private theorem part544 : Route 6 13 14 15 77 0 12 :=
  (Route.split 6 13 7 7 7 8 40 37 0 0 12 (Route.bc part529) (Route.bc part543))
private theorem part545 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part26 part30)
private theorem part546 : Route 2 3 14 1 22 3 1 :=
  (Route.split 2 3 7 7 0 1 11 11 2 1 1 part43 part545)
private theorem part547 : Route 3 4 14 2 6 21 2 :=
  (Route.bc (Route.split 3 14 2 2 1 1 3 3 1 1 21 (Route.bc (Route.ab part546)) (Route.bc (Route.ab part546))))
private theorem part548 : Route 3 6 14 3 9 20 3 :=
  (Route.bc (Route.split 3 14 2 4 1 2 3 6 1 2 20 (Route.bc (Route.ab part546)) (Route.bc part547)))
private theorem part549 : Route 6 6 14 6 6 40 6 :=
  (Route.ab (Route.bc (Route.split 6 14 3 3 3 3 20 20 3 3 6 (Route.bc (Route.ab part548)) (Route.bc (Route.ab part548)))))
private theorem part550 : Route 3 3 7 0 4 10 3 :=
  (Route.split 3 3 3 4 0 0 2 2 4 6 3 (Route.bc part201) part175)
private theorem part551 : Route 3 7 7 1 23 3 6 :=
  (Route.bc (Route.split 3 7 3 4 0 1 10 13 3 3 3 (Route.bc (Route.ab part550)) (Route.bc part526)))
private theorem part552 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part134) part175)
private theorem part553 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part484)) part118)
private theorem part554 : Route 3 7 7 2 25 1 5 :=
  (Route.bc (Route.split 3 7 3 4 0 2 11 14 3 2 1 (Route.bc (Route.ab part552)) (Route.bc part553)))
private theorem part555 : Route 3 7 14 3 48 4 4 :=
  (Route.split 3 7 7 7 1 2 23 25 3 1 4 part551 part554)
private theorem part556 : Route 3 6 7 1 21 7 1 :=
  (Route.split 3 6 3 4 0 1 10 11 3 4 1 (Route.bc (Route.ab part135)) (Route.bc part389))
private theorem part557 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 2 1 6 7 3 part175 part147)
private theorem part558 : Route 3 4 4 2 6 0 3 :=
  (Route.split 3 4 2 2 1 1 3 3 0 0 3 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part393)))
private theorem part559 : Route 3 4 8 2 14 1 3 :=
  (Route.split 3 4 4 4 0 2 8 6 1 0 3 part285 part558)
private theorem part560 : Route 3 7 8 2 27 1 6 :=
  (Route.bc (Route.split 3 8 3 4 0 2 13 14 3 3 1 (Route.bc (Route.ab part557)) (Route.bc part559)))
private theorem part561 : Route 3 7 14 3 48 2 5 :=
  (Route.split 3 7 6 8 1 2 21 27 1 1 5 (Route.bc part556) part560)
private theorem part562 : Route 6 7 14 6 45 6 9 :=
  (Route.ab (Route.bc (Route.split 7 14 3 3 3 3 4 2 4 5 45 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part561)))))
private theorem part563 : Route 6 13 14 12 85 0 15 :=
  (Route.bc (Route.split 6 14 6 7 6 6 40 45 6 9 0 (Route.bc (Route.ab part549)) (Route.bc part562)))
private theorem part564 : Route 6 13 28 27 162 0 0 :=
  (Route.split 6 13 14 14 15 12 77 85 0 0 0 part544 part563)
private theorem part565 : Route 12 13 28 54 135 0 0 :=
  (Route.ab (Route.bc (Route.split 13 28 6 6 27 27 0 0 0 0 135 (Route.bc (Route.ab part564)) (Route.bc (Route.ab part564)))))
private theorem part566 : Route 13 22 28 99 0 90 0 :=
  (Route.bc (Route.split 13 28 10 12 45 54 0 0 0 0 90 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part565))))
private theorem part567 : Route 13 28 42 189 0 0 0 :=
  (Route.split 13 28 20 22 90 99 0 0 0 0 0 (Route.bc part505) (Route.bc part566))
theorem route_13_28_42 : Route 13 28 42 189 0 0 0 := part567
private theorem part568 : Route 7 10 13 12 32 35 0 :=
  (Route.bc (Route.split 7 13 5 5 6 6 16 16 0 0 35 (Route.bc (Route.ab part496)) (Route.bc (Route.ab part496))))
private theorem part569 : Route 6 7 11 5 6 20 16 :=
  (Route.split 6 7 5 6 2 3 1 5 11 9 16 (Route.bc (Route.ab part185)) (Route.bc part536))
private theorem part570 : Route 3 5 7 0 5 11 5 :=
  (Route.bc (Route.split 3 7 2 3 0 0 2 3 2 3 11 (Route.bc (Route.ab part43)) (Route.bc part552)))
private theorem part571 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part169))))
private theorem part572 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part134 part571)
private theorem part573 : Route 3 6 7 3 3 8 4 :=
  (Route.split 3 6 3 4 1 2 1 2 4 4 4 (Route.bc part572) (Route.bc part540))
private theorem part574 : Route 3 7 11 3 8 9 8 :=
  (Route.split 3 7 5 6 0 3 5 3 5 4 8 (Route.bc part570) (Route.bc part573))
private theorem part575 : Route 3 4 6 0 8 3 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 4 4 3 3 3 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part530))))
private theorem part576 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part386)))
private theorem part577 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part576)) part107)
private theorem part578 : Route 4 6 7 1 5 14 7 :=
  (Route.split 4 6 3 4 0 1 3 2 6 8 7 (Route.bc (Route.ab part575)) (Route.bc part577))
private theorem part579 : Route 4 7 11 3 8 12 12 :=
  (Route.split 4 7 5 6 2 1 3 5 5 7 12 (Route.bc part462) (Route.bc part578))
private theorem part580 : Route 7 7 11 6 5 21 20 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 3 3 9 12 8 12 5 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part579)))))
private theorem part581 : Route 7 11 13 11 41 36 0 :=
  (Route.split 7 11 6 7 5 6 20 21 16 20 0 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part580)))
private theorem part582 : Route 7 13 21 23 73 0 24 :=
  (Route.split 7 13 10 11 12 11 32 41 0 0 24 (Route.bc part568) (Route.bc part581))
private theorem part583 : Route 13 14 21 46 0 50 48 :=
  (Route.bc (Route.split 13 21 7 7 23 23 0 0 24 24 50 (Route.bc (Route.ab part582)) (Route.bc (Route.ab part582))))
private theorem part584 : Route 4 5 6 1 10 11 2 :=
  (Route.split 4 5 3 3 1 0 6 4 4 7 2 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part440)))
private theorem part585 : Route 4 5 13 3 20 24 0 :=
  (Route.split 4 5 6 7 1 2 10 10 11 13 0 part584 part494)
private theorem part586 : Route 4 10 13 6 40 21 0 :=
  (Route.bc (Route.split 4 13 5 5 3 3 20 20 0 0 21 (Route.bc part585) (Route.bc part585)))
private theorem part587 : Route 3 4 6 1 12 5 1 :=
  (Route.split 3 4 3 3 0 1 6 6 3 2 1 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part513)))
private theorem part588 : Route 4 6 6 2 10 2 11 :=
  (Route.split 4 6 3 3 1 1 5 5 1 1 11 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part587)))
private theorem part589 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part52 part52)
private theorem part590 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 1 5 0 1 0 1 1 3 1 (Route.bc (Route.ab part6)) part465)
private theorem part591 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part590))))
private theorem part592 : Route 2 6 7 1 14 6 1 :=
  (Route.split 2 6 3 4 0 1 6 8 3 3 1 (Route.bc part589) (Route.bc part591))
private theorem part593 : Route 4 6 7 2 13 12 2 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 6 6 1 1 13 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part592)))))
private theorem part594 : Route 4 6 13 4 23 23 0 :=
  (Route.split 4 6 6 7 2 2 10 13 11 12 0 (Route.bc part588) part593)
private theorem part595 : Route 4 11 13 7 43 20 0 :=
  (Route.bc (Route.split 4 13 5 6 3 4 20 23 0 0 20 (Route.bc part585) (Route.bc part594)))
private theorem part596 : Route 4 13 21 13 83 0 14 :=
  (Route.split 4 13 10 11 6 7 40 43 0 0 14 (Route.bc part586) (Route.bc part595))
private theorem part597 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part433)) (Route.bc part1))
private theorem part598 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part6 part597)
private theorem part599 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part598)) (Route.bc part104)))
private theorem part600 : Route 2 4 5 1 6 0 4 :=
  (Route.split 2 4 2 3 0 1 3 3 0 0 4 (Route.bc part104) (Route.bc part599))
private theorem part601 : Route 2 5 7 1 12 7 0 :=
  (Route.split 2 5 3 4 0 1 6 6 3 4 0 (Route.bc part53) (Route.bc part600))
private theorem part602 : Route 2 5 13 1 24 13 0 :=
  (Route.split 2 5 6 7 0 1 12 12 6 7 0 part448 part601)
private theorem part603 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part205)
private theorem part604 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part603))))
private theorem part605 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part604))))
private theorem part606 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part3)) (Route.bc part605))
private theorem part607 : Route 2 3 5 1 3 1 3 :=
  (Route.split 2 3 2 3 1 0 1 2 0 1 3 (Route.bc part436) part606)
private theorem part608 : Route 2 4 5 0 6 2 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 2 2 2 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125))))
private theorem part609 : Route 2 5 7 1 9 7 1 :=
  (Route.split 2 5 3 4 1 0 3 6 3 4 1 (Route.bc part607) (Route.bc part608))
private theorem part610 : Route 2 5 13 2 18 12 0 :=
  (Route.split 2 5 6 7 1 1 9 9 5 7 0 part467 part609)
private theorem part611 : Route 2 10 13 3 42 11 0 :=
  (Route.bc (Route.split 2 13 5 5 1 2 24 18 0 0 11 (Route.bc part602) (Route.bc part610)))
private theorem part612 : Route 1 3 13 0 18 7 0 :=
  (Route.split 1 3 6 7 0 0 9 9 3 4 0 part412 part289)
private theorem part613 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part15 part205)
private theorem part614 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part613) (Route.bc part2)))
private theorem part615 : Route 1 3 3 0 2 1 2 :=
  (Route.split 1 3 1 2 0 0 1 1 0 1 2 (Route.bc part2) (Route.bc part614))
private theorem part616 : Route 1 3 6 0 6 3 1 :=
  (Route.split 1 3 3 3 0 0 2 4 2 1 1 (Route.bc part615) part537)
private theorem part617 : Route 1 3 4 1 4 1 0 :=
  (Route.split 1 3 2 2 0 1 2 2 1 0 0 (Route.bc part207) (Route.bc part57))
private theorem part618 : Route 1 3 7 1 6 3 0 :=
  (Route.split 1 3 3 4 0 1 2 4 2 1 0 (Route.bc part615) part617)
private theorem part619 : Route 1 3 13 1 12 6 0 :=
  (Route.split 1 3 6 7 0 1 6 6 3 3 0 part616 part618)
private theorem part620 : Route 1 6 13 1 30 6 0 :=
  (Route.bc (Route.split 1 13 3 3 0 1 18 12 0 0 6 (Route.bc part612) (Route.bc part619)))
private theorem part621 : Route 2 6 13 2 29 12 0 :=
  (Route.ab (Route.bc (Route.split 6 13 1 1 1 1 6 6 0 0 29 (Route.bc (Route.ab part620)) (Route.bc (Route.ab part620)))))
private theorem part622 : Route 2 11 13 4 47 10 0 :=
  (Route.bc (Route.split 2 13 5 6 2 2 18 29 0 0 10 (Route.bc part610) (Route.bc part621)))
private theorem part623 : Route 2 13 21 7 89 0 7 :=
  (Route.split 2 13 10 11 3 4 42 47 0 0 7 (Route.bc part611) (Route.bc part622))
private theorem part624 : Route 4 13 21 14 82 0 14 :=
  (Route.ab (Route.bc (Route.split 13 21 2 2 7 7 0 0 7 7 82 (Route.bc (Route.ab part623)) (Route.bc (Route.ab part623)))))
private theorem part625 : Route 8 13 21 27 69 0 28 :=
  (Route.ab (Route.bc (Route.split 13 21 4 4 13 14 0 0 14 14 69 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part624)))))
private theorem part626 : Route 13 15 21 50 0 46 52 :=
  (Route.bc (Route.split 13 21 7 8 23 27 0 0 24 28 46 (Route.bc (Route.ab part582)) (Route.bc (Route.ab part625))))
private theorem part627 : Route 13 21 29 96 0 100 0 :=
  (Route.split 13 21 14 15 46 50 0 0 48 52 0 (Route.bc part583) (Route.bc part626))
private theorem part628 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part4)))
private theorem part629 : Route 3 4 5 1 2 4 6 :=
  (Route.split 3 4 2 3 0 1 1 1 2 2 6 (Route.bc (Route.ab part628)) (Route.bc part513))
private theorem part630 : Route 3 5 7 1 4 11 4 :=
  (Route.split 3 5 3 4 0 1 2 2 5 6 4 (Route.bc part473) (Route.bc part629))
private theorem part631 : Route 5 6 7 2 20 3 9 :=
  (Route.bc (Route.split 5 7 3 3 1 1 11 9 4 5 3 (Route.bc (Route.ab part630)) (Route.bc (Route.ab part204))))
private theorem part632 : Route 6 7 11 5 7 18 17 :=
  (Route.split 6 7 5 6 2 3 3 4 9 9 17 (Route.bc (Route.ab part631)) (Route.bc part510))
private theorem part633 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part491)))))
private theorem part634 : Route 3 3 7 1 3 12 1 :=
  (Route.split 3 3 3 4 0 1 1 2 6 6 1 (Route.bc part163) part633)
private theorem part635 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part26)))
private theorem part636 : Route 3 3 7 1 1 12 2 :=
  (Route.split 3 3 3 4 0 1 0 1 6 6 2 (Route.bc part635) part513)
private theorem part637 : Route 3 6 7 2 4 11 3 :=
  (Route.bc (Route.split 3 7 3 3 1 1 3 1 1 2 11 (Route.bc part634) (Route.bc part636)))
private theorem part638 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part52)))
private theorem part639 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part638) (Route.bc part31))
private theorem part640 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part158)) (Route.bc part639)))
private theorem part641 : Route 6 6 7 3 3 19 10 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 1 11 8 3 7 3 (Route.bc (Route.ab part637)) (Route.bc (Route.ab part640)))))
private theorem part642 : Route 6 7 11 6 6 17 16 :=
  (Route.split 6 7 5 6 3 3 3 3 7 10 16 (Route.bc (Route.ab part472)) (Route.bc part641))
private theorem part643 : Route 6 11 14 11 13 33 12 :=
  (Route.split 6 11 7 7 5 6 7 6 17 16 12 (Route.bc part632) (Route.bc part642))
private theorem part644 : Route 7 7 11 7 6 20 18 :=
  (Route.split 7 7 5 6 3 4 3 3 9 11 18 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part528)))
private theorem part645 : Route 7 11 14 13 11 38 14 :=
  (Route.split 7 11 7 7 6 7 5 6 20 18 14 (Route.bc part580) (Route.bc part644))
private theorem part646 : Route 11 13 14 24 71 0 26 :=
  (Route.bc (Route.split 11 14 6 7 11 13 33 38 12 14 0 (Route.bc (Route.ab part643)) (Route.bc (Route.ab part645))))
private theorem part647 : Route 3 5 10 2 6 14 3 :=
  (Route.split 3 5 5 5 1 1 3 3 7 7 3 (Route.bc part470) (Route.bc part470))
private theorem part648 : Route 3 5 15 3 9 21 2 :=
  (Route.split 3 5 5 10 1 2 3 6 7 14 2 (Route.bc part470) part647)
private theorem part649 : Route 3 6 7 0 6 11 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 3 3 3 3 11 (Route.bc part552) (Route.bc part552)))
private theorem part650 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part147) (Route.bc part147))
private theorem part651 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part652 : Route 3 4 6 3 3 3 3 :=
  (Route.split 3 4 2 4 1 2 1 2 1 2 3 (Route.bc (Route.ab part30)) part651)
private theorem part653 : Route 3 6 8 3 5 10 3 :=
  (Route.split 3 6 4 4 0 3 2 3 7 3 3 (Route.bc part650) (Route.bc part652))
private theorem part654 : Route 3 6 15 3 11 21 3 :=
  (Route.split 3 6 7 8 0 3 6 5 11 10 3 part649 part653)
private theorem part655 : Route 3 11 15 6 20 18 5 :=
  (Route.bc (Route.split 3 15 5 6 3 3 9 11 2 3 18 (Route.bc part648) (Route.bc part654)))
private theorem part656 : Route 6 11 15 12 14 36 10 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 6 6 18 18 5 5 14 (Route.bc (Route.ab part655)) (Route.bc (Route.ab part655)))))
private theorem part657 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part207)) (Route.bc part41)))
private theorem part658 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 3 3 1 0 0 2 2 2 2 part91 part657)
private theorem part659 : Route 3 4 6 1 8 2 5 :=
  (Route.bc (Route.split 3 6 2 2 0 1 4 4 3 2 2 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part658))))
private theorem part660 : Route 3 4 11 2 15 3 4 :=
  (Route.split 3 4 5 6 1 1 7 8 1 2 4 part347 part659)
private theorem part661 : Route 2 2 11 1 2 8 1 :=
  (Route.split 2 2 5 6 0 1 1 1 4 4 1 part291 part590)
private theorem part662 : Route 2 2 11 0 3 8 2 :=
  (Route.split 2 2 5 6 0 0 1 2 4 4 2 part291 part531)
private theorem part663 : Route 2 4 11 1 16 2 3 :=
  (Route.bc (Route.split 2 11 2 2 1 0 8 8 1 2 2 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part662))))
private theorem part664 : Route 4 4 11 2 4 15 6 :=
  (Route.bc (Route.split 4 11 2 2 1 1 2 2 3 3 15 (Route.bc (Route.ab part663)) (Route.bc (Route.ab part663))))
private theorem part665 : Route 4 7 11 4 7 13 10 :=
  (Route.bc (Route.split 4 11 3 4 2 2 3 4 4 6 13 (Route.bc (Route.ab part660)) (Route.bc part664)))
private theorem part666 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 4 2 1 5 (Route.bc part82) (Route.bc part66)))
private theorem part667 : Route 4 4 6 1 4 8 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 5 3 3 3 4 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part533)))))
private theorem part668 : Route 4 4 11 2 7 15 5 :=
  (Route.split 4 4 5 6 1 1 3 4 7 8 5 part478 part667)
private theorem part669 : Route 4 8 11 4 11 13 11 :=
  (Route.bc (Route.split 4 11 4 4 2 2 4 7 6 5 13 (Route.bc part664) (Route.bc part668)))
private theorem part670 : Route 4 11 15 8 18 21 9 :=
  (Route.split 4 11 7 8 4 4 7 11 10 11 9 (Route.bc part665) (Route.bc part669))
private theorem part671 : Route 7 11 15 14 12 39 14 :=
  (Route.ab (Route.bc (Route.split 11 15 3 4 6 8 18 21 5 9 12 (Route.bc (Route.ab part655)) (Route.bc (Route.ab part670)))))
private theorem part672 : Route 11 13 15 26 75 0 24 :=
  (Route.bc (Route.split 11 15 6 7 12 14 36 39 10 14 0 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part671))))
private theorem part673 : Route 11 13 29 50 146 0 0 :=
  (Route.split 11 13 14 15 24 26 71 75 0 0 0 part646 part672)
private theorem part674 : Route 13 22 29 100 0 96 0 :=
  (Route.bc (Route.split 13 29 11 11 50 50 0 0 0 0 96 (Route.bc (Route.ab part673)) (Route.bc (Route.ab part673))))
private theorem part675 : Route 13 29 43 196 0 0 0 :=
  (Route.split 13 29 21 22 96 100 0 0 0 0 0 (Route.bc part627) (Route.bc part674))
theorem route_13_29_43 : Route 13 29 43 196 0 0 0 := part675
private theorem part676 : Route 5 6 6 2 18 2 8 :=
  (Route.bc (Route.split 5 6 3 3 1 1 9 9 4 4 2 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136))))
private theorem part677 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part95) (Route.bc part23))
private theorem part678 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part41) (Route.bc part41))
private theorem part679 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part41) part678)
private theorem part680 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part677)) (Route.bc (Route.ab part679)))))
private theorem part681 : Route 3 6 6 0 6 4 11 :=
  (Route.split 3 6 3 3 0 0 3 3 2 2 11 (Route.bc part680) (Route.bc part680))
private theorem part682 : Route 3 6 6 3 3 4 6 :=
  (Route.bc (Route.split 3 6 2 4 1 2 1 2 2 4 4 (Route.bc (Route.ab part253)) (Route.bc part540)))
private theorem part683 : Route 6 6 6 3 3 8 17 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 0 3 4 4 11 6 3 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part682)))))
private theorem part684 : Route 6 6 11 5 5 16 15 :=
  (Route.split 6 6 5 6 2 3 2 3 8 8 15 (Route.bc (Route.ab part676)) part683)
private theorem part685 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part52) part162)
private theorem part686 : Route 3 3 6 0 5 9 2 :=
  (Route.split 3 3 3 3 0 0 1 4 6 3 2 (Route.bc part163) (Route.bc (Route.ab (Route.bc part201))))
private theorem part687 : Route 3 5 6 0 9 9 3 :=
  (Route.bc (Route.split 3 6 2 3 0 0 4 5 1 2 9 (Route.bc (Route.ab part685)) (Route.bc part686)))
private theorem part688 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part58) part169)
private theorem part689 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part688))))
private theorem part690 : Route 4 5 6 2 7 12 1 :=
  (Route.split 4 5 3 3 0 2 4 3 7 5 1 (Route.bc (Route.ab part440)) (Route.bc (Route.ab part689)))
private theorem part691 : Route 5 6 7 2 21 4 7 :=
  (Route.split 5 6 3 4 0 2 9 12 3 1 7 (Route.bc (Route.ab part687)) (Route.bc (Route.ab part690)))
private theorem part692 : Route 2 6 7 1 22 1 3 :=
  (Route.bc (Route.split 2 7 3 3 0 1 11 11 2 1 1 (Route.bc part43) (Route.bc part545)))
private theorem part693 : Route 4 6 7 2 21 2 6 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 1 1 3 3 21 (Route.bc (Route.ab part692)) (Route.bc (Route.ab part692)))))
private theorem part694 : Route 6 6 7 3 3 20 9 :=
  (Route.bc (Route.split 6 7 2 4 1 2 1 2 3 6 20 (Route.bc (Route.ab part692)) (Route.bc (Route.ab part693))))
private theorem part695 : Route 6 7 11 5 7 16 18 :=
  (Route.split 6 7 5 6 2 3 4 3 7 9 18 (Route.bc (Route.ab part691)) (Route.bc part694))
private theorem part696 : Route 6 11 13 10 12 33 11 :=
  (Route.split 6 11 6 7 5 5 5 7 15 18 11 (Route.bc part684) (Route.bc part695))
private theorem part697 : Route 3 5 6 1 3 8 5 :=
  (Route.split 3 5 3 3 0 1 1 2 5 3 5 (Route.bc part246) (Route.bc part202))
private theorem part698 : Route 4 5 6 2 2 10 6 :=
  (Route.split 4 5 3 3 1 1 1 1 5 5 6 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part347)))
private theorem part699 : Route 5 6 7 3 18 11 1 :=
  (Route.split 5 6 3 4 1 2 8 10 5 6 1 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part698)))
private theorem part700 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 1 2 5 4 3 (Route.bc part134) (Route.bc part201))
private theorem part701 : Route 3 6 6 0 6 6 9 :=
  (Route.split 3 6 3 3 0 0 3 3 3 3 9 (Route.bc part700) (Route.bc part700))
private theorem part702 : Route 4 4 6 2 2 7 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 3 3 7 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part591))))
private theorem part703 : Route 4 6 6 3 3 6 9 :=
  (Route.bc (Route.split 4 6 2 4 1 2 1 2 3 6 6 (Route.bc (Route.ab part591)) (Route.bc part702)))
private theorem part704 : Route 6 6 7 3 12 18 3 :=
  (Route.split 6 6 3 4 0 3 6 6 9 9 3 (Route.bc (Route.ab part701)) (Route.bc (Route.ab part703)))
private theorem part705 : Route 6 7 11 6 23 4 15 :=
  (Route.split 6 7 5 6 3 3 11 12 1 3 15 (Route.bc (Route.ab part699)) (Route.bc part704))
private theorem part706 : Route 3 5 7 2 5 10 2 :=
  (Route.bc (Route.split 3 7 2 3 1 1 1 4 1 1 10 (Route.bc (Route.ab part545)) (Route.bc part508)))
private theorem part707 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part291) (Route.bc part465)))
private theorem part708 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part460) (Route.bc part707))
private theorem part709 : Route 4 5 7 2 5 10 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 5 5 3 3 5 (Route.bc (Route.ab part708)) (Route.bc (Route.ab part708)))))
private theorem part710 : Route 5 7 7 4 20 3 8 :=
  (Route.bc (Route.split 5 7 3 4 2 2 10 10 2 6 3 (Route.bc (Route.ab part706)) (Route.bc (Route.ab part709))))
private theorem part711 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 1 0 2 3 6 part163 part635)
private theorem part712 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 3 3 0 1 1 2 3 1 6 (Route.bc part147) (Route.bc part633))
private theorem part713 : Route 3 6 7 1 4 12 4 :=
  (Route.split 3 6 3 4 0 1 1 3 6 6 4 (Route.bc part711) (Route.bc part712))
private theorem part714 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part679)) (Route.bc (Route.ab part679))))
private theorem part715 : Route 4 6 7 1 4 10 11 :=
  (Route.split 4 6 3 4 0 1 3 1 4 6 11 (Route.bc (Route.ab part714)) (Route.bc part390))
private theorem part716 : Route 6 7 7 2 22 3 15 :=
  (Route.bc (Route.split 6 7 3 4 1 1 12 10 4 11 3 (Route.bc (Route.ab part713)) (Route.bc (Route.ab part715))))
private theorem part717 : Route 7 7 11 6 6 23 18 :=
  (Route.split 7 7 5 6 4 2 3 3 8 15 18 (Route.bc (Route.ab part710)) (Route.bc (Route.ab part716)))
private theorem part718 : Route 7 11 13 12 10 33 17 :=
  (Route.split 7 11 6 7 6 6 4 6 15 18 17 (Route.bc (Route.ab part705)) (Route.bc part717))
private theorem part719 : Route 11 13 13 22 66 0 28 :=
  (Route.bc (Route.split 11 13 6 7 10 12 33 33 11 17 0 (Route.bc (Route.ab part696)) (Route.bc (Route.ab part718))))
private theorem part720 : Route 3 4 6 0 4 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 2 2 9 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27))))
private theorem part721 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part169 part59)
private theorem part722 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part175) part31)
private theorem part723 : Route 3 6 7 3 4 5 6 :=
  (Route.bc (Route.split 3 7 2 4 2 1 1 3 1 5 5 (Route.bc (Route.ab part721)) (Route.bc part722)))
private theorem part724 : Route 3 6 11 3 8 9 6 :=
  (Route.split 3 6 4 7 0 3 4 4 4 5 6 (Route.bc part720) part723)
private theorem part725 : Route 6 6 11 6 5 18 12 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 3 3 9 9 6 6 5 (Route.bc (Route.ab part724)) (Route.bc (Route.ab part724)))))
private theorem part726 : Route 3 6 6 0 14 2 9 :=
  (Route.split 3 6 3 3 0 0 7 7 1 1 9 (Route.bc part182) (Route.bc part182))
private theorem part727 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 3 3 1 0 7 6 5 7 1 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part650))))
private theorem part728 : Route 6 6 7 1 3 21 13 :=
  (Route.split 6 6 3 4 0 1 2 1 9 12 13 (Route.bc (Route.ab part726)) (Route.bc (Route.ab part727)))
private theorem part729 : Route 6 7 11 4 6 20 18 :=
  (Route.split 6 7 5 6 3 1 3 3 7 13 18 (Route.bc (Route.ab part472)) (Route.bc part728))
private theorem part730 : Route 6 11 13 10 11 30 14 :=
  (Route.split 6 11 6 7 6 4 5 6 12 18 14 (Route.bc part725) (Route.bc part729))
private theorem part731 : Route 3 5 7 1 12 10 1 :=
  (Route.split 3 5 3 4 0 1 5 7 5 5 1 (Route.bc (Route.ab part473)) (Route.bc part347))
private theorem part732 : Route 5 6 7 2 20 11 2 :=
  (Route.bc (Route.split 5 7 3 3 1 1 10 10 1 1 11 (Route.bc (Route.ab part731)) (Route.bc (Route.ab part731))))
private theorem part733 : Route 3 3 6 0 4 10 2 :=
  (Route.split 3 3 3 3 0 0 1 3 6 4 2 (Route.bc part163) (Route.bc (Route.ab part201)))
private theorem part734 : Route 3 6 6 0 6 5 10 :=
  (Route.split 3 6 3 3 0 0 4 2 2 3 10 (Route.bc part733) (Route.bc part135))
private theorem part735 : Route 6 6 7 3 11 19 3 :=
  (Route.split 6 6 3 4 0 3 5 6 10 9 3 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part703)))
private theorem part736 : Route 6 7 11 5 22 5 17 :=
  (Route.split 6 7 5 6 2 3 11 11 2 3 17 (Route.bc (Route.ab part732)) (Route.bc part735))
private theorem part737 : Route 7 11 13 11 10 37 16 :=
  (Route.split 7 11 6 7 5 6 5 5 17 20 16 (Route.bc (Route.ab part736)) (Route.bc part580))
private theorem part738 : Route 11 13 13 21 67 0 30 :=
  (Route.bc (Route.split 11 13 6 7 10 11 30 37 14 16 0 (Route.bc (Route.ab part730)) (Route.bc (Route.ab part737))))
private theorem part739 : Route 13 13 22 43 0 58 45 :=
  (Route.split 13 13 11 11 22 21 0 0 28 30 45 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part738)))
private theorem part740 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 1 0 3 7 2 2 0 (Route.bc part169) part439)
private theorem part741 : Route 2 3 13 1 19 8 0 :=
  (Route.split 2 3 6 7 0 1 9 10 4 4 0 part685 part740)
private theorem part742 : Route 3 4 13 2 16 18 0 :=
  (Route.bc (Route.split 3 13 2 2 1 1 8 8 0 0 18 (Route.bc (Route.ab part741)) (Route.bc (Route.ab part741))))
private theorem part743 : Route 3 6 13 3 24 17 0 :=
  (Route.bc (Route.split 3 13 2 4 1 2 8 16 0 0 17 (Route.bc (Route.ab part741)) (Route.bc part742)))
private theorem part744 : Route 3 10 13 5 40 15 0 :=
  (Route.bc (Route.split 3 13 4 6 2 3 16 24 0 0 15 (Route.bc part742) (Route.bc part743)))
private theorem part745 : Route 6 10 13 10 35 30 0 :=
  (Route.ab (Route.bc (Route.split 10 13 3 3 5 5 15 15 0 0 35 (Route.bc (Route.ab part744)) (Route.bc (Route.ab part744)))))
private theorem part746 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part412) (Route.bc part412))
private theorem part747 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part104)) part284)
private theorem part748 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part82)) (Route.bc part747)))
private theorem part749 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part746)) (Route.bc (Route.ab part748)))))
private theorem part750 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part41) part491)
private theorem part751 : Route 3 4 6 2 10 2 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 1 1 2 (Route.bc (Route.ab part750)) (Route.bc (Route.ab part750))))
private theorem part752 : Route 3 6 6 3 15 1 3 :=
  (Route.bc (Route.split 3 6 2 4 1 2 5 10 1 2 1 (Route.bc (Route.ab part750)) (Route.bc part751)))
private theorem part753 : Route 6 6 6 3 2 11 15 :=
  (Route.split 6 6 3 3 0 3 1 1 8 3 15 (Route.bc (Route.ab part749)) (Route.bc (Route.ab part752)))
private theorem part754 : Route 3 6 6 1 4 6 8 :=
  (Route.split 3 6 3 3 1 0 1 3 3 3 8 (Route.bc part210) (Route.bc part700))
private theorem part755 : Route 2 4 6 0 8 2 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 4 4 2 2 2 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part531))))
private theorem part756 : Route 4 6 6 1 4 7 12 :=
  (Route.bc (Route.split 4 6 2 4 0 1 2 2 4 8 7 (Route.bc (Route.ab part755)) (Route.bc part577)))
private theorem part757 : Route 6 6 7 2 13 20 3 :=
  (Route.split 6 6 3 4 1 1 6 7 8 12 3 (Route.bc (Route.ab part754)) (Route.bc (Route.ab part756)))
private theorem part758 : Route 6 6 13 5 24 35 0 :=
  (Route.split 6 6 6 7 3 2 11 13 15 20 0 (Route.bc (Route.ab part753)) part757)
private theorem part759 : Route 6 6 13 6 21 34 0 :=
  (Route.ab (Route.bc (Route.split 6 13 3 3 3 3 17 17 0 0 21 (Route.bc (Route.ab part743)) (Route.bc (Route.ab part743)))))
private theorem part760 : Route 6 12 13 11 45 29 0 :=
  (Route.bc (Route.split 6 13 6 6 5 6 24 21 0 0 29 (Route.bc part758) (Route.bc part759)))
private theorem part761 : Route 6 13 22 21 80 0 19 :=
  (Route.split 6 13 10 12 10 11 35 45 0 0 19 (Route.bc part745) (Route.bc part760))
private theorem part762 : Route 5 5 6 2 9 13 2 :=
  (Route.split 5 5 3 3 1 1 4 5 7 6 2 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part203)))
private theorem part763 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part57))
private theorem part764 : Route 1 3 6 1 10 0 0 :=
  (Route.split 1 3 3 3 1 0 4 6 0 0 0 part763 part25)
private theorem part765 : Route 3 4 6 1 3 10 2 :=
  (Route.bc (Route.split 3 6 1 3 1 0 0 3 0 2 10 (Route.bc (Route.ab part764)) (Route.bc part680)))
private theorem part766 : Route 3 5 6 2 3 9 2 :=
  (Route.bc (Route.split 3 6 1 4 1 1 0 3 0 2 9 (Route.bc (Route.ab part764)) (Route.bc part765)))
private theorem part767 : Route 5 6 6 3 15 2 8 :=
  (Route.bc (Route.split 5 6 3 3 2 1 9 6 2 6 2 (Route.bc (Route.ab part766)) (Route.bc (Route.ab part506))))
private theorem part768 : Route 5 6 11 5 28 4 6 :=
  (Route.split 5 6 5 6 2 3 13 15 2 2 6 (Route.bc (Route.ab part762)) part767)
private theorem part769 : Route 5 6 6 2 12 2 13 :=
  (Route.split 5 6 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183)))
private theorem part770 : Route 6 6 11 5 4 28 9 :=
  (Route.split 6 6 5 6 2 3 2 2 13 15 9 (Route.bc (Route.ab part769)) (Route.bc part753))
private theorem part771 : Route 6 11 11 10 8 15 23 :=
  (Route.split 6 11 5 6 5 5 4 4 6 9 23 (Route.bc (Route.ab part768)) (Route.bc part770))
private theorem part772 : Route 3 5 11 2 6 16 3 :=
  (Route.split 3 5 5 6 1 1 3 3 7 9 3 (Route.bc part470) part136)
private theorem part773 : Route 4 4 5 0 3 7 8 :=
  (Route.split 4 4 2 3 0 0 1 2 3 4 8 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part525)))
private theorem part774 : Route 4 5 11 2 6 21 5 :=
  (Route.split 4 5 4 7 0 2 3 3 8 13 5 (Route.bc part773) part462)
private theorem part775 : Route 5 7 11 4 37 4 8 :=
  (Route.bc (Route.split 5 11 3 4 2 2 16 21 3 5 4 (Route.bc (Route.ab part772)) (Route.bc (Route.ab part774))))
private theorem part776 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part52)) (Route.bc part201))
private theorem part777 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part484)))
private theorem part778 : Route 3 5 7 1 16 6 2 :=
  (Route.split 3 5 3 4 0 1 7 9 3 3 2 (Route.bc (Route.ab part776)) (Route.bc part777))
private theorem part779 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part524)) part118)
private theorem part780 : Route 3 6 7 1 23 6 1 :=
  (Route.split 3 6 3 4 0 1 10 13 3 3 1 (Route.bc (Route.ab part135)) (Route.bc part779))
private theorem part781 : Route 3 7 11 2 39 3 5 :=
  (Route.split 3 7 5 6 1 1 16 23 2 1 5 (Route.bc part778) (Route.bc part780))
private theorem part782 : Route 6 7 11 4 37 6 10 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 2 2 3 3 5 5 37 (Route.bc (Route.ab part781)) (Route.bc (Route.ab part781)))))
private theorem part783 : Route 7 11 11 8 10 18 33 :=
  (Route.split 7 11 5 6 4 4 4 6 8 10 33 (Route.bc (Route.ab part775)) (Route.bc (Route.ab part782)))
private theorem part784 : Route 11 11 13 18 33 56 0 :=
  (Route.split 11 11 6 7 10 8 15 18 23 33 0 (Route.bc (Route.ab part771)) (Route.bc (Route.ab part783)))
private theorem part785 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part11) part24)
private theorem part786 : Route 3 3 5 1 4 8 0 :=
  (Route.split 3 3 2 3 1 0 2 2 2 6 0 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part163)))
private theorem part787 : Route 3 5 5 2 11 1 3 :=
  (Route.split 3 5 2 3 1 1 3 8 1 0 3 (Route.bc (Route.ab part785)) (Route.bc (Route.ab part786)))
private theorem part788 : Route 5 5 7 3 2 10 10 :=
  (Route.split 5 5 3 4 2 1 1 1 3 7 10 (Route.bc (Route.ab part787)) (Route.bc (Route.ab part376)))
private theorem part789 : Route 5 5 11 4 3 17 9 :=
  (Route.split 5 5 4 7 1 3 1 2 7 10 9 (Route.bc (Route.ab part376)) part788)
private theorem part790 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part202))))
private theorem part791 : Route 5 5 6 2 4 12 7 :=
  (Route.split 5 5 3 3 1 1 2 2 6 6 7 (Route.bc (Route.ab part790)) (Route.bc (Route.ab part790)))
private theorem part792 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 1 0 4 9 1 2 1 (Route.bc (Route.ab part590)) (Route.bc part27)))
private theorem part793 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part678)) (Route.bc (Route.ab part60)))
private theorem part794 : Route 4 5 6 2 12 2 6 :=
  (Route.split 4 5 3 3 1 1 6 6 1 1 6 (Route.bc (Route.ab part793)) (Route.bc (Route.ab part793)))
private theorem part795 : Route 5 6 6 3 3 9 11 :=
  (Route.split 5 6 2 4 1 2 1 2 3 6 11 (Route.bc (Route.ab part792)) (Route.bc (Route.ab part794)))
private theorem part796 : Route 5 6 11 5 7 16 9 :=
  (Route.split 5 6 5 6 2 3 4 3 7 9 9 (Route.bc part791) part795)
private theorem part797 : Route 5 11 11 9 10 12 18 :=
  (Route.bc (Route.split 5 11 5 6 4 5 3 7 9 9 12 (Route.bc part789) (Route.bc part796)))
private theorem part798 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part322)) (Route.bc part439))
private theorem part799 : Route 3 4 5 1 12 1 2 :=
  (Route.split 3 4 2 3 0 1 6 6 0 1 2 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part633)))
private theorem part800 : Route 4 5 5 1 2 4 12 :=
  (Route.split 4 5 2 3 0 1 1 1 2 2 12 (Route.bc (Route.ab part798)) (Route.bc (Route.ab part799)))
private theorem part801 : Route 5 5 8 2 11 21 1 :=
  (Route.split 5 5 4 4 1 1 4 7 12 9 1 (Route.bc (Route.ab part800)) (Route.bc (Route.ab part348)))
private theorem part802 : Route 3 5 6 1 5 9 3 :=
  (Route.split 3 5 3 3 1 0 4 1 3 6 3 (Route.bc (Route.ab part468)) (Route.bc part164))
private theorem part803 : Route 5 6 8 3 21 10 3 :=
  (Route.split 5 6 3 5 1 2 9 12 3 7 3 (Route.bc (Route.ab part802)) (Route.bc (Route.ab part791)))
private theorem part804 : Route 5 8 11 5 42 4 8 :=
  (Route.split 5 8 5 6 2 3 21 21 1 3 8 (Route.bc (Route.ab part801)) (Route.bc part803))
private theorem part805 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part320)) (Route.bc part439))
private theorem part806 : Route 4 5 6 1 3 7 10 :=
  (Route.split 4 5 2 4 0 1 2 1 2 5 10 (Route.bc (Route.ab part805)) (Route.bc part316))
private theorem part807 : Route 5 6 8 2 14 20 2 :=
  (Route.split 5 6 4 4 1 1 7 7 10 10 2 (Route.bc (Route.ab part806)) (Route.bc (Route.ab part806)))
private theorem part808 : Route 3 4 4 0 4 2 7 :=
  (Route.split 3 4 2 2 0 0 2 2 1 1 7 (Route.bc (Route.ab part439)) (Route.bc (Route.ab part439)))
private theorem part809 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98))))
private theorem part810 : Route 4 4 6 0 5 13 4 :=
  (Route.split 4 4 3 3 0 0 2 3 7 6 4 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part809)))
private theorem part811 : Route 4 6 6 0 6 7 13 :=
  (Route.split 4 6 2 4 0 0 1 5 3 4 13 (Route.bc (Route.ab part747)) (Route.bc part810))
private theorem part812 : Route 6 6 8 3 13 22 3 :=
  (Route.split 6 6 4 4 3 0 6 7 9 13 3 (Route.bc (Route.ab part703)) (Route.bc (Route.ab part811)))
private theorem part813 : Route 6 8 11 5 42 5 11 :=
  (Route.split 6 8 5 6 2 3 20 22 2 3 11 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part812)))
private theorem part814 : Route 8 11 11 10 9 19 37 :=
  (Route.split 8 11 5 6 5 5 4 5 8 11 37 (Route.bc (Route.ab part804)) (Route.bc (Route.ab part813)))
private theorem part815 : Route 11 11 13 19 31 55 0 :=
  (Route.split 11 11 5 8 9 10 12 19 18 37 0 (Route.bc (Route.ab part797)) (Route.bc (Route.ab part814)))
private theorem part816 : Route 11 13 22 37 64 0 37 :=
  (Route.split 11 13 11 11 18 19 33 31 0 0 37 (Route.bc part784) (Route.bc part815))
private theorem part817 : Route 13 17 22 58 0 43 56 :=
  (Route.bc (Route.split 13 22 6 11 21 37 0 0 19 37 43 (Route.bc (Route.ab part761)) (Route.bc (Route.ab part816))))
private theorem part818 : Route 13 22 30 101 0 101 0 :=
  (Route.split 13 22 13 17 43 58 0 0 45 56 0 (Route.bc part739) (Route.bc part817))
private theorem part819 : Route 13 30 44 202 0 0 0 :=
  (Route.split 13 30 22 22 101 101 0 0 0 0 0 (Route.bc part818) (Route.bc part818))
theorem route_13_30_44 : Route 13 30 44 202 0 0 0 := part819
private theorem part820 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part604)) (Route.bc part605))
private theorem part821 : Route 2 3 7 0 3 8 2 :=
  (Route.split 2 3 3 4 0 0 1 2 4 4 2 (Route.bc part820) part678)
private theorem part822 : Route 2 3 7 1 2 5 2 :=
  (Route.bc (Route.split 2 7 1 2 0 1 1 1 1 1 5 (Route.bc (Route.ab part313)) (Route.bc part87)))
private theorem part823 : Route 3 4 7 1 13 2 4 :=
  (Route.bc (Route.split 3 7 2 2 0 1 8 5 2 2 2 (Route.bc (Route.ab part821)) (Route.bc (Route.ab part822))))
private theorem part824 : Route 3 7 7 1 24 2 7 :=
  (Route.bc (Route.split 3 7 3 4 0 1 11 13 3 4 2 (Route.bc (Route.ab part552)) (Route.bc part823)))
private theorem part825 : Route 6 7 7 3 22 3 13 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 1 1 2 6 7 22 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part824)))))
private theorem part826 : Route 7 7 11 6 6 22 19 :=
  (Route.split 7 7 5 6 3 3 3 3 9 13 19 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part825)))
private theorem part827 : Route 7 11 13 12 39 35 0 :=
  (Route.split 7 11 6 7 6 6 17 22 16 19 0 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part826)))
private theorem part828 : Route 5 8 13 6 48 17 0 :=
  (Route.bc (Route.split 5 13 4 4 3 3 24 24 0 0 17 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part585))))
private theorem part829 : Route 2 3 6 0 6 6 1 :=
  (Route.split 2 3 3 3 0 0 3 3 3 3 1 (Route.bc part52) (Route.bc part52))
private theorem part830 : Route 3 4 6 0 12 6 2 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 1 1 6 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part829))))
private theorem part831 : Route 4 6 6 1 13 2 11 :=
  (Route.split 4 6 3 3 1 0 7 6 0 2 11 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part830)))
private theorem part832 : Route 3 4 6 1 2 5 6 :=
  (Route.split 3 4 3 3 1 0 1 1 2 3 6 (Route.bc part513) (Route.bc part147))
private theorem part833 : Route 4 6 7 2 12 14 1 :=
  (Route.split 4 6 3 4 1 1 5 7 6 8 1 (Route.bc (Route.ab part832)) (Route.bc (Route.ab part577)))
private theorem part834 : Route 4 6 13 3 25 25 0 :=
  (Route.split 4 6 6 7 1 2 13 12 11 14 0 (Route.bc part831) part833)
private theorem part835 : Route 2 3 7 1 7 6 0 :=
  (Route.split 2 3 3 4 0 1 3 4 3 3 0 (Route.bc part52) part393)
private theorem part836 : Route 2 3 13 1 13 12 0 :=
  (Route.split 2 3 6 7 0 1 6 7 6 6 0 part829 part835)
private theorem part837 : Route 3 4 13 2 24 12 0 :=
  (Route.bc (Route.split 3 13 2 2 1 1 12 12 0 0 12 (Route.bc (Route.ab part836)) (Route.bc (Route.ab part836))))
private theorem part838 : Route 4 6 13 4 24 22 0 :=
  (Route.bc (Route.split 4 13 3 3 2 2 12 12 0 0 22 (Route.bc (Route.ab part837)) (Route.bc (Route.ab part837))))
private theorem part839 : Route 6 8 13 7 47 21 0 :=
  (Route.bc (Route.split 6 13 4 4 3 4 25 22 0 0 21 (Route.bc (Route.ab part834)) (Route.bc (Route.ab part838))))
private theorem part840 : Route 8 11 13 13 38 41 0 :=
  (Route.bc (Route.split 8 13 5 6 6 7 17 21 0 0 41 (Route.bc (Route.ab part828)) (Route.bc (Route.ab part839))))
private theorem part841 : Route 11 13 15 25 76 0 26 :=
  (Route.split 11 13 7 8 12 13 35 41 0 0 26 (Route.bc (Route.ab part827)) (Route.bc (Route.ab part840)))
private theorem part842 : Route 11 13 16 26 82 0 25 :=
  (Route.split 11 13 8 8 13 13 41 41 0 0 25 (Route.bc (Route.ab part840)) (Route.bc (Route.ab part840)))
private theorem part843 : Route 11 13 31 51 158 0 0 :=
  (Route.split 11 13 15 16 25 26 76 82 0 0 0 part841 part842)
private theorem part844 : Route 13 22 31 102 0 107 0 :=
  (Route.bc (Route.split 13 31 11 11 51 51 0 0 0 0 107 (Route.bc (Route.ab part843)) (Route.bc (Route.ab part843))))
private theorem part845 : Route 3 6 7 1 22 2 5 :=
  (Route.bc (Route.split 3 7 3 3 0 1 11 11 3 2 2 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part514))))
private theorem part846 : Route 3 7 13 3 45 11 0 :=
  (Route.split 3 7 6 7 1 2 22 23 5 6 0 (Route.bc part845) (Route.bc part520))
private theorem part847 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part15) part15)
private theorem part848 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part847)
private theorem part849 : Route 1 2 3 1 2 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 1 0 1 0 (Route.bc (Route.ab part434)) (Route.bc part848)))
private theorem part850 : Route 2 2 3 1 0 2 2 :=
  (Route.bc (Route.split 2 3 1 1 1 0 0 0 1 1 2 (Route.bc (Route.ab part849)) (Route.bc (Route.ab part51))))
private theorem part851 : Route 2 3 4 1 4 4 0 :=
  (Route.split 2 3 2 2 1 0 2 2 2 2 0 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part41)))
private theorem part852 : Route 2 3 7 1 7 7 0 :=
  (Route.split 2 3 3 4 0 1 3 4 3 4 0 (Route.bc part52) part851)
private theorem part853 : Route 2 3 13 1 13 13 0 :=
  (Route.split 2 3 6 7 0 1 6 7 6 7 0 part829 part852)
private theorem part854 : Route 3 4 13 2 25 12 0 :=
  (Route.bc (Route.split 3 13 2 2 1 1 13 12 0 0 12 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part836))))
private theorem part855 : Route 3 8 13 4 49 10 0 :=
  (Route.bc (Route.split 3 13 4 4 2 2 25 24 0 0 10 (Route.bc part854) (Route.bc part837)))
private theorem part856 : Route 3 13 15 7 94 0 7 :=
  (Route.split 3 13 7 8 3 4 45 49 0 0 7 (Route.bc part846) (Route.bc part855))
private theorem part857 : Route 3 8 13 4 48 10 0 :=
  (Route.bc (Route.split 3 13 4 4 2 2 24 24 0 0 10 (Route.bc part837) (Route.bc part837)))
private theorem part858 : Route 3 4 6 0 14 6 1 :=
  (Route.split 3 4 3 3 0 0 7 7 3 3 1 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147)))
private theorem part859 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part15)))
private theorem part860 : Route 1 1 4 0 2 3 0 :=
  (Route.split 1 1 2 2 0 0 1 1 2 1 0 part859 part1)
private theorem part861 : Route 1 2 4 0 5 2 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 2 0 0 2 (Route.bc (Route.ab part860)) (Route.bc part281)))
private theorem part862 : Route 2 3 4 0 5 5 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 2 3 0 0 5 (Route.bc (Route.ab part861)) (Route.bc part104)))
private theorem part863 : Route 2 3 7 0 8 9 0 :=
  (Route.split 2 3 3 4 0 0 3 5 4 5 0 (Route.bc part146) part862)
private theorem part864 : Route 3 4 7 1 15 7 0 :=
  (Route.bc (Route.split 3 7 2 2 0 1 9 6 0 0 7 (Route.bc (Route.ab part863)) (Route.bc (Route.ab part835))))
private theorem part865 : Route 3 4 13 1 29 13 0 :=
  (Route.split 3 4 6 7 0 1 14 15 6 7 0 part858 part864)
private theorem part866 : Route 3 8 13 3 53 11 0 :=
  (Route.bc (Route.split 3 13 4 4 1 2 29 24 0 0 11 (Route.bc part865) (Route.bc part837)))
private theorem part867 : Route 3 13 16 7 101 0 7 :=
  (Route.split 3 13 8 8 4 3 48 53 0 0 7 (Route.bc part857) (Route.bc part866))
private theorem part868 : Route 3 13 31 14 195 0 0 :=
  (Route.split 3 13 15 16 7 7 94 101 0 0 0 part856 part867)
private theorem part869 : Route 6 13 31 28 181 0 0 :=
  (Route.ab (Route.bc (Route.split 13 31 3 3 14 14 0 0 0 0 181 (Route.bc (Route.ab part868)) (Route.bc (Route.ab part868)))))
private theorem part870 : Route 12 13 31 56 153 0 0 :=
  (Route.ab (Route.bc (Route.split 13 31 6 6 28 28 0 0 0 0 153 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part869)))))
private theorem part871 : Route 13 23 31 107 0 102 0 :=
  (Route.bc (Route.split 13 31 11 12 51 56 0 0 0 0 102 (Route.bc (Route.ab part843)) (Route.bc (Route.ab part870))))
private theorem part872 : Route 13 31 45 209 0 0 0 :=
  (Route.split 13 31 22 23 102 107 0 0 0 0 0 (Route.bc part844) (Route.bc part871))
theorem route_13_31_45 : Route 13 31 45 209 0 0 0 := part872
private theorem part873 : Route 3 4 7 0 15 8 1 :=
  (Route.split 3 4 3 4 0 0 7 8 3 5 1 (Route.bc (Route.ab part147)) (Route.bc part285))
private theorem part874 : Route 3 4 13 1 26 15 0 :=
  (Route.split 3 4 6 7 1 0 11 15 7 8 0 part359 part873)
private theorem part875 : Route 4 6 13 3 27 24 0 :=
  (Route.bc (Route.split 4 13 3 3 1 2 15 12 0 0 24 (Route.bc (Route.ab part874)) (Route.bc (Route.ab part854))))
private theorem part876 : Route 4 12 13 7 50 20 0 :=
  (Route.bc (Route.split 4 13 6 6 4 3 23 27 0 0 20 (Route.bc part594) (Route.bc part875)))
private theorem part877 : Route 8 12 13 14 43 40 0 :=
  (Route.ab (Route.bc (Route.split 12 13 4 4 7 7 20 20 0 0 43 (Route.bc (Route.ab part876)) (Route.bc (Route.ab part876)))))
private theorem part878 : Route 8 13 23 27 81 0 27 :=
  (Route.split 8 13 11 12 13 14 38 43 0 0 27 (Route.bc part840) (Route.bc part877))
private theorem part879 : Route 13 16 23 54 0 54 54 :=
  (Route.bc (Route.split 13 23 8 8 27 27 0 0 27 27 54 (Route.bc (Route.ab part878)) (Route.bc (Route.ab part878))))
private theorem part880 : Route 13 16 46 108 0 108 0 :=
  (Route.split 13 16 23 23 54 54 0 0 54 54 0 part879 part879)
private theorem part881 : Route 13 32 46 216 0 0 0 :=
  (Route.bc (Route.split 13 46 16 16 108 108 0 0 0 0 0 (Route.bc part880) (Route.bc part880)))
theorem route_13_32_46 : Route 13 32 46 216 0 0 0 := part881
private theorem part882 : Route 6 8 13 6 48 24 0 :=
  (Route.bc (Route.split 6 13 4 4 3 3 24 24 0 0 24 (Route.bc (Route.ab part875)) (Route.bc (Route.ab part875))))
private theorem part883 : Route 8 12 13 13 45 41 0 :=
  (Route.bc (Route.split 8 13 6 6 7 6 21 24 0 0 41 (Route.bc (Route.ab part839)) (Route.bc (Route.ab part882))))
private theorem part884 : Route 4 6 13 4 24 23 0 :=
  (Route.bc (Route.split 4 13 3 3 2 2 12 12 0 0 23 (Route.bc (Route.ab part854)) (Route.bc (Route.ab part854))))
private theorem part885 : Route 4 12 13 7 51 20 0 :=
  (Route.bc (Route.split 4 13 6 6 3 4 27 24 0 0 20 (Route.bc part875) (Route.bc part884)))
private theorem part886 : Route 8 12 13 14 44 40 0 :=
  (Route.ab (Route.bc (Route.split 12 13 4 4 7 7 20 20 0 0 44 (Route.bc (Route.ab part885)) (Route.bc (Route.ab part885)))))
private theorem part887 : Route 12 13 16 27 81 0 31 :=
  (Route.split 12 13 8 8 13 14 41 40 0 0 31 (Route.bc (Route.ab part883)) (Route.bc (Route.ab part886)))
private theorem part888 : Route 13 16 23 53 0 56 55 :=
  (Route.split 13 16 11 12 26 27 0 0 25 31 55 (Route.bc (Route.ab part842)) (Route.bc (Route.ab part887)))
private theorem part889 : Route 1 3 5 0 7 0 2 :=
  (Route.split 1 3 2 3 0 0 3 4 0 0 2 (Route.bc part17) part236)
private theorem part890 : Route 3 3 5 0 2 7 4 :=
  (Route.bc (Route.split 3 5 1 2 0 0 0 2 2 2 7 (Route.bc (Route.ab part889)) (Route.bc (Route.ab part487))))
private theorem part891 : Route 3 5 5 0 4 6 7 :=
  (Route.split 3 5 2 3 0 0 2 2 2 4 7 (Route.bc (Route.ab part487)) (Route.bc part890))
private theorem part892 : Route 3 5 11 1 8 12 6 :=
  (Route.split 3 5 5 6 0 1 4 4 6 6 6 part891 part506)
private theorem part893 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part521))))
private theorem part894 : Route 3 3 5 1 2 7 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 4 2 (Route.bc (Route.ab part52)) (Route.bc part893))
private theorem part895 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part52)) (Route.bc part134))
private theorem part896 : Route 3 5 6 1 4 5 7 :=
  (Route.split 3 5 3 3 1 0 2 2 2 3 7 (Route.bc part894) (Route.bc part895))
private theorem part897 : Route 3 5 11 2 7 9 6 :=
  (Route.split 3 5 5 6 1 1 3 4 4 5 6 part470 part896)
private theorem part898 : Route 5 6 11 3 21 6 12 :=
  (Route.bc (Route.split 5 11 3 3 1 2 12 9 6 6 6 (Route.bc (Route.ab part892)) (Route.bc (Route.ab part897))))
private theorem part899 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part13) (Route.bc part13))
private theorem part900 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part411))))
private theorem part901 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part899)) (Route.bc (Route.ab part900)))
private theorem part902 : Route 5 6 11 4 20 3 12 :=
  (Route.split 5 6 5 6 2 2 8 12 2 1 12 (Route.bc part471) part901)
private theorem part903 : Route 6 10 11 7 9 17 24 :=
  (Route.bc (Route.split 6 11 5 5 3 4 6 3 12 12 17 (Route.bc (Route.ab part898)) (Route.bc (Route.ab part902))))
private theorem part904 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part337)) (Route.bc part164)))
private theorem part905 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part161) (Route.bc part161))
private theorem part906 : Route 3 5 11 1 5 9 8 :=
  (Route.split 3 5 5 6 1 0 3 2 3 6 8 part904 part905)
private theorem part907 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part291 part82)
private theorem part908 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part81) part91)
private theorem part909 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part908 part530)
private theorem part910 : Route 2 5 11 1 5 8 4 :=
  (Route.bc (Route.split 2 11 2 3 0 1 2 3 2 2 8 (Route.bc part907) (Route.bc part909)))
private theorem part911 : Route 4 5 11 2 4 16 8 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 8 8 4 4 4 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part910)))))
private theorem part912 : Route 5 7 11 3 25 3 16 :=
  (Route.bc (Route.split 5 11 3 4 1 2 9 16 8 8 3 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part911))))
private theorem part913 : Route 4 4 5 1 2 9 5 :=
  (Route.split 4 4 2 3 0 1 1 1 4 5 5 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part110)))
private theorem part914 : Route 4 5 7 2 15 9 1 :=
  (Route.split 4 5 3 4 1 1 6 9 4 5 1 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part913)))
private theorem part915 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part13))))
private theorem part916 : Route 3 5 7 1 6 5 7 :=
  (Route.split 3 5 3 4 0 1 2 4 3 2 7 (Route.bc part895) (Route.bc part915))
private theorem part917 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part41 part386)
private theorem part918 : Route 2 5 7 2 5 3 3 :=
  (Route.bc (Route.split 2 7 2 3 1 1 2 3 1 2 3 (Route.bc part917) (Route.bc part339)))
private theorem part919 : Route 4 5 7 3 4 8 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 1 3 5 3 3 4 (Route.bc (Route.ab part918)) (Route.bc (Route.ab part708)))))
private theorem part920 : Route 5 7 7 4 13 3 13 :=
  (Route.bc (Route.split 5 7 3 4 1 3 5 8 7 6 3 (Route.bc (Route.ab part916)) (Route.bc (Route.ab part919))))
private theorem part921 : Route 5 7 11 6 22 4 11 :=
  (Route.split 5 7 4 7 2 4 9 13 1 3 11 (Route.bc (Route.ab part914)) part920)
private theorem part922 : Route 7 10 11 9 7 19 27 :=
  (Route.bc (Route.split 7 11 5 5 3 6 3 4 16 11 19 (Route.bc (Route.ab part912)) (Route.bc (Route.ab part921))))
private theorem part923 : Route 10 11 13 16 36 51 0 :=
  (Route.split 10 11 6 7 7 9 17 19 24 27 0 (Route.bc (Route.ab part903)) (Route.bc (Route.ab part922)))
private theorem part924 : Route 11 13 17 27 87 0 25 :=
  (Route.split 11 13 7 10 11 16 36 51 0 0 25 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part923)))
private theorem part925 : Route 3 6 8 0 6 13 6 :=
  (Route.bc (Route.split 3 8 3 3 0 0 3 3 3 3 13 (Route.bc part557) (Route.bc part557)))
private theorem part926 : Route 3 8 12 3 11 9 10 :=
  (Route.split 3 8 6 6 3 0 5 6 3 6 10 (Route.bc part653) (Route.bc part925))
private theorem part927 : Route 3 4 5 0 2 5 7 :=
  (Route.split 3 4 2 3 0 0 1 1 2 3 7 (Route.bc (Route.ab part628)) (Route.bc part147))
private theorem part928 : Route 3 5 9 1 5 14 4 :=
  (Route.split 3 5 4 5 0 1 2 3 7 7 4 (Route.bc part927) (Route.bc part470))
private theorem part929 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part147) part156)
private theorem part930 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part52 part59)
private theorem part931 : Route 3 5 7 2 4 5 6 :=
  (Route.bc (Route.split 3 7 2 3 1 1 2 2 2 4 5 (Route.bc (Route.ab part930)) (Route.bc part518)))
private theorem part932 : Route 3 7 9 3 6 12 4 :=
  (Route.split 3 7 4 5 1 2 2 4 6 6 4 (Route.bc part929) (Route.bc part931))
private theorem part933 : Route 3 9 12 4 11 8 11 :=
  (Route.split 3 9 5 7 1 3 5 6 4 4 11 (Route.bc part928) (Route.bc part932))
private theorem part934 : Route 3 12 17 7 22 21 5 :=
  (Route.split 3 12 8 9 3 4 11 11 10 11 5 (Route.bc part926) (Route.bc part933))
private theorem part935 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part21 part21)
private theorem part936 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))
private theorem part937 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 1 0 1 4 6 5 3 (Route.bc part156) (Route.bc part936))
private theorem part938 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part935)) (Route.bc part937)))
private theorem part939 : Route 3 6 8 2 5 10 5 :=
  (Route.split 3 6 3 5 1 1 1 4 4 6 5 (Route.bc part572) (Route.bc part506))
private theorem part940 : Route 3 8 12 3 10 11 9 :=
  (Route.split 3 8 6 6 1 2 5 5 6 5 9 (Route.bc part938) (Route.bc part939))
private theorem part941 : Route 3 4 12 1 5 13 5 :=
  (Route.split 3 4 5 7 0 1 2 3 6 7 5 part54 part722)
private theorem part942 : Route 3 5 12 2 8 12 5 :=
  (Route.split 3 5 6 6 1 1 4 4 6 6 5 part506 part506)
private theorem part943 : Route 3 9 12 3 13 11 10 :=
  (Route.bc (Route.split 3 12 4 5 1 2 5 8 5 5 11 (Route.bc part941) (Route.bc part942)))
private theorem part944 : Route 3 12 17 6 23 19 8 :=
  (Route.split 3 12 8 9 3 3 10 13 9 10 8 (Route.bc part940) (Route.bc part943))
private theorem part945 : Route 6 12 17 13 16 40 13 :=
  (Route.ab (Route.bc (Route.split 12 17 3 3 7 6 21 19 5 8 16 (Route.bc (Route.ab part934)) (Route.bc (Route.ab part944)))))
private theorem part946 : Route 2 2 12 0 4 8 2 :=
  (Route.split 2 2 6 6 0 0 2 2 4 4 2 part531 part531)
private theorem part947 : Route 2 2 12 1 3 8 1 :=
  (Route.split 2 2 6 6 0 1 2 1 4 4 1 part531 part590)
private theorem part948 : Route 2 4 12 1 16 3 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 8 8 2 1 3 (Route.bc (Route.ab part946)) (Route.bc (Route.ab part947))))
private theorem part949 : Route 4 4 12 2 6 15 6 :=
  (Route.bc (Route.split 4 12 2 2 1 1 3 3 3 3 15 (Route.bc (Route.ab part948)) (Route.bc (Route.ab part948))))
private theorem part950 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part104) part105)
private theorem part951 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part950))))
private theorem part952 : Route 4 4 12 2 3 15 7 :=
  (Route.split 4 4 6 6 1 1 2 1 7 8 7 part577 part951)
private theorem part953 : Route 4 8 12 4 9 13 13 :=
  (Route.bc (Route.split 4 12 4 4 2 2 6 3 6 7 13 (Route.bc part949) (Route.bc part952)))
private theorem part954 : Route 7 8 12 7 6 24 22 :=
  (Route.ab (Route.bc (Route.split 8 12 3 4 3 4 11 13 9 13 6 (Route.bc (Route.ab part940)) (Route.bc (Route.ab part953)))))
private theorem part955 : Route 2 3 12 1 12 3 2 :=
  (Route.split 2 3 6 6 1 0 6 6 1 2 2 part253 part589)
private theorem part956 : Route 3 4 12 2 6 11 4 :=
  (Route.bc (Route.split 3 12 2 2 1 1 3 3 2 2 11 (Route.bc (Route.ab part955)) (Route.bc (Route.ab part955))))
private theorem part957 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part134 part134)
private theorem part958 : Route 3 3 12 1 3 12 4 :=
  (Route.split 3 3 6 6 0 1 2 1 6 6 4 part957 part572)
private theorem part959 : Route 3 5 12 2 6 11 6 :=
  (Route.bc (Route.split 3 12 2 3 1 1 3 3 2 4 11 (Route.bc (Route.ab part955)) (Route.bc part958)))
private theorem part960 : Route 3 9 12 4 12 9 10 :=
  (Route.bc (Route.split 3 12 4 5 2 2 6 6 4 6 9 (Route.bc part956) (Route.bc part959)))
private theorem part961 : Route 2 2 12 0 3 9 2 :=
  (Route.split 2 2 6 6 0 0 1 2 5 4 2 part82 part531)
private theorem part962 : Route 2 4 12 1 6 8 3 :=
  (Route.bc (Route.split 2 12 2 2 1 0 3 3 1 2 8 (Route.bc part947) (Route.bc part961)))
private theorem part963 : Route 4 4 12 2 5 16 6 :=
  (Route.ab (Route.bc (Route.split 4 12 2 2 1 1 8 8 3 3 5 (Route.bc (Route.ab part962)) (Route.bc (Route.ab part962)))))
private theorem part964 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part85 part85)
private theorem part965 : Route 2 5 8 1 5 5 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 2 3 2 2 5 (Route.bc part964) (Route.bc part340)))
private theorem part966 : Route 4 5 8 2 4 10 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 5 5 4 4 4 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part965)))))
private theorem part967 : Route 4 5 12 3 6 15 7 :=
  (Route.split 4 5 4 8 1 2 2 4 5 10 7 (Route.bc part913) part966)
private theorem part968 : Route 4 9 12 5 11 13 13 :=
  (Route.bc (Route.split 4 12 4 5 2 3 5 6 6 7 13 (Route.bc part963) (Route.bc part967)))
private theorem part969 : Route 7 9 12 9 7 22 23 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 4 5 9 13 10 13 7 (Route.bc (Route.ab part960)) (Route.bc (Route.ab part968)))))
private theorem part970 : Route 7 12 17 16 13 45 15 :=
  (Route.split 7 12 8 9 7 9 6 7 22 23 15 (Route.bc part954) (Route.bc part969))
private theorem part971 : Route 12 13 17 29 85 0 28 :=
  (Route.bc (Route.split 12 17 6 7 13 16 40 45 13 15 0 (Route.bc (Route.ab part945)) (Route.bc (Route.ab part970))))
private theorem part972 : Route 13 17 23 56 0 53 58 :=
  (Route.split 13 17 11 12 27 29 0 0 25 28 58 (Route.bc (Route.ab part924)) (Route.bc (Route.ab part971)))
private theorem part973 : Route 13 23 33 109 0 113 0 :=
  (Route.split 13 23 16 17 53 56 0 0 55 58 0 (Route.bc part888) (Route.bc part972))
private theorem part974 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 5 5 2 1 1 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part87))))
private theorem part975 : Route 2 6 7 1 15 1 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 5 10 2 3 1 (Route.bc (Route.ab part270)) (Route.bc part974)))
private theorem part976 : Route 4 6 7 2 14 2 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 1 1 5 5 14 (Route.bc (Route.ab part975)) (Route.bc (Route.ab part975)))))
private theorem part977 : Route 4 6 13 3 27 4 9 :=
  (Route.split 4 6 6 7 1 2 13 14 2 2 9 part831 part976)
private theorem part978 : Route 4 4 4 0 2 6 8 :=
  (Route.split 4 4 2 2 0 0 1 1 3 3 8 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part284)))
private theorem part979 : Route 4 4 7 1 9 14 1 :=
  (Route.split 4 4 3 4 1 0 3 6 6 8 1 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part978)))
private theorem part980 : Route 4 7 8 2 18 2 13 :=
  (Route.split 4 7 4 4 1 1 9 9 1 1 13 (Route.bc part979) (Route.bc part979))
private theorem part981 : Route 4 7 13 4 28 3 11 :=
  (Route.split 4 7 5 8 2 2 10 18 1 2 11 (Route.bc part494) part980)
private theorem part982 : Route 4 13 13 7 55 0 20 :=
  (Route.bc (Route.split 4 13 6 7 3 4 27 28 9 11 0 (Route.bc part977) (Route.bc part981)))
private theorem part983 : Route 8 13 13 14 48 0 40 :=
  (Route.ab (Route.bc (Route.split 13 13 4 4 7 7 0 0 20 20 48 (Route.bc (Route.ab part982)) (Route.bc (Route.ab part982)))))
private theorem part984 : Route 8 13 24 27 86 0 27 :=
  (Route.split 8 13 11 13 13 14 38 48 0 0 27 (Route.bc part840) part983)
private theorem part985 : Route 13 16 24 54 0 59 54 :=
  (Route.bc (Route.split 13 24 8 8 27 27 0 0 27 27 59 (Route.bc (Route.ab part984)) (Route.bc (Route.ab part984))))
private theorem part986 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part531)) (Route.bc part253)))
private theorem part987 : Route 4 5 6 2 9 2 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 1 1 4 4 9 (Route.bc (Route.ab part986)) (Route.bc (Route.ab part986)))))
private theorem part988 : Route 2 5 6 0 5 4 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 2 3 2 3 4 (Route.bc part531) (Route.bc part530)))
private theorem part989 : Route 5 5 6 1 4 10 11 :=
  (Route.ab (Route.bc (Route.split 5 6 2 3 0 1 4 6 5 6 4 (Route.bc (Route.ab part988)) (Route.bc (Route.ab part506)))))
private theorem part990 : Route 5 6 9 3 6 19 8 :=
  (Route.split 5 6 4 5 2 1 2 4 8 11 8 (Route.bc (Route.ab part987)) (Route.bc part989))
private theorem part991 : Route 4 5 6 2 4 6 8 :=
  (Route.split 4 5 3 3 1 1 2 2 3 3 8 (Route.bc (Route.ab part777)) (Route.bc (Route.ab part777)))
private theorem part992 : Route 4 6 9 3 6 16 5 :=
  (Route.split 4 6 4 5 1 2 2 4 8 8 5 (Route.bc part577) (Route.bc part991))
private theorem part993 : Route 6 8 9 6 32 3 10 :=
  (Route.bc (Route.split 6 9 4 4 3 3 16 16 5 5 3 (Route.bc (Route.ab part992)) (Route.bc (Route.ab part992))))
private theorem part994 : Route 6 9 13 9 51 18 0 :=
  (Route.split 6 9 5 8 3 6 19 32 8 10 0 (Route.bc (Route.ab part990)) (Route.bc part993))
private theorem part995 : Route 9 12 13 18 36 42 0 :=
  (Route.bc (Route.split 9 13 6 6 9 9 18 18 0 0 42 (Route.bc (Route.ab part994)) (Route.bc (Route.ab part994))))
private theorem part996 : Route 6 6 9 3 3 25 11 :=
  (Route.split 6 6 4 5 1 2 2 1 11 14 11 (Route.bc (Route.ab part831)) (Route.bc (Route.ab part901)))
private theorem part997 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part13))))
private theorem part998 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part13)) (Route.bc part997))
private theorem part999 : Route 3 6 9 3 5 12 3 :=
  (Route.split 3 6 4 5 0 3 2 3 7 5 3 (Route.bc part650) (Route.bc part998))
private theorem part1000 : Route 3 4 6 0 3 7 6 :=
  (Route.split 3 4 3 3 0 0 1 2 4 3 6 (Route.bc part209) (Route.bc part175))
private theorem part1001 : Route 3 6 9 1 7 12 6 :=
  (Route.split 3 6 4 5 0 1 3 4 6 6 6 (Route.bc part1000) (Route.bc part506))
private theorem part1002 : Route 6 6 9 4 4 24 9 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 1 12 12 3 6 4 (Route.bc (Route.ab part999)) (Route.bc (Route.ab part1001)))))
private theorem part1003 : Route 6 9 12 7 7 20 21 :=
  (Route.split 6 9 6 6 3 4 3 4 11 9 21 (Route.bc part996) (Route.bc part1002))
private theorem part1004 : Route 3 4 12 2 2 14 4 :=
  (Route.split 3 4 6 6 1 1 1 1 7 7 4 part138 part138)
private theorem part1005 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part53)) (Route.bc part54))
private theorem part1006 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part24)) (Route.bc part201))
private theorem part1007 : Route 3 5 6 1 6 6 5 :=
  (Route.split 3 5 3 3 0 1 4 2 3 3 5 (Route.bc part1006) (Route.bc part202))
private theorem part1008 : Route 3 5 12 1 9 15 5 :=
  (Route.split 3 5 6 6 0 1 3 6 9 6 5 part1005 part1007)
private theorem part1009 : Route 3 9 12 3 11 13 9 :=
  (Route.bc (Route.split 3 12 4 5 2 1 2 9 4 5 13 (Route.bc part1004) (Route.bc part1008)))
private theorem part1010 : Route 4 6 9 2 5 18 6 :=
  (Route.split 4 6 4 5 1 1 2 3 8 10 6 (Route.bc part577) (Route.bc part806))
private theorem part1011 : Route 4 9 12 4 10 12 16 :=
  (Route.split 4 9 6 6 2 2 5 5 6 6 16 (Route.bc part1010) (Route.bc part1010))
private theorem part1012 : Route 7 9 12 7 7 25 25 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 3 4 13 12 9 16 7 (Route.bc (Route.ab part1009)) (Route.bc (Route.ab part1011)))))
private theorem part1013 : Route 9 12 13 14 45 46 0 :=
  (Route.split 9 12 6 7 7 7 20 25 21 25 0 (Route.bc (Route.ab part1003)) (Route.bc (Route.ab part1012)))
private theorem part1014 : Route 9 13 24 32 81 0 28 :=
  (Route.split 9 13 12 12 18 14 36 45 0 0 28 (Route.bc part995) (Route.bc part1013))
private theorem part1015 : Route 13 17 24 59 0 54 55 :=
  (Route.bc (Route.split 13 24 8 9 27 32 0 0 27 28 54 (Route.bc (Route.ab part984)) (Route.bc (Route.ab part1014))))
private theorem part1016 : Route 13 24 33 113 0 109 0 :=
  (Route.split 13 24 16 17 54 59 0 0 54 55 0 (Route.bc part985) (Route.bc part1015))
private theorem part1017 : Route 13 33 47 222 0 0 0 :=
  (Route.split 13 33 23 24 109 113 0 0 0 0 0 (Route.bc part973) (Route.bc part1016))
theorem route_13_33_47 : Route 13 33 47 222 0 0 0 := part1017
private theorem part1018 : Route 4 6 13 2 30 25 0 :=
  (Route.bc (Route.split 4 13 3 3 1 1 15 15 0 0 25 (Route.bc (Route.ab part874)) (Route.bc (Route.ab part874))))
private theorem part1019 : Route 4 12 13 6 53 21 0 :=
  (Route.bc (Route.split 4 13 6 6 2 4 30 23 0 0 21 (Route.bc part1018) (Route.bc part594)))
private theorem part1020 : Route 8 12 13 12 47 42 0 :=
  (Route.ab (Route.bc (Route.split 12 13 4 4 6 6 21 21 0 0 47 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1019)))))
private theorem part1021 : Route 12 13 17 26 88 0 33 :=
  (Route.split 12 13 8 9 12 14 42 46 0 0 33 (Route.bc (Route.ab part1020)) (Route.bc (Route.ab part1013)))
private theorem part1022 : Route 13 17 24 55 0 61 59 :=
  (Route.split 13 17 12 12 26 29 0 0 33 28 59 (Route.bc (Route.ab part1021)) (Route.bc (Route.ab part971)))
private theorem part1023 : Route 13 17 48 114 0 115 0 :=
  (Route.split 13 17 24 24 59 55 0 0 54 61 0 part1015 part1022)
private theorem part1024 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part1025 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part1024)
private theorem part1026 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part1025) (Route.bc (Route.ab part603))))
private theorem part1027 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part1026) (Route.bc part51))
private theorem part1028 : Route 3 3 4 1 3 7 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part1027)) (Route.bc (Route.ab part599)))))
private theorem part1029 : Route 3 4 5 1 11 1 3 :=
  (Route.split 3 4 2 3 0 1 4 7 1 0 3 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part1028)))
private theorem part1030 : Route 3 5 7 1 19 6 1 :=
  (Route.split 3 5 3 4 0 1 8 11 3 3 1 (Route.bc (Route.ab part895)) (Route.bc part1029))
private theorem part1031 : Route 3 5 13 2 33 12 0 :=
  (Route.split 3 5 6 7 1 1 14 19 6 6 0 part183 part1030)
private theorem part1032 : Route 3 9 13 4 57 10 0 :=
  (Route.bc (Route.split 3 13 4 5 2 2 24 33 0 0 10 (Route.bc part837) (Route.bc part1031)))
private theorem part1033 : Route 6 9 13 8 53 20 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 4 4 10 10 0 0 53 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1032)))))
private theorem part1034 : Route 6 13 17 15 100 0 13 :=
  (Route.split 6 13 8 9 7 8 47 53 0 0 13 (Route.bc part839) (Route.bc part1033))
private theorem part1035 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part3) part763)
private theorem part1036 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part51) (Route.bc part25))
private theorem part1037 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 0 0 0 8 (Route.bc (Route.ab part1036)) (Route.bc (Route.ab part1035)))))
private theorem part1038 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part1035)) (Route.bc (Route.ab part1037))))
private theorem part1039 : Route 3 5 6 2 3 3 7 :=
  (Route.split 3 5 3 3 2 0 2 1 0 3 7 (Route.bc part1038) (Route.bc part161))
private theorem part1040 : Route 3 6 8 2 4 13 3 :=
  (Route.split 3 6 3 5 0 2 1 3 6 7 3 (Route.bc part711) (Route.bc part1039))
private theorem part1041 : Route 6 6 8 3 3 24 9 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 2 1 13 11 3 6 3 (Route.bc (Route.ab part1040)) (Route.bc (Route.ab part938)))))
private theorem part1042 : Route 4 6 6 0 12 2 14 :=
  (Route.split 4 6 3 3 0 0 6 6 1 1 14 (Route.bc (Route.ab part858)) (Route.bc (Route.ab part858)))
private theorem part1043 : Route 5 6 6 3 9 2 13 :=
  (Route.bc (Route.split 5 6 3 3 2 1 3 6 7 6 2 (Route.bc (Route.ab part1039)) (Route.bc (Route.ab part506))))
private theorem part1044 : Route 6 6 9 3 4 27 9 :=
  (Route.split 6 6 4 5 0 3 2 2 14 13 9 (Route.bc (Route.ab part1042)) (Route.bc (Route.ab part1043)))
private theorem part1045 : Route 6 6 17 6 7 51 6 :=
  (Route.split 6 6 8 9 3 3 3 4 24 27 6 part1041 part1044)
private theorem part1046 : Route 2 3 10 1 14 3 1 :=
  (Route.split 2 3 5 5 1 0 7 7 1 2 1 part13 part487)
private theorem part1047 : Route 3 6 10 2 6 13 5 :=
  (Route.bc (Route.split 3 10 2 4 1 1 3 3 1 4 13 (Route.bc (Route.ab part1046)) (Route.bc part32)))
private theorem part1048 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part82))))
private theorem part1049 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part96)))
private theorem part1050 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part1049) (Route.bc part484))
private theorem part1051 : Route 4 5 6 1 2 9 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 1 4 5 9 (Route.bc (Route.ab part1048)) (Route.bc (Route.ab part1050))))
private theorem part1052 : Route 2 5 6 2 3 4 2 :=
  (Route.split 2 5 2 4 1 1 1 2 1 3 2 (Route.bc part465) (Route.bc part707))
private theorem part1053 : Route 4 5 6 2 3 8 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 2 4 4 5 2 3 (Route.bc (Route.ab part988)) (Route.bc (Route.ab part1052)))))
private theorem part1054 : Route 4 6 10 3 5 16 7 :=
  (Route.split 4 6 5 5 1 2 2 3 9 7 7 (Route.bc part1051) (Route.bc part1053))
private theorem part1055 : Route 6 7 10 5 29 3 12 :=
  (Route.bc (Route.split 6 10 3 4 2 3 13 16 5 7 3 (Route.bc (Route.ab part1047)) (Route.bc (Route.ab part1054))))
private theorem part1056 : Route 6 7 17 7 51 6 10 :=
  (Route.split 6 7 7 10 2 5 22 29 3 3 10 part716 part1055)
private theorem part1057 : Route 6 13 17 13 102 0 16 :=
  (Route.bc (Route.split 6 17 6 7 6 7 51 51 6 10 0 (Route.bc (Route.ab part1045)) (Route.bc part1056)))
private theorem part1058 : Route 12 13 17 28 87 0 29 :=
  (Route.ab (Route.bc (Route.split 13 17 6 6 15 13 0 0 13 16 87 (Route.bc (Route.ab part1034)) (Route.bc (Route.ab part1057)))))
private theorem part1059 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part41))))
private theorem part1060 : Route 2 3 7 1 8 6 0 :=
  (Route.split 2 3 3 4 0 1 4 4 3 3 0 (Route.bc part1059) part393)
private theorem part1061 : Route 2 3 13 1 14 12 0 :=
  (Route.split 2 3 6 7 0 1 6 8 6 6 0 part829 part1060)
private theorem part1062 : Route 2 6 13 2 27 11 0 :=
  (Route.bc (Route.split 2 13 3 3 1 1 14 13 0 0 11 (Route.bc part1061) (Route.bc part836)))
private theorem part1063 : Route 4 6 13 4 25 22 0 :=
  (Route.ab (Route.bc (Route.split 6 13 2 2 2 2 11 11 0 0 25 (Route.bc (Route.ab part1062)) (Route.bc (Route.ab part1062)))))
private theorem part1064 : Route 2 6 6 0 15 1 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 10 2 4 1 (Route.bc (Route.ab part82)) (Route.bc part1048)))
private theorem part1065 : Route 2 3 7 1 5 8 0 :=
  (Route.split 2 3 3 4 0 1 2 3 4 4 0 (Route.bc part606) part599)
private theorem part1066 : Route 2 6 7 1 13 8 0 :=
  (Route.bc (Route.split 2 7 3 3 0 1 8 5 0 0 8 (Route.bc part863) (Route.bc part1065)))
private theorem part1067 : Route 2 6 13 1 28 14 0 :=
  (Route.split 2 6 6 7 0 1 15 13 6 8 0 (Route.bc part1064) part1066)
private theorem part1068 : Route 4 6 13 3 26 25 0 :=
  (Route.ab (Route.bc (Route.split 6 13 2 2 2 1 11 14 0 0 26 (Route.bc (Route.ab part1062)) (Route.bc (Route.ab part1067)))))
private theorem part1069 : Route 6 8 13 7 47 22 0 :=
  (Route.bc (Route.split 6 13 4 4 4 3 22 25 0 0 22 (Route.bc (Route.ab part1063)) (Route.bc (Route.ab part1068))))
private theorem part1070 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part41)) (Route.bc part52))
private theorem part1071 : Route 3 4 5 0 10 5 2 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 1 1 5 (Route.bc (Route.ab part1070)) (Route.bc (Route.ab part1070))))
private theorem part1072 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part265))))
private theorem part1073 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part1072) (Route.bc part1036))
private theorem part1074 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part1075 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part1074) part14)
private theorem part1076 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part1075)) (Route.bc part379))
private theorem part1077 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part1073)) (Route.bc (Route.ab part1076)))))
private theorem part1078 : Route 3 5 9 0 25 3 5 :=
  (Route.split 3 5 4 5 0 0 10 15 2 1 5 (Route.bc part1071) part1077)
private theorem part1079 : Route 3 3 8 1 9 11 0 :=
  (Route.split 3 3 3 5 0 1 5 4 3 8 0 (Route.bc (Route.ab (Route.bc part134))) part786)
private theorem part1080 : Route 3 6 8 2 22 8 0 :=
  (Route.bc (Route.split 3 8 3 3 1 1 11 11 0 0 8 (Route.bc (Route.ab part1079)) (Route.bc (Route.ab part1079))))
private theorem part1081 : Route 3 8 9 3 33 0 7 :=
  (Route.split 3 8 3 6 1 2 11 22 0 0 7 (Route.bc (Route.ab part1079)) (Route.bc part1080))
private theorem part1082 : Route 3 9 13 3 58 12 0 :=
  (Route.split 3 9 5 8 0 3 25 33 5 7 0 (Route.bc part1078) (Route.bc part1081))
private theorem part1083 : Route 6 9 13 7 54 22 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 4 3 10 12 0 0 54 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1082)))))
private theorem part1084 : Route 6 13 17 14 101 0 15 :=
  (Route.split 6 13 8 9 7 7 47 54 0 0 15 (Route.bc part1069) (Route.bc part1083))
private theorem part1085 : Route 12 13 17 29 86 0 28 :=
  (Route.ab (Route.bc (Route.split 13 17 6 6 15 14 0 0 13 15 86 (Route.bc (Route.ab part1034)) (Route.bc (Route.ab part1084)))))
private theorem part1086 : Route 13 17 24 57 0 57 58 :=
  (Route.split 13 17 12 12 28 29 0 0 29 28 58 (Route.bc (Route.ab part1058)) (Route.bc (Route.ab part1085)))
private theorem part1087 : Route 1 2 3 1 1 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 0 0 1 0 (Route.bc (Route.ab part434)) (Route.bc part603)))
private theorem part1088 : Route 2 3 3 1 1 1 3 :=
  (Route.bc (Route.split 2 3 1 2 1 0 0 1 1 2 1 (Route.bc (Route.ab part1087)) (Route.bc part41)))
private theorem part1089 : Route 3 3 3 1 1 2 5 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 1 1 2 3 1 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part1088)))))
private theorem part1090 : Route 3 3 5 1 2 8 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 5 2 (Route.bc (Route.ab part52)) (Route.bc part1089))
private theorem part1091 : Route 3 3 9 1 3 15 2 :=
  (Route.split 3 3 4 5 0 1 1 2 7 8 2 part147 part1090)
private theorem part1092 : Route 3 6 9 2 26 2 5 :=
  (Route.bc (Route.split 3 9 3 3 1 1 15 11 2 3 2 (Route.bc (Route.ab part1091)) (Route.bc (Route.ab part257))))
private theorem part1093 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part15 (Route.ab part433))
private theorem part1094 : Route 1 2 3 1 1 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 0 1 1 0 1 (Route.bc part613) (Route.bc part1093)))
private theorem part1095 : Route 2 2 3 1 1 2 2 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 1 1 1 (Route.bc (Route.ab part1094)) (Route.bc (Route.ab part207)))))
private theorem part1096 : Route 2 3 4 1 1 4 2 :=
  (Route.split 2 3 2 2 0 1 0 1 2 2 2 (Route.bc part81) (Route.bc part1095))
private theorem part1097 : Route 3 4 4 1 8 1 4 :=
  (Route.bc (Route.split 3 4 2 2 1 0 4 4 2 2 1 (Route.bc (Route.ab part1096)) (Route.bc (Route.ab part678))))
private theorem part1098 : Route 3 4 7 1 14 7 1 :=
  (Route.split 3 4 3 4 0 1 6 8 3 4 1 (Route.bc (Route.ab part175)) (Route.bc part1097))
private theorem part1099 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 2 4 2 1 1 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part605)))
private theorem part1100 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part1099))))
private theorem part1101 : Route 3 4 5 1 9 1 4 :=
  (Route.split 3 4 2 3 1 0 3 6 0 1 4 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part1100)))
private theorem part1102 : Route 3 5 7 1 17 7 1 :=
  (Route.split 3 5 3 4 0 1 8 9 3 4 1 (Route.bc (Route.ab part895)) (Route.bc part1101))
private theorem part1103 : Route 3 7 9 2 31 2 6 :=
  (Route.split 3 7 4 5 1 1 14 17 1 1 6 (Route.bc part1098) (Route.bc part1102))
private theorem part1104 : Route 3 9 13 4 57 11 0 :=
  (Route.split 3 9 6 7 2 2 26 31 5 6 0 (Route.bc part1092) (Route.bc part1103))
private theorem part1105 : Route 6 9 13 8 53 21 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 4 4 10 11 0 0 53 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1104)))))
private theorem part1106 : Route 6 13 17 15 100 0 14 :=
  (Route.split 6 13 8 9 7 8 47 53 0 0 14 (Route.bc part1069) (Route.bc part1105))
private theorem part1107 : Route 12 13 17 29 86 0 29 :=
  (Route.ab (Route.bc (Route.split 13 17 6 6 14 15 0 0 15 14 86 (Route.bc (Route.ab part1084)) (Route.bc (Route.ab part1106)))))
private theorem part1108 : Route 13 17 24 58 0 57 57 :=
  (Route.split 13 17 12 12 29 29 0 0 29 28 57 (Route.bc (Route.ab part1107)) (Route.bc (Route.ab part1085)))
private theorem part1109 : Route 13 17 48 115 0 114 0 :=
  (Route.split 13 17 24 24 57 58 0 0 57 57 0 part1086 part1108)
private theorem part1110 : Route 13 34 48 229 0 0 0 :=
  (Route.bc (Route.split 13 48 17 17 114 115 0 0 0 0 0 (Route.bc part1023) (Route.bc part1109)))
theorem route_13_34_48 : Route 13 34 48 229 0 0 0 := part1110

end RectangularH3.SplitRoute26
