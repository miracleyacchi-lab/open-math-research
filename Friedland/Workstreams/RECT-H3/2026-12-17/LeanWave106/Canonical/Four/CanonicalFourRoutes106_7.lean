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
private theorem part5 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part6 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part7 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part8 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part6 part7)
private theorem part9 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part8)
private theorem part10 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part5 part9)
private theorem part11 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part10) (Route.bc (Route.ab part3))))
private theorem part12 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part11)))))
private theorem part13 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part12))))
private theorem part14 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part15 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab (Route.bc part14))))
private theorem part16 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part14)) part15)
private theorem part17 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part18 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part17))
private theorem part19 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab (Route.bc part18))))))
private theorem part20 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part16)) part19)
private theorem part21 : Route 3 4 5 1 6 7 1 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 0 1 7 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part14)
private theorem part23 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part24 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part23))
private theorem part25 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part22) (Route.bc part24))
private theorem part26 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part6)
private theorem part27 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part26) (Route.bc part1))
private theorem part28 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part27)
private theorem part29 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part30 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part28)) (Route.bc part29))
private theorem part31 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part16)) (Route.bc part30))
private theorem part32 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part31)))))
private theorem part33 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part20)) (Route.bc part32))
private theorem part34 : Route 3 5 9 2 14 2 6 :=
  (Route.split 3 5 4 5 1 1 6 8 1 1 6 (Route.bc part21) part33)
private theorem part35 : Route 5 6 9 4 4 12 12 :=
  (Route.bc (Route.split 5 9 3 3 2 2 2 2 6 6 12 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34))))
private theorem part36 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))))
private theorem part37 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part14)))
private theorem part38 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part14)) (Route.ab part37))
private theorem part39 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part23)) (Route.bc part38))
private theorem part40 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part36 part39)
private theorem part41 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab (Route.bc part24))))))
private theorem part42 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part41 part36)
private theorem part43 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 1 0 9 9 1 2 1 (Route.bc part40) (Route.bc part42)))
private theorem part44 : Route 4 6 6 2 17 2 6 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 3 3 17 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part45 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part7)) part1)
private theorem part46 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part45) (Route.bc part2)))
private theorem part47 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part46)) (Route.bc part29))
private theorem part48 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part22)) (Route.bc part29))
private theorem part49 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part48))))
private theorem part50 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part47)) part49)
private theorem part51 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part41))))
private theorem part52 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part30)) part51)
private theorem part53 : Route 3 5 6 1 3 8 5 :=
  (Route.split 3 5 3 3 0 1 1 2 5 3 5 (Route.bc part50) (Route.bc part52))
private theorem part54 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part49) (Route.bc part49))
private theorem part55 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part40)) (Route.bc part54)))
private theorem part56 : Route 5 6 6 2 17 2 9 :=
  (Route.bc (Route.split 5 6 3 3 1 1 8 9 5 4 2 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part55))))
private theorem part57 : Route 6 6 9 4 4 15 15 :=
  (Route.split 6 6 4 5 2 2 2 2 6 9 15 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part56)))
private theorem part58 : Route 6 9 11 8 27 27 0 :=
  (Route.split 6 9 5 6 4 4 12 15 12 15 0 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part57)))
private theorem part59 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))
private theorem part60 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part59 part15)
private theorem part61 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part15 part16)
private theorem part62 : Route 2 2 9 0 3 6 2 :=
  (Route.split 2 2 4 5 0 0 1 2 3 3 2 part60 part61)
private theorem part63 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part28))))
private theorem part64 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part29) (Route.bc part63))
private theorem part65 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part29) part48)
private theorem part66 : Route 2 3 9 1 9 2 2 :=
  (Route.split 2 3 4 5 1 0 3 6 1 1 2 part64 part65)
private theorem part67 : Route 2 5 9 1 15 2 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 6 9 2 2 2 (Route.bc (Route.ab part62)) (Route.bc part66)))
private theorem part68 : Route 4 5 9 2 14 4 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 2 2 4 4 14 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))))
private theorem part69 : Route 5 7 9 4 6 12 14 :=
  (Route.bc (Route.split 5 9 3 4 2 2 2 4 6 8 12 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part68))))
private theorem part70 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part23) (Route.bc part23))
private theorem part71 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part64))))
private theorem part72 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part7)
private theorem part73 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part72))
private theorem part74 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part73)) (Route.bc part15))
private theorem part75 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part74)))
private theorem part76 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part75))) part49)
private theorem part77 : Route 3 3 9 1 4 7 4 :=
  (Route.split 3 3 4 5 1 0 1 3 3 4 4 part71 part76)
private theorem part78 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))))
private theorem part79 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part78))))
private theorem part80 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part81 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part80 part1)
private theorem part82 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part81) (Route.bc part81)))
private theorem part83 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part15) (Route.bc part15))
private theorem part84 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part83))))
private theorem part85 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))))
private theorem part86 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part48)))
private theorem part87 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part84)) (Route.bc part86))
private theorem part88 : Route 3 4 9 1 4 7 6 :=
  (Route.split 3 4 4 5 1 0 1 3 3 4 6 part79 part87)
private theorem part89 : Route 3 7 9 2 8 6 10 :=
  (Route.bc (Route.split 3 9 3 4 1 1 4 4 4 6 6 (Route.bc part77) (Route.bc part88)))
private theorem part90 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part39)))
private theorem part91 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part29) (Route.bc part29))
private theorem part92 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part93 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part92)) (Route.bc part38))
private theorem part94 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part93)))
private theorem part95 : Route 3 4 7 3 2 7 2 :=
  (Route.split 3 4 3 4 2 1 1 1 2 5 2 (Route.bc part90) (Route.bc part94))
private theorem part96 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65))))
private theorem part97 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part52) (Route.bc part96))
private theorem part98 : Route 3 7 9 4 6 7 6 :=
  (Route.split 3 7 4 5 3 1 2 4 2 5 6 (Route.bc part95) (Route.bc part97))
private theorem part99 : Route 6 7 9 6 4 13 16 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 4 6 7 10 6 4 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part98)))))
private theorem part100 : Route 7 9 11 10 25 30 0 :=
  (Route.split 7 9 5 6 4 6 12 13 14 16 0 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part99)))
private theorem part101 : Route 9 11 13 18 57 0 17 :=
  (Route.split 9 11 6 7 8 10 27 30 0 0 17 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part100)))
private theorem part102 : Route 5 5 6 2 2 14 7 :=
  (Route.split 5 5 3 3 1 1 1 1 7 7 7 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))
private theorem part103 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part104 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part103) part48)
private theorem part105 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part52))))
private theorem part106 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part74) part30)
private theorem part107 : Route 2 5 5 1 8 1 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 3 5 2 2 1 (Route.bc (Route.ab part61)) (Route.bc part106)))
private theorem part108 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part59 part16)
private theorem part109 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part23) part24)
private theorem part110 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part7 (Route.ab part7))
private theorem part111 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part110)
private theorem part112 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part72)
private theorem part113 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part112) (Route.bc (Route.ab part2))))
private theorem part114 : Route 1 3 3 0 3 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 1 2 1 1 1 (Route.bc part111) (Route.bc part113)))
private theorem part115 : Route 1 3 5 0 5 1 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 1 2 (Route.bc part23) part114)
private theorem part116 : Route 2 3 5 0 5 1 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 1 2 2 5 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part115)))))
private theorem part117 : Route 2 5 5 0 9 1 6 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 5 2 4 1 (Route.bc (Route.ab part108)) (Route.bc part116)))
private theorem part118 : Route 4 5 5 1 8 2 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 1 1 4 6 8 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part117)))))
private theorem part119 : Route 5 5 7 2 4 16 7 :=
  (Route.split 5 5 3 4 1 1 2 2 6 10 7 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part118)))
private theorem part120 : Route 5 5 13 4 6 30 5 :=
  (Route.split 5 5 6 7 2 2 2 4 14 16 5 part102 part119)
private theorem part121 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part14 part113)
private theorem part122 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part37 part16)
private theorem part123 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part121)) (Route.bc part122)))
private theorem part124 : Route 1 3 3 0 2 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 2 1 1 1 (Route.bc part112) (Route.bc part113)))
private theorem part125 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part9) (Route.bc part2)))
private theorem part126 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part113)))))
private theorem part127 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part22)) (Route.bc part126))
private theorem part128 : Route 3 3 3 1 1 3 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 1 2 2 2 1 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 3 3 5 1 2 5 4 :=
  (Route.split 3 3 2 3 0 1 1 1 2 3 4 (Route.bc (Route.ab part75)) part128)
private theorem part130 : Route 3 5 5 2 8 1 6 :=
  (Route.bc (Route.split 3 5 2 3 1 1 3 5 2 4 1 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part129))))
private theorem part131 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part121)) (Route.bc part108)))
private theorem part132 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part46))
private theorem part133 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part30))))
private theorem part134 : Route 3 3 5 1 1 5 4 :=
  (Route.split 3 3 2 3 0 1 1 0 2 3 4 (Route.bc (Route.ab part75)) part133)
private theorem part135 : Route 3 5 5 1 9 1 7 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 5 3 4 1 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 5 5 6 3 2 13 7 :=
  (Route.split 5 5 3 3 2 1 1 1 6 7 7 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part135)))
private theorem part137 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part103 part60)
private theorem part138 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part73 part14)
private theorem part139 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part22 part138)
private theorem part140 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part63 part60)
private theorem part141 : Route 2 3 7 1 2 5 2 :=
  (Route.bc (Route.split 2 7 1 2 0 1 1 1 1 1 5 (Route.bc (Route.ab part139)) (Route.bc part140)))
private theorem part142 : Route 2 5 7 1 3 5 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 1 2 2 2 5 (Route.bc part137) (Route.bc part141)))
private theorem part143 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part36 part93)
private theorem part144 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part49) part86)
private theorem part145 : Route 3 5 7 1 3 11 4 :=
  (Route.bc (Route.split 3 7 2 3 1 0 1 2 1 3 11 (Route.bc (Route.ab part143)) (Route.bc part144)))
private theorem part146 : Route 5 5 7 2 2 16 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 5 11 4 4 2 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part145)))))
private theorem part147 : Route 5 5 13 5 4 29 5 :=
  (Route.split 5 5 6 7 3 2 2 2 13 16 5 part136 part146)
private theorem part148 : Route 5 10 13 9 10 25 10 :=
  (Route.bc (Route.split 5 13 5 5 4 5 6 4 5 5 25 (Route.bc part120) (Route.bc part147)))
private theorem part149 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part125))
private theorem part150 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part24)))))
private theorem part151 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part48)))
private theorem part152 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part49) part151)
private theorem part153 : Route 3 5 7 2 3 10 3 :=
  (Route.bc (Route.split 3 7 2 3 1 1 1 2 1 2 10 (Route.bc (Route.ab part143)) (Route.bc part152)))
private theorem part154 : Route 5 6 7 3 19 2 8 :=
  (Route.bc (Route.split 5 7 3 3 2 1 10 9 3 5 2 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part97))))
private theorem part155 : Route 5 6 13 5 36 4 6 :=
  (Route.split 5 6 6 7 2 3 17 19 2 2 6 part56 part154)
private theorem part156 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part106))))
private theorem part157 : Route 3 5 7 2 4 9 4 :=
  (Route.split 3 5 3 4 1 1 2 2 4 5 4 (Route.bc part129) (Route.bc part156))
private theorem part158 : Route 3 3 5 0 2 5 5 :=
  (Route.split 3 3 2 3 0 0 1 1 2 3 5 (Route.bc (Route.ab part75)) part49)
private theorem part159 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48)))
private theorem part160 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part93)) (Route.bc part159))
private theorem part161 : Route 3 5 7 1 5 10 4 :=
  (Route.split 3 5 3 4 0 1 2 3 5 5 4 (Route.bc part158) (Route.bc part160))
private theorem part162 : Route 5 6 7 3 19 3 8 :=
  (Route.bc (Route.split 5 7 3 3 2 1 9 10 4 4 3 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part161))))
private theorem part163 : Route 5 6 13 5 36 5 6 :=
  (Route.split 5 6 6 7 2 3 17 19 2 3 6 part56 part162)
private theorem part164 : Route 6 10 13 10 9 31 12 :=
  (Route.bc (Route.split 6 13 5 5 5 5 4 5 6 6 31 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part163))))
private theorem part165 : Route 10 11 13 19 56 0 22 :=
  (Route.bc (Route.split 10 13 5 6 9 10 25 31 10 12 0 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part164))))
private theorem part166 : Route 11 13 19 37 0 39 38 :=
  (Route.split 11 13 9 10 18 19 0 0 17 22 38 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part165)))
private theorem part167 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part16) (Route.bc (Route.ab part92)))
private theorem part168 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part36 part167)
private theorem part169 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part140)) (Route.bc part168)))
private theorem part170 : Route 2 6 7 1 22 1 3 :=
  (Route.bc (Route.split 2 7 3 3 1 0 11 11 1 2 1 (Route.bc part143) (Route.bc part168)))
private theorem part171 : Route 2 7 11 2 38 6 0 :=
  (Route.split 2 7 5 6 1 1 16 22 3 3 0 (Route.bc part169) (Route.bc part170))
private theorem part172 : Route 4 7 11 4 36 12 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 6 6 0 0 36 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part171)))))
private theorem part173 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part16)) (Route.bc part48))
private theorem part174 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part22) (Route.bc part18))
private theorem part175 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part28))
private theorem part176 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part17) part175)
private theorem part177 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part174)))))
private theorem part178 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part177))))
private theorem part179 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part178)))
private theorem part180 : Route 3 5 7 1 18 2 4 :=
  (Route.split 3 5 2 5 0 1 5 13 1 1 4 (Route.bc (Route.ab part173)) part179)
private theorem part181 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part48) (Route.bc part30))
private theorem part182 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part19)))
private theorem part183 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part182)) (Route.bc (Route.ab (Route.bc part49))))
private theorem part184 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab part181)) (Route.bc part184))
private theorem part186 : Route 3 7 11 3 37 9 0 :=
  (Route.split 3 7 5 6 1 2 18 19 4 5 0 (Route.bc part180) (Route.bc part185))
private theorem part187 : Route 5 7 11 5 35 15 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 3 2 3 6 9 0 0 35 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part186)))))
private theorem part188 : Route 7 9 11 9 27 31 0 :=
  (Route.bc (Route.split 7 11 4 5 4 5 12 15 0 0 31 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part187))))
private theorem part189 : Route 7 10 11 10 30 30 0 :=
  (Route.bc (Route.split 7 11 5 5 5 5 15 15 0 0 30 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part187))))
private theorem part190 : Route 7 11 19 19 57 0 21 :=
  (Route.split 7 11 9 10 9 10 27 30 0 0 21 (Route.bc part188) (Route.bc part189))
private theorem part191 : Route 4 5 5 2 7 2 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 1 1 4 4 7 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107)))))
private theorem part192 : Route 5 5 7 3 3 15 6 :=
  (Route.split 5 5 3 4 1 2 1 2 7 8 6 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part191)))
private theorem part193 : Route 5 7 11 6 34 14 0 :=
  (Route.split 5 7 5 6 3 3 15 19 6 8 0 (Route.bc (Route.ab part192)) (Route.bc part162))
private theorem part194 : Route 7 10 11 11 29 29 0 :=
  (Route.bc (Route.split 7 11 5 5 6 5 14 15 0 0 29 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part187))))
private theorem part195 : Route 7 11 19 20 56 0 20 :=
  (Route.split 7 11 9 10 9 11 27 29 0 0 20 (Route.bc part188) (Route.bc part194))
private theorem part196 : Route 11 14 19 39 0 37 41 :=
  (Route.bc (Route.split 11 19 7 7 19 20 0 0 21 20 37 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part195))))
private theorem part197 : Route 11 19 27 76 0 79 0 :=
  (Route.split 11 19 13 14 37 39 0 0 38 41 0 (Route.bc part166) (Route.bc part196))
private theorem part198 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part16) (Route.bc part16))
private theorem part199 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part71)))
private theorem part200 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part4) (Route.bc part25))
private theorem part201 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part92)) part41)
private theorem part202 : Route 2 5 5 0 10 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 0 3 7 2 2 2 (Route.bc (Route.ab part61)) (Route.bc part201)))
private theorem part203 : Route 3 5 5 0 10 2 7 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 2 3 4 10 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part202)))))
private theorem part204 : Route 3 5 9 1 17 3 6 :=
  (Route.split 3 5 4 5 1 0 7 10 1 2 6 (Route.bc part199) part203)
private theorem part205 : Route 2 3 6 1 9 3 0 :=
  (Route.split 2 3 3 3 0 1 6 3 1 2 0 part19 (Route.bc part30))
private theorem part206 : Route 3 4 6 2 6 8 0 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 0 0 8 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part205))))
private theorem part207 : Route 3 3 6 0 6 10 1 :=
  (Route.split 3 3 3 3 0 0 3 3 5 5 1 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49)))
private theorem part208 : Route 3 5 6 1 9 9 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 3 6 0 1 9 (Route.bc (Route.ab part205)) (Route.bc part207)))
private theorem part209 : Route 3 6 9 3 15 1 7 :=
  (Route.split 3 6 4 5 2 1 6 9 0 1 7 (Route.bc part206) (Route.bc part208))
private theorem part210 : Route 3 9 11 4 32 13 0 :=
  (Route.split 3 9 5 6 1 3 17 15 6 7 0 (Route.bc part204) (Route.bc part209))
private theorem part211 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part18) (Route.bc part24))
private theorem part212 : Route 1 3 11 0 18 5 0 :=
  (Route.split 1 3 5 6 0 0 9 9 2 3 0 part174 part211)
private theorem part213 : Route 2 3 11 0 18 10 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 5 5 0 0 18 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part212)))))
private theorem part214 : Route 2 3 11 1 17 6 0 :=
  (Route.split 2 3 5 6 0 1 8 9 3 3 0 part20 part205)
private theorem part215 : Route 3 4 11 1 16 17 0 :=
  (Route.bc (Route.split 3 11 2 2 0 1 10 6 0 0 17 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part214))))
private theorem part216 : Route 3 5 11 2 17 16 0 :=
  (Route.split 3 5 5 6 1 1 8 9 7 9 0 (Route.bc part33) part208)
private theorem part217 : Route 3 9 11 3 33 15 0 :=
  (Route.bc (Route.split 3 11 4 5 1 2 16 17 0 0 15 (Route.bc part215) (Route.bc part216)))
private theorem part218 : Route 6 9 11 7 29 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 4 3 13 15 0 0 29 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part217)))))
private theorem part219 : Route 9 11 13 16 59 0 20 :=
  (Route.split 9 11 6 7 7 9 28 31 0 0 20 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part188)))
private theorem part220 : Route 3 3 11 1 11 17 0 :=
  (Route.split 3 3 5 6 1 0 5 6 7 10 0 part32 part207)
private theorem part221 : Route 3 6 11 2 22 16 0 :=
  (Route.bc (Route.split 3 11 3 3 1 1 11 11 0 0 16 (Route.bc part220) (Route.bc part220)))
private theorem part222 : Route 3 11 11 4 39 0 14 :=
  (Route.split 3 11 5 6 2 2 17 22 0 0 14 (Route.bc part216) (Route.bc part221))
private theorem part223 : Route 6 11 11 8 35 0 28 :=
  (Route.ab (Route.bc (Route.split 11 11 3 3 4 4 0 0 14 14 35 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part222)))))
private theorem part224 : Route 2 4 5 2 2 2 2 :=
  (Route.bc (Route.split 2 5 2 2 1 1 1 1 1 1 2 (Route.bc part122) (Route.bc part122)))
private theorem part225 : Route 4 5 5 3 6 1 7 :=
  (Route.bc (Route.split 4 5 2 3 2 1 2 4 2 5 1 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part160))))
private theorem part226 : Route 5 5 7 4 3 13 5 :=
  (Route.split 5 5 3 4 1 3 2 1 6 7 5 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part225)))
private theorem part227 : Route 4 5 7 2 15 2 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 1 1 3 3 15 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part228 : Route 5 6 7 3 3 14 9 :=
  (Route.bc (Route.split 5 7 2 4 1 2 1 2 3 6 14 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part227))))
private theorem part229 : Route 5 7 11 7 6 14 10 :=
  (Route.split 5 7 5 6 4 3 3 3 5 9 10 (Route.bc part226) (Route.bc part228))
private theorem part230 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part39)) part51)
private theorem part231 : Route 3 3 6 0 4 6 4 :=
  (Route.split 3 3 3 3 0 0 2 2 3 3 4 part51 part51)
private theorem part232 : Route 3 3 11 1 7 10 3 :=
  (Route.split 3 3 5 6 1 0 3 4 4 6 3 part230 part231)
private theorem part233 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part86) part79)
private theorem part234 : Route 3 4 11 2 3 9 5 :=
  (Route.split 3 4 4 7 1 1 1 2 3 6 5 part79 part233)
private theorem part235 : Route 3 7 11 3 10 8 8 :=
  (Route.bc (Route.split 3 11 3 4 1 2 7 3 3 5 8 (Route.bc part232) (Route.bc part234)))
private theorem part236 : Route 6 7 11 6 7 16 16 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 3 3 8 8 8 8 7 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235)))))
private theorem part237 : Route 7 11 11 13 30 0 26 :=
  (Route.bc (Route.split 7 11 5 6 7 6 14 16 10 16 0 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part236))))
private theorem part238 : Route 11 11 13 21 0 54 22 :=
  (Route.split 11 11 6 7 8 13 0 0 28 26 22 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part237)))
private theorem part239 : Route 11 13 20 37 0 42 38 :=
  (Route.split 11 13 9 11 16 21 0 0 20 22 38 (Route.bc (Route.ab part219)) (Route.bc part238))
private theorem part240 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part175)) part71)
private theorem part241 : Route 3 5 5 2 6 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 2 3 3 3 3 1 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part108) (Route.bc part122)))
private theorem part243 : Route 4 5 5 1 7 2 10 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 4 3 7 2 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part87))))
private theorem part244 : Route 5 5 7 3 3 16 5 :=
  (Route.split 5 5 3 4 2 1 1 2 6 10 5 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part243)))
private theorem part245 : Route 3 5 7 2 4 8 4 :=
  (Route.split 3 5 3 4 1 1 2 2 3 5 4 (Route.bc part52) (Route.bc part156))
private theorem part246 : Route 5 6 7 3 18 3 8 :=
  (Route.bc (Route.split 5 7 3 3 2 1 8 10 4 4 3 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part161))))
private theorem part247 : Route 5 7 11 6 34 13 0 :=
  (Route.split 5 7 5 6 3 3 16 18 5 8 0 (Route.bc (Route.ab part244)) (Route.bc part246))
private theorem part248 : Route 7 10 11 11 28 29 0 :=
  (Route.bc (Route.split 7 11 5 5 6 5 13 15 0 0 29 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part187))))
private theorem part249 : Route 7 11 20 21 58 0 19 :=
  (Route.split 7 11 10 10 10 11 30 28 0 0 19 (Route.bc part189) (Route.bc part248))
private theorem part250 : Route 11 14 20 42 0 37 38 :=
  (Route.bc (Route.split 11 20 7 7 21 21 0 0 19 19 37 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249))))
private theorem part251 : Route 11 20 27 79 0 76 0 :=
  (Route.split 11 20 13 14 37 42 0 0 38 38 0 (Route.bc part239) (Route.bc part250))
private theorem part252 : Route 11 27 39 155 0 0 0 :=
  (Route.split 11 27 19 20 76 79 0 0 0 0 0 (Route.bc part197) (Route.bc part251))
theorem route_11_27_39 : Route 11 27 39 155 0 0 0 := part252

end RectangularH3.SplitRoute26
