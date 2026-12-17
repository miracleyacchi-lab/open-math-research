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
private theorem part3 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part4 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part5 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part3)) (Route.bc part4))
private theorem part6 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part5 part5)
private theorem part7 : Route 3 4 6 0 4 6 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 3 3 6 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part8 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part9 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9))))
private theorem part11 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part8) (Route.bc part8)))
private theorem part12 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part13 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part12)
private theorem part14 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part13) (Route.bc part1))
private theorem part15 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part2)))
private theorem part16 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part15))
private theorem part17 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part11)) (Route.bc part16))
private theorem part18 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part10)) part17)
private theorem part19 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18))))
private theorem part20 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part18)) (Route.bc part19))
private theorem part21 : Route 3 6 9 3 7 11 3 :=
  (Route.split 3 6 4 5 0 3 4 3 6 5 3 (Route.bc part7) (Route.bc part20))
private theorem part22 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part14)
private theorem part23 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part4) (Route.bc part23))
private theorem part25 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part11) (Route.bc part11))
private theorem part26 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part27 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part26))))
private theorem part28 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part8) (Route.bc part11))
private theorem part29 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab (Route.bc part28))))))
private theorem part30 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part10)) part29)
private theorem part31 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part32 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part31)
private theorem part33 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part32))
private theorem part34 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part35 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part33)) (Route.bc part34))
private theorem part36 : Route 2 3 5 1 6 2 1 :=
  (Route.split 2 3 2 3 0 1 3 3 1 1 1 (Route.bc (Route.ab part35)) part17)
private theorem part37 : Route 3 4 5 1 4 6 3 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 2 2 1 6 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part36))))
private theorem part38 : Route 3 4 9 2 5 12 2 :=
  (Route.split 3 4 4 5 1 1 1 4 6 6 2 (Route.bc part27) part37)
private theorem part39 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part23) part5)
private theorem part40 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part34)
private theorem part41 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part40) part29)
private theorem part42 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 2 2 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part41))))
private theorem part43 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part8)) (Route.bc part9))
private theorem part44 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part45 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab (Route.bc part43))))))
private theorem part46 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part45)))
private theorem part47 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part44)) part46)
private theorem part48 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part39)) (Route.bc part47)))
private theorem part49 : Route 3 5 9 2 9 12 2 :=
  (Route.split 3 5 4 5 1 1 6 3 4 8 2 (Route.bc part42) (Route.bc part48))
private theorem part50 : Route 3 9 9 4 14 4 10 :=
  (Route.split 3 9 4 5 2 2 5 9 2 2 10 (Route.bc part38) (Route.bc part49))
private theorem part51 : Route 3 9 15 7 21 7 7 :=
  (Route.split 3 9 6 9 3 4 7 14 3 4 7 (Route.bc part21) part50)
private theorem part52 : Route 6 9 15 14 14 14 14 :=
  (Route.ab (Route.bc (Route.split 9 15 3 3 7 7 7 7 7 7 14 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51)))))
private theorem part53 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part54 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part53 part1)
private theorem part55 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part54) (Route.bc part54)))
private theorem part56 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part54) (Route.bc part55)))
private theorem part57 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part40) (Route.bc part16))
private theorem part58 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part57)))))
private theorem part59 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part58) part27)
private theorem part60 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part5))))
private theorem part61 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part5)) (Route.bc part60))
private theorem part62 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part40)) part45)
private theorem part63 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 3 5 7 1 6 5 7 :=
  (Route.split 3 5 3 4 0 1 2 4 3 2 7 (Route.bc part61) (Route.bc part63))
private theorem part65 : Route 3 7 9 3 9 12 3 :=
  (Route.split 3 7 4 5 2 1 3 6 5 7 3 (Route.bc part59) (Route.bc part64))
private theorem part66 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part67 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part66) (Route.bc part4))
private theorem part68 : Route 2 3 8 1 6 3 2 :=
  (Route.split 2 3 4 4 0 1 3 3 2 1 2 part67 part24)
private theorem part69 : Route 3 4 8 2 6 5 4 :=
  (Route.bc (Route.split 3 8 2 2 1 1 3 3 2 2 5 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68))))
private theorem part70 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part35)))
private theorem part71 : Route 2 3 5 0 9 1 2 :=
  (Route.split 2 3 2 3 0 0 4 5 0 1 2 (Route.bc (Route.ab part10)) part70)
private theorem part72 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part12 part31)
private theorem part73 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part72)
private theorem part74 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part73) (Route.bc part8)))
private theorem part75 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part74)))))
private theorem part76 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part75)))
private theorem part77 : Route 2 3 5 1 8 1 1 :=
  (Route.split 2 3 2 3 0 1 3 5 1 0 1 (Route.bc (Route.ab part35)) part76)
private theorem part78 : Route 3 4 5 1 2 8 3 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 2 1 8 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part77))))
private theorem part79 : Route 3 3 4 1 1 2 5 :=
  (Route.split 3 3 2 2 0 1 1 0 1 1 5 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part76)))
private theorem part80 : Route 3 4 5 1 3 8 2 :=
  (Route.split 3 4 2 3 0 1 2 1 3 5 2 (Route.bc (Route.ab part67)) (Route.bc part79))
private theorem part81 : Route 3 5 8 2 5 5 7 :=
  (Route.split 3 5 4 4 1 1 2 3 3 2 7 (Route.bc part78) (Route.bc part80))
private theorem part82 : Route 3 8 9 4 11 11 3 :=
  (Route.split 3 8 4 5 2 2 6 5 4 7 3 (Route.bc part69) (Route.bc part81))
private theorem part83 : Route 3 9 15 7 20 6 8 :=
  (Route.split 3 9 7 8 3 4 9 11 3 3 8 (Route.bc part65) (Route.bc part82))
private theorem part84 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part5 part24)
private theorem part85 : Route 3 4 7 2 4 5 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 2 2 2 2 5 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part84))))
private theorem part86 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part87 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part10)) (Route.bc part16))
private theorem part88 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part87)) (Route.bc part86))
private theorem part89 : Route 3 4 8 1 5 7 5 :=
  (Route.split 3 4 3 5 0 1 2 3 3 4 5 (Route.bc part86) part88)
private theorem part90 : Route 3 4 15 3 9 12 3 :=
  (Route.split 3 4 7 8 2 1 4 5 5 7 3 part85 part89)
private theorem part91 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part24))))
private theorem part92 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part60 part91)
private theorem part93 : Route 3 5 7 2 4 5 6 :=
  (Route.bc (Route.split 3 7 2 3 1 1 2 2 2 4 5 (Route.bc (Route.ab part84)) (Route.bc part92)))
private theorem part94 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part32)
private theorem part95 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part94) (Route.bc (Route.ab part8))))
private theorem part96 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part95)))))
private theorem part97 : Route 2 3 3 1 4 1 1 :=
  (Route.split 2 3 1 2 0 1 2 2 0 1 1 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part96)))
private theorem part98 : Route 2 3 5 1 7 2 1 :=
  (Route.split 2 3 2 3 0 1 3 4 1 1 1 (Route.bc (Route.ab part35)) part97)
private theorem part99 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part8)) (Route.bc part95))
private theorem part100 : Route 1 3 5 0 8 1 1 :=
  (Route.split 1 3 2 3 0 0 4 4 0 1 1 (Route.bc part9) part99)
private theorem part101 : Route 2 3 5 0 8 2 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 1 1 1 1 8 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part102 : Route 3 4 5 1 4 7 3 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 2 1 2 7 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part101))))
private theorem part103 : Route 3 4 5 1 3 7 3 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 2 1 2 7 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part101))))
private theorem part104 : Route 3 5 8 2 7 6 6 :=
  (Route.split 3 5 4 4 1 1 4 3 3 3 6 (Route.bc part102) (Route.bc part103))
private theorem part105 : Route 3 5 15 4 11 11 4 :=
  (Route.split 3 5 7 8 2 2 4 7 5 6 4 part93 part104)
private theorem part106 : Route 3 9 15 7 20 8 7 :=
  (Route.bc (Route.split 3 15 4 5 3 4 9 11 3 4 8 (Route.bc part90) (Route.bc part105)))
private theorem part107 : Route 6 9 15 14 13 14 15 :=
  (Route.ab (Route.bc (Route.split 9 15 3 3 7 7 6 8 8 7 13 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part106)))))
private theorem part108 : Route 6 15 18 28 27 29 0 :=
  (Route.split 6 15 9 9 14 14 14 13 14 15 0 (Route.bc part52) (Route.bc part107))
private theorem part109 : Route 3 5 8 3 6 4 5 :=
  (Route.split 3 5 4 4 1 2 4 2 2 2 5 (Route.bc part63) (Route.bc part19))
private theorem part110 : Route 3 8 9 5 12 9 2 :=
  (Route.split 3 8 4 5 2 3 6 6 4 5 2 (Route.bc part69) (Route.bc part109))
private theorem part111 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67))))
private theorem part112 : Route 3 4 9 1 8 13 2 :=
  (Route.split 3 4 4 5 0 1 4 4 6 7 2 (Route.bc part111) part63)
private theorem part113 : Route 3 4 5 0 4 7 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 2 2 2 2 7 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30))))
private theorem part114 : Route 3 4 9 1 5 13 3 :=
  (Route.split 3 4 4 5 1 0 1 4 6 7 3 (Route.bc part27) part113)
private theorem part115 : Route 3 8 9 2 13 12 5 :=
  (Route.bc (Route.split 3 9 4 4 1 1 8 5 2 3 12 (Route.bc part112) (Route.bc part114)))
private theorem part116 : Route 3 8 18 7 25 21 0 :=
  (Route.split 3 8 9 9 5 2 12 13 9 12 0 part110 part115)
private theorem part117 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part95)) (Route.bc part16)))
private theorem part118 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 0 1 1 1 3 2 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part117)))
private theorem part119 : Route 3 4 8 2 5 6 4 :=
  (Route.split 3 4 3 5 1 1 2 3 2 4 4 (Route.bc part118) part88)
private theorem part120 : Route 3 8 8 3 10 5 9 :=
  (Route.bc (Route.split 3 8 4 4 1 2 5 5 5 4 5 (Route.bc part89) (Route.bc part119)))
private theorem part121 : Route 3 4 8 2 2 6 5 :=
  (Route.split 3 4 4 4 1 1 1 1 3 3 5 part27 part27)
private theorem part122 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part29))))
private theorem part123 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part17)) part122)
private theorem part124 : Route 3 3 8 1 5 7 3 :=
  (Route.split 3 3 3 5 0 1 2 3 3 4 3 part122 part123)
private theorem part125 : Route 3 3 8 2 2 6 3 :=
  (Route.split 3 3 4 4 1 1 1 1 3 3 3 part91 part91)
private theorem part126 : Route 3 6 8 3 7 5 6 :=
  (Route.bc (Route.split 3 8 3 3 1 2 5 2 3 3 5 (Route.bc part124) (Route.bc part125)))
private theorem part127 : Route 3 8 10 5 9 11 3 :=
  (Route.split 3 8 4 6 2 3 2 7 5 6 3 (Route.bc part121) (Route.bc part126))
private theorem part128 : Route 3 8 18 8 19 20 0 :=
  (Route.split 3 8 8 10 3 5 10 9 9 11 0 (Route.bc part120) part127)
private theorem part129 : Route 3 16 18 15 44 13 0 :=
  (Route.bc (Route.split 3 18 8 8 7 8 25 19 0 0 13 (Route.bc part116) (Route.bc part128)))
private theorem part130 : Route 2 3 7 0 6 3 3 :=
  (Route.split 2 3 3 4 0 0 3 3 1 2 3 part5 part67)
private theorem part131 : Route 3 3 4 2 2 2 2 :=
  (Route.split 3 3 2 2 1 1 1 1 1 1 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17)))
private theorem part132 : Route 3 3 7 2 4 5 2 :=
  (Route.split 3 3 3 4 0 2 2 2 3 2 2 part122 part131)
private theorem part133 : Route 3 5 7 2 8 4 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 3 5 3 2 4 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part132))))
private theorem part134 : Route 3 7 9 4 11 10 2 :=
  (Route.split 3 7 4 5 2 2 3 8 5 5 2 (Route.bc part59) (Route.bc part133))
private theorem part135 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part18)) (Route.bc part61))
private theorem part136 : Route 3 5 9 2 6 12 3 :=
  (Route.split 3 5 4 5 1 1 3 3 5 7 3 (Route.bc part88) (Route.bc part135))
private theorem part137 : Route 3 9 9 3 14 5 11 :=
  (Route.split 3 9 4 5 1 2 8 6 2 3 11 (Route.bc part112) (Route.bc part136))
private theorem part138 : Route 3 9 16 7 25 7 7 :=
  (Route.split 3 9 7 9 4 3 11 14 2 5 7 (Route.bc part134) part137)
private theorem part139 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part26)) (Route.bc part91))
private theorem part140 : Route 3 5 8 2 4 5 7 :=
  (Route.split 3 5 4 4 1 1 1 3 3 2 7 (Route.bc part139) (Route.bc part80))
private theorem part141 : Route 3 8 9 4 10 11 3 :=
  (Route.split 3 8 4 5 2 2 6 4 4 7 3 (Route.bc part69) (Route.bc part140))
private theorem part142 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part45)))
private theorem part143 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part67)) (Route.bc part142))
private theorem part144 : Route 3 5 8 1 4 6 8 :=
  (Route.split 3 5 4 4 0 1 3 1 3 3 8 (Route.bc part143) (Route.bc part139))
private theorem part145 : Route 3 8 9 3 10 12 4 :=
  (Route.split 3 8 4 5 2 1 6 4 4 8 4 (Route.bc part69) (Route.bc part144))
private theorem part146 : Route 3 9 16 7 20 7 8 :=
  (Route.split 3 9 8 8 4 3 10 10 3 4 8 (Route.bc part141) (Route.bc part145))
private theorem part147 : Route 3 16 18 14 45 15 0 :=
  (Route.split 3 16 9 9 7 7 25 20 7 8 0 (Route.bc part138) (Route.bc part146))
private theorem part148 : Route 6 16 18 29 30 28 0 :=
  (Route.ab (Route.bc (Route.split 16 18 3 3 15 14 13 15 0 0 30 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part147)))))
private theorem part149 : Route 6 18 31 57 57 0 0 :=
  (Route.split 6 18 15 16 28 29 27 30 0 0 0 (Route.bc part108) (Route.bc part148))
private theorem part150 : Route 12 18 31 114 0 0 0 :=
  (Route.ab (Route.bc (Route.split 18 31 6 6 57 57 0 0 0 0 0 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part149)))))
theorem route_12_18_31 : Route 12 18 31 114 0 0 0 := part150
private theorem part151 : Route 2 3 10 1 14 3 1 :=
  (Route.split 2 3 5 5 1 0 7 7 1 2 1 part18 part30)
private theorem part152 : Route 3 4 10 2 6 13 2 :=
  (Route.bc (Route.split 3 10 2 2 1 1 3 3 1 1 13 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part151))))
private theorem part153 : Route 3 8 10 4 12 11 4 :=
  (Route.bc (Route.split 3 10 4 4 2 2 6 6 2 2 11 (Route.bc part152) (Route.bc part152)))
private theorem part154 : Route 3 10 16 8 24 8 7 :=
  (Route.split 3 10 8 8 4 4 12 12 4 4 7 (Route.bc part153) (Route.bc part153))
private theorem part155 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part5)) (Route.bc part122))
private theorem part156 : Route 3 5 5 0 5 5 7 :=
  (Route.split 3 5 2 3 0 0 2 3 2 3 7 (Route.bc (Route.ab part30)) (Route.bc part155))
private theorem part157 : Route 3 5 10 1 8 14 4 :=
  (Route.split 3 5 5 5 1 0 3 5 7 7 4 (Route.bc part135) (Route.bc part156))
private theorem part158 : Route 3 9 10 3 14 12 6 :=
  (Route.bc (Route.split 3 10 4 5 2 1 6 8 2 4 12 (Route.bc part152) (Route.bc part157)))
private theorem part159 : Route 3 10 17 7 26 10 8 :=
  (Route.split 3 10 8 9 4 3 12 14 4 6 8 (Route.bc part153) (Route.bc part158))
private theorem part160 : Route 3 10 33 15 50 18 0 :=
  (Route.split 3 10 16 17 8 7 24 26 8 10 0 part154 part159)
private theorem part161 : Route 3 5 9 2 7 6 6 :=
  (Route.split 3 5 4 5 1 1 4 3 2 4 6 (Route.bc part63) part135)
private theorem part162 : Route 3 5 16 4 11 11 4 :=
  (Route.split 3 5 7 9 2 2 4 7 5 6 4 part93 part161)
private theorem part163 : Route 3 10 16 8 22 7 8 :=
  (Route.bc (Route.split 3 16 5 5 4 4 11 11 4 4 7 (Route.bc part162) (Route.bc part162)))
private theorem part164 : Route 3 3 8 1 6 6 3 :=
  (Route.split 3 3 3 5 0 1 2 4 3 3 3 part122 (Route.ab part123))
private theorem part165 : Route 3 5 8 2 9 5 5 :=
  (Route.bc (Route.split 3 8 2 3 1 1 3 6 2 3 5 (Route.bc (Route.ab part68)) (Route.bc part164)))
private theorem part166 : Route 3 8 10 4 13 12 3 :=
  (Route.split 3 8 5 5 2 2 9 4 5 7 3 (Route.bc part165) (Route.bc part140))
private theorem part167 : Route 3 9 10 4 14 12 4 :=
  (Route.split 3 9 5 5 2 2 7 7 6 6 4 (Route.bc part161) (Route.bc part161))
private theorem part168 : Route 3 10 17 8 27 7 8 :=
  (Route.split 3 10 8 9 4 4 13 14 3 4 8 (Route.bc part166) (Route.bc part167))
private theorem part169 : Route 3 10 33 16 49 14 0 :=
  (Route.split 3 10 16 17 8 8 22 27 7 7 0 part163 part168)
private theorem part170 : Route 6 10 33 31 34 32 0 :=
  (Route.ab (Route.bc (Route.split 10 33 3 3 15 16 18 14 0 0 34 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 5 6 16 8 22 7 8 :=
  (Route.bc (Route.split 5 16 3 3 4 4 11 11 4 4 7 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162))))
private theorem part172 : Route 3 5 8 1 5 7 7 :=
  (Route.split 3 5 3 5 0 1 2 3 3 4 7 (Route.bc part61) part135)
private theorem part173 : Route 3 5 17 3 12 13 5 :=
  (Route.split 3 5 8 9 1 2 5 7 7 6 5 part172 part161)
private theorem part174 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part117))))
private theorem part175 : Route 3 3 5 1 2 7 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 4 2 (Route.bc (Route.ab part5)) (Route.bc part174))
private theorem part176 : Route 3 5 5 2 3 3 6 :=
  (Route.split 3 5 2 3 1 1 1 2 1 2 6 (Route.bc (Route.ab part18)) (Route.bc part175))
private theorem part177 : Route 3 5 10 3 6 7 5 :=
  (Route.split 3 5 5 5 2 1 3 3 3 4 5 part176 part135)
private theorem part178 : Route 3 5 17 5 10 12 3 :=
  (Route.split 3 5 7 10 2 3 4 6 5 7 3 part93 part177)
private theorem part179 : Route 5 6 17 8 25 7 8 :=
  (Route.bc (Route.split 5 17 3 3 3 5 13 12 5 3 7 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part178))))
private theorem part180 : Route 5 6 33 16 47 14 0 :=
  (Route.split 5 6 16 17 8 8 22 25 7 7 0 part171 part179)
private theorem part181 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part31)) part1)
private theorem part182 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part181) (Route.bc part8)))
private theorem part183 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part181) (Route.bc part182))
private theorem part184 : Route 1 3 5 0 8 0 2 :=
  (Route.split 1 3 2 3 0 0 3 5 0 0 2 (Route.bc part182) part183)
private theorem part185 : Route 2 3 5 0 8 1 3 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 1 2 1 8 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part100)))))
private theorem part186 : Route 3 4 5 1 2 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 1 1 3 7 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 3 5 8 2 5 7 6 :=
  (Route.split 3 5 4 4 1 1 2 3 4 3 6 (Route.bc part186) (Route.bc part103))
private theorem part188 : Route 3 5 17 4 12 13 4 :=
  (Route.split 3 5 8 9 2 2 5 7 7 6 4 part187 part161)
private theorem part189 : Route 3 5 8 2 5 6 6 :=
  (Route.split 3 5 3 5 1 1 2 3 2 4 6 (Route.bc part175) part135)
private theorem part190 : Route 3 5 17 4 12 12 4 :=
  (Route.split 3 5 8 9 2 2 5 7 6 6 4 part189 part161)
private theorem part191 : Route 5 6 17 8 25 8 8 :=
  (Route.bc (Route.split 5 17 3 3 4 4 13 12 4 4 8 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part190))))
private theorem part192 : Route 5 6 33 16 47 15 0 :=
  (Route.split 5 6 16 17 8 8 22 25 7 8 0 part171 part191)
private theorem part193 : Route 6 10 33 32 29 31 0 :=
  (Route.bc (Route.split 6 33 5 5 16 16 14 15 0 0 31 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 6 20 33 63 63 0 0 :=
  (Route.bc (Route.split 6 33 10 10 31 32 34 29 0 0 0 (Route.bc part170) (Route.bc part193)))
private theorem part195 : Route 12 20 33 126 0 0 0 :=
  (Route.ab (Route.bc (Route.split 20 33 6 6 63 63 0 0 0 0 0 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part194)))))
theorem route_12_20_33 : Route 12 20 33 126 0 0 0 := part195
private theorem part196 : Route 2 3 6 1 8 2 1 :=
  (Route.split 2 3 3 3 0 1 5 3 1 1 1 part70 part17)
private theorem part197 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part29 part44)
private theorem part198 : Route 3 4 6 1 4 8 3 :=
  (Route.bc (Route.split 3 6 2 2 1 0 2 2 1 2 8 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 3 6 8 2 8 6 7 :=
  (Route.split 3 6 4 4 1 1 4 4 3 3 7 (Route.bc part198) (Route.bc part198))
private theorem part200 : Route 6 6 8 5 5 11 13 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 3 2 5 6 6 7 5 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part199)))))
private theorem part201 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28)))))
private theorem part202 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part5)))
private theorem part203 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part142)))
private theorem part204 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part8)) (Route.bc part22))
private theorem part205 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part204)) part91)
private theorem part206 : Route 3 5 6 3 4 6 2 :=
  (Route.split 3 5 3 3 2 1 1 3 3 3 2 (Route.bc part205) (Route.bc part123))
private theorem part207 : Route 3 6 9 3 14 3 6 :=
  (Route.split 3 6 4 5 0 3 10 4 1 2 6 (Route.bc part203) (Route.bc part206))
private theorem part208 : Route 6 6 9 6 6 11 12 :=
  (Route.bc (Route.split 6 9 3 3 3 3 3 3 6 6 11 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part207))))
private theorem part209 : Route 6 6 17 11 11 22 7 :=
  (Route.split 6 6 8 9 5 6 5 6 11 11 7 part200 part208)
private theorem part210 : Route 6 11 17 19 18 14 15 :=
  (Route.bc (Route.split 6 17 5 6 8 11 7 11 8 7 14 (Route.bc (Route.ab part179)) (Route.bc part209)))
private theorem part211 : Route 3 3 6 0 4 10 2 :=
  (Route.split 3 3 3 3 0 0 1 3 6 4 2 (Route.bc part46) (Route.bc (Route.ab part122)))
private theorem part212 : Route 3 4 6 2 2 8 2 :=
  (Route.split 3 4 3 3 1 1 1 1 4 4 2 (Route.bc part91) (Route.bc part91))
private theorem part213 : Route 3 6 7 2 6 4 8 :=
  (Route.split 3 6 3 4 0 2 4 2 2 2 8 (Route.bc part211) (Route.bc part212))
private theorem part214 : Route 3 7 11 3 12 15 3 :=
  (Route.split 3 7 5 6 1 2 6 6 7 8 3 (Route.bc part64) (Route.bc part213))
private theorem part215 : Route 3 6 7 3 6 4 6 :=
  (Route.bc (Route.split 3 7 2 4 1 2 2 4 2 4 4 (Route.bc (Route.ab part84)) (Route.bc part85)))
private theorem part216 : Route 3 7 11 5 10 12 2 :=
  (Route.split 3 7 5 6 2 3 4 6 6 6 2 (Route.bc part93) (Route.bc part215))
private theorem part217 : Route 6 7 11 8 7 27 5 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 3 5 15 12 3 2 7 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part216)))))
private theorem part218 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part34 part40)
private theorem part219 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part218) (Route.bc part39)))
private theorem part220 : Route 4 5 5 2 4 4 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 2 4 4 4 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part219)))))
private theorem part221 : Route 5 5 6 3 6 12 3 :=
  (Route.split 5 5 2 4 1 2 2 4 4 8 3 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part220)))
private theorem part222 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part122) (Route.bc part60))
private theorem part223 : Route 3 5 6 0 5 9 5 :=
  (Route.bc (Route.split 3 6 2 3 0 0 2 3 2 3 9 (Route.bc (Route.ab part197)) (Route.bc part222)))
private theorem part224 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part53)
private theorem part225 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part224 part8)
private theorem part226 : Route 1 2 6 0 2 5 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 1 1 0 0 5 (Route.bc part225) (Route.bc part225)))
private theorem part227 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part224) (Route.bc part224)))
private theorem part228 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part224) (Route.bc part227))
private theorem part229 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part228) (Route.bc part28))
private theorem part230 : Route 1 5 6 0 5 5 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 2 3 0 0 5 (Route.bc part226) (Route.bc part229)))
private theorem part231 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part15 part40)
private theorem part232 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part233 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part232 part40)
private theorem part234 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part233) (Route.bc part231)))
private theorem part235 : Route 2 5 6 2 3 4 2 :=
  (Route.split 2 5 2 4 1 1 1 2 1 3 2 (Route.bc part231) (Route.bc part234))
private theorem part236 : Route 3 5 6 2 3 9 2 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 2 5 4 0 2 3 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part235)))))
private theorem part237 : Route 5 6 6 2 18 3 7 :=
  (Route.bc (Route.split 5 6 3 3 0 2 9 9 5 2 3 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part236))))
private theorem part238 : Route 5 6 11 5 30 6 4 :=
  (Route.split 5 6 5 6 3 2 12 18 3 3 4 (Route.bc (Route.ab part221)) part237)
private theorem part239 : Route 6 10 11 10 12 25 8 :=
  (Route.bc (Route.split 6 11 5 5 5 5 6 6 4 4 25 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part238))))
private theorem part240 : Route 6 11 17 18 19 13 17 :=
  (Route.split 6 11 7 10 8 10 7 12 5 8 17 (Route.bc part217) (Route.bc part239))
private theorem part241 : Route 11 12 17 37 27 0 32 :=
  (Route.bc (Route.split 11 17 6 6 19 18 14 13 15 17 0 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 3 5 9 1 6 6 8 :=
  (Route.split 3 5 4 5 0 1 3 3 3 3 8 (Route.bc part143) part48)
private theorem part243 : Route 1 4 6 0 4 5 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 2 2 0 0 5 (Route.bc part226) (Route.bc part226)))
private theorem part244 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part232 part34)
private theorem part245 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part34 part15)
private theorem part246 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part245) (Route.bc part244)))
private theorem part247 : Route 2 4 6 1 3 5 2 :=
  (Route.split 2 4 2 4 0 1 1 2 2 3 2 (Route.bc part244) (Route.bc part246))
private theorem part248 : Route 3 4 6 1 3 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 5 5 0 2 3 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part247)))))
private theorem part249 : Route 3 6 9 3 6 4 8 :=
  (Route.split 3 6 4 5 1 2 3 3 2 2 8 (Route.bc part248) (Route.bc part236))
private theorem part250 : Route 3 9 11 4 12 16 3 :=
  (Route.split 3 9 5 6 1 3 6 6 8 8 3 (Route.bc part242) (Route.bc part249))
private theorem part251 : Route 6 9 11 8 8 32 6 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 4 4 16 16 3 3 8 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part250)))))
private theorem part252 : Route 3 5 9 3 5 6 5 :=
  (Route.split 3 5 4 5 2 1 2 3 2 4 5 (Route.bc part19) part135)
private theorem part253 : Route 5 6 9 5 18 3 8 :=
  (Route.bc (Route.split 5 9 3 3 2 3 12 6 3 5 3 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part40) (Route.bc (Route.ab part10)))
private theorem part255 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part4) (Route.bc part4))
private theorem part256 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part87)))
private theorem part257 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part254)) (Route.bc part256))
private theorem part258 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part22)) (Route.bc part4))
private theorem part259 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part4) part258)
private theorem part260 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 0 2 2 2 6 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part30))))
private theorem part261 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part259)) (Route.bc part260))
private theorem part262 : Route 3 6 9 3 5 9 5 :=
  (Route.split 3 6 4 5 1 2 3 2 4 5 5 (Route.bc part257) (Route.bc part261))
private theorem part263 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122)))
private theorem part264 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part4) part255)
private theorem part265 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part197))))
private theorem part266 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part264)) (Route.bc part265))
private theorem part267 : Route 3 6 9 0 8 11 8 :=
  (Route.split 3 6 3 6 0 0 6 2 2 9 8 (Route.bc part263) (Route.bc part266))
private theorem part268 : Route 6 6 9 3 5 20 13 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 0 9 11 5 8 5 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part267)))))
private theorem part269 : Route 6 9 11 8 8 21 15 :=
  (Route.split 6 9 5 6 5 3 3 5 8 13 15 (Route.bc (Route.ab part253)) (Route.bc part268))
private theorem part270 : Route 9 11 12 16 53 21 0 :=
  (Route.split 9 11 6 6 8 8 32 21 6 15 0 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part269)))
private theorem part271 : Route 11 12 18 32 42 0 37 :=
  (Route.split 11 12 9 9 16 16 21 21 0 0 37 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270)))
private theorem part272 : Route 11 12 35 69 69 0 0 :=
  (Route.split 11 12 17 18 37 32 27 42 0 0 0 part241 part271)
private theorem part273 : Route 12 22 35 138 0 0 0 :=
  (Route.bc (Route.split 12 35 11 11 69 69 0 0 0 0 0 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part272))))
theorem route_12_22_35 : Route 12 22 35 138 0 0 0 := part273

end RectangularH3.SplitRoute26
