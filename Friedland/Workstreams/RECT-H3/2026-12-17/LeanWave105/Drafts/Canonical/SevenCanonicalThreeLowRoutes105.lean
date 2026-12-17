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
private theorem part4 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part3))
private theorem part5 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part6 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part5)
private theorem part7 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part6) (Route.bc part6))
private theorem part8 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part4) part7)
private theorem part9 : Route 2 3 7 0 12 6 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 3 3 0 0 12 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8)))))
private theorem part10 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part11 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part12 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part11)
private theorem part13 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part12)
private theorem part14 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part13) (Route.bc (Route.ab part2))))
private theorem part15 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 1 2 1 0 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part10)))))
private theorem part16 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part15)))
private theorem part17 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab (Route.bc part5))))
private theorem part18 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part5)) part17)
private theorem part19 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part20 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part19)
private theorem part21 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part20)
private theorem part22 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part21)))
private theorem part23 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part23)))
private theorem part25 : Route 2 3 7 1 9 5 0 :=
  (Route.split 2 3 3 4 0 1 5 4 2 3 0 (Route.bc part16) part24)
private theorem part26 : Route 2 6 7 1 21 5 0 :=
  (Route.bc (Route.split 2 7 3 3 0 1 12 9 0 0 5 (Route.bc part9) (Route.bc part25)))
private theorem part27 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part28 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 0 1 6 4 1 3 0 part27 part24)
private theorem part29 : Route 2 6 7 2 20 3 0 :=
  (Route.bc (Route.split 2 7 3 3 1 1 10 10 0 0 3 (Route.bc part28) (Route.bc part28)))
private theorem part30 : Route 4 6 7 3 19 8 0 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 2 5 3 0 0 19 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part29)))))
private theorem part31 : Route 4 6 7 2 20 10 0 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 5 5 0 0 20 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26)))))
private theorem part32 : Route 6 7 8 5 18 0 17 :=
  (Route.split 6 7 4 4 3 2 8 10 0 0 17 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part31)))
private theorem part33 : Route 3 4 7 2 8 9 0 :=
  (Route.bc (Route.split 3 7 2 2 1 1 4 4 0 0 9 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28))))
private theorem part34 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part35 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part2 part34)
private theorem part36 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part35) (Route.bc part35)))
private theorem part37 : Route 1 3 7 0 9 4 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 3 6 0 0 4 (Route.bc part35) (Route.bc part36)))
private theorem part38 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part36) (Route.bc part37)))
private theorem part39 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part40 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part6)) (Route.bc part39))
private theorem part41 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part39) part40)
private theorem part42 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part43 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part42 part23)
private theorem part44 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part42 part18)
private theorem part45 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part41) (Route.bc part45))
private theorem part47 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part46)))))
private theorem part48 : Route 3 7 9 3 22 0 8 :=
  (Route.split 3 7 4 5 2 1 8 14 0 0 8 (Route.bc part33) (Route.bc part47))
private theorem part49 : Route 6 7 9 6 19 0 16 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 3 3 0 0 8 8 19 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48)))))
private theorem part50 : Route 6 7 17 11 37 0 11 :=
  (Route.split 6 7 8 9 5 6 18 19 0 0 11 part32 part49)
private theorem part51 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part52 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part42 part17)
private theorem part53 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part51 part52)
private theorem part54 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part23 part52)
private theorem part55 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part53) (Route.bc part54)))
private theorem part56 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part6) (Route.bc part4))
private theorem part57 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56)))))
private theorem part58 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part22))
private theorem part59 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part3) part58)
private theorem part60 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part56)))))
private theorem part61 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 0 0 8 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part60))))
private theorem part62 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part52) (Route.bc part52)))
private theorem part63 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part23) (Route.bc part39))
private theorem part64 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part65 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part64) (Route.bc part64))
private theorem part66 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part65))))
private theorem part67 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part66)))
private theorem part68 : Route 4 5 7 2 18 1 5 :=
  (Route.split 4 5 3 4 1 1 8 10 0 1 5 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part67)))
private theorem part69 : Route 4 7 7 3 23 0 8 :=
  (Route.bc (Route.split 4 7 2 5 1 2 5 18 3 5 0 (Route.bc (Route.ab part55)) (Route.bc part68)))
private theorem part70 : Route 7 7 8 6 0 16 20 :=
  (Route.split 7 7 4 4 3 3 0 0 8 8 20 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69)))
private theorem part71 : Route 2 5 7 0 15 8 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 4 4 0 0 15 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))))
private theorem part72 : Route 4 5 7 1 14 14 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 6 8 0 0 14 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part71)))))
private theorem part73 : Route 5 7 7 2 24 0 13 :=
  (Route.split 5 7 3 4 1 1 10 14 0 0 13 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part72)))
private theorem part74 : Route 7 7 9 5 0 21 21 :=
  (Route.split 7 7 4 5 3 2 0 0 8 13 21 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part73)))
private theorem part75 : Route 7 7 17 11 0 37 15 :=
  (Route.split 7 7 8 9 6 5 0 0 16 21 15 part70 part74)
private theorem part76 : Route 7 13 17 22 0 26 26 :=
  (Route.bc (Route.split 7 17 6 7 11 11 0 0 11 15 26 (Route.bc (Route.ab part50)) (Route.bc part75)))
private theorem part77 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part39) (Route.bc part39))
private theorem part78 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part20) (Route.bc part1))
private theorem part79 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part5)))
private theorem part80 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part5)) (Route.ab part79))
private theorem part81 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part64)) (Route.bc part80))
private theorem part82 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part81)))
private theorem part83 : Route 3 4 8 2 2 10 3 :=
  (Route.split 3 4 4 4 1 1 1 1 5 5 3 (Route.bc part82) (Route.bc part82))
private theorem part84 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part17) (Route.bc (Route.ab part79)))
private theorem part85 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part86 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part85) (Route.bc part85))
private theorem part87 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part86)) part39)
private theorem part88 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 1 0 3 5 0 0 2 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part87)))
private theorem part89 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part17) (Route.ab (Route.bc part17)))
private theorem part90 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part89) (Route.bc (Route.ab part87)))
private theorem part91 : Route 2 4 8 1 16 1 2 :=
  (Route.split 2 4 4 4 1 0 8 8 0 1 2 part88 part90)
private theorem part92 : Route 4 4 8 2 2 15 4 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 1 2 2 15 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part91))))
private theorem part93 : Route 4 7 8 4 25 0 7 :=
  (Route.bc (Route.split 4 8 3 4 2 2 10 15 3 4 0 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part92))))
private theorem part94 : Route 7 8 8 8 0 14 21 :=
  (Route.split 7 8 4 4 4 4 0 0 7 7 21 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93)))
private theorem part95 : Route 4 5 7 2 13 12 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 6 6 0 0 13 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))))
private theorem part96 : Route 5 7 8 3 26 0 12 :=
  (Route.split 5 7 4 4 1 2 14 12 0 0 12 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part95)))
private theorem part97 : Route 7 8 9 7 0 19 22 :=
  (Route.split 7 8 4 5 4 3 0 0 7 12 22 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part96)))
private theorem part98 : Route 7 8 17 15 0 33 14 :=
  (Route.split 7 8 8 9 8 7 0 0 14 19 14 part94 part97)
private theorem part99 : Route 7 14 17 26 0 22 25 :=
  (Route.bc (Route.split 7 17 6 8 11 15 0 0 11 14 22 (Route.bc (Route.ab part50)) (Route.bc part98)))
private theorem part100 : Route 7 17 27 48 0 51 0 :=
  (Route.split 7 17 13 14 22 26 0 0 26 25 0 (Route.bc part76) (Route.bc part99))
private theorem part101 : Route 5 6 7 2 20 13 0 :=
  (Route.bc (Route.split 5 7 3 3 1 1 10 10 0 0 13 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47))))
private theorem part102 : Route 6 7 9 5 21 0 17 :=
  (Route.split 6 7 4 5 3 2 8 13 0 0 17 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part101)))
private theorem part103 : Route 6 7 18 11 40 0 11 :=
  (Route.split 6 7 9 9 6 5 19 21 0 0 11 part49 part102)
private theorem part104 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part11)) part1)
private theorem part105 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part104) (Route.bc part2)))
private theorem part106 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part105))
private theorem part107 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part22)) (Route.bc part39))
private theorem part108 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part107))))
private theorem part109 : Route 3 3 5 1 1 5 4 :=
  (Route.split 3 3 2 3 0 1 1 0 2 3 4 (Route.bc (Route.ab part16)) part108)
private theorem part110 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51)))
private theorem part111 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part81))))
private theorem part112 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part110)) (Route.bc part111))
private theorem part113 : Route 3 5 7 2 12 9 0 :=
  (Route.split 3 5 3 4 1 1 5 7 4 5 0 (Route.bc (Route.ab part109)) (Route.bc part112))
private theorem part114 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part10)) (Route.bc part80))
private theorem part115 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part64)) part114)
private theorem part116 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part105)) (Route.bc part39))
private theorem part117 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part39) part116)
private theorem part118 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part17) (Route.bc part17))
private theorem part120 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part85 part1)
private theorem part121 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part120) (Route.bc part120)))
private theorem part122 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))))
private theorem part123 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part122)))
private theorem part124 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part5 part78)
private theorem part125 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120))))
private theorem part126 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part124) (Route.bc part125))
private theorem part127 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87)))
private theorem part128 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part128)))
private theorem part130 : Route 4 5 7 2 12 13 0 :=
  (Route.split 4 5 3 4 1 1 7 5 4 9 0 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part129)))
private theorem part131 : Route 5 7 7 4 22 0 10 :=
  (Route.split 5 7 3 4 2 2 9 13 0 0 10 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part130)))
private theorem part132 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part11) part11)
private theorem part133 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part132)
private theorem part134 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 0 1 0 0 1 0 0 part11 part19)
private theorem part135 : Route 1 1 4 1 1 2 0 :=
  (Route.split 1 1 2 2 1 0 0 1 1 1 0 part134 part132)
private theorem part136 : Route 1 1 7 1 2 3 0 :=
  (Route.split 1 1 3 4 0 1 1 1 1 2 0 part133 part135)
private theorem part137 : Route 1 2 7 1 5 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 1 3 2 0 0 3 (Route.bc part35) (Route.bc part136)))
private theorem part138 : Route 1 3 7 1 8 3 0 :=
  (Route.bc (Route.split 1 7 1 2 0 1 3 5 0 0 3 (Route.bc part35) (Route.bc part137)))
private theorem part139 : Route 1 5 7 1 14 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 1 6 8 0 0 3 (Route.bc part36) (Route.bc part138)))
private theorem part140 : Route 2 5 7 1 14 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 1 4 3 0 0 14 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part139)))))
private theorem part141 : Route 4 5 7 2 13 13 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 7 6 0 0 13 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part46)))))
private theorem part142 : Route 5 7 7 3 23 0 12 :=
  (Route.split 5 7 3 4 1 2 10 13 0 0 12 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part141)))
private theorem part143 : Route 7 7 10 7 0 22 19 :=
  (Route.split 7 7 5 5 4 3 0 0 10 12 19 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part142)))
private theorem part144 : Route 7 7 18 13 0 38 13 :=
  (Route.split 7 7 8 10 6 7 0 0 16 22 13 part70 part143)
private theorem part145 : Route 7 13 18 24 0 27 24 :=
  (Route.bc (Route.split 7 18 6 7 11 13 0 0 11 13 27 (Route.bc (Route.ab part103)) (Route.bc part144)))
private theorem part146 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part15) part107)
private theorem part147 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 1 2 3 5 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part41))))
private theorem part148 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part79 part18)
private theorem part149 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part148) (Route.bc part44)))
private theorem part150 : Route 4 4 5 2 1 6 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 3 3 3 3 1 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part149)))))
private theorem part151 : Route 4 5 7 3 11 11 0 :=
  (Route.split 4 5 3 4 1 2 5 6 5 6 0 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part150)))
private theorem part152 : Route 5 7 8 5 24 0 9 :=
  (Route.split 5 7 4 4 3 2 11 13 0 0 9 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part130)))
private theorem part153 : Route 7 8 9 9 0 16 20 :=
  (Route.split 7 8 4 5 4 5 0 0 7 9 20 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part152)))
private theorem part154 : Route 7 8 18 16 0 35 13 :=
  (Route.split 7 8 9 9 7 9 0 0 19 16 13 part97 part153)
private theorem part155 : Route 7 14 18 27 0 24 24 :=
  (Route.bc (Route.split 7 18 6 8 11 16 0 0 11 13 24 (Route.bc (Route.ab part103)) (Route.bc part154)))
private theorem part156 : Route 7 18 27 51 0 48 0 :=
  (Route.split 7 18 13 14 24 27 0 0 24 24 0 (Route.bc part145) (Route.bc part155))
private theorem part157 : Route 7 27 35 99 0 0 0 :=
  (Route.split 7 27 17 18 48 51 0 0 0 0 0 (Route.bc part100) (Route.bc part156))
theorem route_7_27_35 : Route 7 27 35 99 0 0 0 := part157
private theorem part158 : Route 2 2 7 0 6 8 0 :=
  (Route.ab (Route.bc (Route.split 2 7 1 1 0 0 4 4 0 0 6 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36)))))
private theorem part159 : Route 2 2 7 1 5 5 0 :=
  (Route.split 2 2 3 4 0 1 2 3 3 2 0 part15 (Route.ab part84))
private theorem part160 : Route 2 4 7 1 13 5 0 :=
  (Route.bc (Route.split 2 7 2 2 0 1 8 5 0 0 5 (Route.bc (Route.ab part158)) (Route.bc part159)))
private theorem part161 : Route 2 7 7 1 25 0 5 :=
  (Route.split 2 7 3 4 0 1 12 13 0 0 5 (Route.bc part9) (Route.bc part160))
private theorem part162 : Route 1 1 4 1 1 1 0 :=
  (Route.split 1 1 2 2 1 0 0 1 0 1 0 part20 part132)
private theorem part163 : Route 1 2 4 1 3 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 1 2 1 0 0 1 (Route.bc part34) (Route.bc part162)))
private theorem part164 : Route 1 2 7 1 5 2 0 :=
  (Route.split 1 2 3 4 0 1 2 3 1 1 0 part14 part163)
private theorem part165 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35))))
private theorem part166 : Route 1 4 7 1 13 2 0 :=
  (Route.bc (Route.split 1 7 2 2 1 0 5 8 0 0 2 (Route.bc part164) (Route.bc part165)))
private theorem part167 : Route 1 7 7 1 25 0 2 :=
  (Route.split 1 7 3 4 0 1 12 13 0 0 2 (Route.bc part8) (Route.bc part166))
private theorem part168 : Route 2 7 7 2 24 0 4 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 1 1 0 0 2 2 24 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167)))))
private theorem part169 : Route 4 7 7 3 23 0 9 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 1 2 0 0 5 4 23 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part168)))))
private theorem part170 : Route 7 7 8 6 0 17 20 :=
  (Route.split 7 7 4 4 3 3 0 0 8 9 20 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part169)))
private theorem part171 : Route 7 7 18 13 0 39 13 :=
  (Route.split 7 7 8 10 6 7 0 0 17 22 13 part170 part143)
private theorem part172 : Route 7 7 36 26 0 77 0 :=
  (Route.split 7 7 18 18 13 13 0 0 39 38 0 part171 part144)
private theorem part173 : Route 7 14 36 52 0 51 0 :=
  (Route.bc (Route.split 7 36 7 7 26 26 0 0 0 0 51 (Route.bc part172) (Route.bc part172)))
private theorem part174 : Route 7 9 14 12 0 39 14 :=
  (Route.split 7 9 6 8 5 7 0 0 17 22 14 (Route.bc (Route.ab part102)) (Route.bc part97))
private theorem part175 : Route 7 14 18 24 0 28 27 :=
  (Route.split 7 14 9 9 12 12 0 0 14 14 27 (Route.bc part174) (Route.bc part174))
private theorem part176 : Route 7 14 36 51 0 52 0 :=
  (Route.split 7 14 18 18 24 27 0 0 28 24 0 part175 part155)
private theorem part177 : Route 7 28 36 103 0 0 0 :=
  (Route.bc (Route.split 7 36 14 14 52 51 0 0 0 0 0 (Route.bc part173) (Route.bc part176)))
theorem route_7_28_36 : Route 7 28 36 103 0 0 0 := part177
private theorem part178 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part40 part77)
private theorem part179 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part107 part77)
private theorem part180 : Route 2 3 14 1 18 1 2 :=
  (Route.split 2 3 7 7 0 1 9 9 1 0 2 part178 part179)
private theorem part181 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part87)) part127)
private theorem part182 : Route 2 4 14 1 31 1 2 :=
  (Route.split 2 4 6 8 0 1 15 16 0 1 2 part181 part91)
private theorem part183 : Route 2 7 14 2 49 0 4 :=
  (Route.bc (Route.split 2 14 3 4 1 1 18 31 2 2 0 (Route.bc part180) (Route.bc part182)))
private theorem part184 : Route 4 7 14 4 47 0 8 :=
  (Route.ab (Route.bc (Route.split 7 14 2 2 2 2 0 0 4 4 47 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183)))))
private theorem part185 : Route 5 7 14 5 46 0 10 :=
  (Route.split 5 7 6 8 2 3 20 26 0 0 10 (Route.bc part101) part96)
private theorem part186 : Route 7 9 14 9 0 42 18 :=
  (Route.bc (Route.split 7 14 4 5 4 5 0 0 8 10 42 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 7 14 18 18 0 36 33 :=
  (Route.split 7 14 9 9 9 9 0 0 18 18 33 (Route.bc part186) (Route.bc part186))
private theorem part188 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part179))))
private theorem part189 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part10))
private theorem part190 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part189)) (Route.bc (Route.ab (Route.bc part189))))))
private theorem part191 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part190))))
private theorem part192 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part107)) part191)
private theorem part193 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41))))
private theorem part194 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part192) (Route.bc part193))
private theorem part195 : Route 3 7 9 3 4 9 7 :=
  (Route.split 3 7 4 5 2 1 0 4 4 5 7 (Route.bc part188) (Route.bc part194))
private theorem part196 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part40)))
private theorem part197 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part196) (Route.bc part82))
private theorem part198 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part107)) part192)
private theorem part199 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part178)) (Route.bc part198)))
private theorem part200 : Route 3 7 9 3 7 9 6 :=
  (Route.split 3 7 4 5 1 2 4 3 4 5 6 (Route.bc part197) (Route.bc part199))
private theorem part201 : Route 3 9 14 6 11 13 6 :=
  (Route.split 3 9 7 7 3 3 4 7 7 6 6 (Route.bc part195) (Route.bc part200))
private theorem part202 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part39) part107)
private theorem part203 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part64)) part190)
private theorem part204 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part202))))
private theorem part205 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part202)) (Route.bc part204))
private theorem part206 : Route 3 6 10 4 4 10 4 :=
  (Route.split 3 6 5 5 2 2 2 2 5 5 4 (Route.bc part205) (Route.bc part205))
private theorem part207 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part77)))
private theorem part208 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part207 part82)
private theorem part209 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part77)) part82)
private theorem part210 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part18) (Route.bc (Route.ab part64)))
private theorem part211 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part210)) (Route.bc part82))
private theorem part212 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part209) (Route.bc part211))
private theorem part213 : Route 3 8 10 3 5 11 8 :=
  (Route.split 3 8 4 6 1 2 1 4 5 6 8 (Route.bc part208) (Route.bc part212))
private theorem part214 : Route 3 10 14 7 9 12 7 :=
  (Route.split 3 10 6 8 4 3 4 5 4 8 7 (Route.bc part206) (Route.bc part213))
private theorem part215 : Route 3 14 19 13 20 13 6 :=
  (Route.split 3 14 9 10 6 7 11 9 6 7 6 (Route.bc part201) (Route.bc part214))
private theorem part216 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part87) (Route.bc part87))
private theorem part217 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part81)))
private theorem part218 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part217)))
private theorem part219 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part216)) part218)
private theorem part220 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part119))))
private theorem part221 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part17 part79)
private theorem part222 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part221)))
private theorem part223 : Route 2 4 7 1 15 2 1 :=
  (Route.split 2 4 3 4 0 1 7 8 1 1 1 (Route.bc part220) part222)
private theorem part224 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part111)) part128)
private theorem part225 : Route 4 5 7 3 3 13 3 :=
  (Route.bc (Route.split 4 7 2 3 1 2 2 1 1 2 13 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part224))))
private theorem part226 : Route 4 7 9 4 4 8 12 :=
  (Route.split 4 7 4 5 1 3 1 3 5 3 12 (Route.bc part219) (Route.bc part225))
private theorem part227 : Route 4 6 7 4 2 12 4 :=
  (Route.bc (Route.split 4 7 3 3 2 2 1 1 2 2 12 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part224))))
private theorem part228 : Route 4 7 10 5 3 9 11 :=
  (Route.split 4 7 4 6 1 4 1 2 5 4 11 (Route.bc part219) (Route.bc part227))
private theorem part229 : Route 4 7 19 9 7 17 7 :=
  (Route.split 4 7 9 10 4 5 4 3 8 9 7 part226 part228)
private theorem part230 : Route 4 7 9 6 3 6 10 :=
  (Route.split 4 7 3 6 2 4 1 2 2 4 10 (Route.bc (Route.ab part224)) (Route.bc part227))
private theorem part231 : Route 4 7 19 11 6 15 5 :=
  (Route.split 4 7 9 10 6 5 3 3 6 9 5 part230 part228)
private theorem part232 : Route 4 14 19 20 13 6 12 :=
  (Route.bc (Route.split 4 19 7 7 9 11 7 6 7 5 6 (Route.bc part229) (Route.bc part231)))
private theorem part233 : Route 7 14 19 33 0 19 18 :=
  (Route.ab (Route.bc (Route.split 14 19 3 4 13 20 13 6 6 12 0 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part232)))))
private theorem part234 : Route 7 14 37 51 0 55 0 :=
  (Route.split 7 14 18 19 18 33 0 0 36 19 0 part187 part233)
private theorem part235 : Route 7 8 18 14 0 38 15 :=
  (Route.split 7 8 9 9 7 7 0 0 19 19 15 part97 part97)
private theorem part236 : Route 7 15 18 27 0 25 28 :=
  (Route.bc (Route.split 7 18 7 8 13 14 0 0 13 15 25 (Route.bc part171) (Route.bc part235)))
private theorem part237 : Route 7 9 15 12 0 43 14 :=
  (Route.split 7 9 7 8 5 7 0 0 21 22 14 (Route.bc part74) (Route.bc part97))
private theorem part238 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part10) part189)
private theorem part239 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part238)))))
private theorem part240 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part10) (Route.bc part10))
private theorem part241 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part63))))
private theorem part242 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part58)) part241)
private theorem part243 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part239)) (Route.bc part242)))
private theorem part244 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part122)) (Route.bc part220))
private theorem part245 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part120) (Route.bc part121)))
private theorem part246 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part245)))))
private theorem part247 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part18) (Route.bc part80))
private theorem part248 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part247)))))
private theorem part249 : Route 3 4 5 1 12 1 2 :=
  (Route.split 3 4 2 3 0 1 6 6 0 1 2 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part248)))
private theorem part250 : Route 4 5 5 1 2 4 12 :=
  (Route.split 4 5 2 3 0 1 1 1 2 2 12 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part249)))
private theorem part251 : Route 5 5 7 3 11 15 0 :=
  (Route.split 5 5 3 4 2 1 7 4 3 12 0 (Route.bc (Route.ab (Route.bc part243))) (Route.bc (Route.ab part250)))
private theorem part252 : Route 1 5 7 0 20 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 8 12 0 0 3 (Route.bc part165) (Route.bc part8)))
private theorem part253 : Route 2 5 7 0 20 6 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 3 3 0 0 20 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part252)))))
private theorem part254 : Route 2 2 7 0 5 9 0 :=
  (Route.split 2 2 3 4 0 0 2 3 4 5 0 part64 part87)
private theorem part255 : Route 2 5 7 1 19 4 0 :=
  (Route.bc (Route.split 2 7 2 3 0 1 9 10 0 0 4 (Route.bc (Route.ab part254)) (Route.bc part28)))
private theorem part256 : Route 3 5 7 1 19 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 3 4 0 0 19 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part255)))))
private theorem part257 : Route 5 5 7 1 13 19 0 :=
  (Route.bc (Route.split 5 7 2 3 0 1 6 7 0 0 19 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part256))))
private theorem part258 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part41)) (Route.bc part192)))
private theorem part259 : Route 2 4 5 2 6 0 2 :=
  (Route.bc (Route.split 2 5 2 2 1 1 3 3 1 1 0 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part148))))
private theorem part260 : Route 4 5 5 3 1 5 7 :=
  (Route.bc (Route.split 4 5 2 3 2 1 0 1 2 5 5 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part112))))
private theorem part261 : Route 5 5 7 4 10 13 0 :=
  (Route.split 5 5 3 4 1 3 5 5 6 7 0 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part260)))
private theorem part262 : Route 5 7 10 5 32 0 9 :=
  (Route.split 5 7 5 5 1 4 19 13 0 0 9 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part261)))
private theorem part263 : Route 5 7 15 8 47 0 6 :=
  (Route.split 5 7 5 10 3 5 15 32 0 0 6 (Route.bc (Route.ab part251)) part262)
private theorem part264 : Route 7 10 15 16 0 39 12 :=
  (Route.bc (Route.split 7 15 5 5 8 8 0 0 6 6 39 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part263))))
private theorem part265 : Route 7 15 19 28 0 26 27 :=
  (Route.split 7 15 9 10 12 16 0 0 14 12 27 (Route.bc part237) (Route.bc part264))
private theorem part266 : Route 7 15 37 55 0 51 0 :=
  (Route.split 7 15 18 19 27 28 0 0 25 26 0 part236 part265)
private theorem part267 : Route 7 29 37 106 0 0 0 :=
  (Route.bc (Route.split 7 37 14 15 51 55 0 0 0 0 0 (Route.bc part234) (Route.bc part266)))
theorem route_7_29_37 : Route 7 29 37 106 0 0 0 := part267
private theorem part268 : Route 7 8 10 8 0 21 21 :=
  (Route.split 7 8 5 5 3 5 0 0 12 9 21 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part152)))
private theorem part269 : Route 7 10 15 15 0 40 14 :=
  (Route.split 7 10 7 8 7 8 0 0 19 21 14 (Route.bc part143) (Route.bc part268))
private theorem part270 : Route 7 15 19 27 0 28 28 :=
  (Route.split 7 15 9 10 12 15 0 0 14 14 28 (Route.bc part237) (Route.bc part269))
private theorem part271 : Route 7 7 9 6 0 20 20 :=
  (Route.split 7 7 4 5 3 3 0 0 8 12 20 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part142)))
private theorem part272 : Route 7 9 15 13 0 42 13 :=
  (Route.split 7 9 7 8 6 7 0 0 20 22 13 (Route.bc part271) (Route.bc part97))
private theorem part273 : Route 7 15 19 28 0 27 27 :=
  (Route.split 7 15 9 10 13 15 0 0 13 14 27 (Route.bc part272) (Route.bc part269))
private theorem part274 : Route 7 19 30 55 0 55 0 :=
  (Route.split 7 19 15 15 27 28 0 0 28 27 0 (Route.bc part270) (Route.bc part273))
private theorem part275 : Route 7 30 38 110 0 0 0 :=
  (Route.split 7 30 19 19 55 55 0 0 0 0 0 (Route.bc part274) (Route.bc part274))
theorem route_7_30_38 : Route 7 30 38 110 0 0 0 := part275
private theorem part276 : Route 7 9 16 14 0 44 12 :=
  (Route.split 7 9 8 8 7 7 0 0 22 22 12 (Route.bc part97) (Route.bc part97))
private theorem part277 : Route 7 9 31 26 0 87 0 :=
  (Route.split 7 9 15 16 12 14 0 0 43 44 0 part237 part276)
private theorem part278 : Route 5 7 15 5 50 0 10 :=
  (Route.split 5 7 7 8 2 3 24 26 0 0 10 part73 part96)
private theorem part279 : Route 7 10 15 13 0 42 16 :=
  (Route.bc (Route.split 7 15 5 5 5 8 0 0 10 6 42 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part263))))
private theorem part280 : Route 7 10 16 16 0 42 13 :=
  (Route.split 7 10 8 8 8 8 0 0 21 21 13 (Route.bc part268) (Route.bc part268))
private theorem part281 : Route 7 10 31 29 0 84 0 :=
  (Route.split 7 10 15 16 13 16 0 0 42 42 0 part279 part280)
private theorem part282 : Route 7 19 31 55 0 58 0 :=
  (Route.bc (Route.split 7 31 9 10 26 29 0 0 0 0 58 (Route.bc part277) (Route.bc part281)))
private theorem part283 : Route 7 20 31 58 0 55 0 :=
  (Route.bc (Route.split 7 31 10 10 29 29 0 0 0 0 55 (Route.bc part281) (Route.bc part281)))
private theorem part284 : Route 7 31 39 113 0 0 0 :=
  (Route.split 7 31 19 20 55 58 0 0 0 0 0 (Route.bc part282) (Route.bc part283))
theorem route_7_31_39 : Route 7 31 39 113 0 0 0 := part284

end RectangularH3.SplitRoute26
