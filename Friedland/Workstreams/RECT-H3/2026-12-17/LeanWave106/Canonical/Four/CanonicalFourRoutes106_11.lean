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
private theorem part5 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part6 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part5)
private theorem part7 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part8 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part6)) (Route.bc part7))
private theorem part9 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part3) (Route.bc part3))
private theorem part11 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part12 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part11)
private theorem part13 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part12) (Route.bc part1))
private theorem part14 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part13)
private theorem part15 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part14))))
private theorem part16 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part7) (Route.bc part15))
private theorem part17 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part16))))
private theorem part18 : Route 3 3 7 1 4 4 4 :=
  (Route.split 3 3 3 4 0 1 1 3 3 1 4 part9 (Route.ab part17))
private theorem part19 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part6) (Route.bc part6))
private theorem part20 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part21 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part5)))
private theorem part23 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part5)) (Route.ab part22))
private theorem part24 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part21)) (Route.bc part23))
private theorem part25 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part24))))
private theorem part26 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part27 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part26) (Route.bc part7))
private theorem part28 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27))))
private theorem part29 : Route 3 4 7 1 7 4 5 :=
  (Route.split 3 4 3 4 1 0 3 4 1 3 5 (Route.bc part25) part28)
private theorem part30 : Route 3 7 7 2 11 3 9 :=
  (Route.bc (Route.split 3 7 3 4 1 1 4 7 4 5 3 (Route.bc part18) (Route.bc part29)))
private theorem part31 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part32 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part31)
private theorem part33 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part32)
private theorem part34 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part33) (Route.bc (Route.ab part2))))
private theorem part35 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part34)) (Route.bc part23)))
private theorem part36 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 0 1 1 1 3 2 2 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part35)))
private theorem part37 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab (Route.bc part5))))
private theorem part38 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part5)) part37)
private theorem part39 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part38) (Route.bc part23))
private theorem part40 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part41 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part40)
private theorem part42 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part41) (Route.bc (Route.ab part33))))
private theorem part43 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part42)) (Route.bc part8))
private theorem part44 : Route 3 4 4 1 8 2 2 :=
  (Route.split 3 4 2 2 1 0 3 5 1 1 2 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part43)))
private theorem part45 : Route 3 4 7 2 13 4 1 :=
  (Route.split 3 4 3 4 1 1 5 8 2 2 1 (Route.bc (Route.ab part36)) part44)
private theorem part46 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part47 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part46 part1)
private theorem part48 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part47) (Route.bc part47)))
private theorem part49 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part37) (Route.bc part37))
private theorem part50 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part49))))
private theorem part51 : Route 3 4 4 0 4 2 7 :=
  (Route.split 3 4 2 2 0 0 2 2 1 1 7 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50)))
private theorem part52 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part37 part37)
private theorem part53 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part37 part22)
private theorem part54 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part52) (Route.bc (Route.ab part53))))
private theorem part55 : Route 4 4 4 2 2 3 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 1 1 3 3 3 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54))))
private theorem part56 : Route 4 4 7 2 5 13 2 :=
  (Route.split 4 4 3 4 0 2 2 3 7 6 2 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part55)))
private theorem part57 : Route 4 7 7 4 9 3 11 :=
  (Route.split 4 7 3 4 2 2 4 5 1 2 11 (Route.bc (Route.ab part45)) (Route.bc part56))
private theorem part58 : Route 7 7 7 6 6 7 20 :=
  (Route.bc (Route.split 7 7 3 4 2 4 3 3 9 11 7 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part34)) (Route.bc part38)))
private theorem part60 : Route 2 3 7 0 5 4 3 :=
  (Route.split 2 3 3 4 0 0 2 3 2 2 3 part59 part27)
private theorem part61 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part11 part31)
private theorem part62 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part61)
private theorem part63 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part62) (Route.bc part2)))
private theorem part64 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part34)))))
private theorem part65 : Route 2 2 7 1 3 4 1 :=
  (Route.split 2 2 3 4 1 0 1 2 2 2 1 part64 part52)
private theorem part66 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part38 part52)
private theorem part67 : Route 2 4 7 1 7 3 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 4 3 1 2 3 (Route.bc (Route.ab part65)) (Route.bc part66)))
private theorem part68 : Route 2 7 7 1 12 3 6 :=
  (Route.bc (Route.split 2 7 3 4 0 1 5 7 3 3 3 (Route.bc part60) (Route.bc part67)))
private theorem part69 : Route 2 3 7 1 5 3 2 :=
  (Route.split 2 3 3 4 1 0 2 3 1 2 2 part35 part27)
private theorem part70 : Route 2 2 7 1 3 3 1 :=
  (Route.split 2 2 3 4 1 0 1 2 1 2 1 part23 part52)
private theorem part71 : Route 2 4 7 1 6 3 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 3 3 1 2 3 (Route.bc part70) (Route.bc part66)))
private theorem part72 : Route 2 7 7 2 11 2 5 :=
  (Route.bc (Route.split 2 7 3 4 1 1 5 6 2 3 2 (Route.bc part69) (Route.bc part71)))
private theorem part73 : Route 4 7 7 3 10 5 11 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 1 2 3 2 6 5 10 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part72)))))
private theorem part74 : Route 7 7 8 7 8 22 6 :=
  (Route.split 7 7 4 4 4 3 3 5 11 11 6 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part73)))
private theorem part75 : Route 7 7 15 13 14 42 0 :=
  (Route.split 7 7 7 8 6 7 6 8 20 22 0 (Route.bc part58) part74)
private theorem part76 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part47) (Route.bc part48)))
private theorem part77 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part39)))))
private theorem part78 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part76)))))
private theorem part79 : Route 3 4 4 0 8 3 3 :=
  (Route.split 3 4 2 2 0 0 2 6 3 0 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part78)))
private theorem part80 : Route 3 4 7 1 14 4 2 :=
  (Route.split 3 4 3 4 1 0 6 8 1 3 2 (Route.bc (Route.ab part77)) part79)
private theorem part81 : Route 4 7 7 3 9 4 12 :=
  (Route.split 4 7 3 4 1 2 4 5 2 2 12 (Route.bc (Route.ab part80)) (Route.bc part56))
private theorem part82 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part46) (Route.bc part46))
private theorem part83 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part82)) part7)
private theorem part84 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part85 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part31)))
private theorem part86 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part85) (Route.bc part61))
private theorem part87 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part5))))
private theorem part88 : Route 2 2 4 1 0 4 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 2 1 part84 (Route.bc part87))
private theorem part89 : Route 2 4 4 1 3 1 4 :=
  (Route.split 2 4 2 2 0 1 3 0 0 1 4 (Route.bc part83) (Route.bc part88))
private theorem part90 : Route 2 4 7 1 6 2 4 :=
  (Route.split 2 4 3 4 0 1 3 3 1 1 4 (Route.bc part43) part89)
private theorem part91 : Route 4 4 7 2 5 5 7 :=
  (Route.bc (Route.split 4 7 2 2 1 1 3 2 3 4 5 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 4 4 7 2 5 6 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 3 3 3 3 5 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part71)))))
private theorem part93 : Route 4 7 8 4 11 13 3 :=
  (Route.split 4 7 4 4 2 2 5 6 7 6 3 (Route.bc part91) (Route.bc (Route.ab part92)))
private theorem part94 : Route 4 7 15 7 20 25 0 :=
  (Route.split 4 7 7 8 3 4 9 11 12 13 0 (Route.bc part81) part93)
private theorem part95 : Route 7 8 15 14 50 13 0 :=
  (Route.bc (Route.split 7 15 4 4 7 7 25 25 0 0 13 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94))))
private theorem part96 : Route 7 15 15 27 92 0 0 :=
  (Route.split 7 15 7 8 13 14 42 50 0 0 0 (Route.bc (Route.ab part75)) (Route.bc part95))
private theorem part97 : Route 1 1 3 0 1 3 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 2 0 (Route.bc part0) part85)
private theorem part98 : Route 1 1 7 0 2 6 0 :=
  (Route.split 1 1 3 4 0 0 1 1 3 3 0 part97 part47)
private theorem part99 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part32))
private theorem part100 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part99 part5)
private theorem part101 : Route 1 2 7 1 5 1 0 :=
  (Route.split 1 2 3 4 1 0 2 3 0 1 0 part14 part100)
private theorem part102 : Route 1 3 7 1 11 1 0 :=
  (Route.bc (Route.split 1 7 1 2 0 1 6 5 0 0 1 (Route.bc (Route.ab part98)) (Route.bc part101)))
private theorem part103 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part20) (Route.bc part34))
private theorem part104 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47))))
private theorem part105 : Route 1 4 4 0 9 1 1 :=
  (Route.split 1 4 2 2 0 0 6 3 0 1 1 (Route.bc part104) (Route.bc part100))
private theorem part106 : Route 1 4 7 0 15 2 1 :=
  (Route.split 1 4 3 4 0 0 6 9 1 1 1 (Route.bc part103) part105)
private theorem part107 : Route 1 7 7 1 26 1 1 :=
  (Route.split 1 7 3 4 1 0 11 15 0 1 1 (Route.bc part102) (Route.bc part106))
private theorem part108 : Route 2 7 7 2 25 2 2 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 1 1 1 1 1 1 25 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107)))))
private theorem part109 : Route 4 7 7 4 23 4 4 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 2 2 2 2 2 2 23 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part108)))))
private theorem part110 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part3)) (Route.bc part23))
private theorem part111 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part21)) part110)
private theorem part112 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part20))
private theorem part113 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part112)) (Route.bc (Route.ab (Route.bc part112))))))
private theorem part114 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part38)) part113)
private theorem part115 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part114))))
private theorem part116 : Route 3 4 7 1 6 10 2 :=
  (Route.split 3 4 2 5 0 1 2 4 3 7 2 (Route.bc (Route.ab part27)) part115)
private theorem part117 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part63)))))
private theorem part118 : Route 2 2 7 1 3 7 0 :=
  (Route.split 2 2 3 4 1 0 1 2 3 4 0 part117 part49)
private theorem part119 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part85)))
private theorem part120 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part119)
private theorem part121 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part120))))
private theorem part122 : Route 2 2 7 0 3 8 1 :=
  (Route.split 2 2 3 4 0 0 1 2 4 4 1 part121 part49)
private theorem part123 : Route 2 4 7 1 6 7 1 :=
  (Route.bc (Route.split 2 7 2 2 1 0 3 3 0 1 7 (Route.bc part118) (Route.bc part122)))
private theorem part124 : Route 4 4 7 2 5 14 2 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 7 7 1 1 5 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part123)))))
private theorem part125 : Route 4 7 7 3 24 4 4 :=
  (Route.split 4 7 3 4 1 2 10 14 2 2 4 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part124)))
private theorem part126 : Route 7 7 8 7 8 8 20 :=
  (Route.split 7 7 4 4 4 3 4 4 4 4 20 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part125)))
private theorem part127 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part20) (Route.bc part14))
private theorem part128 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part128)))
private theorem part130 : Route 3 4 8 2 6 11 1 :=
  (Route.split 3 4 4 4 0 2 4 2 6 5 1 (Route.bc part28) (Route.bc part129))
private theorem part131 : Route 3 8 8 4 12 2 9 :=
  (Route.split 3 8 4 4 2 2 6 6 1 1 9 (Route.bc part130) (Route.bc part130))
private theorem part132 : Route 2 4 4 0 4 2 4 :=
  (Route.split 2 4 2 2 0 0 2 2 1 1 4 (Route.bc part49) (Route.bc part49))
private theorem part133 : Route 2 4 8 1 8 3 3 :=
  (Route.split 2 4 4 4 1 0 4 4 1 2 3 part54 part132)
private theorem part134 : Route 4 4 8 2 6 7 6 :=
  (Route.bc (Route.split 4 8 2 2 1 1 3 3 3 3 7 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 4 8 8 4 12 5 12 :=
  (Route.bc (Route.split 4 8 4 4 2 2 6 6 6 6 5 (Route.bc part134) (Route.bc part134)))
private theorem part136 : Route 7 8 8 8 8 7 21 :=
  (Route.ab (Route.bc (Route.split 8 8 3 4 4 4 2 5 9 12 8 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part135)))))
private theorem part137 : Route 7 8 15 15 16 41 0 :=
  (Route.split 7 8 7 8 7 8 8 8 20 21 0 (Route.bc part126) (Route.bc part136))
private theorem part138 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48)))))
private theorem part139 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part53)))
private theorem part140 : Route 2 4 4 0 8 2 2 :=
  (Route.split 2 4 2 2 0 0 4 4 1 1 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49)))
private theorem part141 : Route 2 4 8 1 16 3 1 :=
  (Route.split 2 4 4 4 1 0 8 8 1 2 1 part139 part140)
private theorem part142 : Route 4 4 8 2 6 15 2 :=
  (Route.bc (Route.split 4 8 2 2 1 1 3 3 1 1 15 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part141))))
private theorem part143 : Route 4 8 8 4 12 4 13 :=
  (Route.split 4 8 4 4 2 2 6 6 2 2 13 (Route.bc part142) (Route.bc part142))
private theorem part144 : Route 8 8 8 8 8 8 26 :=
  (Route.bc (Route.split 8 8 4 4 4 4 4 4 13 13 8 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143))))
private theorem part145 : Route 8 8 15 16 15 47 0 :=
  (Route.split 8 8 7 8 8 8 7 8 21 26 0 (Route.bc (Route.ab part136)) (Route.bc part144))
private theorem part146 : Route 8 15 15 31 88 0 0 :=
  (Route.split 8 15 7 8 15 16 41 47 0 0 0 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 15 15 15 58 0 0 61 :=
  (Route.split 15 15 7 8 27 31 0 0 0 0 61 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part146)))
private theorem part148 : Route 4 7 7 3 23 4 4 :=
  (Route.split 4 7 3 4 1 2 10 13 2 2 4 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part56)))
private theorem part149 : Route 4 7 8 4 26 4 3 :=
  (Route.split 4 7 4 4 2 2 13 13 2 2 3 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56)))
private theorem part150 : Route 4 7 15 7 49 8 0 :=
  (Route.split 4 7 7 8 3 4 23 26 4 4 0 part148 part149)
private theorem part151 : Route 7 8 15 14 16 42 0 :=
  (Route.bc (Route.split 7 15 4 4 7 7 8 8 0 0 42 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150))))
private theorem part152 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part31 (Route.ab part31))
private theorem part153 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part152)
private theorem part154 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part153) (Route.bc (Route.ab part2))))
private theorem part155 : Route 2 2 3 0 1 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 1 1 3 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part154))))
private theorem part156 : Route 2 2 4 1 1 3 1 :=
  (Route.split 2 2 2 2 1 0 0 1 2 1 1 (Route.bc part87) part37)
private theorem part157 : Route 2 2 7 1 2 6 1 :=
  (Route.split 2 2 3 4 0 1 1 1 3 3 1 part155 part156)
private theorem part158 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part99)) (Route.bc part37))
private theorem part159 : Route 2 2 7 0 4 7 1 :=
  (Route.split 2 2 3 4 0 0 2 2 3 4 1 part158 part49)
private theorem part160 : Route 2 4 7 1 6 6 2 :=
  (Route.bc (Route.split 2 7 2 2 1 0 2 4 1 1 6 (Route.bc part157) (Route.bc part159)))
private theorem part161 : Route 4 4 7 2 5 13 3 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 7 6 1 2 5 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part160)))))
private theorem part162 : Route 4 7 8 4 26 5 3 :=
  (Route.split 4 7 4 4 2 2 13 13 2 3 3 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part161)))
private theorem part163 : Route 4 7 15 7 49 9 0 :=
  (Route.split 4 7 7 8 3 4 23 26 4 5 0 part148 part162)
private theorem part164 : Route 7 8 15 14 17 42 0 :=
  (Route.bc (Route.split 7 15 4 4 7 7 8 9 0 0 42 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part163))))
private theorem part165 : Route 7 15 16 28 33 0 28 :=
  (Route.split 7 15 8 8 14 14 16 17 0 0 28 (Route.bc part151) (Route.bc part164))
private theorem part166 : Route 2 3 4 1 6 2 0 :=
  (Route.split 2 3 2 2 0 1 4 2 1 1 0 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part15)))
private theorem part167 : Route 3 4 4 1 4 1 6 :=
  (Route.split 3 4 2 2 0 1 2 2 1 0 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part166)))
private theorem part168 : Route 4 4 7 3 3 12 2 :=
  (Route.split 4 4 3 4 1 2 1 2 6 6 2 (Route.bc (Route.ab part167)) (Route.bc part55))
private theorem part169 : Route 2 4 4 1 7 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 3 1 1 1 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part156))))
private theorem part170 : Route 2 4 7 1 14 3 1 :=
  (Route.split 2 4 3 4 0 1 7 7 1 2 1 (Route.bc part50) (Route.bc part169))
private theorem part171 : Route 4 4 7 2 6 13 2 :=
  (Route.bc (Route.split 4 7 2 2 1 1 3 3 1 1 13 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part170))))
private theorem part172 : Route 4 7 8 5 9 4 10 :=
  (Route.split 4 7 4 4 3 2 3 6 2 2 10 (Route.bc part168) (Route.bc part171))
private theorem part173 : Route 4 8 15 9 21 22 0 :=
  (Route.split 4 8 7 8 5 4 9 12 10 12 0 (Route.bc part172) (Route.bc part135))
private theorem part174 : Route 4 4 15 4 11 28 0 :=
  (Route.split 4 4 7 8 2 2 5 6 13 15 0 part56 part142)
private theorem part175 : Route 4 8 15 8 22 24 0 :=
  (Route.bc (Route.split 4 15 4 4 4 4 11 11 0 0 24 (Route.bc part174) (Route.bc part174)))
private theorem part176 : Route 8 8 15 17 13 46 0 :=
  (Route.ab (Route.bc (Route.split 8 15 4 4 9 8 22 24 0 0 13 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part175)))))
private theorem part177 : Route 8 15 16 33 28 0 30 :=
  (Route.split 8 15 8 8 17 16 13 15 0 0 30 (Route.bc part176) (Route.bc part145))
private theorem part178 : Route 15 15 16 61 0 0 58 :=
  (Route.bc (Route.split 15 16 7 8 28 33 0 0 28 30 0 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part177))))
private theorem part179 : Route 15 15 31 119 0 0 0 :=
  (Route.split 15 15 15 16 58 61 0 0 0 0 0 part147 part178)
theorem route_15_15_31 : Route 15 15 31 119 0 0 0 := part179
private theorem part180 : Route 2 4 7 1 7 6 1 :=
  (Route.split 2 4 3 4 0 1 3 4 3 3 1 (Route.bc part27) (Route.bc part54))
private theorem part181 : Route 4 4 7 2 6 12 2 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 6 6 1 1 6 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part180)))))
private theorem part182 : Route 2 3 4 0 3 1 4 :=
  (Route.split 2 3 2 2 0 0 1 2 1 0 4 (Route.bc part121) (Route.bc part21))
private theorem part183 : Route 2 2 2 0 1 1 3 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 3 (Route.bc (Route.ab part119)) (Route.bc (Route.ab (Route.bc part119))))
private theorem part184 : Route 2 2 4 0 2 5 1 :=
  (Route.split 2 2 2 2 0 0 1 1 3 2 1 (Route.bc part183) (Route.bc part37))
private theorem part185 : Route 2 4 4 0 5 1 5 :=
  (Route.split 2 4 2 2 0 0 2 3 1 0 5 (Route.bc part184) (Route.bc part83))
private theorem part186 : Route 2 4 7 0 8 9 1 :=
  (Route.split 2 4 3 4 0 0 3 5 4 5 1 (Route.bc part182) (Route.bc part185))
private theorem part187 : Route 4 4 7 1 7 15 2 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 0 6 9 1 1 7 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part186)))))
private theorem part188 : Route 4 7 8 3 27 4 5 :=
  (Route.split 4 7 4 4 2 1 12 15 2 2 5 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part187)))
private theorem part189 : Route 7 8 8 7 8 8 23 :=
  (Route.split 7 8 4 4 4 3 4 4 3 5 23 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part188)))
private theorem part190 : Route 4 8 8 4 14 4 12 :=
  (Route.bc (Route.split 4 8 4 4 2 2 7 7 6 6 4 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part134))))
private theorem part191 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part37) (Route.bc (Route.ab part22)))
private theorem part192 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part191)))
private theorem part193 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part37) (Route.ab (Route.bc part37)))
private theorem part194 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part193) (Route.bc (Route.ab part83)))
private theorem part195 : Route 2 4 8 1 16 5 0 :=
  (Route.split 2 4 4 4 1 0 8 8 2 3 0 (Route.bc part192) (Route.bc part194))
private theorem part196 : Route 4 4 8 2 8 15 1 :=
  (Route.bc (Route.split 4 8 2 2 1 1 5 3 0 1 15 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part141))))
private theorem part197 : Route 4 8 8 4 14 3 13 :=
  (Route.split 4 8 4 4 2 2 8 6 1 2 13 (Route.bc part196) (Route.bc part142))
private theorem part198 : Route 8 8 8 8 7 10 25 :=
  (Route.bc (Route.split 8 8 4 4 4 4 4 3 12 13 10 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 8 8 15 15 18 48 0 :=
  (Route.split 8 8 7 8 7 8 8 10 23 25 0 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part198)))
private theorem part200 : Route 8 15 16 31 33 0 32 :=
  (Route.split 8 15 8 8 16 15 15 18 0 0 32 (Route.bc part145) (Route.bc part199))
private theorem part201 : Route 8 15 16 32 30 0 31 :=
  (Route.split 8 15 8 8 16 16 15 15 0 0 31 (Route.bc part145) (Route.bc part145))
private theorem part202 : Route 8 15 32 63 63 0 0 :=
  (Route.split 8 15 16 16 31 32 33 30 0 0 0 part200 part201)
private theorem part203 : Route 15 16 32 126 0 0 0 :=
  (Route.bc (Route.split 15 32 8 8 63 63 0 0 0 0 0 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part202))))
theorem route_15_16_32 : Route 15 16 32 126 0 0 0 := part203

end RectangularH3.SplitRoute26
