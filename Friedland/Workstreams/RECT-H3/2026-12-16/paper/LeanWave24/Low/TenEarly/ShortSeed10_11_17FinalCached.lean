import ShortSeed10_11_17Rows0
import ShortSeed10_11_17Rows12
import ShortSeed10_11_17Rows24
import ShortSeed10_11_17Rows36
import ShortSeed10_11_17Rows48
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q10_11_17_rc0 : ∀ n < 58, (fun q => labelsRow Q10_11_17_red Q10_11_17_xt1 Q10_11_17_yt1 10 11 q) n = true := by
  let p : Nat → Bool := (fun q => labelsRow Q10_11_17_red Q10_11_17_xt1 Q10_11_17_yt1 10 11 q)
  have h0 := check_zero p
  have h1 := check_step (p:=p) (n:=0) h0 Q10_11_17_s0_0
  have h2 := check_step (p:=p) (n:=1) h1 Q10_11_17_s0_1
  have h3 := check_step (p:=p) (n:=2) h2 Q10_11_17_s0_2
  have h4 := check_step (p:=p) (n:=3) h3 Q10_11_17_s0_3
  have h5 := check_step (p:=p) (n:=4) h4 Q10_11_17_s0_4
  have h6 := check_step (p:=p) (n:=5) h5 Q10_11_17_s0_5
  have h7 := check_step (p:=p) (n:=6) h6 Q10_11_17_s0_6
  have h8 := check_step (p:=p) (n:=7) h7 Q10_11_17_s0_7
  have h9 := check_step (p:=p) (n:=8) h8 Q10_11_17_s0_8
  have h10 := check_step (p:=p) (n:=9) h9 Q10_11_17_s0_9
  have h11 := check_step (p:=p) (n:=10) h10 Q10_11_17_s0_10
  have h12 := check_step (p:=p) (n:=11) h11 Q10_11_17_s0_11
  have h13 := check_step (p:=p) (n:=12) h12 Q10_11_17_s0_12
  have h14 := check_step (p:=p) (n:=13) h13 Q10_11_17_s0_13
  have h15 := check_step (p:=p) (n:=14) h14 Q10_11_17_s0_14
  have h16 := check_step (p:=p) (n:=15) h15 Q10_11_17_s0_15
  have h17 := check_step (p:=p) (n:=16) h16 Q10_11_17_s0_16
  have h18 := check_step (p:=p) (n:=17) h17 Q10_11_17_s0_17
  have h19 := check_step (p:=p) (n:=18) h18 Q10_11_17_s0_18
  have h20 := check_step (p:=p) (n:=19) h19 Q10_11_17_s0_19
  have h21 := check_step (p:=p) (n:=20) h20 Q10_11_17_s0_20
  have h22 := check_step (p:=p) (n:=21) h21 Q10_11_17_s0_21
  have h23 := check_step (p:=p) (n:=22) h22 Q10_11_17_s0_22
  have h24 := check_step (p:=p) (n:=23) h23 Q10_11_17_s0_23
  have h25 := check_step (p:=p) (n:=24) h24 Q10_11_17_s0_24
  have h26 := check_step (p:=p) (n:=25) h25 Q10_11_17_s0_25
  have h27 := check_step (p:=p) (n:=26) h26 Q10_11_17_s0_26
  have h28 := check_step (p:=p) (n:=27) h27 Q10_11_17_s0_27
  have h29 := check_step (p:=p) (n:=28) h28 Q10_11_17_s0_28
  have h30 := check_step (p:=p) (n:=29) h29 Q10_11_17_s0_29
  have h31 := check_step (p:=p) (n:=30) h30 Q10_11_17_s0_30
  have h32 := check_step (p:=p) (n:=31) h31 Q10_11_17_s0_31
  have h33 := check_step (p:=p) (n:=32) h32 Q10_11_17_s0_32
  have h34 := check_step (p:=p) (n:=33) h33 Q10_11_17_s0_33
  have h35 := check_step (p:=p) (n:=34) h34 Q10_11_17_s0_34
  have h36 := check_step (p:=p) (n:=35) h35 Q10_11_17_s0_35
  have h37 := check_step (p:=p) (n:=36) h36 Q10_11_17_s0_36
  have h38 := check_step (p:=p) (n:=37) h37 Q10_11_17_s0_37
  have h39 := check_step (p:=p) (n:=38) h38 Q10_11_17_s0_38
  have h40 := check_step (p:=p) (n:=39) h39 Q10_11_17_s0_39
  have h41 := check_step (p:=p) (n:=40) h40 Q10_11_17_s0_40
  have h42 := check_step (p:=p) (n:=41) h41 Q10_11_17_s0_41
  have h43 := check_step (p:=p) (n:=42) h42 Q10_11_17_s0_42
  have h44 := check_step (p:=p) (n:=43) h43 Q10_11_17_s0_43
  have h45 := check_step (p:=p) (n:=44) h44 Q10_11_17_s0_44
  have h46 := check_step (p:=p) (n:=45) h45 Q10_11_17_s0_45
  have h47 := check_step (p:=p) (n:=46) h46 Q10_11_17_s0_46
  have h48 := check_step (p:=p) (n:=47) h47 Q10_11_17_s0_47
  have h49 := check_step (p:=p) (n:=48) h48 Q10_11_17_s0_48
  have h50 := check_step (p:=p) (n:=49) h49 Q10_11_17_s0_49
  have h51 := check_step (p:=p) (n:=50) h50 Q10_11_17_s0_50
  have h52 := check_step (p:=p) (n:=51) h51 Q10_11_17_s0_51
  have h53 := check_step (p:=p) (n:=52) h52 Q10_11_17_s0_52
  have h54 := check_step (p:=p) (n:=53) h53 Q10_11_17_s0_53
  have h55 := check_step (p:=p) (n:=54) h54 Q10_11_17_s0_54
  have h56 := check_step (p:=p) (n:=55) h55 Q10_11_17_s0_55
  have h57 := check_step (p:=p) (n:=56) h56 Q10_11_17_s0_56
  have h58 := check_step (p:=p) (n:=57) h57 Q10_11_17_s0_57
  exact h58
theorem Q10_11_17_rc1 : ∀ n < 58, (fun q => labelsProductCheck Q10_11_17_red 986 10 11 17 52 q) n = true := by
  let p : Nat → Bool := (fun q => labelsProductCheck Q10_11_17_red 986 10 11 17 52 q)
  have h0 := check_zero p
  have h1 := check_step (p:=p) (n:=0) h0 Q10_11_17_s1_0
  have h2 := check_step (p:=p) (n:=1) h1 Q10_11_17_s1_1
  have h3 := check_step (p:=p) (n:=2) h2 Q10_11_17_s1_2
  have h4 := check_step (p:=p) (n:=3) h3 Q10_11_17_s1_3
  have h5 := check_step (p:=p) (n:=4) h4 Q10_11_17_s1_4
  have h6 := check_step (p:=p) (n:=5) h5 Q10_11_17_s1_5
  have h7 := check_step (p:=p) (n:=6) h6 Q10_11_17_s1_6
  have h8 := check_step (p:=p) (n:=7) h7 Q10_11_17_s1_7
  have h9 := check_step (p:=p) (n:=8) h8 Q10_11_17_s1_8
  have h10 := check_step (p:=p) (n:=9) h9 Q10_11_17_s1_9
  have h11 := check_step (p:=p) (n:=10) h10 Q10_11_17_s1_10
  have h12 := check_step (p:=p) (n:=11) h11 Q10_11_17_s1_11
  have h13 := check_step (p:=p) (n:=12) h12 Q10_11_17_s1_12
  have h14 := check_step (p:=p) (n:=13) h13 Q10_11_17_s1_13
  have h15 := check_step (p:=p) (n:=14) h14 Q10_11_17_s1_14
  have h16 := check_step (p:=p) (n:=15) h15 Q10_11_17_s1_15
  have h17 := check_step (p:=p) (n:=16) h16 Q10_11_17_s1_16
  have h18 := check_step (p:=p) (n:=17) h17 Q10_11_17_s1_17
  have h19 := check_step (p:=p) (n:=18) h18 Q10_11_17_s1_18
  have h20 := check_step (p:=p) (n:=19) h19 Q10_11_17_s1_19
  have h21 := check_step (p:=p) (n:=20) h20 Q10_11_17_s1_20
  have h22 := check_step (p:=p) (n:=21) h21 Q10_11_17_s1_21
  have h23 := check_step (p:=p) (n:=22) h22 Q10_11_17_s1_22
  have h24 := check_step (p:=p) (n:=23) h23 Q10_11_17_s1_23
  have h25 := check_step (p:=p) (n:=24) h24 Q10_11_17_s1_24
  have h26 := check_step (p:=p) (n:=25) h25 Q10_11_17_s1_25
  have h27 := check_step (p:=p) (n:=26) h26 Q10_11_17_s1_26
  have h28 := check_step (p:=p) (n:=27) h27 Q10_11_17_s1_27
  have h29 := check_step (p:=p) (n:=28) h28 Q10_11_17_s1_28
  have h30 := check_step (p:=p) (n:=29) h29 Q10_11_17_s1_29
  have h31 := check_step (p:=p) (n:=30) h30 Q10_11_17_s1_30
  have h32 := check_step (p:=p) (n:=31) h31 Q10_11_17_s1_31
  have h33 := check_step (p:=p) (n:=32) h32 Q10_11_17_s1_32
  have h34 := check_step (p:=p) (n:=33) h33 Q10_11_17_s1_33
  have h35 := check_step (p:=p) (n:=34) h34 Q10_11_17_s1_34
  have h36 := check_step (p:=p) (n:=35) h35 Q10_11_17_s1_35
  have h37 := check_step (p:=p) (n:=36) h36 Q10_11_17_s1_36
  have h38 := check_step (p:=p) (n:=37) h37 Q10_11_17_s1_37
  have h39 := check_step (p:=p) (n:=38) h38 Q10_11_17_s1_38
  have h40 := check_step (p:=p) (n:=39) h39 Q10_11_17_s1_39
  have h41 := check_step (p:=p) (n:=40) h40 Q10_11_17_s1_40
  have h42 := check_step (p:=p) (n:=41) h41 Q10_11_17_s1_41
  have h43 := check_step (p:=p) (n:=42) h42 Q10_11_17_s1_42
  have h44 := check_step (p:=p) (n:=43) h43 Q10_11_17_s1_43
  have h45 := check_step (p:=p) (n:=44) h44 Q10_11_17_s1_44
  have h46 := check_step (p:=p) (n:=45) h45 Q10_11_17_s1_45
  have h47 := check_step (p:=p) (n:=46) h46 Q10_11_17_s1_46
  have h48 := check_step (p:=p) (n:=47) h47 Q10_11_17_s1_47
  have h49 := check_step (p:=p) (n:=48) h48 Q10_11_17_s1_48
  have h50 := check_step (p:=p) (n:=49) h49 Q10_11_17_s1_49
  have h51 := check_step (p:=p) (n:=50) h50 Q10_11_17_s1_50
  have h52 := check_step (p:=p) (n:=51) h51 Q10_11_17_s1_51
  have h53 := check_step (p:=p) (n:=52) h52 Q10_11_17_s1_52
  have h54 := check_step (p:=p) (n:=53) h53 Q10_11_17_s1_53
  have h55 := check_step (p:=p) (n:=54) h54 Q10_11_17_s1_54
  have h56 := check_step (p:=p) (n:=55) h55 Q10_11_17_s1_55
  have h57 := check_step (p:=p) (n:=56) h56 Q10_11_17_s1_56
  have h58 := check_step (p:=p) (n:=57) h57 Q10_11_17_s1_57
  exact h58
theorem seed_10_11_17 : GridSpan 10 11 17 52 := labels_grid (D:=Q10_11_17_red) (X:=Q10_11_17_xt1) (Y:=Q10_11_17_yt1) (a:=10) (b:=11) (c:=17) (e:=58) (r:=52) (by decide) Q10_11_17_old Q10_11_17_xlab Q10_11_17_ylab Q10_11_17_rc0 Q10_11_17_ub Q10_11_17_rc1
#print axioms seed_10_11_17
end RectangularH3.QuotientBinary
