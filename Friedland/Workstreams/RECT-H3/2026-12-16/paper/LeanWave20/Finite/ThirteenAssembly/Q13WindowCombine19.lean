import Q13WindowParts32
import Q13WindowParts43
import Q13WindowParts54
import Q13WindowParts65
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

theorem Q13_13_30_window38 : ∀ i<38, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=37) (check_step (p:=Q13_13_30_win) (n:=36) (check_step (p:=Q13_13_30_win) (n:=35) (check_step (p:=Q13_13_30_win) (n:=34) (check_step (p:=Q13_13_30_win) (n:=33) (check_step (p:=Q13_13_30_win) (n:=32) (by intro i hi; simp only [Q13_13_30_win, if_pos hi] : ∀ i<32, Q13_13_30_win i=true) Q13_13_30_window_at32) Q13_13_30_window_at33) Q13_13_30_window_at34) Q13_13_30_window_at35) Q13_13_30_window_at36) Q13_13_30_window_at37)

theorem Q13_13_30_window44 : ∀ i<44, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=43) (check_step (p:=Q13_13_30_win) (n:=42) (check_step (p:=Q13_13_30_win) (n:=41) (check_step (p:=Q13_13_30_win) (n:=40) (check_step (p:=Q13_13_30_win) (n:=39) (check_step (p:=Q13_13_30_win) (n:=38) Q13_13_30_window38 Q13_13_30_window_at38) Q13_13_30_window_at39) Q13_13_30_window_at40) Q13_13_30_window_at41) Q13_13_30_window_at42) Q13_13_30_window_at43)

theorem Q13_13_30_window50 : ∀ i<50, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=49) (check_step (p:=Q13_13_30_win) (n:=48) (check_step (p:=Q13_13_30_win) (n:=47) (check_step (p:=Q13_13_30_win) (n:=46) (check_step (p:=Q13_13_30_win) (n:=45) (check_step (p:=Q13_13_30_win) (n:=44) Q13_13_30_window44 Q13_13_30_window_at44) Q13_13_30_window_at45) Q13_13_30_window_at46) Q13_13_30_window_at47) Q13_13_30_window_at48) Q13_13_30_window_at49)

theorem Q13_13_30_window56 : ∀ i<56, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=55) (check_step (p:=Q13_13_30_win) (n:=54) (check_step (p:=Q13_13_30_win) (n:=53) (check_step (p:=Q13_13_30_win) (n:=52) (check_step (p:=Q13_13_30_win) (n:=51) (check_step (p:=Q13_13_30_win) (n:=50) Q13_13_30_window50 Q13_13_30_window_at50) Q13_13_30_window_at51) Q13_13_30_window_at52) Q13_13_30_window_at53) Q13_13_30_window_at54) Q13_13_30_window_at55)

theorem Q13_13_30_window62 : ∀ i<62, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=61) (check_step (p:=Q13_13_30_win) (n:=60) (check_step (p:=Q13_13_30_win) (n:=59) (check_step (p:=Q13_13_30_win) (n:=58) (check_step (p:=Q13_13_30_win) (n:=57) (check_step (p:=Q13_13_30_win) (n:=56) Q13_13_30_window56 Q13_13_30_window_at56) Q13_13_30_window_at57) Q13_13_30_window_at58) Q13_13_30_window_at59) Q13_13_30_window_at60) Q13_13_30_window_at61)

theorem Q13_13_30_window68 : ∀ i<68, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=67) (check_step (p:=Q13_13_30_win) (n:=66) (check_step (p:=Q13_13_30_win) (n:=65) (check_step (p:=Q13_13_30_win) (n:=64) (check_step (p:=Q13_13_30_win) (n:=63) (check_step (p:=Q13_13_30_win) (n:=62) Q13_13_30_window62 Q13_13_30_window_at62) Q13_13_30_window_at63) Q13_13_30_window_at64) Q13_13_30_window_at65) Q13_13_30_window_at66) Q13_13_30_window_at67)

theorem Q13_13_30_window74 : ∀ i<74, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=73) (check_step (p:=Q13_13_30_win) (n:=72) (check_step (p:=Q13_13_30_win) (n:=71) (check_step (p:=Q13_13_30_win) (n:=70) (check_step (p:=Q13_13_30_win) (n:=69) (check_step (p:=Q13_13_30_win) (n:=68) Q13_13_30_window68 Q13_13_30_window_at68) Q13_13_30_window_at69) Q13_13_30_window_at70) Q13_13_30_window_at71) Q13_13_30_window_at72) Q13_13_30_window_at73)

theorem Q13_13_30_window75 : ∀ i<75, Q13_13_30_win i = true :=
  (check_step (p:=Q13_13_30_win) (n:=74) Q13_13_30_window74 Q13_13_30_window_at74)

end RectangularH3.QuotientBinary
