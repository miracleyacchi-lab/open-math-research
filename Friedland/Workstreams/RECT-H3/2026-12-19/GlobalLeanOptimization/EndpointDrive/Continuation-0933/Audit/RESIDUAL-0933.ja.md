# P39真残域の最新受理済み縮約
正準P39＝scopeAfterFive8120853。旧102cutを固定。以下すべてScope祖先の消費であり新cutではない。真右端以外ではCapを省かない。
C：five_p39_true_right_gap0933 {b c : ℕ} (hs : Strict 5 b c) (ht : c=smallRankHigh0225 5 b (expected 5 b c)) (hp : scopeAfterFive8120853 5 b c) : b+5≤c。gap≤4を全称で残存根から除いた実定理。
five_gap_five_even_grouped0933 {m : ℕ} (hm : 14≤m) (hBudget : 3*(m+1)≤5*((m+1)/3+(m-1)/3)) : activeGroupedHit0411 5 (2*m) (2*m+5) は旧Hitを実供給。
five_p39_gap_five_residual0933 hs ht hp : b+6≤c ∨ (b=5∧c=10) ∨ ∃m,3≤m∧m≤25∧m≠9∧b=2m∧c=2m+5∧(m<14∨5*((m+1)/3+(m−1)/3)<3*(m+1))。真P39条件。残余m候補の算術評価は{3,4,5,6,7,8,10,11,12,13,15,16,18,21}、live確認済み数ではない。
five_p39_even_parabolic_gap0933 / five_p39_odd_parabolic_gap0933 は旧Spareの実消費、偶 b=2m,c=2m+4t+3 なら4m+4t+6≤5*t*(4t+6)、奇 b=2m+1,c=2m+4k+6なら4m+4k+10≤5*(4k²+10k+4)。
E：four_p39_remainder_bound0853 {b c s} (hs:Strict 4 b c)(hp:scopeAfterFive8120853 4 b c)(htop:c=smallRankHigh0225 4 b (expected 4 b c))(he:deficit 4 b c=L 4 b+s)(hs3:3≤s)(hhalf:2s≤L 4 b) : b+s+2≤4s(s+2) は前回パス不足解消後の正規実受理。Pencil全向き必要band、Spareの正確算術、native widthも受理。a4全域未完。
D：even_t5_generic_grid0933 {a m : ℕ} (ha : 7≤a) (hm : 3*(a*a)≤m) : GridSpan a (2*m) (2*m+a+3) (expected a (2*m) (2*m+a+3)) 無条件幾何範囲。even_t5_generic_active_of_rank0933 はm≥41と実rank式なら旧Active hit。第5対角t=c−L=5と最小contact gap tを区別。奇数幅の実出口は検証中。以前のa7特殊枝を再検証しない。
B：x2_132053_p39_live_iff_no_grouped0853 : (Strict 13 20 53 ∧ scopeAfterFive8120853 13 20 53 ∧ Cap scopeAfterFive8120853 13 20 53) ↔ ¬activeGroupedHit0411 13 20 53。実P27/P29から後段全祖先を消費。任意Mの旧Grouped否定は未供給、外部MILP/LP未収束は反例・否定ではない。中央GridSpanは既受理、再生成なし。
中央A：i-starless/j-markedの全g原台帳→実span受理、j-starlessおよびbothの全g原H0受理。全g実出口・共通raw・衝突・長門・Mixed Validは未完成。
旧6無限入力＋3有限箱、13葉をそのまま保持。全称閉鎖0。firstAxesとsmallDeficitについて上記の一般実縮約を消費。smallWide exact-gap G9以外の一般非等号は未完、early/outer/largeFirstの全域未完。smallLower/smallUpper34/35とcentered/upper47、braid/projectiveは既受理証人と中央一般幾何の統合待ち。BAND91は旧GridSpan合格・公式未接続。箱A r≤1343、B r≤8227、C r≤827155をlive総数としない。

## 09:54の実公式更新
P40 = scopeAfterFourFirstExcess0933。a4,b≥10,E=L+1を一般GridSpan→Valid→新公式同値に実消費し、同一SHA fresh受理。真P39残存との非空交差（具体点）は別途検証中。旧a5/early/centralのP39必要条件はP40の祖先射影により維持。
追加C：five_p39_gap_five_narrow0933 は真P39で b+6≤c または(b,c)=(5,10) または m∈{10,11,12,13,15,16,18,21}, b=2m,c=2m+5。9形式の必要条件のみ。five_p39_interior0933は全Strict a5真右端→DirectSmallDeficitInterior0812。five_p39_first_band_width0933でE=L+s,s≥3⇒b+3+s≤5s(s+3)。
追加D：奇幅odd_t5_generic_grid0933とp39_odd_t5_generic_width0933も実受理。両parityについて別々の実定理からa≥7,c=L+5,b≥6a²は旧除外と判定可。combined single importはinterpreter OOM、単一の統合領域Lean定理とはしない。
追加B：shortCanonicalSevenRows0853→GridSpanの一般定理とv可変版shortSevenPatternHit0853→GridSpan。7≤a、2a≤3(R%a)、4(R%a)<3a、明示7語共通palette条件。元任意y全域の必要条件とは主張しない。公式P40から中央Validの実消費は未了。

10:01更新：four_10_24_p39_live0933 の実P39全条件・R27・E=L+1 が受理。P40 cut非空性は解決。four_p40_excess_residual0933 は実P40でE=L+s,s>0 ⇒ b<10∨3≤s。旧a4 first layer/second layerを消費、外側幅の新幾何成立。13葉全称閉鎖は0。
