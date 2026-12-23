# a=4 実出口 (1015)
基準P40=scopeAfterFourFirstExcess0933。旧S1広幅、第二欠損空性、祖先D36のrank-top幾何、Pencil/Spare exact、BAND91/106/E95固定。既受理の再走なし。

## 実残存の縮約
- FourSmallTop-r1/FourSmallTop1015.lean, RectangularH3.Backwards107.four_p39_small_top1015:
  Strict 4 b c → scopeAfterFive8120853 4 b c → c=smallRankHigh0225 4 b (expected 4 b c) → b<10 →
  (b,c)=(6,13)∨(b,c)=(7,16)∨(b,c)=(8,19)∨(b,c)=(9,15)∨(b,c)=(9,17).
  strict4.412s/3452812 KiB、audit3.529s/3392280、K9.178s/3078492。全3公理。P40祖先hp.1で消費可能。個別点liveはこの縮約だけでは主張しない。
- FourP40Bounds/FourP40Bounds1015.lean, four_p40_width_bounds1015:
  hs:Strict 4 b c, hp:scopeAfterFourFirstExcess0933 4 b c, htop:c=smallRankHigh0225 4 b (expected 4 b c), he:E=L+s, hb:10≤b, hs0:0<s
  ⇒ 3≤s ∧ b+s+2≤4*s*(s+2) ∧ (2*s>L 4 b → b+3≤2*s).
  strict5.179s/3446596、audit3.761s/3393872、K7.583s/3081304。半幅の場合は既受理remainderActualHit否定を実消費、外側は線形境界。数学的全域閉鎖ではない。

## 新一般短幅幾何
- FourS1Extra-r1/FourS1Extra1015.lean: 同じpairX,pairYで選択(j,1)に関する extra_star_moment1015:
  Ann⇒ F_* = α moment(t_j), α=F_*0。extra_star_zero1015: F_*=0なら原F=0。全所有者j、相異非零t、σに2-cycleなし。既受理(j,0)のF_*零を変更しない。
  strict2.942s/2367200、audit1.965s/2330656、K3.153s/2044360。
- FourS1Expanded-r1/FourS1Expanded1015.lean: selected_expanded_gale1015.
  e:Fin4↪J, t(e i)=i+1, t injective/nonzero, σ nonfixed/no2cycle ⇒ GaleDirect (expandedLabel e) (one row all 1) (pairX σ t) pairY。
  expandedLabelは全n個(j,0)＋4個(e i,1)の単射。同じ配置上で共有extra列の4moment独立を明示的4×4 Vandermonde係数で証明（証明項ring、数値専用カーネル外信頼なし）。先に新4個Annが零、既受理のfirst mark Galeで残り零。strict2.650s/2382448、audit1.724s/2330868、K3.078s/2045348。
- FourS1ShortGrid-r2/FourS1ShortGrid1015.lean: grid_four_first_excess_short_family1015 {n:ℕ}(hn:4≤n)(hhi:n≤8):GridSpan 4 (n+1) (3*n-2) (3*n)。
  受理済みGaleUniformPeriod2258、同じGaleラベルのeS再添字、q=2,k=1,w=(n+4,2*n-4)、w各≤n+4、∑w=3n。標数0共通配置・第三因子は既受理定理を実消費。
  strict3.321s/2609548、audit1.841s/2573216、K3.400s/2273800。
- FourS1ShortValid/FourS1ShortValid1015.lean: grid_four_first_excess_short1015 (hs:Strict 4 b c)(hb:5≤b)(hb10:b<10)(he:deficit 4 b c=L 4 b+1): GridSpan 4 b c (expected 4 b c)。valid_four_first_excess_short1015 : Valid fourFirstExcessShortHit1015。
  Hit := a=4 ∧5≤b∧b<10∧deficit=L+1。真R=3b−3、E=b+3、R L=12+(3b−6)E、8≤E≤12より12/E=1、真右端3b−5。rank_step_recovery_full0225で同一rank plateau全点へ移送。
  strict5.379s/2827872、audit2.497s/2781108、K4.449s/2471628。object aeb7e50f7bbeeebe40f207754d7d4a9b3ec084f4cb97b4a19352cccae1912ef1。公式消費は親。live証人は別。

## 非空性候補
(4,6,13;15) の旧Grouped単一class費用: FourS1ShortGroupSlots1015受理 strict7.337/audit2.627/K9.232s。NoGrouped/1104prefix/歴史祖先は未検証。実P40全祖先・Capの受理前にはnonemptyと数えない。

## s≥3一般化の障害
s≥3, 2s≤Lの実残存で旧remainder否定は算術的に (R−c)*floor(E/s)<R と同値。1行Gale独立幅の最大値はfloor(E/s)（全Annがdim Eの同じradial核、各dim≥s）。したがって旧一様1行periodの繰返しは残存を閉じられない。FourPeriodObstruction-r2 は型修正後resource OOM、独立未実施。既受理とは扱わず、同形再走しない。多行Gale/overlapと真の局所証人が不可欠。単純s1のs sector複製は R=3sn+2s−2 に対し q≤3s、選択nのままでは q*n<R。
5真rank-top必要候補の既存SplitRoute構造探索は5件とも見つからず。これは限られた算術証明ルートの探索結果（数値階数や数学的不成立の主張でない）。モーメント/Fourierの均等欠列・4区間gap構造診断でs3全候補に証人なし、旧未検証化しない。最短実幾何は短幅S1で受理済み。s≥3の真残存一般rank/open補題は未証明。

## P42実公式根と残存
親の公式cut FourS1ShortCutP411015 native/fresh同一SHA
7e0023f525c7082ca736e7c90e19a7eadf3adb75a0d0c21c4a10fd188d4b0ca2、6804本体11715補助。P42 = scopeAfterFourFirstExcessShort1015、公式 H3Exact ↔ Ends。同一SHA再構成・Direct受理は親確認済み。
FourP42FirstExcess/FourP42FirstExcess1015.lean:
- four_p42_excess_residual1015 {b c s} (hs:Strict 4 b c) (hp:scopeAfterFourFirstExcessShort1015 4 b c) (htop:c=smallRankHigh0225 4 b (expected 4 b c)) (he:deficit 4 b c=L 4 b+s) (hs0:0<s):3≤s。
- four_p42_small_top1015 {b c} hs hp htop (hb:b<10): (b,c)=(9,15)∨(b,c)=(9,17)。
strict2.744s/3451256、audit2.877s/3409740、K10.567s/3097072。第一・第二欠損は実rank-topから除去。小幅真残存の必要候補は2件のみ。s≥3一般閉鎖未完。
FourP42Residual/r1の集約はstrict interpreterメモリ例外（r1不要import除去の実変更でも3432700 KiB）。同形再走停止。既受理P42FirstExcess、FourP40Bounds、旧FourNativeWidthの正確な分離定理を使用すれば残存入力は供給される。集約未受理を公式成果に数えない。

## 実非空性 (4,6,13;15)
FourS1ShortPrefix1015: 実1104 prefix strict3.517/2924156、audit2.734/2887664、K7.628/2581096。
FourS1ShortOldEarly1015: strict4.251/3400040、audit3.493/3352524、K8.449/3038796。
FourS1ShortOldLate1015: strict3.928/3409388、audit4.308/3352096、K9.749/3038412。奇数Pencil/Mixedの全方向に対する数値算術矛盾を消費。
FourS1ShortP27From1015: strict4.581/3421524、audit2.980/3363800、Kログ。
FourS1ShortNoGrouped1015: 全費用10>9、strict11.733/2922900、audit4.580/2770976、K9.932/2464568。各owner費用の一般化でM=0可能性も行和と最小幅から厳密扱い。
FourS1ShortLiveP401015: RectangularH3.Backwards107.four_6_13_p40_live1015 : Strict 4 6 13 ∧ scopeAfterFourFirstExcess0933 4 6 13 ∧ Cap scopeAfterFourFirstExcess0933 4 6 13 ∧ expected 4 6 13=15 ∧ deficit 4 6 13=L 4 6+1。strict3.074/3450500、K14.618/3094052、3公理。object d950c4452e289d40308eb7a08c2950a5b576eef54ba7eae9f94e875e4a1e718a。同一点全祖先とCapの証明済み。P41 a5-onlyの非交差を実際に消費するFourS1ShortNonempty1015をqueued。

## 次の最小数学義務
実P42以後の4軸真rank-top:
  ∀ b c, Strict 4 b c → scopeAfterFourFirstExcessShort1015 4 b c →
  Cap scopeAfterFourFirstExcessShort1015 4 b c →
  c=smallRankHigh0225 4 b (expected 4 b c) →
  GridSpan 4 b c (expected 4 b c).
残s≥3 必要条件は四軸の物理幾何、full normal rank、共通原配置を要する。b<10は(9,15;21),(9,17;22)だけ。いずれの実P42 Scope/Cap生存も未証明で先に確認すること。s3/4について旧width・gate・剰余等の必要条件からの診断表 S34-CANDIDATES.tsv（11/30件）は数学的な網羅証明・生存証明でない。数値raw証人を生成していない。
旧四軸長枝の exact_budget / grid_bins (偶数), odd_gate (奇数通常), paired_of_gap / everyG (paired) の未復元原本を現行全閉包へ全量取り込む作業は停止。旧even-only依存は69名中共有9、未保有60、確認済みlocal原source3件（ActualBudget28/ActualEven28/ActualGrid28）。追加57原source取得が必要。全148復元・既探索再走は開始しない。
FourS1ShortNonempty1015のP42負値まで含む実消費はstrict3.985s/3442372、audit3.281s/3407148で型・3公理合格したが独立K17.089s停止（exit124）。 公式nonemptyの完全受理とは区別。同一K再走でなくP42短幅幾何をimportしないFiveS1CutP401015＋P40生存だけのP41実liveへの構造縮約を1件だけ実施中。P41 liveが通れば具体E=L+1・5≤6<10のhit成立と既受理P42公式cutに接続できる。
FourS1ShortP41Live1015の構造縮約受理。RectangularH3.Backwards107.four_6_13_p41_live1015 :
 Strict 4 6 13 ∧ scopeAfterFiveFirstExcess1015 4 6 13 ∧ Cap scopeAfterFiveFirstExcess1015 4 6 13 ∧ expected 4 6 13=15 ∧ deficit 4 6 13=L 4 6+1。
strict3.593s/3441788 KiB、audit3.474s/3405956、K14.670s/3095452、標準3公理。実P41のScopeとCapを同一点で完全受理。この点は5≤6<10かつE=L+1なのでP42 hitに属する。P42負値を組み合わせた単一宣言はK時間停止のまま維持し、追加走行しない。既受理P41実生存証拠とP42公式cutのhit定義から数学的に真非空。全受付SHAは各.accepted。
