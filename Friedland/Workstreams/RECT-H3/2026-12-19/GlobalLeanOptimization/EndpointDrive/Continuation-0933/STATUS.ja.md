# 長方形H3 2026-12-23 09:33開始分
固定基準 55d46b9cae8db1b4c50fc6737e26121fe97e8df3。研究ブランチ research/rect-h3-global-lean-plan-20261219 のみ。第4版・統合稿・V24・P39原source/object/受理票固定。Lean4.33.1、固定Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、独立K17s、共有lock、MemAvailable4450000 KiB、標準3公理 propext/Classical.choice/Quot.sound を維持。Kは同一Lean実装の独立再生。公式提出・PR・有料CIなし。
## 1. 新しい一般領域定理と実公式根
a4第1欠損層。元Galeを同一raw・実pair上で構成し、4成分多項式のline-kernel、未使用第二軸成分の消滅、巡回σによるunique row支持、1行selected GaleDirectを実証明。既受理 uniform-period and exact rank-top transportationを消費。外部数値探索なし。
RectangularH3.Four.S1.grid_four_first_excess_family0933 {n : ℕ} (hn : 3≤n) : GridSpan 4 (n+1) (3*n-3) (3*n)。
Strict2.723s/2604564KiB、audit1.824s/2568948、K2.926s/2268940、標準3。
RectangularH3.Backwards107.grid_four_first_excess0933 {b c : ℕ} (hs : Strict 4 b c) (hb : 10≤b) (he : deficit 4 b c=L 4 b+1) : GridSpan 4 b c (expected 4 b c)。
RectangularH3.Backwards107.valid_four_first_excess0933 : Valid fourFirstExcessHit0933。
fourFirstExcessHit0933 a b c := a=4 ∧ 10≤b ∧ deficit a b c=L a b+1。
strict4.416s/2826268KiB、audit1.949s/2776560、K3.209s/2467560。真rank topから全臨界区間へ実transport。
P40 = RectangularH3.Backwards107.official_after_four_first_excess0933 : H3Exact ↔ Ends scopeAfterFourFirstExcess0933。
scopeAfterFourFirstExcess0933 := afterHit scopeAfterFive8120853 fourFirstExcessHit0933。
native strict2.922s/3430120KiB、audit2.413s/3396280、K3.609s/3082176、3公理。source680ae4b4d144e2c009df195802b056a6eac0f8a1343b841a78e9c7ab7b97953a、object fc59a6ebf7d158ad4cca52ae26f25b69852c84dd47f31d5b9dd0f75e358e1fae。
6795 main/11715 companion/frontier0へ空選択再構成、strict2.451s/3434876、audit2.411s/3402020、K2.521s/3086452。同一SHA。旧archive GaleUniformPeriod2258/GalePeriodTransport2258 原source/olean/strict/K 4SHA一致providerを別名ファイルで復元（再証明なし）。NEW-OFFICIAL-ROOT.lean、OfficialReplay/FourS1/EXACT-CLOSURE-0933.parts.sha256（archive SHA a3ee4eef73f2f6e89ebff222f2fa8e357485e0db42c052521232185d30d45dc2）。新規正式一般切断条件1、累積103。当該領域の実P39非空点は別義務、候補(4,10,24;27)の1104 prefix受理のみでは全祖先liveとしない。
official_after_four_first_excess_iff_direct_rank_tops0933 : H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFourFirstExcess0933。
official_after_four_first_excess_iff_direct_boxes0933 : H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFourFirstExcess0933) ∧ DirectFiniteRankBoxInputs0711 scopeAfterFourFirstExcess0933。
four_first_excess_direct_guard_increment0933 のScopeRankTopGuard実増分も受理。真右端に限る祖先Cap輸送。
## 2. 中央F実依存
前回native修復を固定。最初の35,208,443,636 primitive/通常定義単位とP39との合併までstrict/audit/K受理。G20まで824単位個別合格、同P39実合併はinterpreter OOM（2.371s/3432416KiB）。G21–29同形再投入なし。通常Lean module公開境界の小型試験はlegacy ThirdOfficialAfterRestored387Endsをmoduleから直接importできない型/環境エラーで停止（0.548s）。新公理やメモリ上限拡大なし。既受理Validの原proofを取り消さないが、実公式cut未接続。受理済み595 theorem型hashの限定監査のみ、同hash群6・27件、節約候補21の大半小型で十分な削減根拠なし。旧P37の参照なし候補97module約20MBが現P39に存在するが全推移・拡張確認なしに削除しない。正規module化には現legacy根の全必要項を実kernel検証する構造が必要。Audit/PRIMITIVE-BOUNDARY-0933.ja.md、Operations/Resumeの源・実測を保持。
## 3. 中央A
元i-starless/j-marked全g実H0＋aug rank→全g実Rado/carry→原整数台帳から実full originalを合格。実AnyMixedTarget（同じOwn/Next/Out、任意g）受理。j-starless（i marked/両星なし）の全g実H0/full native actual P guard受理。j selected原rawの22秒停止はBankData→物理RawWitness→RawOpenに型分割し全て合格。実x,v,Jj・bank・det非零・元多項式を同一証人で読戻し。
x2_actual_starless_i_full_original_allg0933 strict7.796s/2699976、audit2.581s、K8.078s/2203560。x2_starless_selected_raw_open0933 strict4.057s/2460828、audit1.923s、K7.040s/2126564。標準3公理。
残りj all-i/all-gのglobal original full spanとMixedAtlas→同一raw family/out/physical/Grid/Valid、衝突3種・長門。前段受理を全gの最終GridSpanに読み替えない。
## 4. 中央B
実旧P27/P29→P39祖先実消費、任意M/ρの旧PureRoster/Active否定を固定。x2_132053_p39_live_iff_no_grouped0853 : (Strict 13 20 53 ∧ scopeAfterFive8120853 13 20 53 ∧ Cap scopeAfterFive8120853 13 20 53) ↔ ¬activeGroupedHit0411 13 20 53。strict3.573s/3448508、audit2.834s、K4.416s/3081196。Grouped任意M否定が未解明、外部MILPとLPの未収束は否定でない。c53/c54原GridSpan再生成なし。
新一般領域：RectangularH3.Backwards107.grid_of_short_canonical_seven_rows0853 {a b c : ℕ} (h : shortCanonicalSevenRows0853 a b c) : GridSpan a b c (expected a b c)。可変v版grid_of_short_seven_patterns0853 (h : shortSevenPatternHit0853 a b c) も無条件合格。R=expected,m=R/a,7≤a,2a≤3(R%a),4(R%a)<3a、固定v=2m−b+3、明示7行共通palette整数台帳。周期床一般window・7通り6bit語網羅・全ownerへの実整数供給を消費。七行 iff は許容語共通palette条件であり全自由yの必要条件ではない。strict4.291s/2780224、audit3.025s、K16.163s/2420688、3公理。原allMarkedShortの同一幾何依存のため新公式cut未接続。
## 5. C/D/E と全域残存
C：実P39真右端a5 gap≥5。gap5の必要候補を9形式に縮約（(5,10)またはm∈{10,11,12,13,15,16,18,21}で b=2m,c=2m+5）。真live個別確認なし、binary探索なし。旧Grouped/Spare/Matching実消費、gap≥6の偶奇幅制約とfirst band s≥3⇒b+3+s≤5s(s+3)、全Strict a5真右端→DirectSmallDeficitInterior0812を受理。P40に祖先射影可。全称a5閉鎖0。
D：両parity t=c−L=5、任意a≥7,m≥3a²の一般GridSpan。even_t5_generic_grid0933 : GridSpan a (2*m) (2*m+a+3) (expected …)、odd_t5_generic_grid0933 : GridSpan a (2*m+1) (2*m+a+4) (expected …)。同じha/hm条件。各実P39消費で b<6a² の必要条件を個別受理。したがって既存Active hitが外側a25–47,400a≤bの第五対角全体を覆う（偶奇単独の実定理を保持、単一both parity unionはOOM、K未実施）。P39OuterEarly0933、P39SeamShape0933合格。全称leaf閉鎖ではない。
E：旧Spare/Pencil全向きの正確必要十分条件の構成、a4のd下限全幅、quotient・余りの実読み戻し、P39 s≥3半幅⇒b+s+2≤4s(s+2)。P40で初回欠損層新Valid消費まで完成、BAND91旧物理・GridSpan/Valid保持、公式未除外。
全13葉閉鎖0、6無限入力＋3有限箱の実Direct定義保持。箱A/B/C上限1343/8227/827155は実live数でない。Audit/RESIDUAL-0933.ja.md。中央mixed・衝突・長門、a4/a5一般残り、early/largeFirst/smallWide/outer非等号、他の有限葉は未閉鎖。H3Exact全域未完成。新規受理数を証明率に換算しない。

## 09:57–10:01更新・新cut実非空性
four_10_24_p39_live0933 : Strict 4 10 24 ∧ scopeAfterFive8120853 4 10 24 ∧ Cap scopeAfterFive8120853 4 10 24 ∧ expected 4 10 24=27 ∧ deficit 4 10 24=L 4 10+1。実全旧祖先・Grouped総slot下界17>13、Active/Cyclic包含、Scope/Capを消費し受理。strict3.845s/3448580KiB、audit2.517s/3403604、K11.739s/3092056、標準3公理。P40の一般Hitは実際の残存代表を少なくとも1件除外する（真の新規公式cut1、累積103）。除外される全幅形式数は未計数、範囲条件全体を公式定理で消費済み。
four_p40_excess_residual0933 {b c s} (hs:Strict 4 b c)(hp:scopeAfterFourFirstExcess0933 4 b c)(he:deficit 4 b c=L 4 b+s)(hs0:0<s) : b<10∨3≤s。strict2.634s/3443580,audit2.320s/3402220,K3.127s/3085904。新s1と旧s2を実消費した真残域縮約。a4旧gate必要十分、全幅d条件も受理、一般a4全称はまだ未完。
A：j全i/allg originalは元strict8.460秒/audit2.338秒合格時の同一object 17401129985952f309aae301a596283cab7440fed84b0d3b6c2f99b97814b9e0 をK-only（実flat provider3280 SHA一致、PATH修正、同じ共有ロック・17s）で14.994s/2209228 KiBにより受理。別途MixedAtlasも元strict5.243/audit2.168同一object 3b31fc382f2fdcb84238137d4e88f5d2dbd261c3b42b44e8f14eb674b6b39e08、provider3288 SHA一致、K16.801s/2214668で受理。K-only2件はdispatcherのpaired successと別分類、konly-01/02封印。全starless局所spanを元整数台帳から共通atlasへ実供給。MixedFamily以降は実受理状態を追記する。
## 10:01封印時の最終状態
Familyの元strict5.520s/audit2.368sは許容公理で合格。Kは初回17.008s、同一SHAのcompact K-onlyも17.006s peak128564KiBでreplaying前停止、未受理。探索path72→29、3291 flat provider実SHA一致、lock待0.284s。Out/Physical/Grid/Validは未投入を保持。中央A受理13（通常11、同一object K-only2）、受理純時間strict91.549s/audit28.654s/K126.960s、一般GridSpan増分0。
D追加のP39SeamShape0933、P39OuterEarly0933、P39OddSevenT5FirstAxes0933、P39LongGapPartition0933、旧OddFourthOriginalBudget0933、EarlyThreeWidthP220933の受理は必要条件・祖先消費、無条件全葉ではない。実P39 OddFourthの消費は未受理。EarlySevenThreeの単一root importはメモリ停止。
最終封印88 distinct paired receipts（dispatcher 87 acceptedはfresh1を含み、別K-only実受理2を加え重複fresh1を除く。already-accepted1は再strictなし）、not-accepted34、純strict354.214s・audit204.771s・K742.370s、ピーク3458076/3422980/3107184 KiB。共有hold event合計1512.870s、external wait event34.312s、first-to-last実測1568.014s（event和を壁時計としない）。残る未起動2ticketは撤回保存。K-onlyの元strict/audit/実Kを受理純時間として含み、失敗・待機は別。詳細METRICS.tsv・Operations/EVENTS-0933.jsonl、各stageの全源/ログ/manifest。H3Exact全域は未完成、新規実公式cutは一般a4第1欠損1、累積103、全称13葉閉鎖0。公式提出なし。
