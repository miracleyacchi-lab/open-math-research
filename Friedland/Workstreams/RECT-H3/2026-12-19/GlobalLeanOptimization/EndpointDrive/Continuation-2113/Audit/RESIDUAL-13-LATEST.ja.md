# 長方形H3：13葉の基準P7と2113差分（最新根は末尾）
P0 = scopeAfterP38WideG9Centered1571818。凍結した真の旧根の object SHA-256 は 32d9038d1197ffe170f2884547ca59a824b9c50d2461cfe99a49f4d06b1cf817。
P1 = scopeAfterCenteredPureQuotaPair1858 = afterHit P0 centeredPureQuotaPairHit1858。新しい真の公式同値 official_after_centered_pure_quota_pair_1858 は両検証受理。固定二点は両方とも Strict∧P0∧Cap P0 を受理。
P2 = scopeAfterEvenPureQuota1858 := afterHit P1 evenPureQuotaHit1858。真の公式同値 official_after_even_pure_quota_1858 は厳格・独立受理済み (source 33228e84…, object 03ddf973…)。P1のStrict・Scope・Capを満たす (32,52,92;880) を新たに証明し、一般切断の非空性を独立受理。P3 = scopeAfterPureNumericRoster1858 := afterHit P2 pureNumericRosterHit1858。新しい最終公式同値 official_after_pure_numeric_roster_1858 は真の P2 を消費して両検証受理 (source 41fe400c…, object 40e04049…)。Hit は Nonempty (PureNumericRoster1858 a b c (expected a b c)) で、偶奇・幅上限・クラス数を固定しない。P2 の Strict・Scope・Cap を持つ (9,108,120;497) を二クラスの実ロスターで排除。P4 := afterHit P3 firstAxis447Hit1858。実P3・Capを満たした (4,4,7;9) を除外し、official_after_first_axis_447_1858 が厳格・独立・空選択再現済み。P5 := afterHit P4 firstAxis469Hit2033（(4,6,9;13)、実P4+Cap、公式同値受理・空選択再生済み）。P6 := afterHit P5 firstAxis7ShortShiftHit2033（∃m≥5, a=7,b=2m,c=2m+6）。実P5+Capの(7,16,22;58)を含む無条件一般切断、正確な臨界階数7m+2、公式同値受理。P7 := afterHit P6 evenShortShiftHit2033。∃m,7≤a ∧ 5≤m ∧ b=2m ∧ c=2m+a−1 ∧ expected a b c=a*m+(a+3)/4。P6の実Strict∧Scope∧Capを満たす (8,10,17;42) を追加除外、一般型と公式同値は両検証受理。旧基準P=P7。以下の表はP7に関する基表、最新の差分は末尾。

共通義務はすべての a,b,c について Strict a b c → P a b c → Cap P a b c → 葉の条件 → GridSpan a b c (expected a b c)。
Cap P a b c := c+1<Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c。afterHit P hit a b c := P a b c ∧ Cap P a b c ∧ ¬hit a b c。祖先の Cap は保持し、最新 Cap も義務から勝手に削らない。Strict: 4≤a≤b<c<Upper=(a−1)(b−1)。R=expected、E=deficit、L=a+b−2。
葉はブール的に重なり、互いに排他的なカタログ件数ではない。A=既受理無条件証人・適用、B=空性を既証明、C=受理済み一般物理出口までの有限数値供給のみ、D=同一実配置／必要な階数等が未確認、E=正式依存閉包の復元が残る。Dは数学的反例の主張ではない。

| Coverage.Piece | 追加条件 | A/B/C/D/Eと次の正確な入口 |
|---|---|---|
| firstAxes | a≤12 | B: E=L+2 は P38（双方GF5）で全域空、SIX_ONE祖先は維持。A: 新一般純数値ロスター条件。旧P2で真に生存した (9,108,120;497) を無条件GridSpanと新公式同値で実排除。A: (4,4,7;9) はP4に実公式除外。 (4,6,9;13) はP5実切断、(7,16,22;58) を含むa=7,b=2m,c=b+6,m≥5の無条件一般切断はP6。P7は任意 a≥7、偶数b=2m、c=a+b−1（m≥5、正確なrank gate）まで拡張し、(8,10,17;42)を非空証人とする。D: これらと既受理のペンシル・Spare・Matching等を外れる元接行列の全階数。 |
| largeFirst | 48≤a | A: P7の偶数幅c=a+b−1かつ正確rank gate。D: 旧 quota 適用域以外を閉じる同一実配置。V24 8.15(第一辺3500以上または b≥100a)・8.17(b≥20000)の紙面導出を無条件Lean済みとしない。 |
| smallWide | 13≤a≤24、65≤b | A: 既統合のG9偶・奇・混合の共通算術条件。A: P7の同一実配送（c=a+b−1,偶数幅,正確rank gate）。D: 小 t、ギャップまたは予算の不成立、元G7/G8/G2。 |
| early | c≤L+4 | A: 幅制限を外した allPencilSpareHit0243 と allBoundaryMatchingHit0702 が既に祖先で切断。これらを再追加しない。A: P7はc=L+1の偶数幅で正確rank gate成立域。D: その補集合の c≤L と短正側の実通常列／余剰配送。 |
| smallDeficit | E≤3b | B: E=L+2 全域。A: HIGHER/Case3a/既受理D7/D8/D9・BAND旧92–95は祖先。D/C 境界: BAND91は実P4+Capで生存（band91_live_after_first_axis_4471949 が厳格・独立受理）。純数値ロスターであればhminSから全ownerの重み≤2となり、R=134と矛盾する、同一pair・腕・有限4ブロックが揃い無条件本体が受理されるまでD/部分証明。 |
| smallLower | 13≤a≤24、b≤64、L+5≤c、c+6≤2L | A: 既受理A17/wing。D: 付録Sの配分から元物理接行列への同一点接続、一般G9補集合。 |
| smallUpper34 | 13≤a≤24、b≤34、2L≤c+5、3b<E | D: 上側独立代表から実支持/行階数。b=34/35境界を混ぜない。 |
| smallUpper35 | 13≤a≤24、35≤b≤64、2L≤c+5、3b<E | D: 上側の同じ全射出口。ただし別幅条件の実証人・有限配分。 |
| outer | 25≤a≤47、400a≤b | A: P7のt=1,偶数幅で正確rank gate成立域（実Scopeとの交差のみ）。D: 残るt=1..4 の原通常列・近傍を除く配送、および遠側の一列を全方向にする物理写像。V24 8.81–83は別の幾何であり再び m≥348 だけを確認しても不足。 |
| braid | 25≤a≤47、4a≤b<400a、L+5≤c≤L+b | D: 整数分割と局所行読戻しを共通対配置で全階数に接続する。歴史監査の局所 satellite parking は全域GridSpanではない。 |
| projective | 25≤a≤47、4a≤b、L+b<c | D: 具体高側形式の全局所商で同じ実ラベル・共通コアが必要。歴史高側監査の射影ランクは全受信者の共通配置を供給しない。 |
| centered | 25≤a≤47、b<4a、L+5≤c、c+6≤2L | A: 祖先7幅＋(25,76,157;1166) を保持。この回に実 P0∧Cap の (32,50,90;848)、(34,50,100;935) を真に追加除外。A: 一クラス偶数owner配置の全 scalar 条件は新一般cutで消費済み。追加非空証人 (32,52,92;880)。D: 同条件を外れる中央。固定原chartと実singleton seedにおける真正Generic Guard、全所有者Y証人は受理。旧From77直接消費はstrict-only/K停止、別のGuardOneRawが原W/W′・明示の寸法・cotype予算・有限単射Yから真正Genericと共通SYを同一原raw上に実供給し両検証受理。実MassLabels、GNext、ActiveNativeWitness受理。Capacity・全H0・全Hall・同じ物理全行列読戻しは未供給。 |
| upper47 | 25≤a≤47、b<4a、2L≤c+5 | D: 117鍵の外部有限field検査の正確さと、標数0／同一原配置の全階数を接続する義務。既存中央固定GridSpanからのサイズ輸送で上側全域を得ない。 |

E（今回の対象以外）: 1818旧環境のP37/P38復元・裸 Lean の除去は既完。今回は凍結親からの三つの新しい本物の切断と無条件GridSpanであり、旧復元を新証明に数えない。
非重複監査: 旧7つのCENTERED固定点と(25,76,157)はいずれも同rank前幅なし。旧Pencil/Spareの「早側追加」候補を、祖先 allPencilSpareHit0243 が同じゲート全域を既に消費しているため停止。旧BAND c=95 rank135 は92–95のみ、b=13 c=91 rank134への投影には使用不可。

照合原本:
- Coverage.lean source SHA-256 fd0e2f5c2f8577bdd7264132f9f69882a16fef4372f99a88347c0105890b8679、selected object 1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c。
- Friedland V24 PDF SHA-256 62cc2b8926c81905e6f73a6e9d20e2b5d079504a39cccad86a96ef0c82669cad、実 §8.15/8.17/8.21/8.22の条件を比較。grepで切った原文は証明受理ではない。
- UPPER47の原再現は cf7fead66f3c891e021facbb4968b831714183a4、PROJECTIVE局所監査は 06b7f694486b80849549c2ae9a6abdffea925999、BRAID外部算術は 0edc65dfb4d4329e23e6a72c08c2eb4eca78646d。この監査の外部資料はLean/Kの代用にしない。

P7の全13葉閉鎖定理は0。BAND91 W0–12,W22,W33 (15/42)、第1終端1/4、残27窓と終端3。実P7 live受理。純ロスターの必要条件3c≤4L、多クラス5c≤6Lを適用域判定に使う。projective/upper47の空性を意味しない。旧再構築は停止。


---

# 現行P9・13葉の差分監査

基表: h3-publish-2033/Audit/RESIDUAL-13-LATEST.ja.md（P7）。13葉は元 Coverage.Piece の重複する分岐であり、葉数・幅数を排他的に数えない。共通義務は Strict a b c → Scope a b c → Cap Scope a b c → 当該葉条件 → GridSpan a b c (expected a b c)。古いScopeのCapを新Capに読み替えない。

- P8 = afterHit P7 evenT2ShiftHit2113。Hit は ∃m,7≤a ∧ 7≤m ∧ b=2*m ∧ c=2*m+a ∧ expected a b c=a*m+(a+1)/2。P7の実残存例 (7,40,47;144) と P8除外を Strict・独立で受理。P8 cut/root と選択済み全閉包を fresh replay 済み。L=a+b−2 なので c=L+2、この c は既に排除された「E=L+2」とは別。
- P9 = afterHit P8 firstAxis556Hit2113、Hit は (a,b,c)=(5,5,6)。P8の真の Strict∧Scope∧Cap と GridSpan 5 5 6 11、P9除外を Strict・独立で受理。P9も fresh replay 済み。
- firstAxes (a≤12): P8の正確なゲート成立域とP9の一点が新たに除外。既合格447/469/偶数短幅は維持。P9点の E=14, L=8, f=6。a=4,b=4 では旧447とD2/Matching、a=4,b=5 では既Matching/Spare/D2のみが候補（下記）。ここから firstAxes 全域の空性は主張しない。
- early (c≤L+4): P8の t=c−L=2 の偶数幅で正確rank gate成立域とP9の一点を新たに除外。奇数幅および幾何・算術ゲート外はこのcutでは排除されない。
- smallDeficit (E≤3b): P9の一点も同葉 (14≤15)。P8では E=a*m−(a+1)/2、m≥7,a≥7 なので E>6m=3b（(a−6)m≥7(a−6)>(a+1)/2）。したがって P8をこの葉の削減に重複計上しない。BAND91 (13,13,91;134) は c=a+b−1 または c=a+b でなく、P9の singleton でもない。P7生存から先の同点Lean確認は別担当記録に従う。
- largeFirst (48≤a), smallWide (13≤a≤24, b≥65), outer (25≤a≤47, b≥400a): P8 の偶数幅 c=L+2 のゲート成立域との論理的交差のみ。この3葉で P8 が削除した Strict∧旧Scope∧Cap 点の非空性を個別には証明していない。smallWide の既 G9 WideBudget 切断は別条件、補集合の小 t/予算外を一律消去しない。
- smallLower, smallUpper34, smallUpper35, braid, projective, centered, upper47 は今回 P8/P9 の hit による直接改善なし。P8 c=L+2 で c≥L+5 不成立、Upper側 2L≤c+5 も L≥19 で不成立、projective の L+b<c も b≥14 で不成立。これらの葉の空性/被覆は主張しない。Scope 定義に残る辺長・臨界右端条件は維持。
- P8の rank gate の確認用（今回のLean追加定理ではない）: expected=am+ceil(am/(a+2m−1))。a 偶数では expected=am+a/2 ↔ (a−2)(a−1)<4m、a 奇数では expected=am+(a+1)/2 ↔ (a−1)^2<2m。厳密不等号。元ゲートを勝手に削らない。

## 小さいa=4の空性確認

旧固定状態 h3-g9-1949/FirstAxis44Empty1949.lean、h3-root-2033/FirstAxis45/FirstAxis45Empty2033.lean。どちらも P4 の Strict と Scope だけで False を目標とするため、受理後は P8/P9 へは祖先射影のみで転用できる。新しい物理証人や公式cutではない。

- (4,4) 厳格幅 5–8。c=5,6 は E=8=L+2 でP38の既D2消費から排除、c=7はP4 singleton、c=8は元Matching（R=10, L=6, 16=10+1*6）。
- (4,5) 厳格幅 6–11。R=10,10,11,12,12,13。ソースの排除割当: c=6,7,11 Matching、c=8 P38 D2、c=9,10 Spare。いずれも元述語を実際に展開する決定的Leanチェック。全空性のreceiptを確認するまでは新たなBには数えない。

証明済み D2/Matching/Spare そのものの再検証なし。既存 P7 の他のA/B/C/D/E評価を変更しない。ここでの派生不等式・交差分析は read-only であり、新規Lean受理は上記のP8/P9定理に限る。

## P10（追記、actual/fresh paired）

P10 = afterHit P9 odd7ShortShiftHit2113。Hit は ∃m,17≤m ∧ a=7 ∧ b=2m+1 ∧ c=2m+7。正確な R=7m+6。P9の真の残存例 (7,37,43;132) を、元の両検証済み実配置族から排除。完全修飾名 RectangularH3.Backwards107.official_after_odd7_short_shift2113 : H3Exact ↔ Ends scopeAfterOdd7ShortShift2113。実物と fresh .olean は同一 SHA256 91542ae051023286c194a5e3e47426abd3578272c569954d380c052d320dda47。
このhitは firstAxes と early のみ。c=L+1 であるが E=7m+1>6m+3=3b（m≥17）につき smallDeficit ではない。偶数幅P6/P7、c=L+2 のP8、a=5 のP9と同じhitではない。奇数幅の低幅 m<17 や a≠7 へは適用しない。a4空性候補は引き続き旧P4のScopeだけで判定し、P10での新cutとして数えない。

(4,5) read-only 数値照合: Matching の第2順列 (a,c,b) で c=6 は 24≤10+2·8=26、c=7 は 28≤10+2·9=28。第1順列の c=11 は 20≤13+1·7=20。元 Spare.Slice の c=9 は 45≤12+⌊12/4⌋·12=48、c=10 は 50≤12+⌊12/4⌋·13=51。c=8 の E=20−11=9=L+2。従ってソースで選択した順列/左右は数値上整合する。Leanの祖先射影が通った事実とは別。

## P11（追記、actual/fresh paired）

P11 = afterHit P10 firstAxis9BelowSplitHit2113。Hit は ∃m, 5≤m ∧ m≤12 ∧ a=9 ∧ b=2m ∧ c=2m+8。正確な R=9m+2。P10の実残存例 (9,10,18;47) を排除。RectangularH3.Backwards107.official_after_first_axis9_below_split2113 : H3Exact ↔ Ends scopeAfterFirstAxis9BelowSplit2113、native/fresh object SHA256 b337cb85f8a9722cf4d6472052b3a5a604df390d0ecdf303374a39da692e69eb。先の一般 P7 の同じ形 c=L+1 でも、その rank gate は a=9 では 9m+3 が必要なので、今回の R=9m+2 の有限域を排除していない。P11 hit は firstAxes と early のみ（E=9m−2>3b）。8幅すべての hit Valid と、P10で非空の明示例は区別する。

BAND91 は元の accepted P7 証跡を起点に、新しい4ヒットの不成立（P8 は b が奇数13、P9/P10/P11 は a が5/7/9で13でない）を明示する単一の band91_live_after_below9_2113 を用意。13,13,91 の各祖先Capは対応する親ScopeのCapと Scope の射影で輸送する。Fresh P11を実インポートした strict/独立受理記録が揃うまで新Scopeでの生存は未検証扱い。BAND本体のGridSpanではない。

BAND91 の所属監査: a=b=13, L=24, c=91, R=134, E=35。13葉では smallDeficit のみ（E=35≤3b=39、smallUpper34 には反対の 3b<E が必要、smallLower の c+6≤2L は不成立）。次幅 c=92 は R=135 であり、旧 c=92–95 の同一rank輸送で c=91 を排除できない。

a=9 の m=13..30 について：既受理 even_short_rank_data2113 の厳密なP7閾値は m≥31。「5≤m≤12のP11をFinの型だけ拡げる」ことは不可。BelowSplit の固定ロスターでは M=m+1 の所有者が4,8のみ、d=1 の行は3,4,7,8のみで、クラス1の総量は4m+2。一方 g=1,2,3,6,7 は M(g)=M(prev g)=m なので物理予算の要求は各 m−2（t=8、R−M−Mprev=7m+2）。必要5m−10≤4m+2はm≤12を強制する。これは固定ロスター／非負同クラス配分だけの算術障害であり、別ロスター・別幾何の不可能性や中間18幅の実生存を意味しない。

同じ全補完 cyclic 接続のロスター全般にも、現行の全クラスsize guardを保つ限り障害がある（read-only整数監査、Lean未実装）。U_g=M_g−m を符号付き、s_g=U_g+U_prev≥0 とすると ∑s_g=4、t_g=8−s_g、max d=max s。全クラス size guard は 2max(s)+1≤8−max(s) を強制するので max s≤2。cyclic な平方差を足すと ∑s_g U_g=∑s_g U_prev=½∑s_g²。したがって非負配分の大域weighted供給は 4m+½∑s_g²。s=0 の z 受信者だけで必要 z(m−2)−8∑_{s=0}U。
- s の正部分が (1,1,1,1): ∑_{s=0}U=0、5m−10≤4m+2 ⇒ m≤12。
- (2,1,1): 唯一の s=2 位置で 2U_g=s_g−s_prev+…+s_prev^8≤4 なので ∑_{s=0}U=U_(s=2)−1≤1、6m−20≤4m+3 ⇒ m≤11。
- (2,2): ∑_{s=0}U=0、7m−14≤4m+4 ⇒ m≤6。
これは同じ型の全補完 cyclic 配送候補だけの不可能性。クラスsize条件の緩和を正当化した物理出口、別構成、または公式補集合の被覆を否定しない。


## P12最終追記（旧表とP11監査からの実差分）
現行P=scopeAfterFirstAxis10BelowSplit2113。P12はP11に firstAxis10BelowSplitHit2113（a=10,b=2m,c=2m+9,5≤m≤7）を追加。E=10m−2>6m=3b、c=L+1、firstAxesとearlyのみ。P11実差分非空例(10,10,19;52)で検証。13葉の他の枝をこれで全域閉鎖扱いしない。
B: (a,b)=(4,4),(4,5) の祖先P4 Scope-only空性を両検証で受理。正確な型は STATUS.ja.md。最新P12への射影可、既存切断の再利用で新規cutではない。
A: 奇数owner単一classは厳格・独立で旧Spare.Sliceに含まれることを証明した。現存projective/upper47の空性とは別。
D: a=9,m=13…30を現行固定ロスターで延長できない。幅1供給4m+2、必要5(m−2)からm≤12。代替配置または一般別理論が必要。本文のa=4h+1一般候補は未受理。
P12でBAND91のStrict・Scope・Capも実供給済み（band91_live_after_below10_2113）。これは残存義務の確認、GridSpan/cutではない。
BAND最終19/42、終端1/4。中央最終は同じ元anchored bankを実Generic guardへ供給する MassOneRaw R5 合格、全ロスターrank/Hall/hRead未供給。両者公式cutなし。
