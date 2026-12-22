# 長方形H3：現行13葉の正確な残存義務（2033・最新P7）
P0 = scopeAfterP38WideG9Centered1571818。凍結した真の旧根の object SHA-256 は 32d9038d1197ffe170f2884547ca59a824b9c50d2461cfe99a49f4d06b1cf817。
P1 = scopeAfterCenteredPureQuotaPair1858 = afterHit P0 centeredPureQuotaPairHit1858。新しい真の公式同値 official_after_centered_pure_quota_pair_1858 は両検証受理。固定二点は両方とも Strict∧P0∧Cap P0 を受理。
P2 = scopeAfterEvenPureQuota1858 := afterHit P1 evenPureQuotaHit1858。真の公式同値 official_after_even_pure_quota_1858 は厳格・独立受理済み (source 33228e84…, object 03ddf973…)。P1のStrict・Scope・Capを満たす (32,52,92;880) を新たに証明し、一般切断の非空性を独立受理。P3 = scopeAfterPureNumericRoster1858 := afterHit P2 pureNumericRosterHit1858。新しい最終公式同値 official_after_pure_numeric_roster_1858 は真の P2 を消費して両検証受理 (source 41fe400c…, object 40e04049…)。Hit は Nonempty (PureNumericRoster1858 a b c (expected a b c)) で、偶奇・幅上限・クラス数を固定しない。P2 の Strict・Scope・Cap を持つ (9,108,120;497) を二クラスの実ロスターで排除。P4 := afterHit P3 firstAxis447Hit1858。実P3・Capを満たした (4,4,7;9) を除外し、official_after_first_axis_447_1858 が厳格・独立・空選択再現済み。P5 := afterHit P4 firstAxis469Hit2033（(4,6,9;13)、実P4+Cap、公式同値受理・空選択再生済み）。P6 := afterHit P5 firstAxis7ShortShiftHit2033（∃m≥5, a=7,b=2m,c=2m+6）。実P5+Capの(7,16,22;58)を含む無条件一般切断、正確な臨界階数7m+2、公式同値受理。P7 := afterHit P6 evenShortShiftHit2033。∃m,7≤a ∧ 5≤m ∧ b=2m ∧ c=2m+a−1 ∧ expected a b c=a*m+(a+3)/4。P6の実Strict∧Scope∧Capを満たす (8,10,17;42) を追加除外、一般型と公式同値は両検証受理。現行P=P7。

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
