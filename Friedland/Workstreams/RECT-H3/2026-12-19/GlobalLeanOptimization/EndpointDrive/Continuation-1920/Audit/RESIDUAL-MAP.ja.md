# 累積根から逆算した残存義務
定義の原本は `ThirdOfficialAfterRestored387Ends.lean` の Scope、Cap、Ends、afterHit と `Coverage.lean` の算術分割。切断後の Scope を (P_*=) `afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848` とする。個々の域の正確な義務は「`Strict a b c ∧ P_* a b c ∧ Cap P_* a b c` から `GridSpan a b c (expected a b c)`」。`Cap P a b c` は `c+1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c` であり、単なる階数右端比較ではない。新しい `afterHit P H` は `P ∧ Cap P ∧ ¬H`、次の Cap に以前の Cap を運ぶには `P'` の第1射影を用いる。

## 何を実際に取り除くか
- 第1854期の HIGHER hit (b≥350, 2b<E, 4E<5L, L+2f<f²)（(f=E−L)）は基底 `scopeAfterHigherWideSqrt1828` に含まれる既存切断。
- 今回の旧高欠損 hit (13≤a, L+10≤E, 2E≤3b) はこの基底に対する新しい切断。二切断自体は (2b<E) と (2E≤3b) が両立しないため交わらない。この不交差だけから公式同値を推論せず、公式側は Valid を消費する。
- BAND (13,13,95;135)、D8 (13,38,375;437)、G29 (25,47,75;608) はどちらの hit にも入らない。順に ((L,E)=(24,34),(49,57),(70,567))。(b<350) と、順に (68>39), (59>57), (1134>141)。3前期証人は `band_pilot_live_1624`, `case3a_d8_375_still_live_after_d7_1104`, `g29_pilot_live_1703`。Cap は単調輸送できるため、これらの未証明GridSpanを省略しない。

## 残存する分割（全行に上記 Strict/Scope/Cap を必ず交差）
以下は参照する入口の対応であって、残存個数の再集計・相互重複なしの幾何学的分類・公式受理済み証明の一覧ではない。曖昧な紙面域を一括で切らない。次の大きな入力が完成した時にだけ `Valid` と既存 `afterHit_iff` で除く。

| 算術分割の枝 | 残存条件の追加・既存証拠 | 次の必要入力 |
|---|---|---|
| firstAxes | a≤12。旧固定小軸・第三ギャップのcutを含めた (P_*)。新旧高欠損の条件13≤aはこの枝に無関係だがHIGHER hitは別に判定。 | 固定小軸の未供給幾何・有限端点は最新Scope/Capを照会してから着手。 |
| largeFirst | a≥48、両hitと既受理境界を除いたもの。 | 残存の実接列全射、紙面の幅条件だけを無条件にしない。 |
| early | c≤L+4。例として第三ギャップ t=3 にも既受理支群と未証明の枝が混在。 | 一般G9の固定有限有理チャート全被覆、G8共有橋一回、元G2同一点hzero、または厳密に当たる別物理証人。 |
| smallDeficit | E≤3b。新しい旧高欠損cutのほか既定D7/D9と整数余裕域は既に除外。BAND・D8は残る。 | BANDは120次実単射または付録M.2の共通対→Γ、D8は大小単射または定理6.79の同一対のK_i実現。型の異なる証人を混ぜない。 |
| smallWide / smallLower / smallUpper34 / smallUpper35 | (13≤a≤24)、先頭は (b≥65)、低側は (b≤64,L+5≤c,c+6≤2L)、上側は (2L≤c+5,E>3b) をそれぞれ b≤34 と35≤b≤64で分ける。 | 第16版定理8.4は紙面側の候補。有限T・実物理列・全射・格子の形式化なしに (P_*) を削らない。 |
| outer / braid / projective | (25≤a≤47)。幅400a以上、4a以上かつ400a未満で c≤L+b の帯、または幅4a以上かつ c>L+b。 | 原接行列の同一配置での各ブロック全射と共通開、既存の有限葉の最終消費。 |
| centered / upper47 | (25≤a≤47,b<4a)。centeredは (L+5≤c,c+6≤2L)、upper47は (2L≤c+5)。既受理7形式だけを全域としない。G29固定端点はcenteredの範囲。 | G29は8detと4局所全射→固定GridSpan、または同じ端点の別の直接実証人。残りの領域は同じ物理構成から一般全射を供給する。 |

「残存」は未受理という範囲の管理であり、命題が偽または紙面に証明がないと断定するものではない。
