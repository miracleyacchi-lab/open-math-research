# 長方形H3 Continuation-2018
基準 5e6a34c389ddfbf2c7885c75732a4d565b36969a。第4版・統合稿・既受理証拠を変更せず、旧累積根および幾何を再検証しない。研究ブランチのみ、公式提出・PRなし。H3Exactの全域は未完。

## 新しい幅非依存の公式除外
```lean
RectangularH3.Backwards107.official_after_higher_static_budget_2018 :
  H3Exact ↔ Ends scopeAfterHigherStaticBudget2018
```
`scopeAfterHigherStaticBudget2018 = afterHit
  (afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848)
  higherStaticBudgetHit2018`。既受理の `LowDeficit.higher_actual_t0_grid1759` を実際に消費した
`valid_higher_static_budget_2018 : Valid higherStaticBudgetHit2018` を累積根へ適用した。
`Strict` と旧Scope/Capのもとで、新規に切る条件は次の存在条件（原Lean型が正本）。
- (k=3+n, k+B=b, 3+2n<a, k≤⌊B/3⌋, (a-1)k≤(a-(3+2n))⌊B/3⌋)。
- (2B≤E≤3B, 2k+E<2L, L<E≤2L, E<c)。
- (f=E-L) として有理数上で ((1+f/L)(1/(1-L/c)+f/L)≤k(f/L))。

幅350の下限、旧平方根のkレシピを追加しない。数学的仮定の緩和ではなく、既受理の全仮定を明示した一般消費。
Strict 4.904秒／3,121,140 KiB、独立1.536秒／2,676,336 KiB、標準3公理。
旧Scope+Capに現に残っていた `(17,29,279)` が `(k,n,B)=(5,2,24)` で新Hitを満たし、
`RectangularH3.Backwards107.higher_17_29_279_grid_2018 : GridSpan 17 29 279 426`。
この実例の合成はStrict4.771秒／3,141,156 KiB、独立1.554秒／2,677,536 KiB。
数値探索表の件数を公式除外数とは呼ばない。

`HigherStaticFixedScope2018` はBAND、D8、G29の三固定端点が新しいScope+Capに残ることを実際に証明（Strict4.447秒／3,121,516 KiB、K1.561秒／2,677,360 KiB、標準3公理）。`Ends` からこれらを取り出す型は、三点の無条件証明ではない。旧Scopeが `Cap full` を保持するため、単なる同一階数右端からの機械的な追加切断案は停止。詳細 `Audit/RESIDUAL-MAP.ja.md`。

## 論文代替の採否
本文・ソースとも取得できた最新は第16版。第17版以降は取得確認なし。定理8.4の狭い幅と第三ギャップ手前の枝は旧7.32(1)–(3)に依存し、循環なく付録Sの整数分割・元実消去まで遡る。中央構成をこれらに転用しない。BANDのM.2、D8の6.79と同一対、G29の152周期の意味は別候補。一般定理の仮定・実配置・標数0輸送・最終消費が未供給の候補で、既定の実検証を止めない。 `Audit/V16-DEPENDENCIES.ja.md`。

## BAND / D8 / 第三ギャップ
- BANDの固定実配置では `grid_of_lower_rows1828` に必要な条件のみを継続。全幅既受理行と不要な上三角を再計算しない。6印が厳格22秒で止まった未受理区分は同じ実テープを3+3に分け、双方を受理。物理成分と正規化済みの行定理を分けた数値・残量は `BAND/STATUS.ja.md`。 M.2 は (20×20) だけでなく実評価、17腕、同じΓでの私有・残余を供給するまで短縮確認にならないので切り替えない。
- D8の固定構成では全57腕と共通対核を固定。新規の `small_fixed_of_all_rows2018` は全行条件を受けて実hSmallを供給する消費側。行条件が揃っていないためhSmall単体は未完。大の既受理パネルは再検証せず、この回は小を優先。
- D8の別証人（6.79）では `linked_actual_gale_of_quotient1920` の修正版を両検証。固定実係数から `linked_Q_core_zero2018`（432係数）、 `linked_owner_direct2018`（同一真の7所有者）を受理。固定実コア単射、各代替の商射影単射・消滅、共有制限の単射は別。共通15ラベルの有限引戻し、共有に関する交差、同一対での代表選択を `Representative/` に分離。大392次の一括証明を止める根拠にはまだならない。
- G9は全prefixの元実ピボット、分母付き座標の有限再構成を進め、ラベルと同一原ロスターを維持。全悪配置の有限被覆、費用評価での共有橋一回、同じ元接行列のG2 hzeroがなお必要。固定wingの三点（下記の三点のみ）は一般G9全域ではない。

## 最終の新根と追加A17切断
```lean
RectangularH3.Backwards107.official_after_a17_next5_2018 :
  H3Exact ↔ Ends scopeAfterA17Next52018
```
`scopeAfterA17Next52018 := afterHit scopeAfterHigherStaticBudget2018 wingA17Next5Hit2018`。
新Hitは `a=17 ∧ 58≤b ∧ b≤60 ∧ c=b+18`、正確に (17,58,76;503)、(17,59,77;512)、(17,60,78;520)。
原配置からの配送の `RectangularH3.EarlyTransport46.wing_thin_17_58_actual : GridSpan 17 58 76 (expected 17 58 76)` と 59/77・60/78 の対応型を受理
（Strict15.669秒／2,705,056 KiB、K11.816秒／2,264,728 KiB）。
`valid_wing_a17_next5_2018` をHIGHER新根へ実消費した公式合成は
Strict5.006秒／3,122,760 KiB、K1.890秒／2,680,556 KiB、各標準3公理。
ガード待機109.577秒、保持6.994秒。旧Scope及びHIGHER後Scopeの実liveを確認した三点のみを追加した。
b61–63以降をこれら三点の定理から除外しない。ソース・受理は `Endpoints/{Source,log}/`。

### 固定端点の実測・次の位置
| 担当 | 今回受理・未受理を分けた到達点 | 次の必要入力 |
|---|---|---|
| BAND | 新規物理480、計7,320/14,400；必要な下三角2,485/7,260、先頭70行の正規結合を独立受理。物理分純61.672/67.370秒、待機と結合は別。 | 次の行70–71、印0–5。必要残4,775。全120行の同一Uの下三角→ `grid_of_lower_rows1828`。 |
| D8 固定 | 小の必要下三角1,830/4,656、次行60、丸め2,048/4,992。新規純76.543/89.639秒、ピーク3,173,660/2,723,200 KiB。取得したガードの待機和973.296、保持202.111秒（失敗を含む）。大は574/77,028の凍結位置から未更新。 | 小の全行・既受理証拠の型付き適合、大の全パネルの単一U、 `grid_13_38_375_of_mixed1854 hBig hSmall` の実引数。 |
| D8 論文 | (Q*C=0) 実432成分、7者Direct、`generic_d8_normal_le_2018`、全poolの同じraw空間への引戻し、8個の明示的物理poolと同一空間の代表選択を独立検証。PaperD8純20.424/23.779秒、ピーク3,327,640/2,887,372 KiB（代表選択分は別）。 | linked15の残余実証明、共通点での57点実Gale witness、全437点・第三因子まで。 `D8SelectedGale2018` はstrict22秒停止、独立未実施。 |
| G9 一般 | 固定ピボットと残余読戻しを受理。純Strict3.234/4.062秒、K3.505/4.893秒。固定slot診断は型の局所定義で停止原因を特定。 | 診断の警告を除いた版の再入場、有限帰納合成、G8/G2同一点。診断版・守り待ち切れは受理ではない。 |

`LatestFixed/Source/A17Next5FixedScope2018.lean` にてBAND・D8・G29がこの最終P21でも Scope+Cap を満たすことを受理（Strict4.789秒、K1.824秒、ピーク3,120,344/2,679,656 KiB、標準3公理）。先の2回は未復元の探索路が原因であり、証明・メモリ失敗とは区別。既受理の入力閉包を揃えて解消した。

## G29：1128時点を正式受理、1160は生成のみ
010の同一実行列・境界・Padé一致を1096から1128へ更新した。 `RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_one_hundred_twenty_eight_actual_joined`（Strict3.894／K6.762秒）と `RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1128_physical`（3.917／6.620秒）が両検証・標準3公理。新規純60.547／94.676秒、待機622.436秒、保持156.421秒、ピーク3,320,540／2,866,764 KiB。 `G29/Next1128/REPORT.txt`、同所の全ログとハッシュを参照。正式1128、初回detに残954時点（32刻み30窓、最後26）。1160は0.283秒の生成のみ、`G29/Next1160/GENERATED-SHA256`、次 `G29C1160Words0`。011の320空間行は時点に数えない。34/38、8det・原物理合成・固定GridSpanおよび公式除外は未完。 `G29/FIRST-DET-PLAN.md` は仮定を全部満たす将来のPrefix2082との型付き消費を示すが、detの受理ではない。
