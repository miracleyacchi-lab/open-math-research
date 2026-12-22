# 07:11 smallDeficit（最終確定）
基準 P35 `official_after_gap_two_even_0615 : H3Exact ↔ Ends scopeAfterGapTwoEven0615`。受理済み gap2 偶奇、底辺を再実行していない。

## 受理済み
- `five_all_width_small_deficit0711 {b c : ℕ} (hs : Strict 5 b c) : deficit 5 b c≤3*b`。a=5全幅はsmallDeficit葉で処理できる。幾何定理ではない。同時にgap4の正確なrank：偶数 b=2m,c=2m+4 は3≤m≤7で5m+1、m≥8で5m+2。奇数 b=2m+1,c=2m+5 はm≥2で5m+4。object 5b221af3374e289cd51c1aface860977f54b9f17867c65152174171dd449d21b、strict4.186秒/RSS2,840,308、audit3.056秒、独立6.542秒/RSS2,491,940。
- `five_gap_three_even_spare0711 {m : ℕ} (hm : 3≤m) (hs : Strict 5 (2*m) (2*m+3)) : allPencilSpareHit0243 5 (2*m) (2*m+3)`。
- `five_gap_three_odd_pencil0711 {m : ℕ} (hm : 2≤m) : oddPencilActualHit2320 5 (2*m+1) (2*m+4)`。旧P37以前の実Hitであり新規cutでない。object5fe570d301af09867552b6f01b0ad9754675bbfaf2abd99b832f86dcc32857ce、strict9.098秒/RSS3,292,044、audit2.657、K7.065。
- `five_gap_le_three_alternatives0711`、`five_gap_at_least_four0711`：Strict、真rank-top、lower clamp なし、旧Spare/OddPencilとP33/P35のgap2非Hitを仮定すればb+4≤c。b=6,8の偶gap2は真右端でないため数値rank-top計算で排除。object201f07b860592e72d6c23a616578fee817a95fd015c5ff911306a91459840928、strict3.950秒/RSS3,455,144、audit3.194、K6.736。正準P35 Scopeへの実接続は別キュー。
- (5,10,14;26)の実候補について `five_10_14_point1104_live0711`、`five_10_14_old_early0711`、`five_10_14_old_late0711` の Strict・Scope・Cap を受理。最後はP37 `scopeAfterG29D2425660203` まで。object2a21c596aae90188d0f65df058234aaa41eec38c14b3537c132d06ce116b4688、strict4.146/RSS3,427,732、audit3.210、K8.313。現P35までの実所属は未受理なので新規有限幾何証明書の探索を行っていない。

## 残務と順序
- gap4大幅の偶奇について、実5所有者の固定affine M・ρで既存P29 activePermutationHit0338を供給する候補。初版は型の全仮定を埋め公理3つだったがwarningAsError lint（unusedVariables、unnecessarySeqFocus）のため未受理。修正版のみキュー。m=3偶gap4は既存GroupedHitの実割当表が外部計算済み、Lean未受理。両者が通るとgap4残は偶数m=4,5,6,7の4候補（b=8,10,12,14）。
- 実Group不成立の証明は m=5..7 について d幅の和2、d_i≤1を導き、10幅パターンに対する必要 weighted mass の総和不足から排除するルート。これは既存Grouped構成の不成立でありH3の反例ではない。m=4は単純総和等号の場合があり別の行和・2以上辺・受け手3の矛盾を要す。
- 固定候補のP37以降40切断を一括して正準P35 providerで消費するソース案を保存。依存 noGrouped、P37受理。失敗時は分割配置ソースを再利用する。正式P35 liveまでGridSpanの数値証明書生成なし。以前のbinary XOR健全性を使うテンプレートのみ用意済み。
- 単純disjoint-star gap4の2×2/4×4/6×6葉の小規模外部probeで全行rankを供給できなかった。数学的不可能性としない。以後大幅の旧active Hitを優先し、このprobeを繰返さない。

新規公式cut0、無条件GridSpan新規0。a=5全幅の幾何閉鎖未完。c−b≥5の全幅は今後の残務。全受理ログは許容3公理のみ。固定資源・単一dispatcher維持。公式提出なし。
- 追加受理：`five_gap_four_grouped_mass0711 {m n : ℕ} (_hm : 4≤m) (M:Fin 5→ℕ) (d:Fin 5→Fin n) (A:Fin 5→Fin 5→ℕ) (h:GroupedBudget0411 (2*m) (2*m+4) (5*m+1) M d A)`。全d幅≤1、幅和2、M隣接方程式、およびweighted required sum≤weighted mass を同時に導く。source49e57c8a349dd1d453f3680c7019469449bf2e232ba5083a5269ca9da891c495、obj3a45e8d21ddbbd36a196a9313577a303d64442993512fb9710dd1efff04f5729、strict3.219秒/RSS2,832,800、audit2.573秒/RSS2,794,648、K7.962秒/RSS2,493,300。既存Grouped構成の必要条件であり幾何出口ではない。
- 追加受理：`five_gap_four_even_active0711 {m : ℕ} (hm : 8≤m) : activePermutationHit0338 5 (2*m) (2*m+4)`、`five_gap_four_odd_active0711 {m : ℕ} (hm : 2≤m) : activePermutationHit0338 5 (2*m+1) (2*m+5)`。固定affine M・ρで全元Gate変数を実供給。source2a7bd2ddb2eb1e39968d8d097e62e629e403b2dd5a1a7e86cd066235ddfa4c97、obj397f41d0490023db9f7014c62d44067d2b5f041549e4b06f7c22ed90daf21f89、strict12.340秒/RSS2,902,248、audit2.551秒/RSS2,798,164、K8.578秒/RSS2,496,592。これらは既存P29切断に属するため新規公式cut0。
- 追加受理：`no_gap_four_mass_arithmetic0711` は m≥5、d0…d4各≤1、和=2、隣接M等式、required weighted mass≤実source mass の全仮定からFalse。10パターンを循環移動で隣接・非隣接の2型に縮約し、元10配置の回転を明示した。source8496e3eba1dbab1dd153b255860941a31c5baf90a535b1fce482e4e1321d6851、objectff7802a2c999293c9df7ce8a5d111af61cccb44b0d9b0c5e8d5e1589ec48ab50、strict5.067秒/RSS1,145,348、audit0.727秒/RSS1,021,288、K7.006秒/RSS922,164、propext/Quot.soundのみ。旧Grouped実predicateへの薄い接続を次に実検証。
- 実P35 Scopeの直接projection `FiveP35ShortResidual0711` は4.778秒/RSS3,432,968 KiBでinterpreterメモリ例外、独立未起動。既受理の短gap条件付き算術結果は維持し、同一資源失敗を再走しない。E95大閉包軽量化後に正準Scopeを供給する。
- 追加受理：`no_grouped_even_gap_four0711 {m : ℕ} (hm : 5≤m) (hM : m≤7) : ¬activeGroupedHit0411 5 (2*m) (2*m+4)` 。実旧Grouped Gateへ純算術矛盾を供給。source908e203b800022db4e26ef42ba3c8b7b97d9f3b7cf790080d24145748add46d2、objce2eba677dcad3a55bbe8db6abaefd893feef5dddea2d25bf0a161ac1c69335e、strict2.990秒/RSS2,830,128、audit3.032秒/RSS2,799,604、K7.725秒/RSS2,497,956。許容3公理のみ。実候補の旧十分構成から除外できない理由を証明したのであり、全rank否定ではない。
- 親のE95正準P35軽量化が実受理されたので、親指定の新provider `h3-band-0711/P35EReplay` と `objects` を先頭にして実候補P35Liveおよび短gap projectionを各一度だけ新閉包で試験する。旧失敗の同一再走はしない。

## 最終確定（07:43 JST）
- `active_hit_implies_grouped_0534 {a b c : ℕ} : activePermutationHit0338 a b c → activeGroupedHit0411 a b c` は旧sourceのみでobject未回収だった。旧sourceの t=0∨0<t 残目標を既供給 ht で消費し実証明受理。source09131c7eaa20bdb11113450d73206246e3b6493b1d7b369dc06f27967e65c02b、obj791b0a00f858a7d4dad20a7ba7a6a19156523c2777d504116eb27f17e3022b6d、strict3.098秒/RSS2,828,072、audit2.423秒/RSS2,793,584、K7.385秒/RSS2,493,568。
- `five_6_10_grouped0711 : activeGroupedHit0411 5 6 10` 受理。source4ab9870c90e9376cb6af238d255e303648930e134f657f046430ffb6ced239ad、obj20add8508d754d6caf6e1a028d285e125a16555354be2907ee96f1137d1d92cc、strict2.655秒/RSS2,832,112、audit2.754秒/RSS2,797,364、K7.736秒/RSS2,500,028。既存cutの実適用域。
- P35実候補Fastは新閉包で最初上記未回収objectのみを理由に停止（strict1.414秒）。依存を新規供給した後の正準E95への実合成は3.720秒/RSS3,449,540 KiB、interpreterメモリ例外。K未実施。
- P35Shortの新閉包も2.950秒/RSS3,434,344 KiBで同例外、K未実施。旧閉包P35Remaindersもメモリ例外。これらを再試行しない。正準Scopeへの実合成の資源障害でありa=5の数学的反例ではない。
- 厳格/監査/独立全受理12モジュール。旧P37所属の厳密な型 `RectangularH3.Backwards107.five_10_14_old_late0711 : Strict 5 10 14 ∧ scopeAfterG29D2425660203 5 10 14 ∧ Cap scopeAfterG29D2425660203 5 10 14`、source5f3eef443edb6af0d5cc30a6e108d88c26559b690b393208c504393a10ffd1bf、obj2a21c596aae90188d0f65df058234aaa41eec38c14b3537c132d06ce116b4688。P35/P36の実所属は未成立なので有限幾何証明書の新規探索は禁止どおり停止。外部診断を証明に数えない。
- a=5全幅は条件なしでsmallDeficit側の算術 E≤3b が受理。gap3は偶奇とも既存Spare/OddPencil、gap4はすべての奇数幅と偶数m≥8、m=3を元Active/Groupedで供給。これらは既存切断なので新規公式cutに加算しない。残る短い偶数m=4,5,6,7の候補は P35 Scopeへの一括縮約未受理（資源障害）。m=5..7のGrouped不成立は証明済み、m=4未成立。gap≥5の一般幾何も未完。新規無条件GridSpan 0、新規公式cut 0。
- 元受理物は再計算なし。開始済みジョブを途中で止めず、未起動optional ticket `scope-FiveP35NearResidual0711-0711-thin` のみ撤回。親の停止指示に従い追加作業なし。
- 証跡：Receipts/ 全12ペア84ファイル（source/olean/strict/K/receipt/audit-decls/guard）、ACCEPTED.txt、PENDING.txt、Pending/失敗・未起動sourceとログ、LANE-EVENTS.jsonl、DIRECT-DEPENDENCIES.tsv、Tickets/。export.pyがreceipt記載SHA-256を全再照合済み。保存先確定とGit commitは親担当。
