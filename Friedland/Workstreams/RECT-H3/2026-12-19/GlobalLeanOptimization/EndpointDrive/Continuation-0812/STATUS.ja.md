# 長方形H3 Lean化 継続0812（2026-12-23 JST）
基準 1d832ccde7c576bb45c82ed87e751ed66dd565dc、research/rect-h3-global-lean-plan-20261219。第4版・統合稿・V24・旧受理物固定、公式提出/PR/有料CIなし。
今回、新しい実公式cut 1件。H3Exact全域・13全称葉の閉鎖は未完（今回全称葉閉鎖0）。中央の算術条件だけで供給できる一般GridSpan/Validも新規受理。

## 1. 最新正準根と実除外
RectangularH3.Backwards107.official_after_five1014_0812 :
 H3Exact ↔ Ends scopeAfterFive10140812
scopeAfterFive10140812 := afterHit scopeAfterSeven77170711 five1014Hit0812
five1014Hit0812 a b c := a=5 ∧ b=10 ∧ c=14

旧99切断をすべて保持し100切断。実P36 liveを確認した(5,10,14;26)を除外。その他の新規公式cutは0。
source SHA256 50e71deeda6aa23f689235a4b6720e95b6bc1bd88eaadd6f6409ce72f0eb743d（正確な値は下記receipt参照）。
object SHA256 6f1e85f79ca82a12ea751ce99bd77796b07d9e0cb0aa1c411ea1cdb3309142。
strict2.875秒/3454736KiB、audit2.129秒/3420632KiB、独立K2.785秒/3108432KiB。許容3公理のみ。
空選択から親6754+新11=6765 main / 11715 companion、frontier0。同一olean SHAでfresh strict2.833秒/3455604KiB、audit2.261秒/3422776KiB、K2.542秒/3109760KiB 合格。原ソース・receipt・ログ・実closure/header manifestは NEW-OFFICIAL-ROOT.lean、OfficialReplay/Five1014/、Seals/root-07。別機械のLean/Mathlibツールチェーン再インストールとは主張しない。
実所属:
RectangularH3.Backwards107.five_10_14_p36_actual0812 :
 Strict 5 10 14 ∧ expected 5 10 14=26 ∧ 14=smallRankHigh0225 5 10 26 ∧
 scopeAfterSeven77170711 5 10 14 ∧ Cap scopeAfterSeven77170711 5 10 14
RectangularH3.Five1014Physical0812.grid_5_10_14_0812 : GridSpan 5 10 14 26
RectangularH3.Backwards107.valid_five1014_0812 : Valid five1014Hit0812
旧P37→P27→P30→P33→P34→P35→実P36の各段階を受理。巨大一括復元の資源停止を早い正準prefixと小型m5 noGrouped証明へ分割。実P36 receipt後だけ数値候補探索。ランダム重複ありF2探索は40秒上限、最大694/700。重複座標を避けるdistinct binary選択ならseed1=699、seed2=700、0.181秒で満階数。元754列・700行の右逆について既受理SparseTangentXor0258を消費、全7束を厳格・独立受理、GridSpan・Valid・公式cut・fresh復元まで実供給。数値だけでは証明としない。
最新残存根に対し（RectangularH3.Backwards107）
official_after_five1014_iff_direct_rank_tops0812 :
 H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFive10140812
official_after_five1014_iff_direct_boxes0812 :
 H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFive10140812) ∧
 DirectFiniteRankBoxInputs0711 scopeAfterFive10140812
five1014_direct_guard_increment0812 (hs : Strict a b c) :
 ScopeRankTopGuard0711 scopeAfterFive10140812 a b c ↔ P36DirectGuard0711 a b c ∧ ¬five1014Hit0812 a b c
すべて実受理。新しい6無限入力/3有限真rank箱の起点をこの根に更新。旧P36正規化制約は実guardの包含と受理済み制約で保持される。最新根と正規化を一つの再集約宣言にしたものは未受理。P36時点の正規化のfreshはメモリ停止したため別記。Audit/RESIDUAL-NORMALIZED-0812.ja.md 参照。

## 2. 中央X.2: 実配置から算術条件だけの出口まで
A：pointed-gの元ターゲット、全frame実slot、H0・Pker・j射影・pivot、例外列、全列span、原整数配分、Generic、全gマーカー共通atlas、実cyclic全受信者。旧用の全受信者rem=0仮定は不要。両ドナーmarked短門、3種mod衝突なし、算術予算を保持。Canonical2はdependent型変換を小型化しstrict4.816/audit2.545/K10.201秒。原Out・全owner pair-top・NativeKernel、WP/WC、hKillも同一rawで受理。物理B：固定η、θρ多項式全係数、axisでのtop及び残余の全空間span、非零θρの同時選択、元接行列の全射。
conditional physical consumer RectangularH3.X2.short_grid_of_native_all_full0812 はshort_full_actual_table0711の正規入口を消費。src339c97e3fd50eadb7b4410c882f7aff74eb74153766a487269de67415df78db9、obj585e49eec0335a452c59da52e88a2e38825ab9378853c9284f7458e5abaa3c1f、strict4.388/audit3.062/K9.937秒。all-g full span等を明示入力とする物理出口。
さらにA+Bを実合成し、算術条件だけのGridSpan・Validを合格。幾何入力hFull、hKill、hTop、実配置の存在を外部仮定に残していない。
RectangularH3.Backwards107.grid_of_all_marked_short_hit0812
  {a b c : ℕ} (h : allMarkedShortHit0812 a b c) : GridSpan a b c (expected a b c)
RectangularH3.Backwards107.valid_all_marked_short0812 : Valid allMarkedShortHit0812
RectangularH3.Backwards107.all_marked_short_13_23_53_hit0812 : allMarkedShortHit0812 13 23 53
RectangularH3.Backwards107.grid_13_23_53_all_marked_short0812 : GridSpan 13 23 53 183
原条件の完全な型はVerified/Central/AllMarkedShortArithmeticGrid0812.lean、X2AllMarkedShortGrid0812.lean、AllMarkedShortValid0812.lean。純自然数ledger存在条件：a≥7,k≥2,k+3≤a,2k,2k+1,2k+2≠a、Gの実cyclic shift、y δ σ、balancedOwner100、全13算術・配分条件。標準3公理のみ。非均等Mの実例(13,23,53;183)はR%a,R%b非零、y=1,k=2のledgerがLean受理。均等R=a*mの例は旧Spareに属するので新規残域と数えない。非均等実例の最新Scope+Cap live証明は未実施。
X2一般領域は新規無条件領域定理・Validだが最新根のcut未達。実P36 consumerはUnion.olean欠落。新五点cut後の累積consumerはMathlib overlayがSort.oleanをshadowし停止。重複2164 mainにSHA不一致0を確認し、rootの正確なMathlib main/companionsとX2 overlayの全重複をハッシュ照合した12587 files（root8692、overlay-only3895）の共通配線を構成。再試験はstrict2.914s/3406856KiBで外部native実装 Lean.Meta.RefinedDiscrTree.insert._redArg 欠落、K未起動。資源上限変更なし、数学的未証明とは区別。この配線を同形で再試験しない。正当な既存環境でのnative plugin/olean整合に限定した修復が必要。
残務：短門starless i/j、3衝突、長門、全原ledgerの全称存在、全残域から算術Hitへの供給、累積公式消費。全gの実配置成立はmarked-short非衝突予算内のみ。余計な(76)、重複原配置貼合せ、未使用補題なし。

## 3. smallDeficit／early／a4・BAND
C：全a任意幅の偶奇Spare放物線族、first band E=L+s、p=a*s*(s+a−2) の正確な r−c=(a−1)s−p/E、slack=p%E。s≥3,p<Eなら旧remainder Hit。実Scope否定を受理、直接追加合成だけ資源停止。a5全幅smallDeficitの旧成果を保持。gap4条件付き候補は(5,8,12;21),(5,10,14;26),(5,12,16;31)の3点、(5,10,14;26)のみ今回は実live→cut。他2点はlive未確認。m7はE=2L旧Matchingにより除外。gap5奇数m≥3旧Spare、偶数m≥26旧Grouped（固定5所有者実表）、真右端の残候補 (5,5,10;14) 又は偶数m3..25,m≠9。m2で旧Pencilの偽を実decideで確認し、合格扱いせず仮定修正。gap≥6未完。m5 compact noGrouped raw710728B、generic mass2.14MB+rank helperを外し実P36所属復元を成立。
D early：任意 h≥12,m≥100h,2(2h+1)^2≤2m+1 でa=2h+1,b=2m+1,c=2m+a+3、正確expected=am+3h+2の実GridSpan・旧pureNumericRosterHit1858合格（hに有限上限なし）。P36薄い祖先射影合格。現P36でt1–3幅制限・t4制限の直接合成は資源停止。条件付き小seam h=4,m5..10 又は h=5,m6..18 の19候補縮約合格、実live19件ではない。
E a4：真rank-top interiorでd>0,d+3≤b,E=2b−d,r=2b+d,c=b+2+d+floor(d(d+4)/(2b−d)),E%4≠0。d=1,d=2(b≥8)の旧Hitと記号的Pencil band適用条件合格。P36薄い祖先事実合格、combined実P36残余は資源停止。旧一般4-complete数学source特定、歴史的long合成で148 missing研究module/157依存。原本現環境全体の受理ではなく一括復元なし。
BAND91: GridSpan/Valid/42窓4block旧受理を凍結、公式cutなし。P36 vs failed P35実unionの追加163main/40,375,304B（BAND側不変）。実依存境界を監査、A8178全必要、706境界宣言中647必要,59不要、全module不要1本51224Bのみ。P36予測6917main、旧失敗6906mainより大。同一OOM再走なし。F候補D8Plateau2232の9665/9719必要という旧監査維持。新BAND検証0。真削減に乏しいためa4残域へ再配分。

## 4. 資源・残務
Lean4.33.1 Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22秒、K17秒、MemAvailable4450000KiB床、単一共有lock。許容propext/Classical.choice/Quot.soundのみ。独立Kは同じLean実装による独立再生、別実装でない。
2回のtransport切断。1件strict合格後audit/K未開始で中断、元strict/olean SHAを保ったままauditを実施、KのPATH欠落を修復しKのみ再生、完全paired受理。旧原本再検証なし。失敗ログ保存。検証中断と数学的反例を区別。
METRICS.tsv/CHECKPOINTS.tsv/Seals/全sha256・入力検証・Operations/RESUME-0812・event journal参照。72 distinct paired新規module、fresh最新root再生1件別集計。実測はOperations/MEASURED-SUMMARY.txt。単一dispatcher。最終停止時pending0812=0、open dispatched=0。
次の優先：新正準根を固定、中央新Validの正当なMathlib native整合を限定修復（同形再試験なし）、未完starless/衝突/長枝と整数全称ledger、小欠損の残2点の実live確認、一般gap6以降、early/firstAxes/largeFirst/outer/広幅G9非等号・有限3箱その他の全称証明。BAND資源対策だけで全担当を止めない。
