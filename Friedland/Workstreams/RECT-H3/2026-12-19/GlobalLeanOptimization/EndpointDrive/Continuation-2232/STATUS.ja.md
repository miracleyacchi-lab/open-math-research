# 長方形H3 / Continuation-2232
指定基準: 1ea9c545a500e2a92309b6b3f01d7033b2d75030 (P21)。その後の両相受理を固定SHA 00bb6e55fba29096589ae71990f7bad9d45983b7 で照合し、P22から再開。第4版・統合稿・既受理成果を上書きせず、ハッシュ照合のみで再利用。公式提出・PRなし。Lean4.33.1、-j1 -M3350、warningAsError、厳格22秒・独立17秒、同一ロックと4450000 KiB床。

## 新規の無条件公式除外
1. `RectangularH3.Backwards107.official_after_a17_last_2232 : H3Exact ↔ Ends scopeAfterA17Last2232`。
   `scopeAfterA17Last2232 = afterHit scopeAfterA17Next62018 wingA17LastHit2232`。対象はP22で実際に残っていた (17,64,82) だけ。実幾何 `RectangularH3.EarlyTransport46.wing_thin_17_64_actual : GridSpan 17 64 82 (expected 17 64 82)`、expected=555。実幾何7.665/5.497秒、累積公式4.845/1.896秒、累積のピーク3,089,548/2,647,052 KiB。正式記録 `Endpoints/Source/OfficialA17Last2232.lean` と `Endpoints/log/OfficialA17Last2232.{strict,kernel,accepted}`。
2. `RectangularH3.Backwards107.official_after_balanced_quotas_2232 : H3Exact ↔ Ends scopeAfterBalancedQuotas2232`。
   `scopeAfterBalancedQuotas2232 = afterHit scopeAfterA17Last2232 balancedQuotaHit2232`。既受理の `third_grid_of_balanced_pointwise100` の実仮定だけを消費。a≥25、floor(b/2)≥348、正確な階数窓、各受け手の点数・容量・余裕は残すが、旧十分条件6a≤bやc=a+b+1は課さない。元の接行列に直接接続する `valid_balanced_quota_hit_2232 : Valid balancedQuotaHit2232` を実消費。Strict5.628秒・独立2.216秒、3,091,948/2,647,696 KiB。旧P23に残存する (117,696,814) が新条件を満たし、`RectangularH3.Backwards107.balanced_117_696_814_grid_2232 : GridSpan 117 696 814 40792`。旧Scope/Cap・実例の厳格6.322秒・独立2.557秒、3,132,564/2,658,488 KiB。単点の証明ではなく一般Hitが本体。別の数値候補の除外数を主張しない。詳細の型は `General/Verified/OfficialBalancedQuotas2232.lean`、旧Scopeとの実交差は同所 `BalancedQuotaLiteral2232.lean`。全監査は propext/Classical.choice/Quot.sound のみ。

## 論文経路
V18 PDF 733頁とソースZIPを現物取得。 `Audit/V18-DEPENDENCIES.ja.md`、`V18-SOURCE-SHA256SUMS` に出典・条件。G29は付録V.6 → 8.18の混合8/9切片で覆われる。固定75切片、608点、20対の実割当・座標箱を整数で検算したため、**この固定証人について**一般補題8.19の次元論を使わず候補を組める。まだτの共通実配置とε/ηの元接列への復帰がLeanで未供給。152周期とも既存8残差とも別の証人。検算で既定G29を停止しない。BANDのM.2は同一Γと17腕が未供給で既定を維持。V18のa≥25の新章をa=13の根拠にしない。

## 作業記録
共有ロック待ち・保持・純Strict・純独立・失敗・生成を別記録。新規除外のない算術、数値候補、部分的Lean定理、未検証の候補を無条件除外とみなさない。 `Audit/RESIDUAL-MAP.ja.md`、`ACCEPTANCE.tsv`、担当別原ログとアーカイブ。H3Exactの全域は未証明。

### BAND
本来の下三角で行0–79、3,240/7,260（4,020残り）。今回、行76–79の480物理成分と左右シャードの行結合を両相検証。全物理8,520/14,400、全幅62行。新規物理とEntryの純時間は厳格56.337秒、独立64.517秒（結合・待機・失敗別）。行76–77の未受理6印は22秒の後、同じデータを3+3に分割して合格。次は行80–81の印0–5。共通Uの全行を `grid_of_lower_rows1828` に消費し、無条件 `GridSpan 13 13 95 135` と公式根を閉じる必要がある。今回この固定点の除外なし。証跡: `BAND/STATUS.ja.md`、`BAND/CHECKPOINT-SHA256`。
### 一般第三ギャップ G9
`RectangularH3.ThirdG9.g7_four_residual_extensions2018` は明記の固定実行列、4分岐の残余族で厳格4.913秒・独立3.910秒。`g7_fixed_original_code_residual` は原ピボットの各符号の場合を実行列へ戻す（3.525/3.551秒）。`g7_raw_pair_model_read` と `g7_raw_pair_append` は同じ元ラベルの左右座標復元（4.621/3.772秒）。補完・中心成分の結合は未検証、全ラベルでの実配置を有限族で被覆する帰納、G8の共有橋を一度だけ数えた厳密な次元差、元のG2実接行列における `hzero` は未証明。A17一形式と一般G9を混同しない。`G9/README.ja.md`、`G9/SHA256SUMS`。
### D8：論文6.79の別配置で固定行列検査を置換
`RectangularH3.D8Representative.grid_13_38_375_paper2232 : GridSpan 13 38 375 437`。実48×48コア、8候補の実商への単射と消滅、共通実共有ブロックを接続。 `D8Arm1552.linked_actual_15_2123` が同一15標点、`D8Representative.actual_gale_57_2232` が単射な57原ラベルで一つの複素対配置を供給。7×57＋余り38を同じ対の空間で選び、 `common_gale_blocks` と `grid_of_gale1920` でΓ全行階数と第三因子を実消費した。固定旧行列の `hSmall/hBig` を流用していない。GridSpanの厳格3.192秒・独立3.958秒、ピーク3,193,964/2,776,372 KiB、標準3公理。ソース `PaperD8/D8Blocks2232.lean`、原記録 `PaperD8/log/D8Blocks2232.{strict,kernel,accepted}`。
旧固定小2,080/4,656、旧大574/77,028は保存のみに切り替え。この固定形式のため未検証の小2,576＋大76,454＝計79,030必要成分の検証を停止した。別形式への既存の一般構成は破棄しない。
同階数輸送 `RectangularH3.Backwards107.valid_d8_paper2232 : ∀ {a b c : ℕ}, Strict a b c → d8PaperHit2232 a b c → GridSpan a b c (expected a b c)` 合格。 `d8PaperHit2232 a b c = (a=13 ∧ b=38 ∧ 369≤c ∧ c≤375)`。厳格2.796秒・独立3.566秒、ピーク3,187,984/2,776,844 KiB。これは `Valid d8PaperHit2232` と定義的に同じ。P24の真の右端義務は (13,38,375) の一つ（369–374を別の新規残存端点として数えない）。最終公式消費は別ログを要する。
### G29
実行列・境界・Padé一致は正式1192時点。 `RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_one_hundred_ninety_two_actual_joined`（厳格4.577/独立7.822秒）、`RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1192_physical`（厳格4.289/独立7.596秒）が両方受理され、標準3公理。窓全体の純厳格66.628、独立103.188秒。ピーク3,309,496/2,857,056 KiB。待機イベント476.719秒・ロック保持170.973秒は別。第一detに残890観測、28窓（最後26）。1224は生成0.309秒のみ、次はG29C1224Words0。011の320空間行は時点ではない。34/38、8det・実局所全射・固定 `GridSpan 25 47 75 608` と公式除外は未完。原データは `G29/Next1192/`、生成ピンは `G29/Next1224/`。V18候補の縮約が旧ルートを置換できると未検証のまま、既定路を止めない。

### D8の旧経路と新経路の比較
今回の別証人の受理分の純厳格63.616秒・純独立71.474秒（ピーク3,304,716/2,869,868 KiB）。これは21:23までの既受理前提の再演時間を含まない。初回のラベル埋込み・依存射影の型エラー、旧構成の既受理小/大片、および新配置で得た物理合格を区別した。旧固定方式を再開する理由はない。

## 最終累積公式根（P25）
```lean
RectangularH3.Backwards107.official_after_balanced_d8_paper_2232 :
  H3Exact ↔ Ends scopeAfterBalancedD8Paper2232
```
`scopeAfterBalancedD8Paper2232 := afterHit scopeAfterBalancedQuotas2232 d8PaperHit2232`。D8の実 `Valid` をP24へ適用済み。BAND/G29とは寸法 (a,b) が異なるので同じ新切断に含まれない。P24に残存していたD8右端 (13,38,375;437) を実際に除外。同一階数369～375の輸送を保持するが、7点の新規残存減少とは数えない。同じ系統の高欠損Case3a、HIGHER、A17および既存切断も保持。

公式D8合成は厳格5.644秒／3,169,832 KiB、受理された独立2.290秒／2,725,948 KiB。厳格出力の標準3公理を保持したまま、独立相だけをやり直した。初期の独立試験は `G29PackedProductRow` の検索路不足、次は部分Mathlib検索路が既存の `Mathlib/Data/Fintype/Sigma.olean` を隠したため失敗し、いずれも証明自体の失敗ではない。バイト一致した既受理オブジェクトを一つの正規独立検証ツリーに配置して解消。ソース：`Endpoints/D8Official/Source/OfficialAfterBalancedD8Paper2232.lean`、同 `log/OfficialAfterBalancedD8Paper2232.{strict,kernel,accepted}` と失敗診断。最終H3Exact全域の証明は未完。
