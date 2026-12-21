# 既受理の実幾何から幅の十分条件だけを除く

以前の thirdWideNonFourHitNext は c=a+b+1、a≥25、b≥696、b≥6a、
非rank-Fourに限る。実際に元の接行列を構成する
EarlyTransport46.third_grid_of_balanced_pointwise100 の型は、固定 c や
b≥6a を仮定せず、真正な balancedOwner と点ごとの費用を要求する。
新条件 balancedQuotaHit2232 では後者をそのまま採用した。構成自身の
a≥25、floor(b/2)≥348、上下 rank 窓、所有点数、各受け手の容量・余裕は
一つも落としていない。σ の整数読戻しは臨界階数の天井定義から導く。

P23 （A17 b=64 を含む）への真の公式反映は
  RectangularH3.Backwards107.official_after_balanced_quotas_2232 :
  H3Exact ↔ Ends (afterHit scopeAfterA17Last2232 balancedQuotaHit2232)
であり、旧 Scope の Cap full は同じ afterHit 定義により落とさない。

候補監査スクリプトは厳格・独立検証を代用しない。また数値リストを
公式除外数と数えない。旧幅の十分条件の外にある同じ実判定について
(117,696,814;40792) は b=696<6a=702 となる。公式旧 Scope + Cap と
新ゲートを個別に確認し、その上で新しい除外の実例とする。
数値探索では (237,696,935;82653)（c=L+4）も候補だが、別の Lean
受理記録がない限りこの具体例を受理済みとは扱わない。

BAND・D8・G29 の幅は全て 696 未満なので新ゲートが直接成立しない。
旧受理済み幾何、数値証明書、公開用設定を再走・変更しない。
こちらは第18版のG29用8/9混合とは異なる分枝である。

## 公式消費の検証
OfficialBalancedQuotas2232 R2: Strict 5.628秒、peak 3,091,948KiB。
独立カーネル 2.216秒、peak 2,647,696KiB。許容公理は propext、
Classical.choice、Quot.sound のみ。R1は σ の Nat→Int 読戻しの
正規化後に残った反射等式を閉じなかったため未受理。R2では rfl を供給し、
受理済みA17 b=64の次に直接切断した。

実行記録の再現は STRICT-LEAN-PATH と K-LEAN-PATH の現環境接頭辞を
復元する。P23 Endpoint objects と凍結された旧正規ファイル K 投影を
保持してから、今回の作業ディレクトリを検索順の最初に置く。各依存元の
.olean SHA は INPUT-PINS.tsv を確認し、replay-group.sh を用いる。
Strict 22秒、独立K 17秒、共有flock、-j1 -M3350、警告エラー化を変更しない。

## 旧残存域の実在と一次証明

BalancedQuotaLiteral2232 R2 で
  balanced_117_696_814_live_p23_2232 :
    Strict 117 696 814 ∧ scopeAfterA17Last2232 117 696 814 ∧
      Cap scopeAfterA17Last2232 117 696 814
を受理。さらに同じ点の balanced_117_696_814_hit_2232 と
  balanced_117_696_814_grid_2232 : GridSpan 117 696 814 40792
を受理した。これにより今回の公式除外は実際に非空。実数値は
L=811、r=40792、m=348、σ=1352。全 pointwise 条件を kernel の decide
で検査し、数値候補生成器を証明に使っていない。R1の未終了は旧rank-Four
との 40792≠40804 の比較だけであり、R2で decide +kernel を供給した。

band_live_after_balanced_2232、d8_live_after_balanced_2232、
g29_live_after_balanced_2232 により各固定点が新ScopeとCapに残ることを
実際に受理した。いずれの固定GridSpanも証明済みとはしない。
Strict 6.322秒・3,132,564KiB、独立K 2.557秒・2,658,488KiB、
許容公理は標準3件のみ。新しい幾何ゲート全体の除外数は数えていない。
c=L+4 の数値候補は未検証のまま止めた。
