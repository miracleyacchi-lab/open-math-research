# 固定の余裕配分を可変化し、P25 の実残存域へ接続

## 原証明との対応

既合格の循環所有点列 M_g=balancedOwner100 a r g と、元の物理ブロック
の条件から計算する X_g=thirdX100 b c r M g は不変。旧
EarlyThirdBalancedApplication100 は total=σ の余裕を
balancedOwner100 a σ g に固定していた。だが、実 third_padded_group_balance100
と grid_of_third_padded_quotas100 は、その余裕の個別計算法でなく、
その全総和と点ごとの予算を消費する。

新しい証明ではまず一般に任意の pad_g≥0、Σ pad_g=σ を許す actual
GridSpan 定理を供給する。旧所有点、元の cyclic_prev、2クラスの分離、
Hall・丸め・実点・全係数写像は固定。同じ受け手の
Z_g=X_g.toNat+pad_g からそのまま実配置証明へ渡す。

U=floor(5m/2) とし、全 g で X_g.toNat≤U、および
σ≤Σ_g(U−X_g.toNat) が成立するなら、有限容量から pad を構成する。
旧の m≤4X_g、m≥348、a≥25、rank window、点数、受信先余白は保持。
この条件が旧の固有 padding の条件を満たさない入力を扱える。
Lean の有限集合帰納法で適応配分の存在を証明し、外部数値表を使わない。

## 公式の累積先と厳格・独立検証

前根は D8 同じ階数区間 369≤c≤375 の cut を含む
RectangularH3.Backwards107.official_after_balanced_d8_paper_2232。
以下を実消費した新しい累積同値:

RectangularH3.Backwards107.official_after_adaptive_balanced_quota_2258 :
  H3Exact ↔ Ends scopeAfterAdaptiveBalanced2258

scopeAfterAdaptiveBalanced2258 は
afterHit scopeAfterBalancedD8Paper2232 adaptiveBalancedQuotaHit2258
と定義的に一致。Cap full は旧 Scope に残る。
- BalancedAdaptivePhysical2258: Strict 4.557秒・2,664,164KiB、独立K 1.686秒・2,231,684KiB
- OfficialAdaptiveBalancedQuota2258: Strict 7.436秒・3,178,032KiB、独立K 1.837秒・2,726,824KiB
- 許容公理は propext、Classical.choice、Quot.sound のみ。

## 探索と再現

数値探索は scope/adaptive witness の受理を代用せず、除外全数も数えない。
厳格 Lean 4.33.1、-j1 -M3350、warningAsError、Strict22秒・独立K17秒、
共有flockとMemAvailable≥4,450,000KiBを保持。P25 の exact regular kernel 投影と
同一の先頭選択をそのまま継承。入力の絶対接頭辞を復元し、Verified の
ソース/oleans を作業モジュールディレクトリに置く。replay-group.sh、SHA-256、
原ログ、STRICT-LEAN-PATH、K-LEAN-PATH に記録。凍結済み幾何は再走しない。

旧の最大8組は M_g、M_prev、固定pad の実際に出現する組だけなら忠実だが、
存在しない組の条件を追加してはならない。今回は計算対象の圧縮だけでなく、
元の合計容量証明を実際に強める adaptive pad を優先した。

## 旧残存域の実在（P25の時点）

adaptive_235_696_933_live_p25_2258 :
  Strict 235 696 933 ∧ scopeAfterBalancedD8Paper2232 235 696 933 ∧
    Cap scopeAfterBalancedD8Paper2232 235 696 933

adaptive_235_696_933_not_old_quota_2258 :
  ¬ balancedQuotaHit2232 235 696 933

adaptive_235_696_933_grid_2258 : GridSpan 235 696 933 81956

この形式は c=L+4、L=929、m=348、σ=592 である。旧の g=0 では
X=869、旧pad=2、2(X+pad)=1742>1740 で不成立。新条件では最大X=869、
総容量82253≥592が成立する。旧P25の実Scope・Cap と adaptive hit、
および実 GridSpan を別々に Lean で受理した。従って今回の cut は
見かけ上の算術書換えではなく、空でもない。除外全数は未集計。

AdaptiveQuotaLiteral2258: Strict 5.726秒・3,252,528KiB、独立K
2.364秒・2,778,912KiB、許容公理は標準3件。band_still_live_adaptive_2258
と g29_still_live_adaptive_2258 も受理し、BAND・G29 の無条件GridSpan
はまだ必要と分かる。D8 は既に P25 で除かれた範囲を保持する。
