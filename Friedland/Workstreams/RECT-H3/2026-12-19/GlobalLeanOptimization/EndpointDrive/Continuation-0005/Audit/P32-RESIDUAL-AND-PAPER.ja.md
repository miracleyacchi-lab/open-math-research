# P32からの逆算と論文改訂用の残課題

固定起点 6a1abb4539597e6722aa43502bab820c479b5ff5。公開H3の原定義は
https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
にて strict の上端・先に標点を選ぶ量化・Fin (2abc+1) を照合した。提出なし。

`Ends P = ∀ a b c, Strict a b c → P a b c → Cap P a b c →
GridSpan a b c (expected a b c)`。`afterHit P hit = P ∧ Cap P ∧ ¬hit`。
新根は実際に受理した累積同値だけを採る。P32の13枝の正確なガードの原本は
Continuation-2342/Endpoints/RESIDUAL-INTERSECTION.md。下表はそのガードと
元の Strict・現 Scope・現 Cap の共通部分に限る。枝は重なり得る。

| 枝 | 最終消費までに原則残る義務 |
|---|---|
| firstAxes | D2の実残点、SIX_ONE外の原所有ラベルでの階数。右端輸送、既受理D2/Elevenは再利用し旧算術件数を使わない。 |
| largeFirst | AdaptiveBalancedQuota外の不足容量と同じ実配置の全受信先階数。 |
| smallWide | a=13〜24の実周期配送と元の接列。a≥25用V.6をそのまま流用しない。 |
| early | G8実共有橋の全悪分岐厳密次元差と、G2の同じraw例外回避からの全射。 |
| smallDeficit | BAND固定下三角の全称化と範囲外のHIGHER/FIVECORE/POLES実幾何。D7/D8/D9は既除外。 |
| smallLower | §7.76–84の同一ラベルの実占有と費用、実接列のrank。 |
| smallUpper34 | 35未満の補正残余で実rank。一様算術合格は代替しない。 |
| smallUpper35 | 35以上64以下の補正と全受信先共通配置。34側から境界を推論しない。 |
| outer | 共通群パラメータの全受信先での実配置、費用と階数。 |
| braid | 交差セルを二重計上せず、原ロスターの行割当を一つの配置に同時実現。 |
| projective | 同一点の実記録・商・接触費用と元のGridSpan。 |
| centered | 既受理ゲートの外だけ。G29 60組の各実行列を同じraw標点へ帰す。Plan.paintは容量と実配置で同一対象。 |
| upper47 | 117型のうち現Scopeに残るものについて、同一raw記録とrankを元のGridSpanへ。 |

## 改訂チャット向けの数学的依頼（本研究ブランチに記録するだけ）
1. 第22版 §8.52・式(81)、V.6補題続、V.8–9（`src21/proof.tex`,
   `src22/h.tex`, `src22/wopt.cpp`）：
   原差分 `C_i-C_(i-1)=S_i-Z'_(i+2)` から実数の分数部分を払った
   符号付き差分を得る。 `m=R/a`（整数商）、`D=2*m-b`、
   `h=R%a`、`A=m+D,Q=b-1,Z=m+t-2*D+a-3` を実ラベル上で固定。
   `p` は実 `C_i` の最小位置。平行移動を消した
   `a*C'_i ≤ W(raw p)-W(raw i)+4*a` と
   `2*∑ W(raw i)=a*(A+Q+Z)*(a-gcd(a,h))` が正確な入口。
   剰余を全a個で平均する包絡と、実軌道のgcd平均は別。
   係数の非負性、支配される全剰余の範囲、符号付き上界を保つ。
2. 剰余上界が `2*D*(D-a)` より小さいことから得られるのは、禁止されない
   シフトの存在だけ。V.6第五判定の他の全容量条件、割当の整数保存と
   §8.18の原raw・全受信先同一rank・接列復帰を供給して初めて
   `Strict a b c → FifthAccepted a b c → GridSpan a b c (expected a b c)`
   が使える。仮の FifthAccepted に目的の階数を埋め込まない。
3. 減らすべき対象は第22版V.9の詳細 2,567,068 のうち真に現在の残存に
   交わるもの。これは現Scopeの確定件数ではない。まず同一hの証明書で
   葉全域を覆い、健全性と物理出口の両方が通った範囲だけを数える。
   実測前に削減件数や全件完了を約束しない。版23以降の本文と対応ソースの
   組は今回のタイトル検索では確認できず、版22の原資料を使用。
