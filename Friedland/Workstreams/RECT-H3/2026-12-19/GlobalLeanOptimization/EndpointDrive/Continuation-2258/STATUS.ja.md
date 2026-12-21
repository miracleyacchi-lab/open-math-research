# 長方形H3 Lean 継続 2026-12-21 22:58 JST

開始研究SHA 29577c5578e578cc05ca1ce9b8e746d038e61f20。P25・D8の無条件定理と既受理証拠、第4版・統合稿・第18版を変更せず、P25を実際に消費した。公式提出・PRなし。最終 H3Exact は未証明。

## 新しい累積公式除外

正規の連鎖は P25（D8）→ P26（適応予備枠）→ P27（第二欠損）→ P28（整数余裕）。
最新根：
    RectangularH3.Backwards107.official_after_adaptive_remainder_2258 :
      H3Exact ↔ Ends scopeAfterAdaptiveRemainder2258

|段|正確な公式同値|検証 秒（strict / 独立）、ピークKiB|
|---|---|---|
|P26|RectangularH3.Backwards107.official_after_adaptive_balanced_quota_2258 : H3Exact ↔ Ends scopeAfterAdaptiveBalanced2258|7.436 / 1.837、3,178,032 / 2,726,824|
|P27|RectangularH3.Backwards107.official_after_adaptive_second_2258 : H3Exact ↔ Ends scopeAfterAdaptiveSecond2258|5.282 / 2.037、3,170,596 / 2,726,648|
|P28|RectangularH3.Backwards107.official_after_adaptive_remainder_2258 : H3Exact ↔ Ends scopeAfterAdaptiveRemainder2258|4.875 / 2.133、3,171,652 / 2,726,784|

すべて propext, Classical.choice, Quot.sound のみ。待機は別（P27公式は83.640秒・保持7.435秒、P28公式は55.499秒・保持7.112秒）。リテラルの各証跡は Endpoints/STATUS.md と Quotas/Replay/ADAPTIVE-QUOTA.ja.md。最新根source/olean/logは Endpoints/log/OfficialAdaptiveRemainder2258.accepted を参照。

- P26: 旧固定パッドを実際の受信先別余容量で再配分。m=⌊b/2⌋、U=⌊5m/2⌋、σは実余り、各Xは第三軸の実必要数。点ごとに X⁺≤U、σ≤Σ(U−X⁺) からパッドを構成し、固定M・各行の下限・実配送を保つ。幾何条件は全て保持。旧パッドでは不成立でP25-liveだった (235,696,933) で GridSpan 235 696 933 81956。
- P27: f=deficit−L=2。5≤a、a+b奇数、9≤⌊(a+b)/2⌋、⌊(a+b)/2⌋+2≤b の実奇数構成、又は 13≤a かつ (R−c)(L%2)≤R L−E c の自然数整数余裕。旧半幅2E≤3bを必要としない。P26-liveの (13,16,166) と (13,15,155) は GridSpan 13 16 166 179 / GridSpan 13 15 155 167。
- P28: f=E−L、3≤f、2f≤L、(R−c)(L%f)≤R L−E c。旧a≥13、f≤9、2E≤3bは元の AxisGraph.strict_remainder の仮定ではない。P27-liveの f=10 の (14,18,159) は GridSpan 14 18 159 212。BANDおよびG29はなおP28で生存。

いずれも一般Hitの消費であり、4例は非空性の検証。P28は任意許容端点の証明ではない。公式残存の範囲は Audit/RESIDUAL-MAP.ja.md。

## 新経路・検証の区別
- G29新60組: 608ラベル、25所有者・25受信先の真正な整数割当、最大組長24、送達1000対必要965、最大荷重7、余容量最小16。元ラベル配置、組支持の注入、通常補完の単射割当、F_iを保つY調整をLeanで検証。Cyclicの8モジュールは純strict22.249秒・独立30.322秒。具体的な元接列の差、射影後(54)、全傾き共通ηガード、η=0で一受信先だけ残る和、固定ピボット余因子による実核、および存在輸送を検証。全て一つの原raw Y/Zでの25受信先の階数と、同じ元の除去頭部を供給する最終証人は未構成。無条件GridSpan・G29公式除外なし。旧1192正式、1224生成、34/38を保存し、この比較回は旧テープを再開しなかった。次の具体型は Cyclic/RESUME.ja.md と G29/LOCAL_TO_GLOBAL.md。
- 一般G9: 原物理中心の読戻しから次ドナーを合成。ブロックごとに無関係な過去ラベルを選択から外し、原ロスターを保持した有限有理チャートの全ブロック被覆を受理。実残余の枝・局所ランク・スロット数を結ぶ。同じ共有橋を一度だけ課金したG8の大域厳密次元差、その原標点でのG2 hzeroは未供給。一般GridSpanと公式除外なし。
- 小欠損: 共有腕の商での独立性、同一raw対変数上のGale周期の輸送を受理。V19 7.12(II) の大きな欠損枝は従来の静的HIGHERの仮定を満たさず、可動法線・実開条件を仮定のまま置換しない。M.2代替では既存固定H自体に対して別Γ数値候補を再利用し、私有0の最終行30成分のみS3.254/K3.898秒で独立検証。残りの私有、Q*T、20次の同一残余、元GridSpanは未証明。必要積3135と物理係数への読戻し・最終合成を含めた工数が短いと実証されないため、BAND固定経路を止めない。
- 第19版PDF・ソース実取得。V.4の幅一順序対削減とV.6の矩形整数判定を原文・実コードで分離。旧大域カタログを最新のLean残存数としない。G29のV19一点判定の真を数値で再現したが、8.18の物理階数を供給しない。Audit/V19-DEPENDENCIES.ja.md。

## 資源・証跡
Lean4.33.1、-j1 -M3350、warningAsError、厳格22秒、独立17秒、単一共有ロック、4,450,000 KiB床。合格表は ACCEPTANCE.tsv にソース・受理オブジェクト・生strict/kernelログ・SHA-256を保存。途中のlinter/資源失敗、ソースのみ・外部数値は範囲定理として数えない。待ちイベントの和は壁時計ではない。各アーカイブは数値順の .partNN がある場合に連結して ARCHIVE-SHA256SUMS の元ファイルへ戻す。

## 固定BANDの凍結位置
行0–87を共通Uで完全結合（必要三角3916成分）。行88–89は印0–5の必要120成分まで合格、したがって下三角4036/7260、残3224。全幅70行、物理係数9600/14400（1080追加）。次は行88–89の印6–11と共通U結合。積と実係数 Entry の今回の純時間は厳格121.716秒、独立131.484秒、ピーク3,220,892／2,759,928 KiB。待機と行結合は含まない。最終の9群の消費ソースは生成のみ、GridSpanや公式除外ではない。詳細は BAND/STATUS.ja.md と実ログ。
