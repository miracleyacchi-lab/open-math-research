# (25,76,157;1166) の原P37 Scope∧Cap / 14:19

受理済み: Centered157ExactCap1419.lean。元と定義的に同形の PointCap /
PointAfterHit（別名、元を上書きしない）で、任意の actual Hit 列に対して
Strict とは独立に
  PointCuts P hits 25 76 157 ∧ PointCap (PointCuts P hits) 25 76 157
  ↔ P 25 76 157 ∧ ∀ H ∈ hits, ¬ H 25 76 157
を証明。R(158)≠R(157) は13:28の受理票をそのまま使用。
順方向も検証したので、どれか一つの原Hitが真なら生存できない。
逆方向は絶対rank breakで各祖先Capを再供給する。
一般に child Cap→ancestor Cap は偽。実例 (13,36,359) では
R(359)=R(360)、次点だけ除外した naive scope のCapは成立するが、
元Capは偽で正しい afterHit に所属しない。形式化済み。

厳格3.009秒／2,566,036 KiB、監査1.685秒／2,544,940 KiB、
独立K2.912秒／2,244,680 KiB、許容標準3公理のみ。
全SHAは Centered157ExactCap1419.accepted。
既受理の13:28数値証拠と13:52の58強化ガード証拠は再計算しない。

## 元58述語を実消費する有限経路（未起動）
- CENTERED-157-P37-ORDERED-CONTRACT.tsv は原Hitの順序、必要条件、
  原式の反証理由を保存。stage-original-p37-1419.py はそこから
  Centered157OriginalP37Live1419.lean を再生成する。
- 元 root import は OfficialD2AfterG290203 のみ（定義的に同形な
  P38ScopeInterfaceRelink をimportしない）。一つずつ元の predicate から
  必要条件を出し、元58個の ordered PointCuts の全体と
  scopeAfterG29D2425660203 の defeq を rfl で実チェックする。
  検証されれば紛れのない有限 Scope∧Cap iff と原P37 live が得られる。
- 既存原バイナリheaderの最新 walk（P37-SELECTED.tsv）と単一の元研究
  .olean ディレクトリを使用。queue-original-p37-1419.py は元 root SHA、
  選択バイト、到達辺、全standard境界、研究shadow、alternate namespace、
  既受理3receiptを検査する。未解決なら必ず終了3、キュー投入しない。
  内容の仮定や数学的未証明と混同しない。
- 使い方: python queue-original-p37-1419.py SELECTED EXACT_OBJ STANDARD_PATH
  すべて通った時のみ同じ引数へ --submit --dispatcher を付けて共有
  dispatcherへ1件投入する。スクリプトはLeanを直接実行しない。
- 現在のデモ preflight は1237時点のmanifestを1140 cold snapshotに
  当てた結果であり、14:19原先端の最新件数ではない。
  （PREFLIGHT-1237-IN-COLD1140.*、到達1575、51問題、未投入）
  元最終 import が復元されていないので158同順位の仮定などを加えず停止。

いずれの結果も、元GridSpanそのものの新受理でも新公式cutでもない。
13葉のA–Eは P37-EXACT-13-LEAVES-AE.ja.md。
