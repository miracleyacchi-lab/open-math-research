# U2 第20〜22段　元の命題との同値性と未証明範囲

2027年1月1日（日本時間）。基準は [第19段](../stage19/README.ja.md) の f9e6636d540c5617e8e31b067c2e0a87cd5bf3b3。**無条件の `claudeU2Closed` は未証明。** [型と公理の検査結果](records/U2Audit22.log) と [検査用のソース](lean/U2Audit22.lean) で対象を確認できる。

## 対象と結論

名前空間は `RectangularH3.U2Jan`。第19段の略記 S に依存せず元の左辺を展開し、次の定理を確認した。

```lean
theorem target22 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central21) ∧ secondPort1113 (onBand base finite22)
```

右辺の両方を示せば `target22.mpr ⟨hCentral, hFinite⟩` が原目標を証明する。両命題の証明は残っている。どちらも元の port の階数区間右端・12条件の否定・hard 等を保持する。2区分は `central` とその否定で分けてあり、互いに重ならない。

`base` は `ClaudeU2.after1326 S`。第13段の `after1329` と第14段の探索を参照した。今回再構築した small 系では JoinedClaudeA〜D が利用でき、E 以降の全オブジェクトはそろわなかった。このため第19段で r1326 までを再検査し、より広い範囲を扱った。原目標の左辺は変更していない。`scoped22` は任意の T ⊆ after1267 S に対する同値であり、後続の除外条件を保持したまま併用できる。

## 今回証明した部分

- [第20段](lean/U2Stage20.lean) の `unboundedPort` は、U2 のうち b ≥ 3500 かつ中央域の外側を無条件に閉じる。`pass` は既証明の範囲で GridSpan の証拠を返す。`chooseAny` は条件 `affordable` を満たす任意の整数 j を Bank29.Accept89 に接続する。特に j = 84 を用いて大きい d を落とす。
- [第21段](lean/U2Stage21.lean) の `SmallW.Raw.SharedBB.sevenJan` は Strict 7 b c、b ≥ 205、2b+9 ≤ E ≤ 2b+15 から GridSpan を直接証明する。`sevenUpperJan` は同じ Strict と b 条件、7b < 3E ≤ 7b+15、さらに 2L < c+6 または 3E ≤ 7b+11 の下で同じ結論を与える。従来の SharedBB の証明と Cert.answerBB77001 を用い、第24版 §7 の評価を二つの範囲に分け直した。`sevenEdgeClosed` は第19段 sevenEdge の b ≥ 205 全体を閉じる。`port21` はこれを元の U2 に接続する。
- `onPortObstruction` は a ≥ 12、b ≥ 70、E ≤ 3b の対象について GridSpan の不成立を仮定し、任意の指定された generic 条件の下で実際の最大階数接触データ、p < E を含む ValidPG と、部分空間族に対する厳密不等式を導く。`profile` が Q と長さ k の各循環区間が全空間を張るときの交差次元の条件を証明する。論文の接触データから、これと矛盾する特殊化を構成する過程は残る。
- [第22段](lean/U2Stage22.lean) の `width22` は m = ⌊E/d⌋ として系7.15の式 (36) の二つの天井を m+3 以下と評価する。b−a > 2d+m なら Corr715 が成立してしまうため、残りは b−a ≤ 2d+m < 3d に限られる。
- [独立した型確認](lean/U2Audit22.lean) では、二つの a = 7 の補題と第19段の j の二つの選択を、GridSpan (7,205,509,1016)、(7,205,415,953)、(500,501,240787,249465)、(505,508,246708,255493) で検査した。例の数値条件はカーネルで簡約した。

## 残った二つの範囲

Strict は 4 ≤ a ≤ b < c < (a−1)(b−1)。L = a+b−2、r = ⌈abc/(L+c)⌉、E = ab−r、d = E−L。以下は必要条件の抜粋で、各行のすべてが未解決とは限らない。

1. `central21` は 5 ≤ a ≤ 8、41 ≤ b、L+5 ≤ c、c+6 ≤ 2L、E ≤ 3b、かつ L+b ≤ E または (a = 5 かつ 4b+8 < 5d)。a = 7、b ≥ 205 ならさらに 2b+16 ≤ E、7b+11 < 3E。この区分に b の一律な上限は設けていない。第24版第8章の受け手側の空間を同時に構成して GridSpan に接続する箇所が必要。Duet の 902d869a の補題群は参照したが、この接続を仮定していない。
2. `finite22` は中央域の外側で b ≤ 3499。小さい側の b 上限は a = 5,6,7,8 の順に 97,70,204,89、9 ≤ a ≤ 11 では 69。a ≥ 12 かつ b ≥ 70 の部分では d ≤ 86、b−a ≤ 2d+⌊E/d⌋ < 3d ≤ 258。b ≥ 501 なら 30 ≤ d ≤ 86、2b < 3a、15d < L、1 ≤ d−⌊E/d⌋ ≤ 6 も課す。第24版 §§7.13–7.14 の特殊化と次元評価を用いた矛盾、または別の直接構成が要る。小さい側にも個別の証明が必要。

## 検証と再現

- Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。第19段に記した環境で、まず `bash ../stage19/replay.sh`、続いて `bash replay.sh` を実行する。既存 small 系の依存オブジェクトを含む絶対パスを LEAN_PATH に指定する。[主要な入力の照合値](records/inputs.sha256) は今回使用したバイナリを識別するためのものである。
- 4モジュールごとに厳格コンパイル、leanchecker -v の順に成功した。records/ の .times は日本時間と各終了値、.log は型・公理、.check は再検査記録。監査した結論の公理は propext、Classical.choice、Quot.sound の範囲内。旧依存全体のソースからの再構築や公式 H3 の提出は行っていない。
- [探索用の C++](tools/census21.cpp) は一部の整数条件だけによる上界モデルを数える。固定した a,b,d について階数区間右端を計算した。[CSV](records/census21.csv) の件数は実際の port の未解決件数ではない。Lean からは利用しない。以下の比較で出力一致を確認した。

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all tools/census21.cpp -o /tmp/u2-census
/tmp/u2-census | diff - records/census21.csv
sha256sum -c SHA256SUMS
```
