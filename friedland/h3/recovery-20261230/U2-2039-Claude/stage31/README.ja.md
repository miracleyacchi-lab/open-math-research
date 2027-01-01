# 第31段　U2の元の除外条件を使った3候補への縮小

2027年1月1日（日本時間）。基準は[第26〜30段](../stage26-30/README.ja.md)の 53d6ae8e4861cf26ff8118e2b9c2d7bf2c5594ff。**U2 全体は未証明**。今回の証明は [U2Stage31.lean](lean/U2Stage31.lean)、型と公理は [U2Stage31.log](records/U2Stage31.log) にある。

## 結論

```lean
theorem target31 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite31)
```

L = a+b−2、r = ⌈abc/(L+c)⌉、E = ab−r、d = E−L、m = ⌊E/d⌋ とする。中央域外の 501 ≤ b ≤ 3499 で残り得る E は最大3通り。各式で L が定まるので、d と b が決まれば a = E−d−b+2 も定まる。階数区間の右端に限定する条件も引き継いだ。

| E | m | E mod d | 追加の必要条件 |
|---|---|---|---|
| d²−1 | d−1 | d−1 | |
| d²−d−1 | d−2 | d−1 | |
| d²−d−2 | d−2 | d−2 | E < 2b なら d は奇数 |

30 ≤ d ≤ 84、b−a ≤ 2d+m < 3d、2b < 3a、15d < L は[第30段](../stage26-30/lean/U2Stage30.lean)以前の結果を引き継ぐ。表は算術的な必要条件である。ここに載る全ての組が元の対象になるとは限らない。

## 証明の接続

- `exclude31` は S から region1062、wider1074、borderCovered49、edge の否定を取り出す。small 系の実際の定義を使った。
- `slots31` は d(d−1) ≤ E < d² なら E = d²−1 を示す。E ≥ 2b は region1062 を使う。E < 2b なら m = d−1。余りが 0、1 の場合は edge、それ以外で余りが m 未満なら borderCovered49 の k = 0 を使う。
- `odd31` は E = d²−d−2、E < 2b で d が偶数なら 2 が d と E の両方を割るため、wider1074 に該当することを示す。
- `select31` から `reduce31`、`finite_iff31`、`target31` の順につないだ。第30段の6候補中3つは既存条件で除外された。一般の Strict でこれら3つの GridSpan を新たに直接証明したという主張はしていない。
- `target31.mpr ⟨hCentral,hFinite⟩` が原目標の証明になる。中央域の [central24](../stage23-25/README.ja.md) と有限部分の finite31 はいずれも未証明。前者は 5 ≤ a ≤ 8 で b の一律な上限を得ていない。後者は b ≤ 500 の既存部分と上の3候補を含む。FA、FB、FC や H3 本体は仮定していない。

## 検査

第30段までの環境で `bash replay.sh` を実行する。Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。厳格コンパイルと leanchecker -v はともに終了値 0。対象定理の公理は propext、Classical.choice、Quot.sound のみ。旧依存全体の再コンパイルと公式提出は行っていない。

[探索プログラム](tools/census31.cpp) は第30段と同じ上界モデルに今回の条件を加えた。501 ≤ b ≤ 3499 の探索候補は 26,696 件から 11,857 件となる。[全体集計](records/census31.csv) と [第30段の6式の順の内訳](records/detail31.csv) を保存した。実際の未解決件数は不明。この計算は Lean から使っていない。

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all tools/census31.cpp -o /tmp/census31
/tmp/census31 >/tmp/census31.csv 2>/tmp/detail31.csv
diff /tmp/census31.csv records/census31.csv
diff /tmp/detail31.csv records/detail31.csv
sha256sum -c SHA256SUMS
```
