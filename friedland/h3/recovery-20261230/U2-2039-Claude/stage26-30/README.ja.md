# U2 第26〜30段　循環配置による直接証明と欠損の6候補

2027年1月1日（日本時間）。基準は [第23〜25段](../stage23-25/README.ja.md) の cae5d07cab8cc7d699450d764c8811dadb297a9f。無条件の `claudeU2Closed` は未完。

## 元のU2との関係

[第30段](lean/U2Stage30.lean) で次を証明した。[型・公理の検査記録](records/U2Stage30.log) も参照。

```lean
theorem target30 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite30)
```

右辺の両方を証明すると `target30.mpr ⟨hCentral,hFinite⟩` が左辺の証明になる。現時点で二入力は残っている。base は [第19段](../stage19/README.ja.md) で復元した ClaudeU2.after1326 S。元の階数区間の右端、12条件の否定と hard を維持した。FA、FB、FC や H3 本体は仮定していない。

## 直接証明した部分

Strict は 4 ≤ a ≤ b < c < (a−1)(b−1)。L = a+b−2、r = ⌈abc/(L+c)⌉、E = ab−r、d = E−L、m = ⌊E/d⌋ と書く。

`gridExceptSix30` は Strict、L+5 ≤ c、2b < 3a、501 ≤ b、E = L+d、15d < L、E < d² の下で次の集合に E が属さないとき GridSpan a b c r を証明する。b に上限を課していない。Lean では自然数の切り捨てを避けるため、6本の加法の等式で定義した。

**E ∈ {d²−1, d²−2, d²−d−2, d²−d−1, d²−d, d²−d+1}**

- [第26段](lean/U2Stage26.lean) は標点数 j を m+1 または m+2 とし、j²+2 ≤ E+j を確保する。既存の Alias704 の循環配置と Bank29.count30 の偶奇の評価を使い、共有できる分を数える。
- [第27段](lean/U2Stage27.lean) の `cycleGrid27` は m ≥ 27 で m+3 ≤ d の場合などを閉じる。w ≥ 2j で (49)、(50) を使い、小さい w で cycle704 を使う。m+7 ≤ d は既証明の gridMarked で扱う。
- [第28段](lean/U2Stage28.lean) は g = p−w、D = max(0,1+rw−cp) として 11E² ≤ 50r、11E(wd−Lg) ≤ 50D を導き、g = 1、g = 2、g ≥ 3 に分けて評価する。
- [第29段](lean/U2Stage29.lean) の `cycleGrid29` は m+1 ≤ d ≤ m+2、m²+m+2 ≤ E、E+3 ≤ (m+1)d の範囲を j = m+1 で閉じる。前段の評価は w < 2j に用いる。
- [第30段](lean/U2Stage30.lean) の `positions30` で端点を場合分けし、`reduce30` と `finite_iff30` で元の U2 に接続した。[数値例5件](lean/U2Audit30.lean) についても結論を GridSpan の具体的な型で検査した。数値はカーネルで簡約した。[ログ](records/U2Audit30.log) を参照。

## 未証明部分の範囲

1. [central24](../stage23-25/lean/U2Stage24.lean) は 5 ≤ a ≤ 8、41 ≤ b、L+5 ≤ c、c+6 ≤ 2L、E ≤ 3b などを課す。b の一律な上限は得ていない。a = 8、b ≥ 90 に対する実際の部分空間の制約、数値判定だけの限界は [第23〜25段](../stage23-25/README.ja.md) を参照。第24版第8章の同時構成の証明が必要な箇所が残る。
2. finite30 は中央域の外で b ≤ 3499。[第22段](../stage20-22/README.ja.md) の b ≤ 500 の範囲を引き継ぐ。501 ≤ b ≤ 3499 で残り得るのは 12 ≤ a、2b < 3a、15d < L、30 ≤ d ≤ 84、b−a ≤ 2d+m < 3d ≤ 252、m < d ≤ m+2、かつ上の6通りの E に限られる。第24版 §§7.13〜7.14 の特殊化から矛盾を導く経路か、追加の直接構成が必要になる。

これらは必要条件の抜粋である。個別の候補が本当に残ることや GridSpan の不成立を意味しない。

## 計算による確認と再現方法

[探索用 C++](tools/census30.cpp) は整数条件の一部と階数区間右端で候補を数える。501 ≤ b ≤ 3499 の行は前段の 1,197,848 件から 26,696 件となった。[集計](records/census30.csv) と [上記6式の順の内訳](records/detail30.csv) を保存した。これは探索用の上界であり、元の port の未解決件数を確定しない。この集計は Lean の証明に使っていない。

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all tools/census30.cpp -o /tmp/census30
/tmp/census30 >/tmp/census30.csv 2>/tmp/detail30.csv
diff /tmp/census30.csv records/census30.csv
diff /tmp/detail30.csv records/detail30.csv
sha256sum -c SHA256SUMS
```

Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。[第19段の説明](../stage19/README.ja.md) と [旧依存の照合値](../stage20-22/records/inputs.sha256) に従い small 系の環境を用意する。第19段、第20〜22段、第23〜25段の順で各 replay.sh を実行した環境で `bash replay.sh` を実行する。今回の6本は全て厳格コンパイルと leanchecker -v の終了値が0。records/*.times は日本時間。公理を出力した各結論は propext、Classical.choice、Quot.sound の範囲内である。旧依存全体の再ビルドと公式提出は行っていない。
