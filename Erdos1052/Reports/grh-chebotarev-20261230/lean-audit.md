# 公開 Lean 証明から数体の GRH まで

2026 年 12 月 30 日。ここで確認したのは公開ソースの一部、定理型、証明中での使用箇所と局所因子の数学的な意味である。以下の応用は数体の Dedekind ゼータ関数に対する GRH を仮定して記す。

## 版と検査の区別

[MIT の Andrew V. Sutherland による独立検証](https://math.mit.edu/~drew/gln/) が指定した [constantterm/gln の固定版](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) を使用した。MIT 表示の最終更新は 2026-12-29 15:31 UTC（日本時間 12 月 30 日 00:31）。その時点で 8 検査のうち 5 件通過、comparator 1 件実行中、con-ron の 2 件はサイズのため判定なし。判定なしを否定や成功とみなさない。MIT は定理が意図した数学的主張を表すかどうかを別問題として明記している。

- [Challenge.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean) は問題文側で、証明が `sorry` の箇所がある。比較対象のソリューションは `Results.All` である。
- 取得した 17 ファイルは GitHub が返す Git オブジェクト ID と照合した。[上流のハッシュ一覧](upstream.sha256) のうち `Challenge.lean` と `comparator.json` の SHA-256 は MIT の公表値とも一致。比較対象名 3,858 件、許可公理は `propext`、`Quot.sound`、`Classical.choice` である。これは設定ファイルの内容である。
- [検査スクリプト](check_source.py) と [実行ログ](source.log) は対象に選んだ定理型 2 個と定義 2 個を空白正規化後に照合し、証明の使用箇所を検査する。新規の [Extract.lean](Extract.lean) は定理射影と自明表現への特殊化を試すための草稿である。
- 手元の環境には Lean と Lake がなく、利用可能メモリは約 9 GiB。上流は Lean 4.34.1、Mathlib v4.34.1、約 1,816 万行で、MIT の comparator 内では二つのカーネルのメモリ使用量が各々 100 GB を超えた。本作業では全依存のビルド、Lean カーネル検証、新規ファイルのコンパイルを実施していない。上流の数学的正当性全体を保証しない。

## どの結論を使うか

[Results/Main.lean の 132–137 行](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L132-L137) の `Results.riemann_hypothesis_standard_and_pairs` の最後の成分は Mathlib の通常の `RiemannHypothesis` である。これは [GaussianFoundations.Main.riemann](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean#L9) を使う。これだけでは補助数体ごとの仮定は満たされない。

[同 208–209 行](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L208-L209) の `Results.artin_type_implies_artin.1.1` から `Artin.Correspondence` を取る。[Statement.lean 56–74 行](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/GaloisRepresentations/Artin/Statement.lean#L56-L74) の右結合した連言の第 6 成分は `ArtinConjectureAndRiemannHypothesis`。ここで使うのはその後半である。

[Artin/Main.lean 11–18 行](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/GaloisRepresentations/Artin/Main.lean#L11-L18) の証明は `lFunction` をこの位置に入れる。[Conductor.lean 317–344 行](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/GaloisRepresentations/Artin/Conductor.lean#L317-L344) では対応する保型対象を選び、不変部分空間の次元で極の重複度を書き、`po k A c.unitary` から関数と零点回避を得る。331 行で全有限素点の局所因子を同定し、340 行で Euler 積を書き換え、342 行で対象の連言に渡す。これに必要な `GrandRiemannWithPoles` 等の証明の全依存をたどったわけではない。

## 自明表現の局所因子の照合

以下の行は固定版の `Challenge.lean` に対応する。

1. 1008–1010 行の `Fld` は $\overline{\mathbb Q}$ の中間体である。任意の数体 $F$ を埋め込んだ像でよい。9799、9989 行において $n=1$、絶対 Galois 群上の定値 $1$ の表現を取る。ユニタリ性は直ちに成立し、有限拡大の条件は $N=F$ でよい。22632 行の大域不変空間は全空間で次元 1。
2. 34、5997 行の有限素点は整数環の高さ 1 の素イデアル。1516 行でその上の素イデアルを取り、1103 行の `qq` は収縮した素イデアルによる剰余体の位数 $Nv$ である。
3. 22663–22670 行の制限は自明でモノドロミーは 0。1234–1241 行の `invN` も全空間。ここで `Fr` は部分群の外で 0 を返すので、引数が部分群に属することを確認する必要がある。1018、1127、1131、1141 行の定義では剰余体 Frobenius の持ち上げが存在すれば、その逆元は生成される部分群に属する。各有限 Galois 拡大で分解群から剰余体の Galois 群への全射により持ち上げを選べる。有限個の条件は合成体上で同時に満たせるため、絶対 Galois 群のコンパクト性で全体にも存在する。[実際の証明の 352–361 行](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/GaloisRepresentations/Artin/Conductor.lean#L352-L361) でも `weil.phi` の第 1 成分で所属を、第 2 成分中の等式でノルムを使っている。
4. 以上より `Fr` は 1 で、1157、1241 行の制限行列式は $1-(Nv)^{-s}$。22706–22714 行の後半は、ある整関数 $f$ について
   $$
    f(s)\ne0\quad(\Re s>1/2),\qquad
    \prod_v (1-(Nv)^{-s})^{-1}=\frac{f(s)}{s-1}\quad(\Re s>1)
   $$
   を与える。絶対収束域で $f(s)=(s-1)\zeta_F(s)$。解析接続の一意性と通常の Dedekind ゼータの関数等式により、非自明零点の実部は $1/2$ となる。局所因子からこの結論までの議論は紙上での照合である。

## 有効定数

`Challenge.lean` の 19933 行 `PrimeSum` は $O(\sqrt{x}\log^2 x)$ の形で、25425、33197 行の `Chebotarev` は分布を述べる。この記述だけから変動する数体に一様な数値定数を読み取ることはできない。そこで [Grenié–Molteni, Corollary 1.2](https://arxiv.org/pdf/1709.07609#page=3) を [別の入力として適用する](density.md)。

## 再現

固定版のソースディレクトリを引数に `python3 -B check_source.py /path/to/gln` を実行する。ビルド済みの同版のルートで `lake env lean /path/to/Extract.lean` を実行すれば射影の試験ができる。後者は今回の実行記録には含まれない。
