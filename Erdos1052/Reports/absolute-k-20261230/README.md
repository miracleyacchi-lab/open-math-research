# Erdős #1052　奇数成分の分解と $K$ の上界

**2026 年 12 月 30 日。原問題の一般の有限性は未証明。**　ここで述べる結果は紙上の証明案と整数計算による証明であり、第三者査読や Lean による認証を受けていない。新規性の優先権は主張しない。元の研究台帳にある特定の H2 分岐を一般の仮定として使わない。

## 何が分かれば原問題が解けるか

$d\mid n$ と $\gcd(d,n/d)=1$ を満たす正の $d$ の総和を $\sigma^*(n)$ とする。問題は $\sigma^*(n)=2n$ の正整数解が有限個かどうかである。解は偶数であり、
$$
 n=2^a\prod_{q\in P}q^{e_q},\qquad
 (2^a+1)\prod_{q\in P}(q^{e_q}+1)=2n
$$
と書ける。$P$ は相異なる奇素数の集合、$r=|P|$、$\Omega$ は重複込み、$\omega$ は異なる素因数の個数である。次の記号を使う。
$$
\begin{aligned}
 K&=\Omega(n)-2\omega(n)+3,\\
 W&=\sum_{q\in P}(\Omega(q^{e_q}+1)-2)=K-\Omega(2^a+1),\\
 D&=\#\{q\in P:q^{e_q}+1\text{ が奇素数の 2 倍でない}\},\\
 B_h&=\#\{q\in P:e_q\ge2,\ v_2(q+1)>h\}\qquad(h\ge2).
\end{aligned}
$$
$K$ と $W$ の恒等式は上の積の $\Omega$ を比較したもので、$W\ge0$ である。$q^{e_q}+1$ が 2 と奇素数との積なら、底 $q$ からその奇素数へ辺を引く。この有向グラフには $D$ 本の経路がある。

**今回の主な帰結**　[固定した $D$ のみから全解を列挙して停止する証明](new/fixed-D.md) を追加した。従って、全域計算可能な非減少関数 $G$ を、$D\le A$ における $K$ の最大値 $G(A)$（空なら 0）として取ることができる。
$$
 K\le G(D)\le G(W+1).
$$
これは全解での $D$ の上界を与えてはいない。以前の [停止アルゴリズム](new/effective.md) では $D$ と $B_h$ の両方を制限した。今回の証明は 2 進近似と、[有効部分空間定理の明示的な高さ評価](new/adic.md) を追加の入力とする。この入力を使わない場合にも、以前の $K\le F(D,B_2,2)\le F(W+1,2W,2)$ という結論はそのまま残る。

**さらに、$D$ が増加する場合にも有効な条件**　[始点の一部だけを使う証明](new/local.md) で、$K\le G_*(Z)$ を得た。$G_*$ も全域計算可能である。$S$ は始点の集合、$v=1+\lceil\log_2\lceil\log_2(4+D)\rceil\rceil$ として、
$
 \begin{split}
 c(q)&=\#\{p\in P:e_p=1,\ q\mid p+1\},\\
 Z&=\#\{q\in S:q^{e_q}\le v\}
   +\left\lceil\sum_{\substack{q\in S,\ q\le2^{v^2}\\ c(q)>2^{\,2^{\lfloor\sqrt{\log_2 q}\rfloor}}}}\frac1q\right\rceil .
 \end{split}
$
第 1 項は完全素冪の値で数え、第 2 項は非常に多くの供給を受ける底に限って逆数を足す。既知の 5 解の $Z$ は小さい順に $1,0,0,0,1$。全解で $Z\le1$ とは分かっていない。

[同ノート第 7 節](new/local.md) では、始点を指数 1 とそれ以外に分けて個別の閾値を使い、さらに小さい変数 $Z_1\le Z$ に対して $K\le G_1(Z_1)$ を得た。和の項で供給元に数えるのは、指数 1 の始点だけでよい。

従って以下は同値である。

1. ユニタリ完全数が有限個である。
2. $K$ に絶対上界がある。
3. $W$ に絶対上界がある。
4. ある固定 $h\ge2$ で $D+B_h$ に絶対上界がある。
5. $D$ に絶対上界がある。
6. $Z$ に絶対上界がある。
7. **$Z_1$ に絶対上界がある。**

有限なら各最大値が存在し、$W\le K$ である。$D\le W+1$ は費用 0 の例外が $3$ のみであること、$B_2\le2W$ は [奇数部分での供給の等式](new/paths.md) から従う。5 から 1 への推論には無限経路の積を使う。6、7 から 1 にはこれに加え、篩の上界で大きい成分の寄与を抑える。これらの同値性だけからいずれかが真とは結論できない。追加解が 1 個見つかっても、それだけでは有限性の反例にならない。

## 証明の依存関係

| ファイル | 内容 |
|---|---|
| [経路の補題](new/paths.md) | 辺の単射性、奇数部分の収支、$2^a+1$ の相異なる素因数の個数と重複指数の積の評価 |
| [閉路の分類](new/cycles.md) | 唯一の閉路は成分 $9,5$。$D$ だけを固定しても逆数和の一様な尾部評価が得られる |
| [極限への移行](new/rays.md) | $D,B_h$ 有界の無限解族から、有限本の無限経路の積が有理数となることを導く |
| [無限積の超越性](new/return.md) | 指数や鎖長が変動しても、上の経路の積は超越数。極限の各列で時刻ごとの多項式関係を記録し、同じ関係に戻る区間を用いる |
| [因子の補題](new/divisor.md) | 一定の有理関数等式を仮定すると、零点の像から無限個の異なる素因子が生じる矛盾 |
| [停止アルゴリズム](new/effective.md) | 有限性からさらに進み、任意の固定した上限のもとで全解を計算できることを証明 |
| [平均条件への拡張](new/average.md) | 個々の高い付値の個数に上限を置く条件を、各経路の初期部分での和の条件まで弱める |
| [変動係数での拡張](new/moving.md) | $D$ 有界の無限解族があれば固定された同じ指数で $2^{v_2(q+1)}\ge q^\epsilon$ となる底が同時に任意多数現れる必要がある |
| [長い鎖の出現範囲](new/intervals.md) | 極限の経路の積が有理数なら、長い鎖が一定の時間間隔以内に現れる |
| [2 進逆算](new/adic.md) | Hensel の補題と有効部分空間定理を用いて、手前の底を少ない項の和で厳密に表示 |
| [項数の増大](new/growth.md) | 二項展開の係数比較により、少ない項での表示の繰り返しを排除 |
| [固定した D のみでの有限性](new/fixed-D.md) | 長い鎖の出現時刻の密度が 0 になることから矛盾を得て停止を証明 |
| [始点に対する局所条件](new/local.md) | 篩を使った尾部の評価、$Z$ 有界での停止、[有限例の検算](new/local_check.log) |
| [指数 1 の始点](new/ordinary.md) | 重複底と後続の一様上界、[始点 2 個までの検査](new/ordinary_two.log)、[3 で割れない場合](new/ordinary.log) |
| [二次写像に対する別証明](new/mahler.md) | 変動しない特別な場合。一般の証明はこの別証明にも軌道の分類定理にも依存しない |
| [明示的上界](new/sharper.md) と [付値別の改良](new/profile.md) | 全解で $L=4K4^K$ として $\log_2 n\le L(L+2)$。従来の $8K6^K$ を改良。$n$ に対して読むと $K$ の下限になる |
| [2 経路以下](new/two-paths.md) | $D\le2$ の解析的評価と $a\le6$ の直接検査 |
| [最小の底に基づく探索](new/search.md) | 経路の最小素数を先に選び、指数を上から制限せずに列挙する |

## 既知の解との照合

| $n$ | $a$ | $r$ | $D$ | $B_2$ | $W$ | $K$ |
|---|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 1 | 1 | 0 | 0 | 1 |
| 60 | 2 | 2 | 1 | 0 | 0 | 1 |
| 90 | 1 | 2 | 0 | 0 | 0 | 1 |
| 87360 | 6 | 4 | 2 | 0 | 1 | 3 |
| 146361946186458562560000 | 18 | 11 | 6 | 0 | 7 | 11 |

[前回の研究ノート](archive/Erdos1052_20261230.md) には $r\le11$ の全分類、$3\nmid n$ のときの $r\ge3001,\ a\ge3000,\ n>10^{13752}$ と供給元が複数ある奇素数が 21 個以上という下限、経路の逆数和の評価を収めた。前回記載した上界のうち定理 C は今回改良した。変数の文字は各節で定義し直す。

**経路による分類**　$D\le5$ の範囲では小さい方から 4 個の解に限られ、その全てで $K\le3$ である。$D=0$ は閉路の証明で、$1\le D\le5$ は $r\le11$ の分類と、$r\ge12$ における [Python 版](new/paths_check.log)、[C++ 版](new/paths_cpp.log) の追加解 0 で確かめた。$D=5$ は小素数の一部の条件を外した [別走査](new/crosscheck/) も一致した。これらの探索は、解の大きさや $K$ を有限範囲に制限することなく行った。

**$D=6$ の追加計算**　$r\ge12$ について [全 6 区分](new/paths_range.log) が完走し、追加解は 0 個であった。深さ 6 の分割点は各回 23,031 個。共通部分も含めて 126,286,827 節点を検査した。最も重い区分は [別の分割](new/crosscheck/README.md) でも検算した。従って $D\le6$ の範囲は上表の 5 個で尽き、$K\le11$ であり等号例がある。さらに $W\le5$ なら $D\le6$、かつ第 5 の解では $W=7$ なので初めの 4 個に限られる。追加解には $r\ge12,\ D\ge7,\ W\ge6$ が同時に必要である。

**指数 1 の始点による分類**　[計算機併用証明](new/ordinary.md) は、無限経路の議論に依存しない。$S_1=\{q\in S:e_q=1\}$、$s=|S_1|$ とする。$s\le1$ の全解は $6,60,90$ で $K=1$。$s=2$ で追加解があれば、$S_1$ は $\{5,13\}$ または $\{3,73\}$ に限られる。後者には 12 個の奇数成分が同時に必要である。$3\nmid n$ の場合には $s\ge2001$、従って $D\ge2001,\ W\ge2001,\ K\ge2002$ が必要である。

**残る場合**　今回の論証によると、相異なる解を無限に取れる場合には、どの並べ方でも $Z_1\to\infty$、$Z\to\infty$、従って $D\to\infty$ となる。各 $A$ に対し、十分大きな解には $\log(4+D)$ のある固定冪以下に $A$ 個を超える始点が必要になる。その冪は $A$ に依存する。$D$ が増加する場合には、極限に現れる経路の本数が有限とは限らず、有限本の経路上の密度 0 の和を使った結論を適用できない。

## 再現と過去資料

このフォルダを作業ディレクトリとする。検証には Python 3.12、64 ビット Linux、g++、GMP の C++ 開発用ライブラリを使った。以下でバイト列の照合、前回の有限計算、今回の既知解と $D\le6$ の有限計算を順に再実行できる。

~~~sh
python3 audit.py
(cd archive && sha256sum -c SHA256SUMS && python3 verify.py --rerun)
python3 new/local_check.py | diff -u new/local_check.log -
python3 -B new/ordinary.py | diff -u new/ordinary.log -
python3 -B new/ordinary_two.py | diff -u new/ordinary_two.log -
sh new/replay.sh
sh new/replay6.sh
~~~

- [前回の原本](original/Erdos1052_20261230_verification.zip) および [展開済みの全 16 ファイル](archive/) を保存した。検証時に引用資料を別途ダウンロードする必要はない。
- [照合リスト](archive/inputs.txt) にある 38 個の ZIP は [history](history/) に原本を収録した。リスト中の旧台帳ハッシュは [更新前の版](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Erdos1052/LEDGER.md) に対応する。
- 追加の旧資料 299 件は [sources](sources/) の 13 個の ZIP に元のファイル名で収録した。[索引](sources/INDEX.tsv) に格納先、元の名前、バイト数と SHA-256 がある。元の ZIP をさらに収めた場合もある。
- 旧同期・復旧用 ZIP 20 件は [recovery](recovery/) に tar.xz の連結用分割片として収録した。下記で元の ZIP を復元し、全件を照合できる。復旧用データの適用や過去のスクリプトの実行は行わない。
- 保存対象は今回取得できた、タイトルに Erdos1052 を含む過去の研究ファイルと今回の成果。保管した旧版の数学的主張には検討途中のものもある。内容の保存・ハッシュ照合と、証明や実行結果の検査は区別している。

~~~sh
mkdir -p restored
cat recovery/E1052-backups.tar.xz.* | tar -xJf - -C restored
(cd restored && sha256sum -c ../recovery/SHA256SUMS)
~~~

## 参照文献と位置づけ

- [問題の formal-conjectures での定式化](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) と [研究レビュー](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E1052)。Zhou の否認された証明には依存しない。
- [@lania980 のノート](https://gist.github.com/lania980/9a48976afd8a1b3933863102d2422960) の $K$、$\Omega$ の恒等式および有界 $K$ の有限性を出発点とした。今回の $W$ 有界での停止証明は、同ノートの有限探索結果を仮定しない。
- [Wall (1988)](https://www.fq.math.ca/Scanned/26-4/wall.pdf)、[Graham (1989)](https://www.fq.math.ca/Scanned/27-5/graham.pdf)、[Maciejewski 訂正版](https://certxiv.org/abs/certxiv%3A2611.00005) などの適用範囲は [前回の文献整理](archive/Erdos1052_20261230.md) を参照。
- 無限積の主証明の代数的背景は [Hilbert の基底定理](https://stacks.math.columbia.edu/tag/00FM)、[正規化](https://stacks.math.columbia.edu/tag/035E)、[Chevalley の定理](https://stacks.math.columbia.edu/tag/054K)、[Weil 因子](https://stacks.math.columbia.edu/tag/0BE0)、[離散付値環](https://stacks.math.columbia.edu/tag/00PD) を参照。
