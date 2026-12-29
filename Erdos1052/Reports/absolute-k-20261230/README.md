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

**主な帰結**　全解での $K$ の有界性を示すには、$W$ だけを一様に抑えれば十分である。$\Omega(2^a+1)$ に事前の上限は要らない。さらに [停止アルゴリズム](new/effective.md) は全域計算可能な関数 $F$ を与え、
$$
 K\le F(D,B_2,2)\le F(W+1,2W,2)
$$
となる。$F$ は二つの上限のもとでの最大値を返す。これは存在と停止の証明で、計算量や実用的な数値上界を与えるものではない。

従って以下は同値である。

1. ユニタリ完全数が有限個である。
2. $K$ に絶対上界がある。
3. $W$ に絶対上界がある。
4. ある固定 $h\ge2$ で $D+B_h$ に絶対上界がある。

有限なら各最大値が存在し、$W\le K$ である。$D\le W+1$ は費用 0 の例外が $3$ のみであること、$B_2\le2W$ は [奇数部分での供給の等式](new/paths.md) から従う。最後の条件から有限性へは下記の無限積の議論を要する。これらの同値性だけからいずれかが真とは結論できない。追加解が 1 個見つかっても、それだけでは有限性の反例にならない。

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

**一般の場合の制約**　$D$ が有界で解が無限個あれば、ある定数 $c>0,C>1$ で、十分大きな全ての区間 $[X,X^C]$ に $c\log_2 X$ 項以上の第 2 種カニンガム鎖が必要になる。さらに同区間に高い 2 進付値を持つ重複底も必要になる。[証明と量化の順序](new/intervals.md) を参照。これらの条件が不可能であるという結論はまだ得ていない。$D$ 自体が無限に増える場合も残る。

## 再現と過去資料

このフォルダを作業ディレクトリとする。検証には Python 3.12、64 ビット Linux、g++、GMP の C++ 開発用ライブラリを使った。以下でバイト列の照合、前回の有限計算、今回の既知解と $D\le6$ の有限計算を順に再実行できる。

~~~sh
python3 audit.py
(cd archive && sha256sum -c SHA256SUMS && python3 verify.py --rerun)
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
