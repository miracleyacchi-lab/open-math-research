# Uniform anchor 最終 hash の独立レビュー

2026-12-08 JST。担当: literature agent。作者に最終 hash 凍結を確認してから read-only でレビューした。

## 対象と判定

- 原稿: `../residue_receiver_continuation/ANCHOR_UNIFORM_PROOF.md`
- SHA-256: `4980ecaefc422d41b8d68720ce5dbc44237942cf05720748a7e991fd014c8ce1`
- bytes: 9826
- Anchor accepted index SHA-256: `50f8ba732c9c67a13dd13546ddc5d270b515a2dfe29736851539a1ebc42af214`
- Growth accepted index SHA-256: `8101d55ac485222892075960609933412936b377e395850fecb68ae89085a009`

**判定: 記載された fixed-third actual family の全 n,b,E に対する anchor theorem は、指定された有限証明書と記号的成長から正しく従う。数学的 gap は見つからなかった。** 最終 global assembly や原 Friedland 予想までをこの原稿単独で認証していない。

## 1. Exact predicate と dimension count

`s∈{1,2}, n≥2, τ=3+s, b≥2n+s+2, c∈{s+2,s+3,s+4}`。τ full tangents、`p=3n−3` C-only arms、E A-only arms で

\[
D=3bc-\tau(b+c+1)-pc.
\]

固定した C factors は `c=τ−1` の projective frame と `c≥τ` の independent list。A/B factors は自由な actual variables である。この量化を保持している。

D は正である。最小 b,c で `D=sn+(s+1)(s+3)>0`。b または c を増す方向の係数も当該範囲で正。よって floor/ceil thresholds の非負性に暗黙の例外はない。

## 2. 全54 shapes の有限証明書

作者が最終凍結した accepted index の source 108件を hash と照合した。選択 shape は厳密に

\[
(s,n_0,h_0,c)\in\{1,2\}\times\{2,3,4\}\times\{0,1,2\}
\times\{s+2,s+3,s+4\}
\]

の54件で、欠落・重複なし。両 prime の configuration は各 shape で同一。固定した own C factors と own/C-only/probe counts も検査した。

各 shape の E=0, floor(D/3), ceil(D/3)（重複を除く）について、保存された実因子から全 outer-product columns を別実装で再構築した。作者の verifier を import せず、NumPy も使わない scalar modular elimination により **1009側の全144個の指定 minor** を再計算した。全て非零、保存 determinant と一致。minor indices は範囲内で重複なし、minor order は独立に再計算した期待 rank と一致し、raw integer matrix digest も一致した。

厳密な意味は「各 finite actual system に期待 rank 以上の非零整数 minor がある」。一般の dimension-count 上界と合わせて等号になる。無限個の n,b の真偽を54個の sample から推測しているのではない。

初回47 shapesと、同じ明示式で C-only A factors を cubic に変えた7 shapes の区別は index に残る。元の rank drops は generic defect の証明として使用していない。今回それらの失敗全件を別途 rank 再走査したわけではなく、accepted certificates 全件を照合した。

実行記録: `INDEPENDENT_ANCHOR_CHECK.json`。
再現コード: `check_growth_and_anchor_certificates.py`。

## 3. Floor/ceil と全 E

dimension count により初期 conormal は少なくとも D 次元。E−=floor(D/3) で rank が期待値に達しており、各 A-only probe は最大三条件なので、初期 dimension は厳密に D で、最初の E− probes はそれぞれ三条件ずつ独立である。E+=ceil(D/3) の非零 minor は、同じ configuration と probe sequence において残る D mod3 条件を消す。さらに probe を追加すれば飽和を保つ。

したがって全 E に `[D−3E]_+` が従う。ceil だけから floor-prefix の独立性を仮定する誤りはない。

## 4. 成長時の actual Q の共有

`Q_i=(x_i,z_i)` を old/new blocks で共有する。own B factors を old block に支持させたとき、new block へ現れる own full tangent の成分は exactly `x_i⊗B_new⊗z_i`。old A/C arms は old block に残る。new C-only pairs を new block に置くため、列・conormal の直和分解が成立する。

幅6・new pairs9 の成長は

\[
(n,b,p,D)\mapsto(n+3,b+6,p+9,D+3(3c-2\tau)),
\]

幅3・new pairs0 の成長は

\[
(n,b,p,D)\mapsto(n,b+3,p,D+3(3c-\tau)).
\]

原稿の12 accepted growth certificates は別レビューで独立再計算済み。全 counts は perfect なので growth probes を先、anchor probes を最後に並べると、anchor の唯一の端数以外で rank を失わない。

同時性は、共通 own A factors を自由変数に戻した一つの affine parameter space 上で非零 minor polynomials を掛けることで得られる。有限 witness の全 first factors が載っていた conic を以後固定する、という強い主張はしていない。fixed third pattern が base と growth で同一であることは source 実データとも一致した。

## 5. 無限範囲を覆う有限還元

任意の許容 n,b について

\[
n_0=2+((n-2)\bmod3),\quad k=(n-n_0)/3,
\]

\[
H=b-2n-s-2\ge0,\quad h_0=H\bmod3,\quad\ell=(H-h_0)/3
\]

はいずれも指定の有限範囲または非負整数に入る。base 幅 `b0=2n0+s+2+h0` から k 回の幅6成長と ℓ 回の幅3成長を施すと

\[
n_0+3k=n,\quad b_0+6k+3\ell=b,\quad3n_0-3+9k=3n-3.
\]

従って全 n≥2、全 b≥2n+s+2 へ到達する。D の変化はすべて3の倍数で、base の floor/ceil 証明を保持する。この厳密な有限還元が無限族への根拠である。

## 6. Package と scope

証明書再構築コードは sibling directory names を相対的に解決し、作者の source files を変更しない。JSON 内の absolute source paths は実行時記録で、同名の `residue_receiver_continuation/` と `residue_pooling_continuation/` の相対 paths が package 内対応となる。

このレビューは anchor interface のみを対象とする。global C-block allocation、pooling、free blocks の同時性、原 square conjecture への budget はそれぞれ別の証明事項。原稿 §6 がその区別を明示している点を確認した。
