# Pooling / growth 最終 hash の独立レビュー

2026-12-08 JST。担当: literature agent。対象原稿・元証明書は read-only。追加 parameter search は実施していない。

## 対象と判定

- 原稿: `../residue_pooling_continuation/POOLING_AND_GROWTH.md`
- SHA-256: `9d0a81d1360dc2787af75d9df7e344176224a5fc011c37264d91cffcf3504854`
- bytes: 11416
- Growth accepted index: `../residue_pooling_continuation/GROWTH_ACCEPTED_INDEX.json`
- index SHA-256: `8101d55ac485222892075960609933412936b377e395850fecb68ae89085a009`

**判定: 記載された parameter 範囲内で、Lemma P、12個の perfect growth inputs、Lemma T、および今回必要な free C3 input の数学的な gap は見つからなかった。** この原稿単独で全ての residue receiver や原 Friedland 予想を証明したという判定ではない。

## 1. Three-C2 pooling

独立に `b=2n+s+1+H`, `n≥3`, `s=1,2` と置いて counts を計算した。B0 の幅は `7+s`、growth の B2 は n−3 個、dummy B1 は H 個。C-only pairs は `s+3(n−3)=3n+s−9`。

ambient dimension 18b から、九 full tangent の最大条件数 `9(b+7)` と C-only conditions `6(3n+s−9)` を引くと

\[
D=18b-9(b+7)-6(3n+s-9)=3s+9H.
\]

B0 の有限 full witness は s probes。各 growth B2 は三 C2 sectors の既知の 3×2×2 cross で埋まる。三 sectors は同じ新しい三 C-only pairs を共有するが、それぞれの非零 minor は同一の自由な pair-variable space へ pull back される。各射影は全射で、polynomial ring は domain なので三つの非零 polynomial の積も非零。共通 own first factors を使う B0 の minor も同じ空間へ pull back できる。

dummy B1 の各 C2 sector は own A factors を基底にしたとき、conormal の三 row が `(0,a),(b,0),(c,−c)`。probe z=(1,2) による値 `(2a,b,−c)` が injective である。三 sectors に三 probes、総計 `E0=s+3H`。直和の selected actual columns が full span を与え、下界 D=3E0 に等しいため、初期 rank と全 probe-prefix rank が強制される。この段階では端数条件を無視していない。

### 二つの定数基底の独立再構築

保存された整数因子と generator_indices から全列を再構築し、作者 verifier と NumPy を使わない scalar modular elimination で確認した。

| Format | minor size | determinant mod1009 |
|---|---:|---:|
| 3×8×6 | 144 | 1003 |
| 3×9×6 | 162 | 934 |

列 digest と fixed C2 patterns も一致。記録は `INDEPENDENT_POOLING_MINOR_CHECK.json`、再現コードは `check_pooling_minors.py`。非零 modular minor は、同じ整数 minor が C 上で非零であることの厳密な証明である。

## 2. 12個の growth inputs と保持された失敗

`s=1,2`, `c_A=s+2,s+3,s+4` の各々について B6/P9 と B3/P0 の二種類を確認した。B-only pair 数は τ=3+s。C factors は原稿の指定する frame / independent-list と完全に一致する。

B6 の総列数は

\[
9c_A+6\tau+3(3c_A-2\tau)=18c_A,
\]

B3 の総列数は

\[
3\tau+3(3c_A-\tau)=9c_A.
\]

accepted 12 shapes 全てについて実際の外積列から 1009 の determinant を独立再計算し、全件非零・保存値一致。24個の source SHA と、両 prime で同じ integer configuration であることも確認した。非零 square determinant により各 initial column と各 prefix の独立性も得られる。

旧 `(s,c_A)=(2,4)` dummy は削除していない。独立再計算でも rank35。last B-only C factor が `(1,1,1,1)`、last A-only C factor がその15倍なので、両腕の共通 rank-one tensor から**整数係数の列依存**が存在する。その線形結合を実列上で計算して零になることも確認した。一座標だけ 15→16 に変更した accepted tuple は det96 mod1009。これは修正された別の明示的 witness であり、元の失敗を成功に読み替えたものではない。

記録: `INDEPENDENT_GROWTH_CHECK.json`。再現コード: `check_growth_and_anchor_certificates.py`。原稿の12定数形以外の search や sampling は行っていない。

## 3. Uniform growth と fixed actual factors

own y を B_old、new C-only y を B_new に支持させれば、own full tangent の B_new 成分は正確に同じ `(x_i,z_i)` の B-only arms となる。old A/C arms と old C-only pairs は B_old にある。従ってこれは実際の列空間の直和である。

B+6/P+9 の D 増分は `18c_A−6τ−9c_A=3(3c_A−2τ)`、B+3/P0 は `9c_A−3τ=3(3c_A−τ)`。いずれも perfect probe count と整合する。

有限基底の特定の own A factors を次の成長へ固定しているわけではない。fixed C patterns だけを保ち、自由な共通 own A factors と private variables の全空間に各 minor を戻す。その上の非零 polynomial の積により simultaneous genericity が成立する。projective-frame / independent-list という固定 C pattern 自体も、それぞれの generic C configurations の GL(C) と label scalings による標準形である。

## 4. C3 packet と free C3 input

Lemma T の B split、distinguished B2 の AOP predicate の factor permutation、全 probe 数、共有 Q3 の GL(A)×GL(C) normalization、dummy line の六条件を独立に確認した。完全な式と証明は `C3_AND_FREE_C3_AOP_PROOF.md` §2 に保存した。

§5 の F061 の記号置換も整合する。共通因子を元の B、自由な二因子を元の A と C（各3）とし、両 counts が3以上であるという third-case の仮定を満たす。

さらに今回範囲には F061 を使わない直接証明がある。同補足 §3 は、`n≥1, s∈{1,2}, b≥n+2, t=3n+s` で free C3 の full span を `E0=3b−t` probes で構成する。B3 の葉 `T(2,2,2;0;6−s,0,3+s)` と完全に埋まる B1 leaves のみを使う。したがって今回の free input を、未監査の一般行列置換に依存させていない。

## 5. Package と確認限界

再現コードの root は `Path(__file__).resolve().parent.parent`。同梱の sibling directory names `residue_literature_audit`, `residue_pooling_continuation`, `residue_receiver_continuation` を保てば移動後も読取再現できる。既保存 JSON の absolute paths は実行時の provenance として保持しており、同名 sibling paths が package 内で対応する。

本レビューは有限証明書の厳密な再構築と、parameter に上限のない記号的な成長証明を区別した。Lean の幾何 formalization、official checker、原予想の全 parameter coverage、世界的な先行研究の優先性を認証したものではない。原稿の scope 記載はその区別を保っている。
