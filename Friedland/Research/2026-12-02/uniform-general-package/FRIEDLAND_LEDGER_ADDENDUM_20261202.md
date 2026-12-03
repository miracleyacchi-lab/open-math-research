# Friedland共通研究台帳追記候補（2026-12-02）

**状態：上流Lean受理なし。元予想未解決。** GitHub共通台帳への更新はAPI ReadTimeoutの後に二次レート制限429が返り、書込み成功・不成功の最終状態を確認できていない。既存台帳を上書きせず、本ファイルを追記用保全資料とする。競合が解消してから最新共通台帳を読み直し、重複を検査して統合すること。

## F-019：任意a,b,cの明示的有界整数接空間証人（M/C; Lean P）

研究原稿: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-uniform-explicit-20261202/diagnostics/friedland-uniform-explicit-20261202/THEOREMS.md

入力 a,b>=2, B=(a-1)(b-1), 1<=c<=B+1, r=B+1。e0,f0を中心とし、M0=e0 f0, Mij=(e_i+j e0)(f_j+i f0), 1<=i<a,1<=j<b。各第三因子は対応する独立スライスの単位ベクトルか0。c=B+1の場合はM0にも最終スライスを割当。各スライスで S=span(M0,Mij) と標識点の第一/第二因子変分の和は Mat_ab 全体。係数全て0..max(a-1,b-1)で、原命題のFin(2abc+1)内。任意3<=a<=bで、最後のceil(B/(a+b-1))個の臨界幅（c>=bのみ）に予想ランクB+1が成立。臨界帯の帰結そのものは既存F-013と重複、新規は明示的因子と全次元の直接証明。実コードを使ったGF101,GF103の66局所検査と小型全行列検査成功。Lean一般定理未受理。

## F-020：全a,b,cの有限整数格子上界改善（M、Lean P）

複素接空間のr点全域性を仮定したとき、Euler列関係により非零最大小行列式の各x,y,z変数の次数はそれぞれb+c-1,a+c-1,a+b-1以下。多変数の有限格子非零補題を適用して x∈[0,b+c-1], y∈[0,a+c-1], z∈[0,a+b-1] の非負整数証人が存在。これは全域性を仮定する定理であり、原予想の一般非欠損性の証明そのものではない。

## F-021：全n>=4のゼロ埋め最小項数一軸拡張の不可能性（M/C）

(a,b,c)のr旧点の第三因子を新座標で0としk点追加する場合、新座標接空間の次元<=r+k(a+b-1)。n×n×nからn×n×(n+1)に期待項数差k=ceil(n²(n+1)/(3n-1))-ceil(n³/(3n-2))だけ増やすと、n>=4すべてでr+k(2n-1)<n²。4..9は整数検算、n>=10はn²(n-10)+9n-2>0により記号的に証明。従来の単純なゼロ延長法の無限一般障害であり、Friedland予想の反例ではない。

## F-022：q=2臨界新有限証明書（C;一般化は既存文献依存）

(n,n+2,n²-n-1),r=n²-2ではr(a+b+c-2)-abc=2、r0=r、q=ab-r-(a+b-2)=2。先行Vandermonde局所回路の幅上界をちょうど1越えるが、既存Gale q=2丸め原稿はa>=5について条件付き数学的証明を主張し、先行補題の独立形式検証は未確認。今回はn=4の(4,6,11),r=14でGF3の264×294行列がrank264、別の稠密GF3計算で右逆の69,696成分を検査、別のJSビット並列ランク264も一致。原本JSON SHA256 9d276f5b97434d5ae7966dcf7febc33a60cd2579b847535f9c01b83f21303bda（GitHub整形版とは別バイト列）。nの全域に対する新独立証明はない。

### 証拠と再現

研究ブランチ https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-uniform-explicit-20261202
研究の最終書込み応答 commit 31962e8499a2a9cf0ac04c1d264d64db651914e7。GitHubに作成し読み戻したファイルのblob: THEOREMS.md 2d501c6079bf60c97eeac0be340ffb724a2b51fb、verify_explicit_boundary.py 184e46f387d3ac7b05e133b58b2c9ca08045b333、verify_universal_arithmetic.py b58d1090c9c9835852bc1b9bebf5b963228ecfe7、finite_4_6_11_gf3.json 3136408c22645f8b30b0a3a54bce4636274f327b、verify_4_6_11_right_inverse.py bacc88970a749ea8913cec8f2895db6dcefb5790。

ローカル exact 検算: python3 friedland_uniform_explicit_boundary_20261202.py; python3 friedland_uniform_bands_audit_20261202.py; python3 verify_friedland_4_6_11.py。前者で66局所行列と全行列のGF101/GF103検査、中央で11,026組(a,b)、347,445第一帯幅、n=4..10000の障害検査、後者で264x264右逆を検証。数学的無限量化の根拠はTHEOREMS.mdの証明で、有限計算自体から一般量化は推論しない。

未解決：最後のランク帯より内側で項数をB+1からB以下へ落とす全 a,b,c の機構、既存q-plane/Gale幾何学補題の完全な独立監査、Leanの原命題への接続と公式checkerの受理。
