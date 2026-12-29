# 独立監査：Odd two-pencil theorem

対象：`AOP-AllFactors-OddTwoPencil-Uniform-Proof.md`。結論：Theorems A/B、その混合無限族の記載に本質的な論理欠落を見つけなかった。Lean検証・新規数値親行列の再実行なし。

1. **共通点のJacobian。** Sliceで各codim 2、一般のpを一つ選ぶと各codim 1。A0^⊥の独立a0,a1のうちPに依存するlinear form a0(p)a1−a1(p)a0は実際にA0+Cpを消す。dfは分母の非零なchartでこのformのrestrictionの非零scalar倍。dgも同様。同一pでJacobian rank 2を認証するので独立局所配置の合成ではない。標数0でf,gが代数独立ならこれを残りのtranscendence basisに延長し、有限分離代数拡大における微分空間の基底としてdf,dgを含む。
2. **相対代数閉性。** fが非定なxを選び、他変数の体F上でfを非退化1次分数とみなすとF(x)=F(f)。fはF上超越的だから、fと他の全変数はC上代数独立。従って拡大はC(f)上の純超越拡大。相対代数閉性は「非定の有理式が少なくとも一自由変数に実依存すれば、その変数を除いた部分体上でも超越的」から従う。よってg=β(f)∈C(f)が正しい。βとGL₂(F)の1次分数の合成の次数保存は、同次二変数の互いに素な二形式に可逆な線形代入を施すと共通因子を得ないことから従う（無限遠の取りこぼしなし）。βは非定なので次数1。
3. **UFDとblock degree。** 分子分母のgcdを外したcoprime pairのreduced formはunits＝非零定数を除き一意。Möbius変換は定数係数で、変換後のpairもcoprimeのまま。各blockの最高次数部の積は零でないからdegreeは加法的。u,vが本当に依存するIと残りJに対応する因子分解が成立。Jが空なら二annihilatorが一致し、A0+B0=Vと矛盾。I/Jごとのmulti-affine関数は正確に元Segreのlinear sectionsに均質化できる。
4. **全部分集合のgenericity。** 固定tと有限な部分リストごとに、特定の因子集合に射影するパラメータ写像は対応chartにonto。文献／仮定の充満rank・線形独立に必要なrank opensは空でなく、その一斉引戻しは共通irreducibleパラメータ空間で交わる。u,v,h_Aが実際の点から決まっても、対応する点集合の有限部分リスト全てを既に量化済み。記述上の軽微な注意：原稿の「同値に feasible sizes M_S,M_S−1」はt<M_S−1の時に要求の文字通りの同値ではない。必要なものは「実在するM_S−1個およびM_S個の全ての部分リストは独立、存在しなければ空条件」。それを明記すれば本証明のゼロ点個数は変わらない。
5. **BCと丸め。** [Blomenhofer–Casarotti, arXiv:2312.12335, Thm 1.1](https://arxiv.org/pdf/2312.12335) の原文で、B/E−Eまでの非欠損、および一般rankの上界B/E+Eを確認。製品GLの外積irreducible、Segre coneはinvariant/irreducibleで、該当する。整数のceil(B/E+E)を充満rankとして使うのは安全。t側も2t側もD≥6,M≥D³から原稿の正確な比較が成り立つ。bipartition加法D_A+D_B=D、D_A≤A、等式t−B/D_B、M≥144D²からの平方根比較、最後の整数ceil取りは全て整合。
6. **指数の無限族。** p奇素数・m0=2p、2^{2p}≡4 mod p（FLT）、4も割るため2m0=4pが2^{m0}−4を割る。2^{m0}≡−1 mod(2^{m0}+1)なのでM=2^{2^{m0}−3}≡2。D=2^{m0}+1、m0≥6から成長条件。odd upper rankのbinary軸のroomは−(D−4)、同符号二分割の必要条件は|room|≥D−2なので実際に該当軸は使えない。他軸や他の証明の可能性は残る。
