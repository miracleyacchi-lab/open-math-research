# ±1 residue extensions：非perfect臨界も全rで閉じる混合無限族

任意標数0 Segre Yをambient vector dimension M、affine tangent dimension e≥2とする。整数D>e、n=D−e+1≥2。新フォーマットX=Y×P^{n−1}のambient nM、tangent D。Y全階数非欠損を仮定する。M≡0,1,−1 (mod D) の各場合にX全階数非欠損。Mの非零剰余でもnumerically perfectを仮定しない。

## 物理slice式
r総点を最後のfactorのn基底sliceへr_iずつ配置する。slice iに own r_i個のfull Y tangentsと他(r−r_i)個のsimple pure point linesが入り、そのgeneric rankはmin(M,e r_i+r−r_i)。理由：Y非欠損でown接空間rankがmin(M,e r_i)、残り単純pure点は商を張る（一個ずつ非空open）。各sliceの条件は同一全点変数環で非空open、有限交叉で同時成立。従って親rankの下限は上記minの総和（実接空間直和）。全slice subabundantなら全rDの独立、全slice superabundantならnM充満。

M=tD (t≥1): r=nt、全slice r_i=t。各slice weight=tD=M、perfect。

M=tD+1 (t≥0): n<D (e≥2)ゆえfloor(nM/D)=nt、ceil=nt+1。floorは全slice t、weight=tD=M−1。ceilは1 slice t+1、他t。後者すべてweight=tD+1=M、前者weight=M+(e−1)≥M。両critical rank完結。

M=(t+1)D−1 (t≥0): floor=n(t+1)−1、ceil=n(t+1)。floorは1 slice t、他t+1。t+1 slicesのweight=(t+1)D−1=M、t sliceはM−(e−1)。ceilは全slice t+1、weight=(t+1)D=M+1。両critical rank完結。下側で点削除、上側で点追加すれば全rank。

## 無限個の実mixed nonperfect formats
以前のrecursive perfect closureで、seed Y₀=(9,3^8)、初期追加因子57、t=729から全rank非欠損でM_j/D_j=729またはそれ以上の無限Y_jを得た。全因子は奇数でD_jも奇数（再帰D_new=D_j n_j、n_new=D_j(n_j−1)+1は奇数）。従ってM_j奇数、M_j>2D_j+1。各Y_jに対して新D=(M_j−1)/2>D_jを取りn=D−D_j+1を追加するとM_j=2D+1、上の+1 residue caseが適用できる。全rank非欠損で、親ambient/D=2n+n/D、0<n/D<1だからnumerically nonperfect。jが増えるにつれフォーマットの因子数が増え、無限に異なる。これはAOP splittingの明示的算術系で、優先権は主張せず、一般AOP残余の閉鎖ではない。

例えば初期perfect Y=(9,3^8,57)、M=3365793、e=81、D=1682896、n=1682816。M=2D+1、親floor=3365632、ceil=3365633。全rank証明は物理sliceの共通openのみで巨大数値行列を不要とする。