# 任意非欠損seedからの再帰的完全混合族

この全階数定理は AOP split theorem の明示的帰結であり、先行文献にないとの優先権は主張しない。有限ternary mixed9 seed（同梱のexact証明）を繰り返し使い、全階数非欠損の真正無限混合フォーマットを得る。無条件AOP全域の証明ではない。

## 定理
Yを任意の標数0 Segre、ambient vector dimension M、affine tangent dimension e とする。整数D>eでD|Mとし、t=M/D、n=D−e+1≥2。Yのt一般接空間が独立であることだけを仮定する。このときX=Y×P^{n−1}はperfect（従って全secantが期待次元）。

証明：最後のfactorのn基底座標sliceそれぞれにt個の一般Y点を置く。n*t点の正確な親接空間和はslice iに own t個のfull Y tangents、および他sliceの全(n−1)t個のsimple pure point linesを置いた直和。own tangentsのrank teである条件は非空open。非退化なpure coneはYのambient全体を張るので、残りM−te=(n−1)t次元の商を他sliceの(n−1)t個の一般pure vectorsが張る条件も非空open。同じ全n*t点の変数環はdomainで、n個のopenが有限交叉で同時成立。親rank nM、点数nt、affine tangent dim e+n−1=DでntD=nM。したがって完全rankは期待と一致し、点を削除・追加して全階数。各sliceの点選びは相互独立に置き換えない。

新ambient M'=Mn、接dim D'=D。D''=D'nとするとD'' divides M' でD''>D'。次にn'=D'(n−1)+1≥2を追加する。反復すると t=M/D が一定で、各段の接dimと因子数が厳密増加した完全混合族になる。前段全非欠損性によって次段のt接空間独立性が成立（t≤M'/D'）。上の証明を毎段再利用する。

## 今回exact seedからの具体例
Y=(9,3^8)でM=59049、e=25、全階数非欠損を GF7の固定物理階数証明書で別途証明済み。D=81（Mの約数）、n=57、t=729。第1段の次元列は(9,3^8,57)でperfect、generic rank 57·729=41553。次の接dimは81·57=4617、新因子n'=4617−81+1=4537、同じt=729。以後D_new=D_old*n_old、n_new=D_new−D_old+1で無限に追加。初期n=57=3·19は非prime-powerなので、単純なF_q vector-space partitionのprime-power alphabetに限定したperfect構成から直接得られない。もっともこれはAOPの線形split原理の帰結であり、既知結果との差・優先権を別途監査する必要がある。

Lean向け：slice identity、独立接空間rank、pure pointの商生成、有限open交叉もしくは整数多項式minor、整数可除性と帰納が必要。元巨大行列やH3のLean作業は不要。未検証のAOP一般臨界部を閉じたとは数えない。