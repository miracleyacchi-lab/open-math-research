
<!-- erdos1052-forest-expansion-gap-20261201 -->
## 自動研究追加：符号付き森林展開と指数支持のギャップ（2026-12-01）

**M（紙上）**。開始時共有台帳53efd860eb2666ed1eddfd48eadcd3ab4c6f7c3b、索引d40459d81b6a3cb3669151f00d97f374b2b3797e。統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40の原型b4cacd7f1dd8fc29de375938c713eb77fdb3a623、検証ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、上流PR #42923 mergedを取得。既存の22/72、66/293は新規に数えない。§19のR2修正公開、公式PR/CI未受理を継承。

一般有限森でM_p=b^u_p c^v_p、f_p=M_p∏子 f_q−1、R=∏根 f_p、C>=2、b^m|CR−1、m>=1。祖先閉集合Aによる正確な展開R=Σ_A σ_A b^u(A)c^v(A)、符号は未選択根と選択頂点の未選択子の個数のパリティ。D={u(A)}、K=floor(log_b(C Σ_A c^v(A)+1))。s∈D,s<mから次の指数t（mで打ち切り）への部分和はCの倍数−1なので非零、b^tで割れ、絶対値≤b^s(CΣ c^v+1)。従ってm≤K|D∩[0,m)|、U=max D<mならU≤K(|D|−1)。これは先行の局所付値を昇順に切る方法ではなく、祖先閉集合の付値和を用いる。u=0頂点を縮約した最近接正祖先の森F+（J頂点、lambda葉）のideal数Iは木で1+∏子I、森で∏根I。|D|≤I≤2^J、lambda≤元の葉数L。lambda>0では一子選択による経路分割の各長さj_iからI≤∏(j_i+1)≤(1+J/lambda)^lambda。空森I=1。

実balance(E)の全五進源：C=2、b=5,c=2、u=t、U=e−X、K5=floor(log5(2*3^Y+1))≤Y。従ってe≤X+K5(I5+−1)≤X+K5((1+J/lambda)^lambda−1)。J=0ならe=X。L5≤L0固定ならJ≤Y<3Xよりe=O_L0(X^(L0+1))。既存一葉二次上界の再計上ではない。全二進源w=v5(2^a+1)>0ならC=5^w、u=h、I2=全ideal数、U=a−Y、a≤Y+(3X+floor(log2(I2+1)))(I2−1)。固定X,L2≤L0ならa=O((N2+1)^L0 log(N2+2))、a→∞でN2=Ω((a/log a)^(1/L0))。w=0の全源にはC=1の非零障害があるので適用禁止。

奇数q>=3、B>=1、E=Bq、Q=(b^E+1)/(b^B+1)が対応する実源を割る商の完全子孫森ではqが素数である必要はない。二進QではC=(2^B+1)5^v5(Q)>1、W=v5(Q)+ΣtよりBq≤[B+1+3W+floor(log2(I+1))]I。固定B,X,L2で上の増大下界がw=0にも成立（純2冪aと可変Bを一律に覆わない）。五進QではC=5^B+1、H=Σh>=1、(5^B+1)3^H+1<5^(B+H)からBq≤(B+H−1)I+、W<Eの仮定不要。B≥qかつ葉数≤L0ならH≥L0((q/2)^(1/L0)−1)。q素数、eのoddpartにq^mが割る場合、j=2..mのB=b0 q^(j−1)の互いに素な普通素数供給森を加えてY≥(m−1)L0((q/2)^(1/L0)−1)（L5≤L0）。これらは必要下界/条件付き上界。原H2、R2両子、X/Lの一様上界はO。

**C（実行済み）**：標準ライブラリaudit.pyを2回実行しJSON一致。3000合成森/base試験、112678展開ideal、2875追加強制精度試験、計18478 gap検査、2121件でI<2^J。直接ideal列挙と疎多項式再帰・直接値評価、縮約idealの射影と再帰を照合。3実balance対照(a,e)=(2,1),(6,1),(18,4)の6源（H2外）、42商試し割り試験のうち12供給一意源のみ（全balanceとは限らない）。有限検査は全称証明とは別。**P** Lean算術候補partial_nonzero/gap_power_le、Lean/lakeなし、カーネル未実行・公理未監査、既存293に加算なし。公式提出/beat/note/担当変更なし。

- 研究ディレクトリ：diagnostics/erdos1052-research/reports/forest_expansion_gap_20261201/。ローカルZIP erdos1052_forest_expansion_gap_20261201.zip。ローカルコードblob 6b3c6c093720e9c42f05e9aee0156b39ae3d53a4、JSON blob 07b8f63e29cd6f89fed28880757956c49a154e5a、Lean blob 7ba5cb34d9d4dfa543d2764b966cdd418d22a2c9。GitHub公開状態は読戻し時に追記。
- 次：全ideal数ではなく実際に可能な指数支持Dの大きさを完全円分供給と結び、両源収支から絶対上界を探索。公開優先で既存成果の重複を避ける。
