
<!-- erdos1052-group-no-carry-20261202 -->
## 自動研究：互いに素な円分成分ブロックの無繰上げ分割と指数の明示上界（2026-12-02）

開始台帳 db71640befedbbf84919622bc5cb1e246fe66c18 を読取り。索引はHTTP429、その後の再取得も429（haproxy queue timeout）なので、今回のGitHub公開・台帳更新は未実施。既存原本 prime_power_budget_20261202.zip のSHA256 e019a38e768f5dd940f7eaee4e017f6cfe52d33ec0c9a2dc34b29a9ccf9385ea 照合。旧paired_packet_growth、leaf_packing、transfer_no_carry、twin_mersenne_packets、prime_power_budgetを確認。今回新しいのは既存のgroup identity/envelopeそのものではなく、全group予算の同時無繰上げ条件と指数上界。原H2変更なし。

M：正指数完全収支(E)と通常素数一意供給、D2,D5、X=v5(2^a+1)+Σ_D2 t、Y=Σ_D5 h、Z=Y+1、T2=5^X/2^Y,T5=2^Z/5^X∈(1,2)。R2(X)=正の分割X=ΣW_iのうちΣfloor(log₂(5^W_i))=Yを満たす最大部分数。R5(Z)は2,5を交換した定義。二進a=b*u,b=2^v2(a),u=g*v,g>1, gcd(g,v)=1 の任意の奇数ブロック分割。d|vのG_d=∏_(f|g)Φ_(2df)(2^b)=Φ_(2d)(2^(bg))。x=2^(bg),R=G_d/x^φ(d)は1−1/x<R<x/(x−1)。W,Hを各完全森の予算（Wには源5付値を含む）、U=5^W2^(H−bgφ(d))=R F_d、ΣW=X,∏U=T2。bg≥Y+1ならU<1の最小有理ギャップ≥2^(-Y-1)とR下界でU≥1、T2≤2−2^-YとR上界でU<2。W=0ならU=1,F_d<8/7、一方d,dq(q|g素数)のどちらかが正符号packet、R≤3/2なので純packet F≥4/3、矛盾。全group W>=1、Σfloor(log₂(5^W))=Y。従って **τ(v)>R2(X) ⇒ b*g≤Y**。各q^mでこの条件が成立するならa|lcm(1,...,Y)。五進側もe=b5*u5,u5=g*v, H=源2付値+Σh、ΣH=Z。各G>2なのでH≥1。b5*g≥X+1なら5^(-X-1)の下方ギャップとT5≤2−5^-Xから1<U<2、Σfloor(log₅(2^H))=X。ゆえに **τ(v)>R5(Z) ⇒ b5*g≤X**。全q^mで条件成立ならe|lcm(1,...,X)。いずれも任意の葉数・e奇偶。単独q^mの大小だけでなく任意の互いに素なブロックに適用。

M：k=ω(oddpart(a)), k0=floor(log₂ R2(X))+1、k>k0なら最大k−k0個の素数冪ブロックの積gを取ると補集合τ(v)>R2、bg≤Y、残り各prime-power≤g^(1/(k−k0))。従って **a≤Y^[k/(k−k0)]**。五進側も同様のk0でe≤X^[k/(k−k0)]。X固定で少数素因数の場合は未解決。

M（a≡2 mod4の強化、両e奇偶）：a=2s,s=g*v,gcd(g,v)=1, g=2m+1≥2Y+3。d=1群をA±=2^g±2^(m+1)+1の二半因子に分割。R±>1−2^(-Y-1),T2R+<2により1≤U±<2。W+=0はR+>1で矛盾、W−=0ならH−=g、F−=1/R−、純葉はh≥m+1、既存Lean no_unary_uncharged_halfで非充電側2葉以上、H−>g矛盾。従って両予算正。残りgroupと合わせてτ(v)+1分割。**τ(v)≥R2(X) ⇒ g≤2Y+1**。X=17はY=39,R2=2、ω(s)≥2ならg=最大k−1個のprime-power積、v最小prime-power、g≤79,v≤gで **a≤12482**。

M：a=2s, q^m||s,q≥2Y+3,v=s/q^m。d=1 groupを2^(2q)+1の二半因子とΦ_(4q^i)(2),i=2..mに分割。各後続packetはcore q^(i−1)が大きく、1≤U<2。W=0ならF=(1+1/x)/(1+1/x^q),x=2^(2q^(i−1))、既知の純葉強制（Mersenne葉h>2q^(i−1)、h=2q^(i−1)+1がなければ経路積≤1/(1−1/(3x))で矛盾）により2q^(i−1)+1は素数。q^(i−1)=1 mod3なら合成、W≥1。したがって **R2(X)≥τ(v)+1+E_q(m)**、E_q(m)=m−1 (q=1 mod3), floor((m−1)/2) (q=2 mod3)。X=17, q≥81ではv=1、q=1 mod3ならm=1、q=2 mod3ならm≤2。奇数eの固定X=17で小さいq≤79は先行Ω(s)≤34からa≤2*79^34。残る非有界候補形はa=2q、又はa=2q² (q=2 mod3)。存在主張なし。

M（前回の定理の全分岐への接続）：a=2 mod4で先行無繰上げ定理によりR2(X)≥2。a奇数なら3はD2根、4|aなら5∤(2^a+1)で根積2 mod3、どれか根p≡2 mod3が3を子に供給、いずれもT2>4/3。R2(X)=1はfractional part {X log₂5}の厳密下方記録と同値、全記録T2≤5/4。従って全H2でR2(X)≥2、先行X≥16とX16記録からX≥17。絶対X上界ではない。

C：実行 audit.py:210 grouped identities,600 envelopes,264 positive envelopes,66420 binary/153333 five shifts,23060 DP splits,120 X rows。独立verify.py:268 coprime composite-block identities (triangular integer division),131070 ordered compositions + bitset DP,7260/16917 lower margins,600 signed halves,9997 pure gap,1000 residual counts。両プログラム2回JSON完全一致、bash RUN.sh => ALL_GROUP_NO_CARRY_CERTIFICATES_REPRODUCED。初回大きいgridはタイムアウト、X≤120等の実行範囲に縮小。数値検証は全称紙上証明の代替ではない。Lean/lakeなし、今回新規カーネル実行なし、旧Kの再計上なし。親還元/公式CI再取得・新規提出なし。原H2/R2両子O、Xと巨大少数prime-powerの全称上界O。担当変更なし。

原本ZIP erdos1052_group_no_carry_20261202.zip、全証明README、audit.py, verify.py, result.json, verification.json, RUN.sh, SHA256SUMS。原本ソースSHA256 audit.py 7c9aedda6972ca3a1a65bdab62ffc9cc22a0e06c095db110b4a88f41f32c0b36、verify.py 9c12f3bcbd243242ee8d95b4f9a0d74a60363e7b01be40f02fd70c1d3d4de406、result.json efe0f306047c3d6d9ffd8575947f707704d0e6f30e1ccaeb2ccb11f9d7980a51、verification.json c62efad670cc392c5b917c465b89b4d0a2e0d97b09ed10fffad38bae62e0bd8f。公開時は最新版を再取得し本marker有無を確認して追記すること。既存他チャット記録削除禁止。
