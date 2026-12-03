<!-- erdos1052-prime-power-budget-20261202 -->
## 自動研究：3-free純二進森の一様ギャップと指数素因数重複回数の上界（2026-12-02）

開始台帳8263f4208dbd1f68ccf78e36f5e15020323e6096、索引dd251686472f75758010a72fb4cc1a36868579e4、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。前回代表数capのREADMEとverify.pyの公開読戻し、ローカルSHA256SUMSとRUN.sh再現成功。既存の奇数e prime-power asymptotic結果等を再計上しない。

**M**：3を含まない完全一意親普通素数森で全t=v5(p+1)=0なら全p=1 mod3、h=v2(p+1)奇数。子一つ選択の経路分割で各葉からの積≤(p+1)/(p−1)。p=3 mod5の純一子親は倍率≥8かつ同剰余、分岐倍率≥14なので上方tail≤A(p)=1+1/[7(p−1)]。葉7から13,103の有無により経路積≤max(128/111,152/123,(128/103)A(103))=45760/36771。葉31から61,487の有無で≤max(28/27,224/213,256/243)=256/243。葉127≤64/63、他のMersenne葉h奇数≥13の積≤3072/3071。従って任意頂点数・任意大きさで

    F<=767725404160/576249850323<4/3.

詳細の全場合・純tail算術はREADME。元(E)のa=b u,b=2^v2(a),u奇数の完全円分成分Q_d=Phi_(2bd)(2),d|u、W_d=v5(Q_d)+子孫Σt、ΣW_d=X。c=d/rad(d),x=2^(bc),ε=μ(rad(d)),R=Q_d/2^(bφ(d))。既存Mobius積の区間1−1/x<R<x/(x−1)、sign(R−1)=ε。正符号の場合最小素因数rの逆因子と他正項の尾部からR≤1+1/x（d>1厳密）。W=0なら正符号F=2/R≥4/3なので3が必須、全二進森に高々一つ。負符号ではF=1/R。

奇数aならQ1=3、9供給禁止と11→3から3,5∤a、全素因数≥7。他のpacketは3無し。負平方自由dでは純F≥95/64>4/3。負非平方自由dではc≥7奇数、純Mersenne葉h≥c+2なのでF≤1/(1−2/(3x))、一方normalized lower boundからこれより大きい。正符号も純ギャップで排除。従って全d>1でW_d≥1、**τ(a)−1≤X、Ω(a)≤X、a≤P⁺(a)^X≤P⁺(a)^e**。

b≥2, q奇素数,q^j|uのpacket、M=b q^(j−1)偶数、x=2^M。純ならF=(1+1/x)/(1+1/x^q)、葉h>M。葉2^(M+1)−1が無ければF≤1/(1−1/(3x))、(1+1/x)(1−1/(3x))>1+1/x^3から矛盾。従ってW=0ならM+1素数。r=min prime(b+1),ℓ=min prime(br+1),D_b=max(r−1,ℓ−1)≤b(b+1)。q≠rのj=1+k(r−1),k≥1、q=rのj=2+k(ℓ−1),k≥1でM+1合成、W≥1。該当j数E_qならm_q≤(r−1)(E_q+1)又は(ℓ−1)(E_q+1)+1。k=ω(u)≥1の正平方自由packet2^(k−1)は上のj≥2と別、高々一つ純なのでX≥ΣE_q+2^(k−1)−1。**Ω(u)≤D_b(X+1)+1、a≤bP⁺(u)^[D_b(X+1)+1]**。u=1は空積。両e奇偶、L,K,B不要だがbとX,P⁺の上界が必要。

奇数eなら既存a=2s,3∈D5。9|sなら109|2^18+1,11|110,3|12の再供給（既知）でv3(s)≤1。q≠3はord_3(q)≤2の周期、正平方自由packetは全て有料。k=ω(s),c=1_(3|s)で **Ω(s)≤2X−2^k+2k−c≤2X** (k≥1)、s=1は自明。a≤2P⁺(s)^(2X)≤2P⁺(s)^(2e)。固定X発散列ではP⁺(s)→∞が必須。絶対上界は未証明。

**C**：audit.py/verify.pyを再実行してJSON完全一致、ALL_PRIME_POWER_BUDGET_CERTIFICATES_REPRODUCED。1005 normalized packet、360 even prime-power gap、106 odd-a packet、35小quotient試し割り、4960周期、5000一般偶数b予算、10000奇数e予算。独立SPFで1005 packet、9997 gap、3120 Fermat周期、78000重複回数、17981純根候補・59純木・64全小根合併・5000合併試験。3既知balance対照はH2外。単独reproduce.pyの出力もverification.jsonと一致。**P** Lean/lakeなし、4算術候補未コンパイル・公理未監査。新規Kなし。旧代表capは別条件。原H2/R2両子未証明、担当・lease・beat/note・正式提出変更なし。

- 公開README commit 0a5a8a06e3bfcc734bab1a5ebf9c7cee30dd086f、blob 337e14192100397bb40bacfb9515b8969cf0e82c。
- 単独再現コード commit d64c5925df7b2158a1764666e57c259e1f7b845b、blob e355f2ae61235c1367e1108d610503e4a144399b、読戻しは実行版一致。python reproduce.py。ローカル原本ZIP erdos1052_prime_power_budget_20261202.zip に詳細証明・全コード・JSON・Lean候補・SHA256SUMS。全原本のGitHub公開とは区別する。
- 次：有界Xでなお残る巨大素因数とv2(a)無界の場合を排除する。重複回数の上界だけでは全称a上界に達しない。
