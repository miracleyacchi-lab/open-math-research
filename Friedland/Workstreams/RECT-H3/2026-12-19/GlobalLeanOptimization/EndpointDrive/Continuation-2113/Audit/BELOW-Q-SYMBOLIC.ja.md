# a=4h+1 不足ランクの一般候補（数学的導出のみ、Lean未受理）
h≥2、2h+1≤m≤2h²+2h、a=4h+1,b=2m,c=2m+4h,r=am+h。
D=4m+8h−1、Dr−abc=8h²−h−m≥0、abc−D(r−1)=5m−(h−1)(8h−1)。従ってこの箱で正確なrank gateは 5m>(h−1)(8h−1)。h=2は別に正式受理済みm=5…12、h=3はm=10…24候補。現行Scope/Capとの交差は未検証。
u_i=1 iff i in {4,8,…,4h}、M_i=m+u_i。d_i=u_i+u_{i+1}∈{0,1}。幅1の送信者は(4j−1,4j)、j=1…h。b−M(i+1)+d_i=M_i。ρ=thirdRotate102 a trans Equiv.swap 2 3。src0→2,src4h→3、その他+3。幅0はmをρiへ、幅1はm−hをρiへ、h+u_iを特別g2へ送る。chunk≠0なら≥d_i+1。受信者g2への追加送信者は1,2でなくlegal。
U=u_g,V=u_prev,S=U+V∈{0,1}。S=0 iff g.val=1 or g.val%4=2 or 3。幅1主像はS=0全受信者から2を除いたもの。通常S=0ではQ1=m−h、g2ではQ0=m,Q1=h(2h+1)≥m−h、他の受信者はQ1=0,Q0≤m。余剰の実ラベル同型 (j,l):Fin h×Fin2 ↦4*(j.val+1)−1+l.val、各対(h,h+1)。
t=4h−S≥7、容量m−U≥m−1。符号付き需要X=m(1−S)−U(4h−S)−h+S、S=0ならm−h、他≤0。通常のスロットcost≤3ceil(m/7)≤m−1。g2では ceil(m/(4h))+2ceil((2h+1)/4)≤m、後者≤h+2、前者≤m−h−2 (h≥2,m≥2h+1)。同じgrouped compilerの仮定に必要なもののみ。
未Lean：Fin上のresidue/permutation事実、実ラベル同型/列和、キャスト付き需要、最終消費。数学的導出は受理票ではなく、新規公式除外に数えない。
a=9,m=13…30を現行の同じ固定ロスターで機械的に拡張できない：幅1供給合計4m+2に対しpair-zero5受信者需要5(m−2)。従ってm≤12が必要。別の実配置や本来の一般化が必要。m13…30が最新Scopeに全て生存するという主張ではない。
