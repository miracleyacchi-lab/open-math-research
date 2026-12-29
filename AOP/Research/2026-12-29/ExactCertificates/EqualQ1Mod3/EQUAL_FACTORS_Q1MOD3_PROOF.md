# (P^{q−1})^q 全r非欠損：q≡1 mod3, q≥4
以前のq≡1 mod6一般定理をq≡1 mod3へ拡張する。任意整数q≥4、q≡1 mod3の場合、X=(P^{q−1})^qは全r-secant期待次元。全フォーマットに関するAOPを証明したとはせず、優先権を主張しない。

Y=(P^{q−1})^{q−1}, M=q^{q−1}, e=1+(q−1)^2, D=e+q−1=q²−q+1。q³≡−1 mod Dなのでq≡1 mod6ならM≡1 modD、q≡4 mod6ならM≡−1 modD。q≥7なら両場合に必要な最大小側rank u=ceil(M/D)≤M/D+1はBCの確実域内：
M/e−u≥M(q−1)/(D e)−1>q^{q−5}(q−1)−1≥6q²−1>e.
よってYのu接空間は独立。これ以下のrankも点削除で独立。

同一親Xの最後のq coordinate slicesにr_iずつ点を置く。slice iにはown r_i full Y tangents、他(r−r_i) pure point linesが入り、一般rank=min(M,r+(e−1)r_i)を達成する（接独立、商のpure vector spanning、全sliceの共通非空open交叉）。M=tD+1ならfloor=qtに全r_i=t、各weight=M−1、ceil=qt+1には一slice t+1・他t、各weight≥M。M=uD−1ならfloor=qu−1に一slice u−1・他u、各weight≤M、ceil=quには全u、各weight=M+1以上。両極限rankの正確な非欠損性、点削除・追加で全rank。

## q=4 の実seed
q=4 のBC境界は使わない。Y=(P³)^3 でM=64,e=10,D=13,M=5D−1、u=5。3因子4次元の5つの実整数リテラル点のradial＋9微分を使い、64×50物理行列の固定50×50 minor det=50 mod101を検証した。GF101固定pivot検証と整数Bareiss（minor residue代表のfraction-free determinant）一致。故に標数0で5接空間独立、4も点削除で独立。上の−1剰余splitから X=(P³)^4 のfloor19 affine rank247、ceil20 affine rank256。AOP Thm5.2の直接保証とProp5.9だけに頼らず、全critical rankを厳密証明した。優先権は主張しない。

## 再現
```
python3 verify_q4_parent_seed.py q4_parent_seed.json
```
固定点、minor、生成器、実ログ、SHA256:
```
ea3c013459cb96613dd0687e382830757548b0922bfecd0baa45719b5be960e6  verify_q4_parent_seed.py
3076dc282069f6899cca1574a53d15de8bb857a4c9bf4fc3fde8e9511310f1e1  generate_q4_parent_seed.py
59fe1a263b8a9477848743c7c9e6b3632a8483f63eecc0cfdaf84547e04671f5  q4_parent_seed.json
f2e09fe11022358928b09c579e19aa948876f7d4f9a90340cf72f2b6992267a0  q4_parent_seed.log
```
