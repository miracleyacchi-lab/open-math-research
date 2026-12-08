# Staircase allocation: 最終 hash 独立レビュー

監査日: 2026-12-08 JST。担当: literature agent。作成者 history_audit から最終 hash と凍結宣言を受領した後に、対象 bytes を再読・再計算した。原稿及び repository は変更していない。

## 固定対象と判定

- 対象: `/workspace/scratch/811277683bbe/packet_allocation_continuation/PROOF.md`
- SHA-256: `3285e522ac4bd41c2d4e17fa7fd1c7f9cd897a1532219fbd4f0418def2464f59`
- bytes: 15326。
- コピーされた actual graph / packet source の SHA-256: `184821717d7bb6052e2b3d2b2ffab897d720ca5d1a8e530df615f0998fbcebe8`。前回独立レビュー対象と一致。

**判定: 記述された仮定と量化の下で数学的な欠落を認めない。** Theorems 1–4、Corollary 5、source actual theorem への適用を記号的に確認した。数値テスト又はパラメータ走査に基づく承認ではなく、今回追加のテストは行っていない。

## 1. 既知の一般判定と自足的証明

一般の G-distributability 判定は Arora–Dwivedi–Tripathi, *EJC* 32(4) (2025), #P4.63, Proposition 6 に帰属されている。定義 4 の多重集合、空の bins、非負需要、総需要 S という量化と一致する。独立した新規一般定理とはしていない。

\[
a_j\le\left\lceil\frac{s_j}{G}\right\rceil
\iff s_j>G(a_j-1)
\iff\sum_{i<j}a_i\ge(G-1)(a_j-1)
\]

の変形は整数性により厳密である。descending greedy の各段階では、残容量の総和が G(a_j−1)+1 以上となるため、任意の適合する bin へ配置してよい。どの適合 bin を選んでも、残容量の総和という次の帰納条件が保たれる。

必要性では違反する重さ b の最初の出現を選べば、より小さい全 packets の総量 L が (G−1)(b−1) より小さい。二つの分岐は次のとおりで、いずれも合法な非負需要を作る。

1. S≥(G−1)(b−1): 最初の G−1 bins を b−1 とし、残りを最後へ置く。大きさ b 以上の packet は最初の bins に入らず、小さい packets の総量 L が不足する。
2. S<(G−1)(b−1): G 個の容量 b−1 の bins の合計容量は S より大きいので、総和 S の非負整数需要を各 b−1 以下で作れる。実在する大きさ b の packet はどこにも入らない。

従って素朴な obstruction tuple の最後の需要が負になる場合も処理されている。G=1 では不等式違反は起こらず、空集合も別途明記されている。

一次出典: https://doi.org/10.37236/13596 、publisher PDF https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p63/pdf/ 。確認の詳細は `PACKET_ALLOCATION_PRIMARY_SOURCE.md`。

## 2. 実際の staircase multiset に対する exact Γ

height h は cluster size k の h=k−1。各 cluster は重さ 1,…,h の packets を一つずつ与える。R_x=Σ T_min(h,x) は重さ x 以下の実際の packets の総量である。最大高さ K までの全重さが現れるため、一般判定を各重さの最初の出現に適用すると、必要十分条件は

\[
R_x\ge(G-1)x\quad(1\le x<K)
\]

となる。したがって K≥2 で

\[
\Gamma=1+\left\lfloor\min_{1\le x<K}\frac{R_x}{x}\right\rfloor
\]

が正確な最大 universal receiver count である。K≤1 では全 packets が units 又は空なので Γ=+∞ と明記されている。N は nontrivial clusters の個数であり、singletons の own points を幾何的な計数から除いていない。

K≥2 なら x=1 が存在し R₁=N なので Γ≤N+1。この上限は「任意の需要 tuple を保証する」という意味であり、特定の需要 tuple が N+1 を超える receivers に配分可能であることを排除しない。

## 3. Distinct-height 区間の一点評価

異なる高さ dⱼ ごとの区間 Iⱼ=[dⱼ₋₁+1,min(dⱼ,K−1)] は、空区間を除けば 1,…,K−1 を重複なく覆う。この区間には途中の新しい cluster height がないため、active clusters の個数 Aⱼ と expired clusters の総 triangular weight Bⱼ を固定すると

\[
f_j(x)=R_x/x=A_j(x+1)/2+B_j/x
\]

となる。その隣接差は

\[
f_j(x+1)-f_j(x)=A_j/2-B_j/[x(x+1)]
\]

であり、符号が変わる最初の非負整数は

\[
z_j=\min\{z\ge0:A_jz(z+1)\ge2B_j\}.
\]

従って zⱼ を Iⱼ へ clip した一つの整数が最小点を与える。等号では隣接二点が同率になるが、選ばれた点も最小点である。Bⱼ=0 の zⱼ=0 は left endpoint へ clip する。Aⱼ>0 も、最大高さ K の cluster が各対象区間で active であるため保証される。

有限個の比の minimum と floor を交換できるので Theorem 2 の式が成立する。付属 `packet_capacity.py` についても integer square root から floor root を取り、一度だけ correction する算術がこの zⱼ と一致することを静的に確認した。新しい実行結果を主張していない。

## 4. Height band の十分条件

全 positive heights が [L,K] に属し、K−1≤T_L なら、x≤L で R_x/x=N(x+1)/2≥N、L<x<K で R_x≥NT_L≥Nx。従って全ての比が N 以上であり、x=1 で N なので Γ=N+1。

この band 条件は指定された multiset に対する必要条件とは主張されていない。同一 size、size の差が高々一、及び sizes 4 through 8 の例は全て条件を満たす。最後の例は heights 3 through 7、T₃=6=7−1 である。

## 5. Count-only sharp guarantee の量化

固定 N≥1、K≥2 の**全ての** positive height families に対する最悪の場合を考える。最大 height K の一個と残り N−1 個の最小 height 1 より

\[
R_x\ge T_x+N-1
\]

であり、family (K,1,…,1) は全 x で同時に等号を達成する。したがって全 families に対する G-distributability の必要十分条件は

\[
N-1\ge\max_{1\le x<K}\bigl((G-1)x-T_x\bigr).
\]

最大化対象の隣接差は G−x−2。ゆえに z=min(K−1,G−2) が最大点を与え、Theorem 4 の N≥1+(G−1)z−T_z が得られる。G=2 の z=0 は領域外だが x=1 と同じ値 0 なので式は正しい。G=1 は別処理、G=3 は N≥2、K 無制限では N≥1+binom(G−1,2) となる。

この bound の必要性は「全 height families」という量化に対してのみ成立する。指定された一つの height family に対して必要とはしていない。また worst family が donor balance や own-point budget を満たすことを主張していない。従って combinatorial sharpness を actual geometry の最適性に取り違えていない。

## 6. Positive demands、slack、actual corollary

W>0 では zero-demand receivers を配分の計算から除き、G₊ positive demands の一つへ C−W を加える。G₊≤Γ と W≤C により、総和 C のその tuple へ exact partition が存在し、各元の需要を少なくとも満たす。packet の分割は行わず、全供給 C を配るため overfill の総量はちょうど C−W となる。

W=0 では packets を全て unused にできる。この分岐は copied actual theorem の unused option によって直接処理される。G₊=1 のときは全供給を一つの receiver に送れる。zero demands を省く操作は、第一因子の receiver blocks や own points を幾何的な計数から取り除く操作ではない。

copied source は packet 丸ごとの割当、同じ packet 内の shared direction、異なる edges の共有 vertex labels、必要数を超える辺の供給を全て許す。よって Corollary 5 の出力は literal source hypotheses に適合する。receiver ごとに w_g edges を選んで既にレビューした graph theorem を使え、共通 actual factors 上の open と正規化 collision の論証もそのまま利用できる。

この適用でも receiver range、m の divisibility、各 donor の t_i≤m、両 balance inequalities、C_i≤(m−1)t_i−H、総 own-point count r は全て残る。Γ gate の失敗は特定需要の infeasibility 又は tensor defectivity を意味しない。

## 総括的な範囲

今回確認した exactness は、(i) 指定 multiset の全需要に対する Γ、(ii) N,K だけを固定して全 height families を許した worst-case bound という二つの量化である。個別 fixed-demand packing の完全判定、geometry の全 format 化、元の Friedland 予想の全解決を主張していない。一般 distributability theorem の既知帰属、staircase への特殊化、actual source theorem への適用の区別は適切である。
