# 14:44 長方形H3 / X.2 物理Hall（担当4）

凍結した局所入力：13:52 mass stripe/saturation、14:19 actual PairH0 と同じ native 例外 K 集合。旧受理を再検証しない。今回の実装は中央の全体閉包ではなく、同じ物理配置の受け渡しで実際に不足する三点を対象とする。

1. **同一配置の pair full span**。元 J の range=U、元 Out/Next 商の pullback が W 等で、その正確な cotype 次元式があるなら、元 U/P を一切変更せず U⊔P=⊤。共通 chart の全 pivot 結合 target bank に必要な次元証明。次元を変更した別面へ付け替える経路は採用しない。
2. **通常所有者の指定 K 基本列**。受け手の P を固定し、一次所有者源の実 Ψ を選び、元ラベルに埋め込まれた K 本を投影先の基底そのものとする。W と N、Next/Out の元商が同じ Ψ で戻る。通常 u は g∉{u,u+1,u+k+1} であるため、受け手と二 incidence target を異なるラベルとして扱う。例外 j と同一の非零点をこの局所証明だけから主張しない。
3. **基本ラベル不足時の元物理Hall**。旧 actual_rado_paper_roster1328 は δ≤#basic が入力だが、V24 §8.51 末では基本を選んだ後で残余非基本を追加する。新経路は受理済み一律 K envelope・Rado と native exact z install を消費し、元基本の min(δ,#basic) 個を選び、その実 quotient 独立性と次元を証明する。残りは実非基本。基本≤δの場合も不当に「基本だけで全射」としない。
4. **未使用非基本の物理変更**。基本像が受け手上で全射なら元 ambient frame の invertible block shear で元非基本 Y を指定できる。基本支持全空間（従って W,W′,WC, Dstar·W′）を実ベクトルとして固定し、保護された元非基本点も固定。例外の B′≠V には使えないので、例外全 q_j+e_j が既存 H0 に入ることと残基本・非基本残量を最終 consumer 上で別途確認する。
5. 係数 mass stripe の元有限ラベル選択と (77) の全元座標空間での Out 核選択も順次検証。star そのものへの逆差を非零と要求しない。
 
全 owner に同じ raw 変数で admissible な各面の局所 minor→同じ chart→有限非零積を証明するまでは、全体の H0/Hall の witness 完成ではない。ηθδ、hRead/hzero、GridSpan、公式除外は未達。元ファイル・制約・リポジトリへの公開はこの担当では変更しない。

## 今回受理
- ShortHall: RectangularH3.X2.actual_rado_maximal_basic1444。元 native 配置 A・H0 と共通 k の Hall 入力から、hEnough なしで s.card=min(δ, roster.card) の元基本ラベルを選ぶ。A′ は同じ H0、Y、傾きを保持し、実普通列は商で独立かつ同じ次元、足りる場合には全体を張る。Strict 3.500秒 / 2,440,604 KiB、K 5.777秒 / 2,103,980 KiB、標準3公理。
- Top: RectangularH3.X2.same_owner_cotype_top_of_exact_dim1444。injective J、range J=U、元の (P.mkQ.comp J).ker=W と finrank H+finrank W=finrank U+finrank P から、同じ U/P が空間を張ることを証明。別の P を作らず、cotype 実 target bank の前提を直接埋める。Strict 3.516秒 / 2,295,020 KiB、K 5.798秒 / 1,976,328 KiB、標準3公理。

再開手順：共有 dispatcher のみ。Ordinary は受理済み Top を import する。Actual77 は Actual77Base の受理後に投入（旧ソースの exact dependency replay が先）。各 TICKET の SHA を queue.py で現行ソースから計算し、元の歴史的ソースを上書きしない。単なる LEAN_PATH の復旧を独立検証済みと数えない。
