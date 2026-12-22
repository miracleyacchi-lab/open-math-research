# 元拘束チャート hInv — 次の実装で消費する型

この文書は証明済み結果ではない。1328の同一固定幾何とHallの余因子置換を、同じguard上の変数写像へ接合する手順。

1. 元データ：有限 owner ごとに ambient 列 U_i。ピボット付き消去で U_i∩U_next と U_i∩U_out の基底を得る。基底行列は全 owner による同じ ambient 変数に依存し、交差次元および二交差の disjoint を同時に確認する。固定してよいのは局所特殊化のみ。別の受信先用に作った ambient 配置を最終評価点に貼ってはいけない。
2. Source の列ブロックは「基本ラベル上 W の基底」「Δ·D*W′ の基底」「指定部分を含む Out 逆像の残り」「全体の補空間」。W′を W と独立な raw 表とせず W·C′ で表す。WCも W·C_C とし、[C′,C_C] の可逆で同じWの分割を表す。Δ は使用する slope 分母の積。Δ≠0 なら Source の部分空間は分母払い前と同じ。
3. Target は「Next交差の基底×自由GL」「Out交差基底×自由GL」「Ui にある自由残余列」。Source の W/Out が基底なら 1328 Admission の Target=det(Source)⁻¹·J·Source は元 J を正確に読戻し、該当ブロックは固定物理交差の中にある。rank guards と Target の許容変数への読戻しが必要。
4. hInv の許容置換 π: 元 basic ラベルの slope, W, Source 補空間を同時に置換し、使用しないラベルと指定の補助変数を保持。D0/D*の作用は two_slope_receiver_covariance_0113 により同変。Source′=P·Source, Target′=det(P)⁻¹·Target にするとHallの X2OwnerCofactorAction1328 で J′=J·P⁻¹ が成分ごとに成立。Target の列を共通非零スカラー倍するので物理交差所属と該当rankは変わらない。Guardに特定ラベル選択由来のH0/Hall小行列式を入れない（置換で変わる）。これらは rank profile を得てから積で交差する。
5. 局所非零性を同じ自由変数空間に戻すには、各局所特殊化の全 geometric requirements を実際に満たす証人を供給し、固定した ambient 交差ピボットの一般表示に読み戻せることを示す。rank/分母guardだけの非空性とH0/Hallの局所非消滅は別。全受信先を個々の本証明で共有するのは変数空間のみ、特殊化点は異なってよい。最終点の共通性は有限積の非零性による。

## 全元平面の cotype guard の具体的候補
Ui はフル列階数の ambient 行列 X_i の像。各二平面で [X_i,-X_j] の全行階数を非零小行列式にする。必要次元和≥bなら、それぞれ先頭/末尾の座標部分空間で証人がある。異なる i,j,k で三重交差ゼロは二段同次系 [X_i,-X_j,0; X_i,0,-X_k] の全列階数で供給する。M_i+M_j+M_k≤2b なら、各平面の座標除外集合の大きさ b−M_∗ の総和は b 以上なので、除外集合が全座標を覆うよう構成でき、三重交差はゼロ。この一条件ごとの座標証人は異なってよい。全条件を同一 ambient 自由列環に載せ、有限積を使う。ここで作る平面guardだけでは、局所H0/正の枝・Hallの特殊化や raw chart hInv はまだ従わない。
