# HIGHER §3: raw hU の残りと実装順

対象: sqrt/no-discount のみ。原 HIGHER.md §3（blob 9890c05652b4bcc9e78cf9b9b0622d22a3c0901d）。前回4宣言は再走しない。

実レコードの非零証人に必要なのは、抽象 normal-frame の到達性をもう一度示すことではない。最初の二私有水平行を並べた `E × 2B` 行列を M12、第三を M3、任意の後続所有者を Mi とすれば、実初期チャートは次を使う。

- rank M12 = 2B。V1,V2 はこの二行の像そのものとし、D0 は選択した同じ補空間。
- rank [M12 | Mi] = E（i≥3）：共通商射影 π を各所有者水平行に制限して全射。既合格 fixed-projection に渡す P0 は単一の Y0→D0。
- rank [M1 | M3] = rank [M2 | M3] = 2B：第三所有者の ker P0 の各初期Vブロックへの射影が単射。例えばV1成分が0でP0成分も0なら、その像はV2∩U3に属し零。F3単射により原ベクトルも零。V2について対称。
- 個別rank条件の非空だけでは不足する。これらを元の保持セル座標の指定minorで表し、対象Schubert多項式と同一環上で積をとる。水平行とスカラー共有セルを別々の生データに置換しない。
- 上の基準配置から F_i と保持水平行の像の同一性を既合格 private gauge で使い、C を記録するとき共有セルの値を変えない。初回 literal row-sum 核・全実辺の append を同じラベルに戻し、anchored fibre を原変数に適用する。未使用行のスペア写像はその後、既合格 t0 処方で同一商に配置する。

未閉包は、この正確なチャートから作る全保持レコード評価が対象Schubert多項式を非零にすることと、全窓ではなく全所有者ラベルの row-append / 三スロットを一つの raw roster に載せること。新規公式除外・無条件GridSpanはこの段階では主張しない。

個別rankに共通の標準証人は V1⊕V2⊕D0（各 Vj≅Y0）上の M1 y=(y,0,0), M2 y=(0,y,0), 各 Mi y=(y,y,P0 y)（i≥3、P0 onto）。この証人で非零となる固定minorを取り、Schubert pullbackと積にして対象記録を選ぶ。その記録で得た私有ゲージの係数は固定し、同じ保持セルに戻す評価式に使う。一般にゲージ自体が多項式的に変動すると仮定しない。

## R3 再開結果
`RectangularH3.LowDeficit.higher_actual_pure_core_append1159` は保存Pendingソースを変更せず strict 4.083秒 / 2,784,516 KiB、独立 2.980秒 / 2,431,904 KiB、許容3公理。ソース・object・原ログは `Verified/Higher/`。

h=3 の後続行は F3=(H1,H2,P0) から各 i に対し中間行 (H1+F1 A_i,H2,P0)、終点 (H1+F1 A_i,H2+F2 B_i,P0) の文字通り二辺。多項式表のアンカーを共通のゼロ差分ラベル、端点を (i,第一変更)/(i,第二変更) と選べば、二種の所有ブロックを区別したまま `higher_actual_anchored_fibre1159` の端点非一致を供給できる。行数は三初期行＋2(k−3)。特定ターゲットの私有行写像は上の共通 P0 と等像ゲージで戻す。

`RectangularH3.LowDeficit.higher_actual_initial_core_labels1226`：元の各ブロック投影と同一 P を消費し、三初期行（I=Fin 2, 最後のUnit）上の literal row-sum の全射性と実純積核基底を供給。既合格 append の入力そのもの。R3 strict 2.915秒 / 2,241,436 KiB、独立3.246秒 / 1,920,440 KiB、許容3公理。R1/R2 の型・展開失敗は Diagnostic のみ。実全ラベルの hU と無条件 GridSpan は未完。
