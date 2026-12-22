# BAND91 同一原配置の独立ブロック3–4（2033）
- 基礎: raw91seed1、原対核、`Band91CoeffSystem1858`、隔離された support block `k.val / 24`。既受理W11は再検証しない。別レーンがW12–21を担当。
- W22の独立初期化: fresh labels 48–50、donor113、Fin0旧係数、C 24×33、Fin9残自由。
- W33の独立初期化: fresh labels 72–74、donor124、Fin0旧係数、C 24×33、Fin9残自由。
- W32: C 24×24 / Fin0、W41: C 24×17・L 17×24 / Fin0、いずれも同一原物理Cへの現物読戻しを必要とする。W41に24ピボットを強制しない。
- 両初期化の前ブロックcarryへの依存はない。各support外の零は `band91_block_coeff_system1858` で原方程式を保存する制限を採用。
- このレーンの出口: `band91_block3_zero_2033` と `band91_block4_zero_2033`。全42窓の実carryと4ブロック出口が通って初めて `band91_grid_of_four_coeff_blocks1858` を消費して `GridSpan 13 13 91 134`。数値確認・生成・受理・公式切断は別。
- 既受理を照合してから外部依存を送る watcher は `Windows/watch-blocks.py`。唯一の検証器 `h3-dispatch-2033` だけが厳格・独立Kを実行する。
- `TAPE-SHA256SUMS` は使った原テープ397入力を固定。生成済みの全20窓について実際の旧ラベル・終端・ピボット位置・局所積が原テープと一致することをPython側でも検査したが、これはLean受理ではない。
- 後段 `Windows/gen_grid.py` は4ブロックの同じ係数型の出口がすべて物理受理された場合のみ投入できる。厳格・独立K票がなくても別の仮定を足して投入することはない。
- 普通窓と独立リセットのgenerator不一致を修正。W12で露見した Boolean `start` と前窓B内の行offsetの衝突を `reset` / `off` に分離した。こちらの未投入18普通窓すべてで前窓の実carry引数、当該OldReader import、前窓Bランクを静的照合した。リセットのみFin0初期化・支持外零仮定。既受理物は変更していない。

## 正式受理（20:59 JST）
- `RectangularH3.LowDeficit.BAND.band91_window22_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (outside : ∀ k : Fin 91, k.val / 24 ≠ 2 → z k = 0) : bandCarry1818 z 50 51 band91W22Post1858`。olean `1db1a6bb102c14d7361505bc182941a111dece9ab81fd914bf80d7133f9845dd`、strict 2.612秒/2,629,088 KiB・K 6.630秒/2,323,272 KiB。ロック外0.004秒、保持12.335秒、queue289.807秒。
- `RectangularH3.LowDeficit.BAND.band91_window33_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (outside : ∀ k : Fin 91, k.val / 24 ≠ 3 → z k = 0) : bandCarry1818 z 74 75 band91W33Post1858`。olean `223684d8ed60f7ee7e96be90f7b6603486fe2963cb16bc1325cb4d8a5b3f60b7`、strict 3.265秒/2,629,084 KiB・K 10.224秒/2,323,372 KiB。ロック外0.005秒、保持17.476秒、queue245.039秒。
- いずれも同じ原座標、帯外零の実係数族を入力とし、前ブロックのcarryはimportしない。許容標準3公理。W23–32、W34–41のcarry、ブロック3/4の出口およびBAND91全体の無条件GridSpanと公式除外はこの時点で未達。

## 21:02 JSTチェックポイント、再開位置
- P7上でBAND91が残る証明は親レーン `Band91LiveAfterEvenShortShift2033` で別途受理。本レーンのW22/W33は実carryのみで、最新公式根からの新規除外は0。
- 次の普通窓 W23: 既受理W22から旧50を35×9で読戻し、実腕51・52とドナー114を消費。W34: 既受理W33から旧74を同様に読戻し、実腕75・76とドナー125を消費。前者の直接原資料と数値証明書はキュー、後者の検証も未受理、両者のC/carryは未投入。W41のFin0核の候補・キューはあるが正式受理なし。
- 本レーンの追加投入・priority watcherは停止、親の単一verifierには介入していない。次回は `Windows/watch-blocks.py`、実受理4本のSHAを確認してから `Windows/gen_grid.py --submit`。すでに受理されたreset proofsは再計算しない。
