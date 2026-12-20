# 2026-12-21 00:24 継続：検証済み差分と次の実装
第4版、統合稿、従来合格分は不変。研究ブランチであり公式提出は行わない。Geminiへの追加依頼なし。

- SHARED_SPINE：元FULL_MULTIBATCH §3の全scalar放射について、元座標への読戻しと線形独立、同じ物理核への加入、残り核とscalar放射による分解が厳格・独立に合格。元first・later・Schubertの同一点を作るソースを回収し Stage に置いた。Coreの残余座標から旧core核全部を回収するNative合成、真正接触、式(4)、Case3aは別。
- HIGHER：既合格の幅65は再検証しない。旧HigherFiniteEndpointMonotoneはその式に対する単調性定理だが原判定への消費不可。C2は E/L+(1+L/D)(L/f)、refined-smallの追加項は E/L+1+L/D。C1の E²/(Lf) の E は元の数値のまま。原式・整数判定の等価性を別モジュールで検証中。t=0のmarked scalar basisは厳格・独立合格。固定cで同一証人を使うf区間について原式をそのまま端点検証する構成、Pythonによる圧縮再生は数値とLeanを区別。
- 第三ギャップ：a=15,b=46–54 と 55–57 の新公式除外が厳格・公理監査・独立合格。既存b=39,41–45と合わせ同aの18形式。一般G9のG8/G2について、元Vandermonde点での階数1排除を別実装中。高階数と全域は未合格。
- POLES：Aug1はRank/Offsetを元の同じ実行列の商の等式として厳格・独立合格。Aug2以降と全余接写像は別。FIVECOREの3予備行・既存10票は固定、全マークjoint recordの追加実装は進行中。
- G29は右銀行の新しい部分receiptを保存。既存34/38ブロックは不変。CENTEREDの(42,74)幅全体とUPPER47の新規2鍵は元定理とは別の検証単位。
