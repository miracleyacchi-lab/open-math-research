# BAND91 ブロック3・4、22:53継続
基準：W24/W35実carryの既受理SHAから同じ原raw91seed1のみを消費。前回チェックポイント以後に受理した物理arm56 SHA fb9d222c36c5c63b06e0ea5752b79d6fe63ad9fa869b599c54bfccbefd11590e を対応source/olean/strict/Kまで照合。arm56の物理とnative核復元は別であり、後者は開始時未受理。
W25は旧54の実読戻し（object 9a4e7971719a10fcdcd7316acfa719eeedae469d2e3ce75a92058bfbbcda8424）、正規化核（01406e7fd9da6f9bd376d8e5b363650b4cb0e7fe80c3ced998e2d594e7c2d0fb）、同じdonor116の物理までは受理。残るnative arm56・donor readback・実C fused・Carryを最短の次gateとする。
W36は旧78、fresh79/80、donor127。同じ前carryを検証済み状態から一窓ずつ進める。ブロック間のcarry混同なし。
再開：`python -u h3-link-2159/Windows/advance-2253.py`（親の単一dispatcher再開後のみ進む。既受理SHAは再検証しない）。幅≤31 fused、幅>31は1×35行を分離。W32/W41末尾はFin0。両blockのterminal/全four-block GridSpan/公式除外は現在未受理。

### 実carry W25・W36の受理
- `RectangularH3.LowDeficit.BAND.band91_window25_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 54 55 band91W24Post1858) : bandCarry1818 z 56 57 band91W25Post1858`。source `6ec0d011011941529164fd159ebceef9310d6160a7fc8f802a42c94c09b6537a`、object `dd2b3e94881ca58c6ebcd92fdcca4cdd920553d557ae16818aa8e03ede120ec5`。Strict3.018秒/2,624,604 KiB、独立K9.141秒/2,320,784 KiB、標準3公理。fused実C object88bde3ef…。
- `RectangularH3.LowDeficit.BAND.band91_window36_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 78 79 band91W35Post1858) : bandCarry1818 z 80 81 band91W36Post1858`。source `fbef580090e5f5cac3909f3e3c522e292c51fac4bfebdbf044cd9f1417401d79`、object `6f02ac13c8d1a586ed4ddbf9043cad12e8a17da7bad98416fceff6dc64e3fc88`。Strict3.769秒/2,624,404 KiB、独立K11.975秒/2,320,764 KiB、標準3公理。fused実C objectc6ded7ac…。
- 次：W26 old56/fresh57,58/donor117、W37 old80/fresh81,82/donor128。両方25列、実Carryが合格するまでは終端の代用にしない。
- W37実carry受理：`RectangularH3.LowDeficit.BAND.band91_window37_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 80 81 band91W36Post1858) : bandCarry1818 z 82 83 band91W37Post1858`。object `9f06fd6d0938de86009e381f3994e0d97e47f3c90e312836a1bb7dbe71f8d486`、strict 4.008s/2,637,460 KiB、独立K13.937s/2,333,592 KiB、標準3公理。幅25のfused実Cもstrict5.560s/K15.571sで余裕は小さい。追加の積証明束ねは採用しない。W38の34列は安全な分離（V行35一括）を採用し、old82/fresh83–85/donor129。

### 23:21 JST凍結・次の再開
- 今回の追加実carryはW25、W36、W37。W24/W35は前の受理票に固定。ブロック3はW22–25、ブロック4はW33–37の真の連続搬送。ブロック3/4終端・BAND91 GridSpan・公式除外は未達。
- 再開最小位置W26（old56、fresh57/58、donor117）：原物理arm57/58、donor117、arm57 native、物理packed C、正規化packed L·C、KernelDataとKernel は受理。arm58 native、旧積と実OldReader、donor FastRead、fused実C、Carryを同じW25Postから供給する。W26実Carry受理前にW27を投入しない。
- W38（old82、fresh83–85、donor129）：原テープから設計を生成済み。実carryとこの窓の新しい入力証拠は未受理。前のW37 pairedを消費する。幅34なのでVBase、35行V一致、実Cを分離し、終端Fin0まで同じ原配置。
- 受理78モジュールのsource/object/strict/KをSHAで照合。検証票の無いsource・queueは別記。親のSTOPを観測してローカル構成投入は停止。再開は `Windows/advance-2253.py` の、ブロック4 −940／ブロック3 −925。旧合格の一律再走なし。
