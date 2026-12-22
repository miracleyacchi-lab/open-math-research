# BAND91 第3・第4ブロック 2159
- W23/W34は2113のsource/olean/strict/Kの一致する受理票に固定。W22/W33も2033保存の対象。原raw91seed1、共通対核35、元の初期腕・ドナー方程式は変更しない。
- 次はW24（old52/fresh53,54/donor115）とW35（old76/fresh77,78/donor126）。前carryと実腕の受理によってのみ実Cを解放。同じ実Vの35行を単一チェック。最初の候補ではVBase/35行同一性/実C等式を1モジュールへ結合し、独立kernelでも受理されるまで短縮成功と数えない。
- 終端はW32入力24・ランク24、W41入力17・ランク17、両方残る自由変数Fin0。後者を行24と同じランクにしない。最終のhblock3/4は各実carryを順に連結し、Fin0を既受理の `band_terminal_onesided1818` に渡す。
- 再開: `python -u h3-link-2159/Windows/advance.py`。単一 `h3-dispatch-2159` のみ。既受理物のハッシュ再照合はするが、Leanの再検証をしない。

実証された短縮: `Band91Window35CActual1858` fused版は元のVBase、35×29全係数同一性、元Cとの等号を構成し、strict 4.415秒/2,633,004 KiB、独立K13.624秒/2,424,156 KiB、標準3公理で受理。object SHA256 `23a205d4ae0550983dd15ee2ce7f4fde67086dd60e4107b32c3935e6c9387a74`。実C供給と最終carryは別。後続では入力幅≤31の同型だけに同じ方法、幅32以上は安全な1×35行の分離方式（3分割に戻すのではない）を採用する。

### W35実carry受理
`RectangularH3.LowDeficit.BAND.band91_window35_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 76 77 band91W34Post1858) : bandCarry1818 z 78 79 band91W35Post1858`。
object `12439ee0c9e24172631831d5be6d035ed3f569a83b4b94754a0a49736d0f1e7b`、strict 3.838s/2,633,384 KiB、独立K11.786s/2,329,112 KiB、許容3公理。W34を再検証せず元の旧・fresh・donor係数を結合。残自由次元5、ブロック零・GridSpanとは別。次W36はold78 / fresh79,80 / donor127。

### W24実carry・最終凍結
`RectangularH3.LowDeficit.BAND.band91_window24_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 52 53 band91W23Post1858) : bandCarry1818 z 54 55 band91W24Post1858`。
object `a81a6205995f50b89a80ee542bc2279c8ef3242381c25382d46bcc89fe557b53`。strict3.663秒/2,633,472 KiB、独立K8.993秒/2,329,424 KiB、標準3公理。実Cの束ねた版も別受理 object `0d4aab7479f30411cd46985ad277fc7e1cef4fae4d392aaeca837763c89731a6`、strict3.037秒/2,633,236 KiB、K9.886秒/2,426,264 KiB。
W25とW36は実carryなし。W25 donor116の物理読戻しは既存投入により受理（object `aade0f7ec8074354d1067eb61dd41dfa8bee5990101a487b4677eb6e95ca4866`）。各残り旧読み出し、fresh腕、実C/Carryを別々に供給する。W25（旧54、fresh55/56、donor116）、W36（旧78、fresh79/80、donor127）のソース・投入票を保存。W32/W41終端、第3/4ブロック零、GridSpan、公式除外はなお未達。新窓のローカル投入を止め、既存の親single dispatcherには介入しない。
