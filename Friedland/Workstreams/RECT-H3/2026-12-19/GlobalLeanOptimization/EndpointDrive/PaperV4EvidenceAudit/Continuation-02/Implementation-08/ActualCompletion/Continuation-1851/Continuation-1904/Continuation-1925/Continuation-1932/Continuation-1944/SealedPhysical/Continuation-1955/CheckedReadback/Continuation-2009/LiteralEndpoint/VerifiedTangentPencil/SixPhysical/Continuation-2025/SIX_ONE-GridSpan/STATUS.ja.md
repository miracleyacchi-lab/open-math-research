# SIX_ONE の無条件 GridSpan

- `actualD1_grid_unconditional`: a=6、b=3k+s (k≥9, s<3)、c=2b+5 または 2b+6、r=4b−1 の GridSpan。追加の幾何仮定なし。厳格Lean・独立カーネル・標準公理監査に合格。
- `actualSixOne_critical_grid`: b≥27、deficit(6,b,c)=2b+1 の公式臨界階数に同じ構成を接続。SIX_ONE の当該範囲を無条件に閉じる。firstAxes 全域や H3 全体の完成ではない。
- `paperRows_of_withoutSixOne`: 既存 `PaperRows.firstAxes` と字面の一致する固定インターフェースに閉じた枝を差し込み、残りを正確な補集合として保持する定理が両検証に合格。原本 `PaperOrder126` を直接 import する版は別に収録。さらに既合格の387・matching・Pencil・Spareに続けて公式残存端点からSIX_ONEを除外する同値も両検証に合格。
- メモリ対策は `SixOneOddBudgetD1` と `SixOneD1Balanced` の umbrella import 置換のみ。証明本文は無変更。Lean4.33.1、-M3350、共有ロック・メモリ最低値を固定。旧オブジェクトは保存し、狭い新オブジェクトは別の探索先でのみ使用。
- 第三ギャップ: b=2a+1,c=3a+2 の実Spare所有者構成を全 a≥4 で別定理として独立検証。既存387・matching・Pencilに含まれない (55,111,167) のG9等号例を含む。残るArchiveとG9全域は未了。
- SHARED_SPINE: 同一実接触空間の旗下界から式(4)へ接続した。相殺・旗・式(4)の供給には実接触次元恒等式および実Schubert条件が前提として残る。無条件 GridSpan は未証明。

第4版・統合稿・既合格の証拠は無変更。公式提出・PRなし。
