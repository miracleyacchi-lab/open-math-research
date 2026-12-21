# BAND pilot：同一実行列の局所Wと共通のパック積

固定pilot (13,13,95;135) に限定。D8とは原実点・物理行列・Nを共有しない。共用したのは既合格 zmod_product_row_of_exact_pack。既合格実C9の34係数は win0_C9_actual_tape1248 で使用し、再検証していない。Wは元の win0WSmall を局所Nat語に戻し、旧の win0_physical_factor により真の win0Physical win0K と結ぶ。

基数2^26、法1009、桁上界は34×1009²。pilot行9の列0–1：Wは34×2の入力タイル、元のWを17行ずつ読み戻す。CWは局所語とC9から一度の等式で2列を照合。旧の巨大CW展開は行わない。proofが通るまで数値候補の一致は加算しない。

再生成：ルートから python render_cw.py ROOT 2 0 OUT。INPUT-PINS の元記録を照合。Lean 4.33.1、-j1 -M3350、warningAsError、独立leanchecker -v。D8担当の一般行バッチとは重複せず、このpilotは既存の共通パック定理の具体入力だけを供給する。

行9の実行列・列0–1を受理。完全修飾名 RectangularH3.LowDeficit.BAND.cw_physical_9_0W21312 (j : Fin 2) : win0Physical win0K 9 (cwCol0W21312 j) = win0A 9 (cwCol0W21312 j)。物理W 68係数を二分割して受理済み。W0 strict/K 8.705/3.741秒、W1 4.859/4.158秒、実CW 3.183/3.841秒。各許容3公理。合計16.747/11.740秒、ピーク3,301,884/2,865,888 KiB（共有ロック待ちを含まない）。以前のCW0巨大展開OOMとは別ルートで、今回は元実係数に接続した2成分が通った。全域の速度はまだ判断しない。

ここで物理hAは残388/720、hPair ANは残4,585/4,590で変更なし。実対の全ピボット、実スライス、全carry、終端零化、無条件GridSpan、公式除外は未達。旧980端点は再検証しない。

続く列2–5も同じ実CWとして受理。完全修飾名 RectangularH3.LowDeficit.BAND.cw_physical_9_2W41312 (j : Fin 4) : win0Physical win0K 9 (cwCol2W41312 j) = win0A 9 (cwCol2W41312 j)。後半Wを17行同時に読む試みはStrict interpreter OOM 7.391秒/3,431,952 KiB、独立未実施。その後半のみを8行と9行に分け、既受理の最初の17行は再走しなかった。受理分の計算時間はStrict 21.407秒、独立18.068秒（共有待ちを除く）、ピーク3,371,048/2,939,824 KiB、許容3公理。実CW出力単体は5.039/5.130秒。当初の2列と合わせ実hA 336/720、残384/720、hPair AN残4,585/4,590。6列の合格は全帯・全窓を意味しない。

2–5列は render_cw.py ROOT 4 2 OUT の後 split_w2.py OUT で再生成する。生成結果は固定ソースとバイト照合済み。実W照合が帯幅の上限を先に決める。ケース分割した物理Wローカル語を次のC行でも再利用し、同じ列のWを再検証しない。

公式起点 official_after_a17_fifth_d9_and_d7_1104 の固定ソースと旧端点表を照合し、D7切断と非交差を含む算術censusだけを再計算。旧表中Scope+Cap 822、旧表外の同階数右端10、pilotはlive/cap、D8は旧表外。ScopeAuditに原hashと結果、3つのTSVの旧受理censusからのバイト一致を保存。これらはrank/Lean証明の新規再走ではなく、公式除外は依然ない。
