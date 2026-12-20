# G29 時点バッチ — データだけを検証する独立単位

**K**: G29TemporalCompact01L.checked_rows : (List.range n).all rowOK = true、checked_observer : obsOK=true。8時点の元で、初期・終状態、整数行等式、観測等式、桁マスクを検査。G29KrylovTemporal.temporal_step_of_exact_pack は合同化、G29KrylovTemporalApply.temporal_steps_of_sparse_exact / observer_of_exact_pack は疎支持を消費。G29PartialPeeling.det_nonzero_of_partial は実際の残差にのみ適用。34ブロックの元レシピの実証明は再検証しない。

**I**: 実装先 G29TemporalBatch<id>.lean。使用する既存定義は同じ基数 2^32、10bit状態、22bit商、22bit辺（12bit列番号+係数）。固有の入力は split_<pair>_<bank>.json、1本の連続traceで生成した時間区間の状態・商・観測と両端。Replay/stream_batches.pyと承認されたバッチ幅を使用する。既存8時点は skip-prefix 8 で除外。試験で通った場合だけ32時点を本番へ。テープの生成はLeanの受入ではない。

出力する定理型は各namespaceで次の3つ。実装は同じ決定判定で、リテラルや係数を推測しない。

    theorem checked_observer : obsOK=true := by decide +kernel
    theorem checked_rows : (List.range n).all rowOK=true := by decide +kernel
    theorem boundary (i : ℕ) : Previous.getLast i = Current.getFirst i := ...

境界の完全な手順: 同じreadTape幅を使用。by decide +kernel で Previous.lastTape=Current.firstTape、rowTapeとobsTapeの同一性を検査。getLast、getFirstをunfoldしてパックの等式を書き換える。最初のchunkの開始を数値cert vと照合。最後の端点では同じ実残差行列Nのpowerの命題をつなぐ。個別に先頭のNから評価し直さない。

**R**: 実行列との一致（非零だけでなく省いた零）を Small01.Bank0/1.exactScaledNat, exactSupport, temporal_action_match で供給。これが未検証のpairは担当外。合同化は temporal_batch_of_tapes の厳密な入力に渡す。**B**: 全2nモーメント→Krylov–Bézout→残差のdet→部分剥離と左右の核→共有2×2→所有腕後の元行列→G29Fixed34Endpoint.grid_fixed_g29_of_small4。条件付き終端は全体でない。

    lake env lean -j1 -M3350 -DwarningAsError=true -R src -o obj/G29TemporalBatchID.olean src/G29TemporalBatchID.lean
    lake env leanchecker -v G29TemporalBatchID
