# NARROW-ROOT — 既存3欄をそのまま消費する

- **K**: RectangularH3.Backwards107.Parametric.actual_narrow_middle_endpoint : Middle。元 ActualNarrowChild.lean のSHA-256は4b069bc8491dba5cc0058b306eb011d6f654c1d4381f61aebed08e78b80f9beb。元ファイルのimportは ParametricChildMiddleProbe と MiddleFinal28。3証明は Packet.Lower26.smallLower、SplitBatch27.Narrow.smallUpper34、SplitBatch27.Upper35.smallUpper35。
- **I**: 実装先 InstantNarrowRootConsumer.lean。入力は旧版PaperInputsではなく同じParametricの PaperRows tail full と実際のhThird。型と完全な実装は以下。
- **B**: hThirdと残10欄を別単位から渡す。Instantはここで標点や幾何を作らない。

    import ActualNarrowChild
    namespace RectangularH3.Backwards107.Parametric
    theorem instant_h3_with_narrow {tail : ℕ → ℕ → Prop}
        (hThird : ∀ {a b : ℕ}, 4≤a → a≤b →
          (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1))
        (hRows : PaperRows tail full) : H3Exact :=
      (exact_parent_iff_residual_after_narrow hThird).2 hRows
    #print axioms instant_h3_with_narrow
    end RectangularH3.Backwards107.Parametric

入力ファイルは元ActualNarrowChildと固定依存のみ。hThirdは第三ギャップの残差を消費する継続で、これだけでは第三ギャップ全域を証明しない。既受理H3子を使う場合は同モジュールの reference_child_iff_residual_after_narrow。H3ExactからUpstreamH3への既存同型を使い、定義のr・有限格子・上端・量化順は変更しない。

    lake env lean -j1 -M3350 -DwarningAsError=true -R src -o obj/InstantNarrowRootConsumer.olean src/InstantNarrowRootConsumer.lean
    lake env leanchecker -v InstantNarrowRootConsumer
