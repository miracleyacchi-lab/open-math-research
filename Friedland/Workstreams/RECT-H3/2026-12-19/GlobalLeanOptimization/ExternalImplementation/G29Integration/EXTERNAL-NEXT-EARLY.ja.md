# 次の外部AI担当：EARLY Gap2 の物理列を商へ送る接続

渡す資料は 03_EARLY.txt の E1。対象=(11,17,28;97) の同一配置だけ。一般 early 証明も、既存の63×61有限体証明書の再計算も依頼しない。

最初に受信先 g=0 の所有者行で、Y=[I;B] と P=[−B I] が同じ生の配置から出ており、固定幅 M=8,K=9 で、quotient 評価が「下側座標−B*(上側座標)」となることを、既存 Mathlib の `Matrix.fromCols_mulVec_sumElim` を再利用して出す。局所の型付き出口：

    theorem early_gap2_receiver0_quotient {F : Type*} [Field F]
        (B : Matrix (Fin 9) (Fin 8) F)
        (u : Fin 8 → F) (v : Fin 9 → F) :
        (Matrix.fromCols (-B) (1 : Matrix (Fin 9) (Fin 9) F)).mulVec
          (Sum.elim u v) = v - B.mulVec u

この式を `second_gap_residual.py` の g=0 の実 `P[g] @ Y[j]` の係数へ結び、普通列と、同じBで正規化した補正列を明示する。前所有者圧縮 Q_g の代表や次元を推測せず、既存証拠の Z_g,Z_(g-1) から出す。実配置への接続を示せない場合、上の形式式と、未供給の同一点の条件を別に返す。形式式を複素 GridSpan と呼ばない。元の目標は `GridSpan 11 17 28 (expected 11 17 28)` のまま。G29、OUTERの丸め、本線の狭幅などとの重複実装はしない。
