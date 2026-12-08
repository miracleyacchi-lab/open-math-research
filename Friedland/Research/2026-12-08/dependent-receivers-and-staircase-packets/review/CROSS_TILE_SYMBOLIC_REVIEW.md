# Small actual cross tiles: symbolic readback

2026-12-08 JST。担当: literature agent。

対象 `/workspace/scratch/811277683bbe/cross_tile_controls/PROOF.md`、SHA-256 `d65f63de58e9526240e46ff3211b70b28fb1ae91422149e24fc70e0ffc6f6007`、5117 bytes。

三つの actual-factor templates と conormal の手消去を読み、必要な full-rank facts に欠落を認めなかった。`verify_cross.py` 又は determinant computations をこのレビューで再実行したとは主張しない。

## 3×3×3

各 cell の conormal は、P の coordinate direction eᵢ と Q の uⱼ の両方を annihilate する一次元空間であり、掲載された九 cells の表と一致する。三 probes の九 equations は掲載通りで、第一 probe から x₂₂=x₁₂=0 と x₁₁+x₂₁=0、第二から x₂₃=x₃₂=x₃₃=0、第三から x₃₁=x₁₃=x₁₁=0、従って x₂₁=0。全ての unknowns が消える。

## 3×3×2

P/Q equations から得られる三 parameters の表を列ごとに確認した。probe の coefficient matrix は

\[
\begin{pmatrix}0&2&-1\\-2&0&-1\\1&-1&0\end{pmatrix},
\]

その determinant は −4。従ってこの actual first-only probe が三次元の residual conormal を全て消す。

## 3×2×2

P equations 後の F₁=b₂*⊗α、F₂=b₁*⊗β、F₃=(b₁*−b₂*)⊗γ は正しい。Q₁ は β₁=α₁=0、Q₂ は γ₂=β₂=0、Q₃ は γ₁=α₂=0 を与える。従って追加 probe を必要とせず full rank である。

これらの手消去は、保存された full literal determinants −1,−4,−1 と整合する nonzero-rank certificates である。27×27 と12×12 の determinant の符号は列順に依存する保存検証の値として引用し、この監査では fresh full-matrix sign calculation を行っていない。full column independence から whole-probe prefixes の optimality も従う。全て小さい固定 bases の検証であり、一般 theorem は別の block assembly と common-factor open の証明を要する。
