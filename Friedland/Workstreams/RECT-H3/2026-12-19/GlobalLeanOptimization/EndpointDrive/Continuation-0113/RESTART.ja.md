# 0113 最終消費から逆算した再開順

1. **P35 / D2:** `Audit/Source/P35ExactD2AndG290113.lean` は D2 二点と
   G29 の残存だけを証明。固定 GF5-42566 のデータは
   `Archives/GF5-42566-Data0113.tar.gz`、先行 receipt は
   `Archives/GF5-42566-Data0113-receipts.tar.gz`。受理した
   `check_hQS`、`check_hD` はそのまま供給し、
   hG/hQR/hRad/hHG/hHS/hOwn/hDonor を残りの検査と実輸送から埋める。
   源証明を一括検査せず `General/Replay/replay-42566-numeric.sh` と
   差分の両相 receipt を使用。`General/Replay/GF5-42772-SOURCE-PINS.txt`
   は第二点の3709宣言が既存分割11片と元の順序・本文で一致したことを
   示す。第二点の strict/kernel は未実施。次はこのデータの第0片から。
   最新 P35 に対するそれぞれの証人供給が終わるまで P36 としない。

2. **中央:** `Audit/V24-X2-CORE.ja.md` と `X1/RADO-NEXT.ja.md`。
   有限 Rado の真の帰納で代表を選ぶ。`quotient_representatives_lift_0113`
   の入力は、選ばれたブロックの実第三ベクトル写像の商像に入る独立代表と、
   商の次元ぶんの互いに異なる元ラベル。§8.49–8.51の H₀/(74)(75),
   (77)(78) をそのまま用いる。通常 K 列と例外 B′の実 rank、
   使った第三方向の補集合、η/θ/δ の読戻しを別々の構成にせず供給。
   算術 `x3_actual_choices0113` は同一 z を返すが、点ごとの実係数
   上下界は仮定。X.3/X.4の全葉を回す前にV.6とX.2の物理消費を閉じる。

3. **G29:** `G29/RESUME.ja.md` の受理位置から受信先0の完成行の真の
   全射へ進む。次いで各 Fin25 について同じ原ラベルの raw t と
   P/Q の全射・実核、`cyclicProjectedCompletion0005` の全射を構成。
   条件付き `RectangularH3.G29OneTarget.grid_of_native_receiver_witnesses0027`
   がこれらを一つの元 raw 点にまとめ、原 GridSpan へ戻す。
   `Cyclic/RESUME.ja.md`。V24 W.3–5 の別配置を混ぜない。

4. **一般G9:** `G9/README.ja.md`。固定印の全物理占有チャートで、
   原ラベルの hLoss/hChart、共有橋一回の厳密予算、元のG2行列の同一点
   hzero を順に供給。V24 W.2 の片側純積グラフの条件は実配置で
   検証する。チャートの局所形・DPの値だけで二受信先の追加列の
   span を推論しない。
