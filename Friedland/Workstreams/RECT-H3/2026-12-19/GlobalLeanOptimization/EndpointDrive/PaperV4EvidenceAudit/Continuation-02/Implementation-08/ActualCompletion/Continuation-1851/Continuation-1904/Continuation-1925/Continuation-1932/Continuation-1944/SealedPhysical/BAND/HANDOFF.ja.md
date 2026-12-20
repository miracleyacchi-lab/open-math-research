# BAND: (13,13,95;R=135), window0, 元の実行列→完全核基底

元ソースは pilot-exact-nullspaces.json の (stage=window,label=0)。SHA-256
61a51877c3c5044b113afab1ef8a128b47b6307c4690d810121f040d34015a32。raw trace は
f9e980605de695d7374f112b6cc6305077945cc895f4540a0d6794a52021641a。保存した窓は
A:24×30、L:24×24、N:30×6。ピボットは0..23、自由は24..29。slice0..2 K は元の
同じ各24×34資料の核基底。第三ラベル95、重み673,894,825。実腕順序は
第一座標1..12、次に第二座標1..12。実原点の取り替えなし。

## 受理済み
- 13項に圧縮した実腕収縮の型、実標点座標、実重み、同じ積への転写:
  BandWindow0PhysicalAxes/CForm/CRead/Weight/Readback（strict + 独立 K）。
- BandWindow0ExactData、ExactGlue、ExactRow0..7（strict + 独立 K）。
- ExactGlue の free-row identity は 6×6。A*N=0 と pivot 左逆の双方を
  exact_of_free_and_pivot で消費し、単なる次元一致ではない。
- pair-stage の全135実行、pair product cell(0,0)は別の既合格資料。再生しない。

## 新ソースと未完
- BandWindow0PhysicalRow0..23 は C の実13項読み戻しと C*W→win0A を同じ行ごとに確認。
  先頭行を試し中。未合格行を別行の検証で数えない。
- BandWindow0ExactRow8..23 の A*N=0 と L*A_pivot=I が必要。
- BandWindow0ExactAggregate と BandWindow0PhysicalAggregate は、各行の等式を
  行列の等式に組み合わせ、同じ win0Physical win0K の完全な核の一意復元を目指す。
- (0,0) 探索やランク・寸法だけでは代用しない。window0 が閉じても全40窓の
  同一実データでの段階輸送・代表端点全体は別。
