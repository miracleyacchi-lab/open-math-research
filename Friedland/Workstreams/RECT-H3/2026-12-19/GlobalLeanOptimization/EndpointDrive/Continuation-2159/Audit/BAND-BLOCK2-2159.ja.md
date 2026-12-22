# BAND91 第二支持ブロック 21:59再開
固定 (13,13,91;134), seed1/lag0, p=1009。同じ原実標点・同じ対核・既受理 W0–14 を再利用。受理済み50ペアはSHA照合のみ。共有dispatcher h3-dispatch-2159のみ、Lean4.33.1、-j1 -M3350、厳格22秒、独立17秒、標準3公理。ST/O/K の区別を保つ。

## W15実carry
RectangularH3.LowDeficit.BAND.band91_window15_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 32 33 band91W14Post1858) :
  bandCarry1818 z 34 35 band91W15Post1858
source 56831bf8455fc9ff8773e95b62f87069c60021bb574c9730a680abc77c3f301c
olean 2b62aa8e4f2e5c60340c287975fac2d3a3cc759665e07eb90795f5d349a5bc62
厳格2.642s/2663560KiB、監査2.459s/2626972KiB、独立4.365s/2322888KiB、保持9.592s・共有待機0.005s。
donor106、旧活動32（Fin3）、新33/34、幅25→rank24、新活動34（Fin1）。
arm34の初回物理モジュールは厳格22.092秒で上限停止。数学の不成立ではない。元のリテラルおよび正規化済み物理読戻しの証明を分割し、同一実行列の証拠を厳格・独立で受理。未受理初回は FastArms/Arm34/DiagnosticsTimeout。

次W16 (34,35)→(37,38)、donor107、腕35/36/37、幅34→rank24、新活動37（Fin10）。第2支持ブロックはW21で(48,48,Fin0)終端。端点GridSpanと公式除外はこの実carry単体では成立しない。

## W16実carry
RectangularH3.LowDeficit.BAND.band91_window16_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 34 35 band91W15Post1858) :
  bandCarry1818 z 37 38 band91W16Post1858
source 06b86adb84ec5c09cbb0a531dfc84f34a488b4220a73ebcef916fc1e5e5263bc
olean ef6964d6f0ccca314ddd5cfb40eef7a81a983468a0d2edd82d101f37cd5a8578
厳格2.868s/2677148 KiB、監査2.639s/2639524 KiB、独立5.116s/2336976 KiB、保持10.755s・共有待機0.004s、標準3公理。
三新規腕35/36/37・donor107、幅34→10自由を元の同じ実係数系で受理。
W17の実型は(37,38)→(39,40)、donor108、新規38/39、幅32→8自由。W17以降は同じ生成器、受理済み枝を再利用。

## 22:29 発行停止と残り
当担当実受理はW15・W16。連続実窓W0–16、別枝W22–24・W33–35を合わせ実窓23/42。零終端1/4。BAND固定(13,13,91;134)の無条件GridSpan・公式切断なし。
W17はpacked C数値等式 BandW17Physical1858Fast1858 のみ受理（source da620979cdc991c0f7d033aea35139daf49812706096aea9ab7920690abc3784、olean e2b8a137ff312d107787473414cdb69ecc500ecac7b66454f70f7334150a39bf）。W17臨界経路は原腕38/39、donor108、旧活動37、packed正規化。未受理の正確なticketsとregular-heldのVBase・35行V照合・CActual・Carryを保存。先のW18以降に新規発行なし。第二支持ブロックの終端には W17–21 と(48,48,Fin0)が必要。
