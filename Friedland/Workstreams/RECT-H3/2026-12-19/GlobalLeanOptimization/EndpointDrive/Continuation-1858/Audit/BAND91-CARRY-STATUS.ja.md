# BAND91 18:58 継続
固定物理配置：(13,13,91;134)、seed=1、lag=0、ZMod 1009。18:18 の
window 0 の数値証拠、元の PM 座標と同一対核を再検証しない。

window 1: donor92・old slice2（9変数）・fresh slice3,4（各11変数）、
24ピボット、その後は7変数、active slice4。window1–10 は各old
reader が1枚で、window10 は次元0。4区画の独立性は受理済み。

生成器 gen_product.py は既受理 PackedMatMul1312 を使う証明書（和を
原係数で再展開せず行ごとの厳密多倍長等式を使う）。C・正規化・旧
reader の数値等式と物理読戻しは別々に監査。gen_donor.py は物理腕式
の同じ座標との一致、gen_norm.py は正規化によるカーネルの必要方向。
gen_old_reader.py は前段 H×B、gen_window1.py はV、実Cの供給、
window1_carry.py は実係数系を消費する。一方向の不変条件のみで、
退役 slice の零も保存する。新しい証人は導入しない。

残存：実 D/C と旧・新 reader の同一物理読戻しから全窓の carry を
供給する。真の末端 Fin0 を4区画で得て親の消費定理に渡し
GridSpan 13 13 91 134、最新根の切断へ。部分受理は公式除外ではない。

## 受理した移送
- W0 の任意係数系への既受理証拠の接続:
  RectangularH3.LowDeficit.BAND.band91_window0_coeff_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) :
  bandCarry1818 z 2 3 window0PostReader1818.
  Strict 2.828s/K 2.558s、標準3公理。ソース/オブジェクトは同名receipt。
- W1: RectangularH3.LowDeficit.BAND.band91_window1_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 2 3 window0PostReader1818) :
  bandCarry1818 z 4 5 band91W1Post1858.
  Strict 2.650s/2,671,560 KiB、K 3.163s/2,329,356 KiB、標準3公理。
  21a894c4290048b1686bce662530a149ca8a20e4e1c450a2061bb2a00d441198
  → 51848a08992c07206c175c8f363102977016ecb1b2deec81568549515670dca6。
  同じ物理行列上の7変数。slice4が active、0–4の退役込み零不変量。
- 現行根で BAND91 は厳密に live：RectangularH3.Backwards107.
  band91_live_after_even_pure_quota_1858 : Strict 13 13 91 ∧
  scopeAfterEvenPureQuota1858 13 13 91 ∧ Cap scopeAfterEvenPureQuota1858 13 13 91。
  h3-root-1858/Band91Live（Strict 2.686s、K 4.149s）。
- W2以降は gen_regular_window.py（台帳の m,d,p,lo,hi から同一型を
  生成）と advance_regular.py。W2分割の未着手キューは保持し、
  既受理の shared product を使う単一モジュールへ変更。再検証なし。
  W2一つ目の共有packed積はStrict 2.287s、K 3.266sで受理、物理
  carry とは別段階。旧分割証拠と失敗出力は diagnostics へ保存。
- W2も同一物理配置で carry 合格（W0–2の3/42）。定理
  RectangularH3.LowDeficit.BAND.band91_window2_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 4 5 band91W1Post1858) :
  bandCarry1818 z 6 7 band91W2Post1858。
  厳格3.031s/2,670,380 KiB、監査2.976s/2,635,696 KiB、
  独立4.087s/2,332,024 KiB、許容3公理、guard 10.239s。
  SHA256 source 025ec0bbf62d23d8bf9dbbc98e474b24877a1c625e5a9a8e9e3d636cf27757de、
  object 51585dcb0a53c607f1027023ccf824abe16e9d20b2148e8fa292e0692e471f2f。
  donor93、元スライス4,5,6を、active6・5変数へ移送。
  3種のcompact packed積、実腕5/6・実A93、旧readerの W1→W2 実一致を
  すべて消費している。全体の残り39窓、最初の区画はW3–10の8窓。
- 最新累積根更新後も Link の実定理
  band91_live_after_pure_numeric_roster_1858 : Strict 13 13 91 ∧
  scopeAfterPureNumericRoster1858 13 13 91 ∧ Cap scopeAfterPureNumericRoster1858 13 13 91
  が厳格・独立合格。h3-link-1858/Band91RosterLive、厳格3.406s、
  K4.239s、オブジェクト9b12b097d76d726686963610f23a4262c58ad1c9f5f947b09a41fa5c56702684。
- W3の旧readerはW2以降のlastFresh既定型の実一致を利用。
  過去のdonor93のcanonical LEAN_PATH欠落のみで最初の起動失敗。
  同じソース・累積パス修正でpaired、数学的欠落なし。
- W3も同一物理配置で carry 合格（W0–3の4/42）。定理
  RectangularH3.LowDeficit.BAND.band91_window3_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 6 7 band91W2Post1858) :
  bandCarry1818 z 8 9 band91W3Post1858。
  厳格2.468s/2,674,552 KiB、監査2.302s/2,637,824 KiB、
  独立4.270s/2,334,500 KiB、許容3公理、guard 9.171s。
  SHA256 source 55d42997a2732ebce44b5dce1aa31df9fe79e7975908e579018951e2b2a2004f、
  object 1d26eebd949e60012a252e36624f6328259e1bdcdc4b5362529c8f0f41aa52d7。
  donor94、元スライス6,7,8、active8・3変数。全体残り38窓、
  最初のsupport区画はW4–10の7窓。W4次はdonor95、旧8、新9,10、
  25列→1変数、active10。現行BAND領域の公式除外はまだ0。
- 観測された受理済みWindow名付きモジュールのguard保持時間合計
  （壁時計、別担当の腕先行検証、失敗、別ロック待機は別）：
  W1 245.293s＋外部ロック待機0.207s、W2 102.169s＋16.889s、
  W3 111.418s＋0.066s。compact productの持続可能性は実測で確認。
## 確定再開位置：W4完了、W5未着手
RectangularH3.LowDeficit.BAND.band91_window4_actual_carry1858
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(hold : bandCarry1818 z 8 9 band91W3Post1858) :
  bandCarry1818 z 10 11 band91W4Post1858。
ソース 141c4e13818b7b5e2138c606f41d9ae9c17be002456f7d8af58a36f98d6d53e1、
olean 88e136de9c2740f1ddd56661c4db796a88f29b3841832ad52ed6b118d634cc46。
Strict 2.748s / 2,676,432 KiB、監査2.264s / 2,640,080 KiB、
K 4.305s / 2,334,396 KiB、guard保持9.447s、外部待機0.005s、
公理 propext、Classical.choice、Quot.sound のみ。
全35行875成分の構造V一致を単一の型付きチェックに統合し、
その guard保持は10.828s（Strict 3.085s）。元 donor95・スライス8,9,10、
旧3自由変数＋新22→25列、24ピボット。active10の1自由変数が0なら0–10の全成分が0。

再開条件：lean4.33.1・-j1 -M3350・warningAsError、厳格22秒、
独立17秒、共有単一ロック、MemAvailable床4450000 KiBを維持。
元の seed=1,lag=0,mod1009、全134標点（PM座標）、Fin169→Fin35同じN。
Tape は h3-scope-1818/Band91Tape/records と固定SHA manifest。
W5 は donor96、古い active10 の1変数、新しい11,12,13の各11、
34列、rank24、次元10、active13。未着手W5–10のticketは
W5-10-heldに保存。次回の承認済みdispatcherへ経路を合わせて再開し、
同じvariantのArm3/4は h3-recover-1858/Band91Arm3/4 の native objects、
Arm5以降は h3-root-1858/FastArms/Arm{t}、各 donor93以降の累積pathsを使う。
未確認のarm11–13の供給と旧H10×W4のB-selectedの実読戻しを最初に。
最新の厳密な実carryはW4、全体5/42、残37。第一区画にW5–10の6窓。
四区画の零終端まで証明し root の band91_grid_of_four_coeff_blocks1858
に供給後に初めてGridSpan 13 13 91 134、公式除外へ進む。
BANDについてこの時点で新規公式除外なし。作業キュー投入停止。
