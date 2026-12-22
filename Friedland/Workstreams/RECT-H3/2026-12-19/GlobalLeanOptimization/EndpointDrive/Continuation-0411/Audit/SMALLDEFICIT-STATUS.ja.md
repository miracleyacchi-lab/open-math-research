# 04:11 a=5 下端一般幾何 — working report
旧0338 paired 8モジュールをSHA照合のみで再利用。StarPhysical0338 r5のliteral physical_zero/physical_surjectiveも凍結。
最新受理物は新Stageと旧Stageの当時pendingだったOdd証明書群に分かれる（同一証拠を再実行しない）。旧Stageからの今回新規受理のみ最終にNewlyAcceptedOldStageへ受理票4ファイルを読み戻す。実行は単一dispatcherのみ。

新証明：
- StarGenericOpen0411 common_physical : ∀ {b c r n}, (∀ j : Tag n, ∃ P : Marks b c r n ℂ, Function.Surjective ((phys P).submatrix (row j) (col j)).mulVec) → ∃ P : Marks b c r n ℂ, Function.Surjective (phys P).mulVec. 同じsupport座標変数上の有限非零積から共通配置を与える。有限体で共通非零を仮定しない。
- StarGenericGrid0411 grid_of_physical（実physから座標順を保って正規tangentMatrixへ）、grid_of_common_star（各literal block surj証人から一般 GridSpan 5 (b+2n) (c+2n) (r+5n)）。両方厳格・audit・独立K受理。
- odd core=(3,4,6)、local=(5,6,11)の実座標からのmod5 right inverseデータを旧0338で準備し、今回word/rowを個別受理へ進める。cross20 concrete証人は旧固定。その証人が各任意leaf pairと一致するliteral読戻し・same supported chart供給はStarSeeds/StarCrossRead/StarLocalReadで検証中。
- 正確な有効領域を予定：fiveBottomOddHit0411 : Scope := fun a b c => ∃ m : ℕ, 5≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+2、valid_five_bottom_odd0411 : Valid fiveBottomOddHit0411。実GridSpanとValidの受理後のみ公式統合候補。P29/P30の実所属はrootの担当。候補(5,11,12;26) はP1104 live初段受理、累積最新rootの所属とは別。
- even core=(8,9,18)、local=(10,11,23)、cross5+5の候補外部数値は旧固定NPZ。今回generate_even.pyで旧巨大データ定義（>1MB）を<175KiBの独立Tree部分定義へ分割。数学・データ同一、分割後の実受理は未実施。EVEN-CERT-MODULES.jsonに保存。odd出口優先。未採用の高速packing/結合シャード案はNotAdoptedに隔離し、実行しない。

## 04:28 odd出口実受理
- OddCore/Local 全word/row証明書 paired 完了：core 72/72 words,60/60 rows, local176/176 words,90/90 rows。実tangent restricted row surjectivityを返す OddCore.complex_witness（obj3007cb6f3c47c518a526fded9468fa6ec9ac0f5c28d9c3b81d118fd1e69090e1）と OddLocal.complex_witness（obj7880b56769301911399e9cfc95f5f742b4ce8e8b76c03c2d6d6e04ddbba3b0bb）までpaired。単なる数値計算ではない。
- StarSeeds0411: repeat_core_read, repeat_local_read, extend_cross_read, grid_of_star_seeds。obj5f2d1844785409f10968bfd7d8b64446a4d7cc7f0c7975c1568febdd987854f7。各nについてliteralの同じsupport配置上で証人実現を供給。単なる別々の配置の貼合せではない。
- StarCrossRead0411: cross_read_20, actual_cross_seed。objf5450b3f6d3dc42611f9d4e8420e4a4084c7f5afe5cf14d3f102040d5f1f4598。旧20×20実交差行列証人を任意のコア次元・leaf pairへ物理読戻し。
- StarLocalRead0411: one_core_read, one_local_read。obj7f18ce32341272f1a537f686278b8aa32cc71b90b5c5abad0e66d21ce9e97a0e。実コア標点のleaf外零条件を供給したとき、各行列は元tangentMatrixと文字通り一致。
- StarOddNativeInputs0411: odd_core_nat_read, odd_core_row_read, odd_zero_nat, odd_local_rows。obj76916caa943793ace506b4da722eb6fbbd3e9a27eb66854e287cb5a7570d7f12。全有限データの元座標読戻し・同一one-leaf配置・零支持・行ラベル一致を実検証。
- 無条件領域証明 StarOddExit0411：
  - RectangularH3.StarBlocks0338.odd_star_grid {n : ℕ} : GridSpan 5 (3+n*2) (4+n*2) (6+n*5)
  - RectangularH3.StarBlocks0338.odd_five_bottom_grid {m : ℕ} (hm : 5≤m) : GridSpan 5 (2*m+1) (2*m+2) (expected 5 (2*m+1) (2*m+2))
  - source d7db392e…、obj f4ae8ec87ad7e547a30b48dbe7b5908fc7685b05276f3af8f1b9fd775d16481e。strict2.336s/2593668KiB、audit1.606s/2559844KiB、K4.369s/2261764KiB、標準3公理。
- RectangularH3.Backwards107.valid_five_bottom_odd0411 : Valid fiveBottomOddHit0411。
  fiveBottomOddHit0411 a b c := ∃ m : ℕ, 5≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+2。obj b3d5ba1f2565ba7143b5ee4e088611917079df44114f39f60893d0bc33216ad4。strict1.846s/2795588KiB、audit1.828s/2772708KiB、独立受理・標準3。
- rootへ同じ証人を供給。root-OddFiveCutP300411 native P31受理 (objad5ddb536be76e9aba936d32796f7863d78d727b147220a83466026ce1104bbd) を共有dispatcherで確認。公式最終樹・fresh・実live増分はrootが別に報告。
- 偶数小コアの厳密な次元不足： (5,4,5;8)はambient100に対してrank上限8(5+4+5−2)=96、(5,6,7;13)はambient210に対して上限208。従って今回の2×2・5標点ずつ増設方式における最小偶数コアは(5,8,9;18)でありambient360とrank上限360一致。既に候補p5 full rankあり。余分な探索なし。偶数実証明書 core 360 rows/396 words、local190 rows/598 wordsのみ、奇の幾何一般定理を再利用。
04:30 root連携確認：P31 native/fresh同一SHA ad5ddb53…、P31GlobalRankTop0411 obj62ab4d88…、five_11_12_p30_live0411 OBJ12fd95cb…により(5,11,12;26)が実P30+Capのrank top、P31NonemptyCut0411 objb57fe3538951379a1d2f3bd92902a0fe1f606d99b73e1d1277f7e57f2dea49c3 paired。奇数a5下端の公式切断は空ではないことも確認済み。root側の正確な型・原ログ・全閉包はroot報告を参照。
OddFiveExactDelta0411.tar.gz SHA256 41136e4de693163ae92b97c4b448fd7c0b4aef0a47a3e52cf53ac7f45fcde553 (1,315,418 bytes、164 files)、旧凍結8依存以外の今回oddの22paired source/object/strict/K/audit/receipt、SHA読戻し88/88、元入力。

## 04:33 凍結時の偶数側
- 偶数実データ候補の分割済み完全ソース・Input・生成/再開ticket: EvenFivePending0411.tar.gz SHA256 769e965be990ab940ef5ef820c6ec7f0ec261c410a1a23ec69bf976883485105 (644,709 bytes, 93 files)。受理証拠とは区別、再開用。後からこの候補に対してpaired受理したものはStage内の受理票に限る。
- StarEvenCoreRData0411 の R（packed right-inverseのデータ定義）初回paired受理。obj7a9892c9fcdf742518b7cddca9afcac961618c3433c9cc38332ebd664ba837ca、strict2.376s/2586952KiB、audit1.745s/2552196、K4.121s/2254216。R定義そのものの受理であり非特異/右逆性ではない。
- 未受理：even actual core の残データ+全396 word検査・360 row検査、even localデータ+全598 word検査・190 row検査、双方の集約complex surjection、StarEvenNativeInputs0411（元の数値読戻し）、StarEvenExit0411（奇で既受理の一般幾何を具体的に消費）、FiveBottomEvenValid0411。偶数未除外、全体H3Exact未完成。新規探索・重複再走なし。
- 旧P29候補の残余剰余条件はrootがP29TopSpareResidue0411（obj71bddfad…）pairedとして実消費。これ自体は新cutではない。今回の根縮小は奇数a5下端の公式P31実切断。
