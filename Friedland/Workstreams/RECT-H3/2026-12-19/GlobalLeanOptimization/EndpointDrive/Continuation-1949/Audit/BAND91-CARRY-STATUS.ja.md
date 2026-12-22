# BAND91 first block 19:49 continuation
W0–4 formerly paired, W5 newly strict/independent paired. No full GridSpan
or BAND cut yet. Data same original seed=1, lag=0, mod1009, (13,13,91;134).
Current exact result:
RectangularH3.LowDeficit.BAND.band91_window5_actual_carry1858
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(hold : bandCarry1818 z 10 11 band91W4Post1858) :
  bandCarry1818 z 13 14 band91W5Post1858.
Source 83a14efd58f0cb7f584a926636aec3a18e9540713cb10b9ac35937bd70df4186
Object 282e6276711d6896fd4a37e71bfa113b64cb4c0f094cc1b1e1346e063fb4e91f
Strict 2.341s/2,668,356 KiB; independent 4.398s/2,328,328 KiB;
standard three assumptions. Real donor96, old10 plus fresh11–13, active13
with 10 free variables, zero implies every prior slice0–13 zero.
W6も真の係数移送を両検証で受理、7/42。この段階では端点cutはまだない。
RectangularH3.LowDeficit.BAND.band91_window6_actual_carry1858
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(hold : bandCarry1818 z 13 14 band91W5Post1858) :
  bandCarry1818 z 15 16 band91W6Post1858.
Source 0cd24a5dd63eef74c25c18497b3cf45ea5059679c50bf2ac71e04481817a84b5,
Object 817f86b302fce26060ac36b1b3e4926d3ac89759b4ac0ed982b411a9c0cf3fb4.
Strict 3.153s/2,681,248 KiB; independent 5.519s/2,340,584 KiB; standard3.
W7 head: donor98, old15 (8 variables), fresh16/17 (22), width30, rank24,
new6 and active17. Remaining total35, first block W7–10.
W7 paired true carry (8/42 total). The exact conclusion:
RectangularH3.LowDeficit.BAND.band91_window7_actual_carry1858
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(hold : bandCarry1818 z 15 16 band91W6Post1858) :
  bandCarry1818 z 17 18 band91W7Post1858.
Source a85283368d2bbfeca5b48d6a1c4aadeb366005e90a0c146642769bba5c0b63b0,
object 4e7ba37ecdcfb6185201b33bc88c376fcfa027e9943ca58dab8c1ce4796fcd32.
Strict 2.861s/2,683,324 KiB, independent4.889s/2,342,680 KiB; standard3.
Donor98, active17 with six variables. W8 next: old17 plus fresh18,19,
donor99, width28→4 free and active19. First block pending W8–10 only.
The candidate remains in the latest checked official scope by
RectangularH3.Backwards107.band91_live_after_first_axis_4471949 :
  Strict 13 13 91 ∧ scopeAfterFirstAxis4471858 13 13 91 ∧
  Cap scopeAfterFirstAxis4471858 13 13 91.
Native paired source in h3-root-1949/Band91Live; object 6ea01ac5…,
strict 2.534s, independent 4.183s. No coverage or cut is inferred from
finite-field rank or from individual window receipts.
W8 paired real carry (9/42 total):
RectangularH3.LowDeficit.BAND.band91_window8_actual_carry1858
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(hold : bandCarry1818 z 17 18 band91W7Post1858) :
  bandCarry1818 z 19 20 band91W8Post1858.
Source b8587e30999c65d924993e12506a9d6312f7a2e9006f6d0614605b742dd39e41,
object a59b5cb33be5351a2511a0ad310bea9a5eb49c0032351b827dcce18c6769dabb.
Strict 2.927s/2,684,996 KiB, independent4.987s/2,344,816 KiB; standard3.
Donor99; active19 with four free variables. W9 uses real donor100,
old19, fresh20/21, width26→2 free at active21. W10 then donor101,
old21, fresh22/23, width24→Fin0 required for original 0–23 support.

## 最終確定：第一support区画の実消去が完了（11:20:33 UTC）
- W9: RectangularH3.LowDeficit.BAND.band91_window9_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 19 20 band91W8Post1858) :
    bandCarry1818 z 21 22 band91W9Post1858.
  Source 1f5287c35d7f182ac17fd695e529fd496c4ecde3b749594bddd345593026315f;
  object 9a43729a552170a410aa0880fc6ca8b961425ba6cc53d01a458b379bcc8335c0.
  Strict 2.865s/2,686,176 KiB、independent 5.448s/2,347,088 KiB。
  実donor100、active21に2自由変数。
- W10: RectangularH3.LowDeficit.BAND.band91_window10_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 21 22 band91W9Post1858) :
    bandCarry1818 z 24 24 band91W10Post1858.
  Source 35ccfedb29e6ed3bd5e0fb9c86fb14ddc82138060a13af860f2ef3aadb10a468;
  object a2b4be4a4a0b1b4949b87b86360619a6d910c21aa47cf83a01b7b31214a60f97.
  Strict 3.223s/2,689,668 KiB、audit 2.753s/2,652,956 KiB、
  independent 6.400s/2,349,092 KiB。
  実donor101・old21・fresh22,23、24列・24ピボット・0自由変数。
- 第一support区画の実消去：RectangularH3.LowDeficit.BAND.band91_first_block_zero1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (k : Fin 91) (hk : k.val / 24 = 0) : z k = 0.
  Source Band91FirstBlockExit1858.lean SHA256
  88949061735988f4ed636fbbb4061d1b80ca409468defe27d298e7e53a1e8e83;
  object e3597206e14fea4b4bdebd784371af2ae0b87f6535140e2d2588e43823f9fa6f.
  Strict 2.875s/2,680,504 KiB、audit 3.711s/2,653,328 KiB、
  independent 6.612s/2,349,340 KiB、guard hold 13.339s、external wait 0.005s。
  Strict log cd3ab115a02537bcf9c647351b4a7fdb66a1bd2b616daa7172e7556b34cd4457,
  kernel log ac3ae6723423ee722899fb9cd0dd0317b9a1d5e9bb7b2b932109a2574ba9160e.
  公理は三定理とも propext、Classical.choice、Quot.sound のみ。
  数値の零判定ではなく、全実donor方程式からW0–10の正式な移送を
  実消費し、Fin0により同一実配置の全スライス0–23を消去。

第一support区画の追加作業なし。全GridSpan/公式cutは未完成。
次の唯一のBAND91本経路は残る三support区画の同型実終端（子担当が
W11の独立リセットを別に検証済み）。次区画W11→W12（donor103、
旧active26の9変数、新27,28の22変数、31→7、active28）。
既定の四区画同一zの消費定理へ全終端を渡すまで公式除外0。
親dispatcher STOP確認後は新規チケット発行なし。
