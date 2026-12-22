# 02:25 小欠損の正準化（P25）
新規の真の公式除外0／新規個別GridSpan 0／全13葉閉鎖0。単一dispatcher、Strict22/K17/audit22、-j1 -M3350、標準3公理。既受理算術・物理は再検証なし。
正確な最終型：
```lean
RectangularH3.Backwards107.small_deficit_p25_iff_rank_top0225 :
  (∀ {a b c : Nat}, Strict a b c → p25EarlyGuard0143 a b c →
    deficit a b c≤3*b → Goal a b c) ↔
  SmallDeficitRankTopInputs0225 scopeAfterEvenOwnerTwoAlt0143
```
右辺は4≤a≤b、0<r<ab、(a−3)b≤r、区間非空、および文字通りの P25 a b hi ∧ Cap P25 a b hi を仮定する GridSpan a b hi r。hi=min(Upper−1, floor(rL/(ab−r)))、lo=max(b+1,floor((r−1)L/(ab−r+1))+1)。区間空を明示。P25 Valid消費は21＋17＋50=88。真のHitか祖先Cap由来の同rank厳格次点かを区別し有限帰納。accepted GridSpan を複素 SpanAt に読戻し、既存射影を消費。H3Exact・Endsは一切仮定しない。
最終source/OLean/Strict/K は Stage/SmallDeficitP25TopR20225.*、strict2.758s 3451792 KiB、audit2.314s 3413344 KiB、independent3.774s 3095284 KiB、queue0.183s、external wait0.006s、hold8.969s。R1は r の全面 rewrite による型不一致のみ（失敗を保存、再実行せずR2に局所修正）。CANONICAL-13-P25.ja.md に実残差の差分を保存。

## P26実親への輸送
```lean
RectangularH3.Backwards107.small_deficit_p26_iff_rank_top0225 :
  (∀ {a b c : Nat}, Strict a b c → p26Guard0225 a b c →
    deficit a b c≤3*b → Goal a b c) ↔
  SmallDeficitRankTopInputs0225 scopeAfterLowerOddBoundary0225
```
P26の実固定byte (804f7795…)を使い、P25 Valid鎖に lowerOdd の実cutを一段だけ追加。p26Guard0225は厳密にScope∧Cap（公式縮約のp26EarlyGuard0225と同じ定義）。源570043a4…、obj78b60de7…。Strict2.516s/3453816 KiB・audit2.264s/3415592・K4.389s/3098348、hold9.288s。初回はReducedLeafInputs0013検索パス不足、修正後のみ受理。P26範囲表では band91 は物理証人と実生存、root公式cutは別。
## OUTER正4段
- `RectangularH3.EarlyTransport46.OuterOddT4.outer_odd_t4_roster0143`：実純積ロスター。対応の無条件動径 `outer_odd_t4_actual_grid0143` は 12≤h≤23、m≥4999 に対し `GridSpan (A h) (2*m+1) (2*m+A h+3) (A h*m+3*h+2)`。obj cb2a261f…、strict5.616s/2711232 KiB・audit1.978s・K3.602s、標準3公理。最終の実prevは finRotate_symm_apply で同じ保持者に読戻し、余分なchangeは除いた。
- `RectangularH3.Backwards107.outer_odd_t4_grid0143`：25≤a≤47、400*a≤b、c=L+4、a・b奇数の下で `GridSpan a b c (expected a b c)`。obj e0061b13…；旧exact ceiling公式を使う。`valid_outer_odd_t4_0225 : Valid outerOddT4Hit0225` はこの正確な条件（obj a9688c8d…）。
- 実ロスターは既祖先の "PureNumericRoster" Hit を供給するため、重複する新公式cutを立てない方針。T4EvenScope0143の既受理偶側上限と併せて、実P26で全parityを空と示す作業中。第一 combined ticket は strict interpreter OOM (3432844 KiB), K未実施。この失敗は実幾何の失敗ではない。
- 最終：`RectangularH3.Backwards107.outer_t4_p26_empty0225 {a b c : Nat} (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b) (hc : c=L a b+4) : ¬scopeAfterLowerOddBoundary0225 a b c` がC26実閉包でpaired。奇奇は受理 `outer_odd_t4_pure_hit0225`（obj4d8ed5c…）から祖先PureNumericRoster。偶側は受理旧P24 exact-width上限による矛盾。元のP26標準選択はOOM; C26の同一SHAで実選択しStrict2.998s/3438844 KiB・audit2.069s/3393792・K9.849s/3079472。新しい公式切断は加えていない。
- さらにpaired `RectangularH3.Backwards107.outer_positive_through_four_p26_0225 {a b c : Nat} (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b) (h1 : L a b<c) (h4 : c≤L a b+4) : ¬scopeAfterLowerOddBoundary0225 a b c`。標準3公理。旧P22側で閉じたt=1..3を祖先射影で受け、今回t=4の真の祖先hitに接続。正短幅1〜4は全て空。c≤L/t≥5やOUTER全域には拡張しない。
