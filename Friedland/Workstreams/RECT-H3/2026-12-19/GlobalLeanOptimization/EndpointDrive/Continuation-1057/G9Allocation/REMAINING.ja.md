# G9 Step C：固定の実支払いから無橋特殊受信先への接続（1057）
10:34の受理済み3件はハッシュ照合のみ。すべての検証はrootの単一ディスパッチを使用。

## 採用経路
1. 同じ元名簿上の特殊所有者補集合は、大きさ R-(t-q)（既受理）。元のgap等式を符号付きで消費し、型付きの N + D = A*B と ↑D = ↑q*(↑A + ↑B - ↑q - 1) を抽出する。
2. 固定の補集合・元の時系列・元ownerを名前付きの定義で固定。許容step A元slotを一度だけ選び、同じslotから割当の度数、上限、特殊無橋の全rankの厳密DP費用を供給する。別slotの費用を移植しない。
3. 同じ厳密DP費用を元raw環で全rankの特異集合を排除する多項式へ消費する。rank0は列ベクトルの張る空間から直接0とする。ここで閉じるのは特殊無橋の尾部に必要なテストであり、元物理hLocalではない。
4. 物理hLocalには、特殊所有者t-q個の同一配置での基底化によるhead消去と、所有者の真の補集合上でのradial／双方向元列→tail読戻しが残る。全普通単独、一橋の左右hP/hQ、混合末箱、例外／特別供与者の循環マスクは別入力。

## 資源監査（10:34の既試験。再走なし）
- ThirdG9StepBEvenWidePure1034 の既存全合成は strict 6.875秒・3,447,668 KiB、interpreter memory exception、K未実施。大きい EvenConcrete/FullOwner との合算依存を含む。
- ThirdG9NativeWideSpecialActualPay1034 は軽量化後 strict 21.493秒・2,538,808 KiB。OOMでなく200000 heartbeatのwhnf停止、K未実施。
- 今回は純算術、名前付き物理型・実費用、実raw排除の三段分離。メモリ・時間・公理制約の緩和は未実施。受理判定は .accepted の4SHAと独立ログのみ。

## 受理
- ExactArea1057 により実特殊商の N+D=A*B と符号付き需要恒等式を供給。算術単独。
- NativeWideSpecialActualPay1057 r5：実特殊補集合の同じ元slotに対し、払い度数の上限・非零払いの下限・払出し総量・legalと全rankの厳密DPを同時供給。以前のwhnf/OOMを再現せず、Strict4.444秒・RSS2,542,644 KiB、K7.268秒・RSS2,209,084 KiB、名前付き監査2.471秒・許容3公理。これは純特殊のhPay実供給であり、橋付き正規化hPayや物理hLocalではない。
- 原raw非零多項式の消費と物理head/tail系は別dispatch ticketであり、受理票のないものを受理として数えない。
- RawOpen1057 r1: 上の同じ元slotの strict DP を全rankの有限積で消費し、同一の元raw環に Q≠0 を得た。eval z Q≠0 なら actual diagonal と同じslotの chronological block-star 方程式を満たす任意の M は0。Strict3.582秒・RSS2,539,680 KiB、独立6.864秒・RSS2,210,944 KiB、監査2.689秒・許容3公理。これは純特殊の元tail obstruction排除だが、実行列全体のhLocalではない。
- 次の実消費候補は ThirdG9PureSingletonConormal1057 → ThirdG9PureSingletonTail1057、別途 ThirdG9NativeSpecialHeadTag1057、それらと RawOpen の実配置統合 ThirdG9NativeSpecialPhysicalLocal1057。物理配置との一致や実払出しマスクを供給する未受理コードを受理に含めない。

最終キュー確認：実費用および同一rawの非零積が受理。g9_native_wide_special_actual_pay1057 厳格4.444秒／監査2.471秒／独立7.268秒、g9_native_wide_special_raw_open1057 3.582／2.689／6.864秒。どちらも標準3公理。元物理head/tail、同時の左右商、全受信先のhLocal・hsel・hcoverは未供給。
