# 0203 新公式根（確認済み）

完全修飾名:
RectangularH3.Backwards107.official_after_fixed_g29_0203

型:
H3Exact ↔ Ends scopeAfterG290203

scopeAfterG290203 := afterHit scopeAfterBand0027 fixedG29Hit0203
fixedG29Hit0203 a b c := a = 25 ∧ b = 47 ∧ c = 75

同じ公開命題との定義、Strict、Cap、目的端点の expected を保持。
元の P35 生存は凍結 g29_live_p35_0113。
同値が実消費した新証明:
RectangularH3.G29OneTarget.grid_g29_literal0134 : GridSpan 25 47 75 608。
全25の同じraw環における各局所証人、元の物理Mを消費。
旧34/38・1192受理・1224生成のみのテープは保存、採用経路では不要。

厳格 5.915 秒（3,288,640 KiB）、独立 6.300 秒（2,842,412 KiB）。
propext, Classical.choice, Quot.sound。
原証拠は Cyclic/log/OfficialG29AfterP350203.{strict,kernel,accepted}。

RectangularH3.Backwards107.p36_second_exact_two_0203 は新根の
Strict ∧ scopeAfterG290203 ∧ Cap scopeAfterG290203 ∧ (deficit=L+2)
と旧の正確な二候補 D2P34Candidates0027 を同値にした。
(4,25,66;71)、(4,27,72;77) がどちらもまだ実残存。
厳格6.047秒（3,293,200 KiB）、独立6.145秒（2,845,356 KiB）、
同じ標準3公理。分類入力は原 P35 の受理定理を再利用し、
算術カタログを再計算していない。D2点の GridSpan とは別。

## D2第一点を含む最終更新根

RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203
scopeAfterG29D2425660203 := afterHit scopeAfterG290203 fixedD242566Hit0203
fixedD242566Hit0203 a b c := (a,b,c) = (4,25,66)

RectangularH3.Packed5.GF5ShardF42566.exact_grid :
  GridSpan 4 25 66 (expected 4 25 66)
の同一実Dの9入力を全部使った。expected = 71 は旧p35_second_ranksを再利用。
この実証人から singleton Valid を作り、P35由来のG29切断を保持したまま
新しい累積公式残存同値を得た。
p37_second_remaining_0203 : Strict ∧ Scope ∧ Cap ∧ (deficit=L+2)
と (a,b,c)=(4,27,72) の正確な同値も同時に受理した。

実Grid厳格3.529秒（2,603,128 KiB）、独立4.000秒（2,191,912 KiB）。
最終累積厳格8.351秒（3,323,404 KiB）、独立9.236秒（2,878,240 KiB）。
両方標準3公理。新たな公式除外はG29とD2第一点の計2点。
