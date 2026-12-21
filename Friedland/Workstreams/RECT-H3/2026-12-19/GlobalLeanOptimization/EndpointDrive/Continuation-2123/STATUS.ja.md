# 長方形 H3 / 21:23 JST 再開チェックポイント
基準コミット 1ea9c545a500e2a92309b6b3f01d7033b2d75030。第4版、統合稿、既受理物は未変更。再確認はSHA-256照合のみ。Lean 4.33.1、-j1 -M3350、warningAsError、厳格22秒・独立17秒、単一共有ロックと4450000 KiB床。公式提出・PRなし。

## 公式根の実縮小
旧 `RectangularH3.Backwards107.official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018` に、下の Valid を実際に適用。
```lean
RectangularH3.Backwards107.official_after_a17_next6_2018 :
  H3Exact ↔ Ends scopeAfterA17Next62018
```
`scopeAfterA17Next62018 = afterHit scopeAfterA17Next52018 wingA17Next6Hit2018`。
hit は `a=17 ∧ 61≤b ∧ b≤63 ∧ c=b+18`。
`RectangularH3.EarlyTransport46.wing_thin_17_61_actual : GridSpan 17 61 79 529`、
`wing_thin_17_62_actual : GridSpan 17 62 80 538`、
`wing_thin_17_63_actual : GridSpan 17 63 81 546`。物理幾何の厳格14.245秒、独立11.987秒、各ピーク2,705,776/2,252,760 KiB。元P21でlive・Capである三点を新公式モジュールで照合しており、追加除外はこの3点のみ。公式合成は厳格5.226秒/3,091,904 KiB・独立1.743秒/2,646,232 KiB。いずれも標準3公理のみ。
原ソース `Endpoints/Source/{ThirdWingThinA17Part06,OfficialA17Next62018}.lean`、原ログと4 SHA `Endpoints/log/OfficialA17Next62018.{strict,kernel,accepted}`。ユーザー指定の公式最終H3Exactは未証明。三固定端点のliveは同じ新根にて輸送済み。第三ギャップ全域の一般G9/G2は未完。

## HIGHER: 同じ除外を整数判定で使用する。新幾何ではない
`RectangularH3.Backwards107.higher_static_integer_hit_iff_2123 {a b c : ℕ} (hs : Strict a b c) :
  higherStaticIntegerHit2123 a b c ↔ higherStaticBudgetHit2018 a b c`。
分母正値から符号を保って整数化し、単調性によって全k列挙を最小許容kの一回の積比較へ置換。l<e≤2l、e<c、枠負荷、旧不等式すべて維持。`General/Verified/` の終端：
```lean
RectangularH3.Backwards107.official_p22_integer_residual_iff_2123 :
  H3Exact ↔ ∀ a b c,
    (p21IntegerResidual2123 a b c ∧ ¬wingA17Next6Hit2018 a b c) → Goal a b c
```
P21部分は Strict、旧P19、Cap full、整数Hit否定、A17 b58–60の否定。P22は加えて b61–63 のhit否定。Cap full は祖先から導き、省いていない。公式P22と同じ義務を別の判定で表し、新規公式除外は追加しない。終端検証は厳格4.633秒／ピーク3,092,872 KiB、独立1.965秒／ピーク2,647,068 KiB、許容3公理。

## BAND と一般第三ギャップの確定チェックポイント
- BAND: 720実係数を追加検証。全物理8,040/14,400、必要な下三角2,926/7,260（残4,334）、lower行0–75、全幅は0–41と60–75。次は76–77行・印0–5。新算術・成分の純時間は厳格66.998秒、独立75.252秒（行結合・待機別）。同じ固定Uの、既受理上側・全行を再検証しない。残る全てのlowerを `grid_of_lower_rows1828` へ供給してから無条件GridSpan／P22 cut。M.2の実評価・腕・私有・実残余の全供給なしに切替なし。BAND/CHECKPOINT-SHA256 と受理ログ。
- 一般G9: 同じ実配置での有限ピボットコード、固定スロット、左右積成分と核条件、旧ラベルを保持した一段追加を両相受理。全4枝の有限族と元の全ラベル帰納合成は未受理。先の有限族は22.039秒、raw liftは22.056秒で厳格監視タイムアウト。分割候補はロック待ち期限で未実施。G8の共有橋の厳密次元と元同一点G2のhzeroも不足。G9/EXACT-STATUS.ja.md と G9/SHA256SUMS。

## D8：同一共有ブロックと代表選択を受理、物理15標点全体は未完
固定経路：64行目（0始まり）から再開。行60–63で必要下三角を250増やし2,080/4,656（残2,576）、丸め後2,304/4,992。厳格30.259秒／独立33.498秒、ピーク3,164,928/2,693,932 KiB、guardイベント待ち447.142秒／保持86.495秒は初回22秒停止含む。二行の停止後は一行単位。大側は574/77,028を維持し、同じパネル再走なし。
論文経路：`RectangularH3.D8Arm1552.linked_shared_injective2123 : Function.Injective (linkedL2123 * (linkedQ2018 * sharedH 0)).mulVec` は実行列上で受理。最初の合成はメモリ失敗だったが、8×8数値と実読戻しを分離して両相合格。48×48実コアの左逆積は32/48行（1,536成分）、alt0–4の実商射影・単射・消滅まで受理。残りcore32–47、alt5–7と物理15標点の合成が必要。`selected_gale2123` は同じraw zと既定の8局所条件から代表を選ぶ条件付き定理として受理し、物理ラベルの全Γ証人そのものではない。
論文枝の純検証は厳格96.311秒／独立99.825秒、ピーク3,303,636/2,870,172 KiB。両経路ともGraph/Γの全仮定を満たすまでGridSpanやP22の除外とは数えない。今後は PaperD8/NEXT-GLUE.ja.md の同一15ラベル→同一複素対空間→7×57＋38→ `grid_of_gale1920` を使う。

## 純検証と待機を区別した追加記録
新規受理の相時間の和（待機と失敗を除く）は Endpoints 27.001/15.691 秒、General 14.739/5.476 秒、BAND 74.617/85.762 秒（正準行結合を含む）、G9 16.343/16.925 秒。P22公式合成のguard待ち121.860秒・保持7.084秒、整数Scope合成のguard待ち114.051秒・保持6.699秒。これらの和は複数担当の同時進行を含むので壁時計時間とみなさない。未受理の候補・失敗段階は各担当のREADME、診断ログへ分離保存。

## G29：第一左残差の物理一致を1,160時点へ
`RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_one_hundred_sixty_actual_joined` および
`RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1160_physical` が厳格・独立に両方合格したので、正式位置を1,128から1,160（添字0–1159）へ更新。実行列・境界状態・Padéを同時に読み戻した。Actualの厳格3.992秒/3,199,352 KiB、独立6.533秒/2,773,564 KiB。Prefixは厳格3.279秒/3,202,344 KiB、独立6.951秒/2,776,380 KiB。ともに標準3公理。
第一縮約行列の必要2,082モーメントのうち残922。まだ非特異性は未受理、34/38を維持。011の320は空間行であり時点ではない。終端はFIRST-DET-PLANの厳密なtail型から始め、後の7det、共有穴・実行列・無条件GridSpanの消費を別に残す。論文152周期は全152矩形とフーリエ実係数が必要な別証人で、現8残差の証拠ではない。旧失敗走は再試験しない。
G29の純検証は厳格58.575秒／独立91.174秒、ピーク3,307,992/2,855,084 KiB、guard待ちイベント和608.313秒／保持150.809秒。1192は0.253秒の生成のみ、未検証（次はG29C1192Words0）。残り29窓、最後26時点。1192ソースのマニフェストSHA-256 3f430cb2c79456958d5c3fb62d44b0193c3718f748b0b715f5a328ea8cdadca8。`G29/Next1160/log/G29C1160{Actual,Prefix}.SHA256` にソース、olean、strict、独立の個別SHA。archiveの内部封印 20261221T123654Z-checkpoint.tar.gz は b12db9fdf335a8dcb6660096ca3e01085626df99350b69a5041a5688e11b98ce。GitHubでは同じ証跡を外側の Archives/G29-2123.tar.gz に収録。

再開：新公式根の下で3固定点に必要な実入力を選び直す。D8では残る局所証明と同一点グループ合成、BANDでは同じUの行76以降、G29では1192、一般G9では元ラベルの全分岐と実G8/G2。第17版の紙面・ソースを確認したが、それだけでこれらを無条件除外とはしない。今回の新規公式除外は上記のA17三点に限る。
