# G29固定形式の実受信証人
対象は (25,47,75;608)。0134までの元データと検証制約を維持。旧G29テープ、W.3〜5、既受理証明は再走していない。

## 受理済みの実入力
g=0〜24 の元ラベルの小証明書が全て二相受理。g=0〜11は0134から再利用、g=12〜24は今回の独立検証。個別受理記録は ROSTER-RESULT.tsv。異なるgに同型性を仮定せず、必要な各元ラベルと値を消費した。
共有の exact constructor receiver_native_projected0134 が厳格・独立受理済み。各gの実データ束から同じ原raw環、真の商核、同じ物理Mに対する局所全射を返す。固定 g=1 の receiver_one_literal_completed0134 も厳格・独立受理済み。g=0は別担当の receiver_zero_native_projected0005 および receiver_zero_completed_row0027 が独立に受理済み。
共通の係数パック独立性と reserve tail / ordinary の所属合成を原係数の型付き等式で確認した。最終段は同じV上の実列の担がれる積の張り合わせ。raw標点の共通化は旧受理 grid_of_native_receiver_witnesses0027 をそのまま消費する。

## 公式接続
P35での生存（Strict、scopeAfterBand0027、Cap）は元の g29_live_p35_0113 が厳格・独立済み。判定を再計算していない。公式consumerの import順重複監査は P35-OVERLAP-AUDIT.tsv。探索パスではP35の受理済みCoverage、SixOneD1Balanced、SixOneOddBudgetD1のみを先に選び、旧G29側の異なるオブジェクトを優先させない。

## 今回の無条件成果
RectangularH3.G29OneTarget.all_receiver_native_projected0203：実受信先25/25、各 t・P・Q と実 M の射影全射を証明。
RectangularH3.G29OneTarget.grid_g29_literal0134 : GridSpan 25 47 75 608。唯一の最終局所→全体出口を実消費。厳格2.763秒（peak3107796KiB）、独立3.762秒（peak2684136KiB）、標準3公理。CyclicAllLiteralRoot0134.lean SHA 0a84673b0c3172054a44c5ad94fdd558b8904abb4cef0848f51bb586836f717a、受理オブジェクト SHA b8468c50ac897331096546e6753be2efa19d0242f4958ecf1009cab4a33bf676。

## P35の正確な公式消費（新規除外1件）
RectangularH3.Backwards107.official_after_fixed_g29_0203 : H3Exact ↔ Ends scopeAfterG290203、scopeAfterG290203 = afterHit scopeAfterBand0027 fixedG29Hit0203。hit は (25,47,75) のみ。受理済み g29_live_p35_0113（同じP35のStrict・Scope・Cap）と fixed_g29_excluded_0203（新Scopeでは偽）で、この点を実際に一つ除外した。公式への外部提出は行っていない。
OfficialG29AfterP350203.lean SHA-256 6b7df7e39fe81dc7eed179bf6311586f08cb43bfba5193adfab2bc759a92908e、オブジェクト 41554864ef1f2dbadd9246889a9fed084d2e860b0f90aaf925f9051bfa0c9c83。厳格5.915秒 / peak3288640KiB、独立6.300秒 / peak2842412KiB、標準3公理。最終共有待機61.873秒・保持12.316秒。旧予備テープや第24版に変更なし。以後この固定G29 endpoint の再計算は不要。
