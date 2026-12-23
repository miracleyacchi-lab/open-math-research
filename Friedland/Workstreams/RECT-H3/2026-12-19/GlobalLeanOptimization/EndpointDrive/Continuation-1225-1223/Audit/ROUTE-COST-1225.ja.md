# 公式最終経路の選択（V24 W.1 p.763）
基準P50直接公式同値はnative/freshとも受理済。6無限入力＋3有限箱へ厳密に逆算する。旧rootを逐次拡張することは必須でない。
- P50 native：6875 main / 11715 companion。strict 3.378s / 3449312 KiB、audit 2.256s / 3419180、K6.438s / 3106848。既受理のrootは再試験しない。
- 旧native mixedとBand91をP50に全importする場合の既知実closure/差分：mixed 4474 mainのうちP50と同SHA重複4137、差337 (229478664生bytes)、BAND新845 (111948928生bytes)、単純集合和8057名（追加337+845）。キャッシュ生bytesはRSSではない。過去の巨大union OOMを同形で再走しない。
- 旧正式module経路：P47の未供給99 Valid + P50 Valid。Light8 216単位残、70単位の試験で22秒停止。全99移植は公式最終定理への必須作業ではない。実Valid単位の小試験を残したが全量を開始しない。
- BAND91旧module差分 8876単位、480受理、8396残。代替：既受理band91_singleton_grid_supply0013をnative小型葉環境へ直接import。SmallDeficitBandConsumer1225実受理（strict6.400s/2887228、audit4.080s/2867640、K11.233s/2558024）。smallDeficit入力に¬band91Hit0013を追加してよいことを同値化し、6入力の正確なconsumerへ直接供給。数学を再検証せず、残8396の自動module移植を停止。
- finite箱mixed：RankBoxMixedResidual1140旧受理を直接消費。Bandとmixedの実証明を同じnative葉環境で DirectBandMixedInputs1225 に合成。strict4.900s/3015680、audit4.923s/2980720、K初回17.018s停止。入力Union.olean未取得の試行は既有同SHA FullStandardOverlayで修正済。strict+auditで合格した原source/objectは変更なし。K専用の172→12 search root縮約、4288 hardlink/旧manifest対照first-path変更0、同一byte再生K2.700s/2675072 exit0、許容3公理。K-onlyは原strict/auditと同一objectからの独立再生であり、当初失敗は別保存。
- P50のscope-defのみ（230選択宣言）を同じnative葉環境に厳密に原providerから登録し、既存同名は型/level/value/kind一致検査で再登録せず、actual P50 direct packへ特殊化。別Scope-only oleanをlegacyと混在しない（実装と受理状態はSTATUS）。
- 採用：既受理native P50を保存し、各全称葉の有効な部分をnative直接消費する。最終段の実同一環境統合は全葉の証人が供給後に必要最小だけ行う。この時点でH3Exact ↔ Ends afterHit P50 mixed/BAND の新公式根は成立したと数えない。葉同値は公式最終定理とは別。
