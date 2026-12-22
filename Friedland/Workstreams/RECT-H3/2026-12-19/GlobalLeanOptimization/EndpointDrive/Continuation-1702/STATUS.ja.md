# 長方形H3・2026-12-22 17:02継続
基準 f52a9186f330c380ecc6076398c2a425cae63b47、研究ブランチのみ。第4版・統合稿・V24・既受理147件を維持し、公式提出・PRなし。
## 今回の実成果
- 原 BinaryThird9919108 の元 .olean 1d58b03e621be7421d145a091cc17793acaca3d7bfd147378169eb0e51a74d0a を原リテラル・分割9行検査から復元。RectangularH3.Binary.grid_third_9_9_108 : GridSpan 9 9 (9+9+1) (expected 9 9 (9+9+1))、strict15.457s/2558736KiB、audit1.681s、K2.161s/2243108。原SHA一致。
- ArchiveBinary、WideNonFour、DirectFour、AllFour、ArchiveOutside、ArchiveWing、G9Wing、A14二群、A15三群、CENTERED七幅、BandCheap、AllPencilSpare、AllBoundaryMatching、A16五群、Case3aRootReduction/LowLive を実前段と実証人を消費して元公式祖先として復元。公式祖先21件（ArchiveBinary→A16第五）とCase3a二接続は旧SHA一致。CENTERED元欠落54/54（53原ソース再生＋1同宣言の4段互換分割）、G9Wing Part2の3点分割を実消費した最終元公式物も旧SHA一致。いずれも新規公式除外ではなく過去の根の復元。
- Case3aRootReduction0848 old af4260f555ba8cd9405596936e2f253f7e7ef3f0e3a93ef96412ebd80d4f7b41、Case3aLowLive0848 old 5702bca85b28005496eae3cb8ac31d8e89b62f5006eccea2ceef9f38633e9ef2。いずれもstrict/独立/許容3公理。
## 最終根の実試験（新規cut 0）
P37 原定理 RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203。
分類 p37_second_remaining_0203 : ∀ {a b c : ℕ}, (Strict a b c ∧ scopeAfterG29D2425660203 a b c ∧ Cap scopeAfterG29D2425660203 a b c ∧ deficit a b c = L a b+2) ↔ (a,b,c)=(4,27,72)。
P37の実到達2420名（2269研究+151標準境界）、未解決frontier0/未読ヘッダ0/未到達余分選択0。元 source45e9d78… を現行strict3,350制限で実試験: interpreter memory exception、2.597s/3,644,636KiB exit134、K未到達。これは数学的誤りではない。**元受理物7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73 の今回実閉包での独立K再生は成功** 4.299s/3,354,860KiB exit0。旧strictと現K-onlyの成功、現strictの停止を分離し、当該モジュールの新しいstrict+K受理票は作らない。
P38 原定理 RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 : H3Exact ↔ Ends scopeAfterG29D2Both0203。
no_second_deficit_after_g29_and_d2_both_0203 {a b c : ℕ} (hs : Strict a b c) (hp : scopeAfterG29D2Both0203 a b c) (he : deficit a b c=L a b+2) : False。
P38 predecessor 2569名（2418研究+151標準境界）+ target source、frontier0/未読ヘッダ0。原source01dfd0dd…を上記K-only成功P37旧objectから実消費して試験: interpreter memory exception、2.822s/3,676,020KiB exit134、独立未実施。
別P38二証人経路: 重複Scope宣言を正準387へ再エクスポートした別モジュールのstrict/独立/公理監査合格。正準Scope上で実二証人consumersのimport・型確認 P38BothWitnessesNativeScope1702 strict2.896s/3,381,952KiB、audit2.656s、K3.749s/2,972,688。実P37を入力したP38公式合成自体は未合格。新規cut0。元P37の数学的定理を現実の閉包で独立再生できたことは重要だが、新しいstrict再受理・公式最終H3は未完。
## その他
中央X.2: FixedMarked、同一Uの座標商NeighborQuot、ActualRoutineCarry、HallLiteralZeroMinor を新たに受理。FixedOwner/SourceSlotsには22秒停止、全共通ガード・全Hall・hRead/h0不足。混合G9: 実残余trace、native book、ordinary book rank、special exact tag、normal local、receiver rows、special rank、cycle masks等を受理。tail reserve型問題が継続、pair localなど未供給、無条件GridSpan/Valid/公式cutなし。BAND: 旧pilot維持、次候補(13,13,91;134)は旧Scope算術候補で新P37 live未検証、既受理GridSpanなし。HIGHER・Case3aの旧合格は再証明せず実祖先に消費。
## 実測と再開
188 paired receipts うち復元・新規補助証明を含む（H3証明割合ではない）。成功strict635.179s、audit314.518s、K604.806s、guard保持1776.368s、guard外待ち28.535s（別々のイベント和）、dispatcher経過1887.120s。25 not-accepted、4 invalid-ticket、3 not-dispatched。Lean4.33.1、固定Mathlib、前回と同じ stricter guard -j1 -M3350 warningAsError、strict/audit22s K17s、単一lock、4450000KiB floor、標準3公理のみ。メモリ制限変更なし。独立K-onlyは別ログ、receipt集計に含めない。
次の具体的義務は不足復元ではなく実到達閉包の縮小。最上位 P37 42566固定実証人だけで固有167研究object/71.494MiB、P36固有2087/705.632MiB。演繹上同一GridSpanを与える小型実証人への置換（未証明）、またはHIGHER surface 117固有名/39.646MiB、Case3aLocalAbstract 94固有名/41.609MiB の真の依存削減を比較。これらは生データ量でRSS削減確定ではない。薄いwrapper・同一試験の再走・上限緩和は禁止。P37 exact current K-only は固定し、strict可能な公式消費の経路を見つける。P38本体はメモリを解消してから。全推移閉包の空環境再現は未実施。
検証ログ: OfficialReplay/FINAL-CLOSURE-CUSTODY.tar.gz の分割再結合、METRICS.tsv、CHECKPOINTS.tsv、Operations/ATTEMPT-KINDS.tsv、Sealsの原receipt。元受理物・新互換分割・未合格ログを分離。
