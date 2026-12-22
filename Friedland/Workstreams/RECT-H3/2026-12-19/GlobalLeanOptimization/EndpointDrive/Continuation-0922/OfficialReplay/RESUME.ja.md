# P38の再開と受理条件
基準 69b2bcd0175c7d4bb4a11548b5066d438c087cde。
消費ソースは Continuation-0857/OfficialReplay/OfficialD242772AfterP370203.lean
の SHA-256 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2。
これを変更せずに、次の三宣言を名前付きで監査する。

- RectangularH3.Backwards107.valid_fixed_d2_42772_0203 :
  Valid fixedD242772Hit0203
- RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 :
  H3Exact ↔ Ends scopeAfterG29D2Both0203
- RectangularH3.Backwards107.no_second_deficit_after_g29_and_d2_both_0203 :
  {a b c : ℕ} → Strict a b c → scopeAfterG29D2Both0203 a b c →
  deficit a b c = L a b + 2 → False

入力ルートは OfficialD2AfterG290203 と GF5ShardF42772Grid。後者のオブジェクト
SHA-256 ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1
を再計算しない。no_second_deficit へ新たな Cap 仮定を追加しない。

1. 保存済みオブジェクトと受理票から過去の P37 選択を復元し、PencilWideGlobal
   および旧 SIX_ONE を Continuation-0857/OfficialReplay/OVERRIDES.tsv に固定する。
2. 今回収録の BATCH.json から source/olean/strict/kernel の SHA-256 を照合。
   元Gitソースおよび原アーカイブとの区別は各レーンの証跡を参照する。
   同名の Relink 版を原名の代わりに選択しない。
3. snapshot-accepted.sh は既受理ファイルのヘッダだけを加えた計画を作る。
   現作業環境の基礎ヘッダは Continuation-0453/OfficialReplay/P38-headers-last.tsv
   と 0857/OfficialReplay/Phase5-headers.tsv を元の順で使用した。別コンピュータでは
   元オブジェクトを先に取得し、InspectHeader.lean でパス付きの候補表を再生成する。
   SELECTED.tsv のモジュール・ハッシュ表は、別形式の候補パス表としては読ませない。
4. 研究側と標準側の完全閉包が確認できるまで run-closed.sh の定理起動を抑止。
   完全になった時点で新しい空ディレクトリに元コンパイラで構成し、
   同じ原ソースを Strict22/K17/名前付き公理監査、-j1 -M3350、warningAsError、
   一共有ロック・4,450,000 KiB 床で確認する。許容公理は
   propext/Classical.choice/Quot.sound。既受理旧証拠は再検証しない。
5. P38 の実受理以前は P37 のまま。候補生成・添付探索失敗・ヘッダ未閉包・
   guard待ち・Leanタイムアウト・Lean反例はそれぞれ別事象。
