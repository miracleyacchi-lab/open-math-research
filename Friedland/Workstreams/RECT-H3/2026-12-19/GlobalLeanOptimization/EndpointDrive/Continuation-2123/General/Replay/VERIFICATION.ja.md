# 厳格・独立検証と復元

- HigherStaticOppInteger2123 R3: Strict 4.596秒・3,100,532KiB、独立K 1.379秒・2,640,592KiB。原分母の正値から有理数条件と整数積条件の同値。
- HigherStaticKInterval2123 R1: Strict 5.510秒・3,129,920KiB、独立K 2.132秒・2,657,920KiB。閉区間条件、product budget単調性、Strict下で旧hitと新整数hitの同値。整数hitは有限列挙でなく固定数の算術比較から Decidable。
- 許容公理: propext, Classical.choice, Quot.sound の部分集合。元の幾何と公式根の既存受理宣言を再走せずに消費。
- R1、R2の分母払い試験は成功扱いしない。warningAsError により余分な ring と不要な <;> を順に除いた。Scopeの初回は相対検索パスの相違による未知モジュールで停止。既存 .olean 破損や数学的反例ではない。
- 検証は Lean 4.33.1、-j1 -M3350、warningAsError、Strict22秒、独立leanchecker -v 17秒。共有flock・MemAvailable≥4,450,000KiB。不必要な全候補検証・上限変更・公式提出なし。
- Replay/INPUT-PINS.sha256 を復旧し、旧 19:20 通常ファイル K 投影、20:18 の正確な小差分、棚保存の A17 第5・第6 group .oleanを弁別。作業ディレクトリに Verified のソースとバイナリを配置し、選択パスの環境接頭辞を適切に置換する。獲得ガードと証跡は replay-group.sh。
- LatestP21IntegerResidual2123 R2: Strict 4.633秒・3,092,872KiB、独立K 1.965秒・2,647,068KiB。P21に加え受理済み最新P22を直接消費し、両方の Strict + Scope + Cap と同値。新規幾何除外なし。公理は標準3件のみ。
- P22 の正確な宣言: RectangularH3.Backwards107.official_p22_integer_residual_iff_2123 :
  H3Exact ↔ ∀ a b c, (p21IntegerResidual2123 a b c ∧ ¬wingA17Next6Hit2018 a b c) → Goal a b c。
