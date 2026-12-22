# 起点と終了判定
指示の旧起点は Continuation-0453 / 73fd08813259ff2efbe21728df98a95482908e81 の40境界。指示どおり後続の二相受理票を照合し、Continuation-1140 / 86b2e451b3b14cb10e27b55fae3be1e835e64256 の18境界と正規側選択ハッシュを起点として採用。過去の報告の「元25」と「現行の推移の先端」を別表で管理。
 
公式P37: RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
公開命題の正確な量化は旧 Continuation-0453/Official/Target/PUBLIC-TARGET.ja.md の固定上流と実定義が正本。同値の選び直しだけではH3Exactの証明にならない。祖先Capを省略しない。中央・一般G9だけで全13枝を尽くす証明はない。既受理のD2 (4,27,72;77)、D7/D9/D8、固定BAND、G29、既存のHIGHER幾何はこの回では再検証しない。
 
P38原ソース SHA-256：
01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2。
元の証人GF5ShardF42772Grid .olean:
ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1。
既受理証拠の再計算なし。最後は以下の原宣言のすべてが厳格Lean、独立Kernel、許容3公理と遠隔読戻しを通してから公式cutとして扱う。
 
  RectangularH3.Backwards107.valid_fixed_d2_42772_0203 : Valid fixedD242772Hit0203
  RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 :
    H3Exact ↔ Ends scopeAfterG29D2Both0203
  RectangularH3.Backwards107.no_second_deficit_after_g29_and_d2_both_0203
    {a b c : ℕ} (hs : Strict a b c) (hp : scopeAfterG29D2Both0203 a b c)
    (he : deficit a b c = L a b + 2) : False
 
今回の依存表は名前の入替・オブジェクトのヘッダ改変なし。旧元25の受理情報は Continuation-0453/OfficialReplay/ORIGINAL-25-ACCOUNTING.tsv、旧G29詳細17点は Continuation-0453/Official/Recovery/G29-LEGACY-RECEIPTS.tsv を参照する。元のArchival issueを数理未証明と混同しない。
