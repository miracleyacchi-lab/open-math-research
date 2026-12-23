# P40/P42実定数依存とScope-only軽量境界
基準51dfb2bc8dba3d02e9f4600dcc0b0408d37de628。旧原本を変更せず、P40 actual closureに含まれる2890 research moduleを対象に実const type/value依存を監査。原P37のSHA一致1819 moduleはmetadataを再利用、差分1071 moduleのみLean.readModuleData（証明受理と別の読取）で監査。全2890、到達宣言53,826（2,747 provider modules）、外部4,182。直接参照無し143 module/38,648,512 raw bytesは削除可否ではない。Scope定義からの到達は219宣言/146 provider、16,592,592 raw bytes。root proofと定義の違いを実DAGで確認。
101の公式theorem chain、実直接Valid84を分離。最大exclusive raw proof providers D8 paper 273/79,861,720 bytes、BAND pilot固定 106/48,286,856、Case3a 84/39,887,504、D2固定42566 159/24,398,800、D2固定42772 149/22,012,608。これらのproof termsは実必要なので数値/局所証拠として除去しない。D8/BAND/D2等原本再計算なし。RHSの静的容量はRSSではない。
## 独立した正規Scope-only成果
Target, EarlyBalancedOwners100と元標準import、4研究module。元Scope等226再登録ユニット（229到達宣言うち3 constructorはkernel生成）。Lean.addDeclは元型・元def/proof value・universe・kindを比較、unsafe/axiomを拒否、3 inductiveと全constructor/recursor metadataを実照合。7群すべてstrict/audit/K受理。元P40の103 afterHit連鎖を原const bodyから抽出し、一覧のfoldlとrflで一致。P41/P42の4実新定義をSHA一致再登録。全105hitの元順を保持。
RectangularH3.Backwards107.p42_scope_exact_fold1015 :
 scopeAfterFourFirstExcessShort1015 = p42ActualCutList1015.foldl afterHit full
RectangularH3.Backwards107.p42_scope_no_hit1015 {a b c : Nat} (hp : scopeAfterFourFirstExcessShort1015 a b c) :
 ∀ H ∈ p42ActualCutList1015, ¬ H a b c
RectangularH3.Backwards107.p42_scope_iff_full_cap_no_hit1015 {a b c : Nat} (hc : Cap full a b c) :
 scopeAfterFourFirstExcessShort1015 a b c ↔ ∀ H ∈ p42ActualCutList1015, ¬ H a b c
strict2.594s/RSS2570636 KiB、audit1.772/2548492、K2.206/2248980、標準3。object86e425a52fc09f4fcaa872e56bb12d62c98f37c5ac681da8b75b6a20bf92d4e0。元P42全根のfresh strict3.115s/3436380と約865744 KiB差（純Scope用途、全公式proof削減と混同しない）。
RectangularH3.Backwards107.p42_true_rank_top_scope_iff_no_hit1015 {a b c : Nat} (hs:Strict a b c) (ht:c=smallRankHigh0225 a b(expected a b c)) : scopeAfterFourFirstExcessShort1015 a b c ↔ ∀ H∈p42ActualCutList1015, ¬H a b c
RectangularH3.Backwards107.p42_direct_rank_top_guard_iff_no_hit1015 {a b c : Nat} (hs:Strict a b c) : ScopeRankTopGuard0711 scopeAfterFourFirstExcessShort1015 a b c ↔ c=smallRankHigh0225 a b(expected a b c) ∧ ∀ H∈p42ActualCutList1015, ¬H a b c
元rank_top_cap_any0225を実消費。真rank-top以外はCap fullを勝手に消さない。初回strictのunknown identifier（診断sorryAx, exit1、未受理）は正しいRectangularH3.strict_rank_range0143元依存37unit追加で解消。新Scope用途では元Scope名/型/値を正規kernelで再生、元Legacyの同名宣言を同一環境にimportしない。公式P42 theoremのproofはこのScope-only railに無いので新公式根としない。環境拡張や投影notationの暗黙継承を主張せず、実証明項・明示定義消費のみ。
## 公式P40 proofの必要宣言限定suffix実試験
実到達と逆import DAGから、未到達143module中の純削減候補をreplay負荷で算出。中央旧primitiveの共通import rootsは保護。budget600候補、影響182module/raw50,196,832 bytes、実最終proofに必要595宣言（theorem408, def187）、duplicate0、非必要module全量再生なし。残る正規import 6613本体、2708 research、140最大root。元P40 theorem型/Scope値そのままを目標、595 checked declaration再登録は新しい依存閉包証明のためにのみ実行。base strict3.384/3408820、audit2.564/3380260、K3.421/3060572。G00–G02合計120宣言accepted。G01初回はnamed aux .match_1 のlinter警告-as-errorのみ。公共名監査を選択した別sourceで受理。G02 strict3.231/3437580、audit2.532/3383684、Kログ保存。全595の公式消費・中央Valid同時根はまだ別。旧G20のP39 OOM同形再試行なし。
正規Lean4.33.1 local source確認：processHeaderCoreのlegacy level=.private、Environment.importModulesCoreではlegacy rootの全推移modules読み込み、module flags無視。module側からlegacyを直接import不可。従って薄いwrapperやmoduleヘッダのみでは削減不能。新公理や別プロセス証明の仮定化なし。
