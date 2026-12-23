# 中央Valid実依存：P39からprimitive閉包の再構成
基準55d46b9cae8db1b4c50fc6737e26121fe97e8df3。P39 root原ソースを固定commit遠隔bytesと照合、原object SHA1f0fd155…、6788/11715/frontier0確認。旧受理根再コンパイルなし。
前回のnative署名修復は固定、旧91module境界とG03 OOMを再試行していない。必要な原定数のみの実DAGは1112 unit（うち1標準Mathlib公開定数は通常importから）。11 inductive、35 constructor、11 recursorを元の全型・パラメータ・生成metadataと照合し、通常定義/定理はLean.addDeclによって実kernelで再登録。x2Replay0933 ではunsafe/partial/axiomを拒否、型・値・level・kind・defn safety/hintsを比較。違う定理proofの同名は同じ型の選んだ元providerを使用し下流全proofを実kernelが検査する。元宣言を新規axiomに置換しない。入力provider SHAは各SealsのBATCH.jsonに記録。
最低共通境界：CyclicTensorHead2320、EarlyBalancedOwners100、Mathlib.Algebra.Polynomial.FieldDivision、Mathlib.Data.Matrix.ColumnRowPartitioned、Mathlib.LinearAlgebra.TensorProduct.Pi、ThirdOfficialAfterRestored387Ends、Mathlib.Algebra.Module.Submodule.Union、Mathlib.LinearAlgebra.Lagrange、Lean.Elab.Command、Lean.AddDecl、Lean.Util.FoldConsts。前回の41MiB余分な原境界は読み込まない。
G00–G15合計636 unit、生成olean合計約35MiB。P39と実importを合わせ、段階別 header True 診断をstrict/audit/Kで受理。これはValid実消費とは別。
|実合成|対象unit数|strict s/peak KiB|audit s/peak KiB|K s/peak KiB|
|---|---:|---:|---:|---:|
|P39X2PrimitiveHeader0933|旧単一型のみ|7.493/3424860|3.148/3396612|16.563/3084048|
|P39PrimitiveG020933|35|2.496/3431076|2.769/3397316|11.758/3083388|
|P39PrimitiveG050933|208|2.943/3436896|2.477/3404352|10.951/3088704|
|P39PrimitiveG100933|443|2.672/3446452|2.430/3413604|11.023/3097848|
|P39PrimitiveG150933|636|2.516/3456716|2.146/3422980|10.977/3107184|
旧P37+180境界、91境界+G03のinterpreter停止と異なり、実データ・実kernel・現行制限で前進。全1111 unitと中央Validの実根消費、freshは未達段階。必要なDAGだけ段階受理、同一失敗を再走しない。

09:50 G20（824単位）個別strict/audit/K受理、P39実和だけstrict2.371s RSS3432416 interpreter memory exception、K未実施。残りG21–G29は投入しない。G20初回実和を繰り返さず、根の通常module公開境界を試験。X2PublicShortExit0933 は標準のmodule/public importから原Validの実消費を試みたが、ThirdOfficialAfterRestored387Endsがlegacy非moduleであるためstrict0.548sに型/環境停止 (cannot import non-module from module)。通常moduleへ移行するには原legacyの依存を実kernel再登録する正規移行が必要で、単なるmodule書き換えやヘッダ偽造をしない。
G00–G20の受理済み595 theorem型のhashを限定監査（数学再検証なし）：同hash/level countの6群27件、可能な重複21件の大半がdepth≤12、1群のみdepth46。hash一致は型一致の保証ではなく、十分な実節約の根拠がないためalias化・同形再走をしない。旧P37監査の「直接参照なし」97module約20.09MBが現P39にも残るが、全依存・環境拡張・旧以後の使用を再監査せず削除不可。新規全量relinkを目的化しない。
