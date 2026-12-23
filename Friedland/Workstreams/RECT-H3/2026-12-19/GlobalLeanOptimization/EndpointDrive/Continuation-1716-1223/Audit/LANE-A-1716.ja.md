# A中央X.2 / 1716 STATUS（2026-12-23 JST）
基準: d1e45efc5e4aff5beaab23bdcc9b913345866571 (1550) 原成果＋1630復元。P50固定、今回の新規公式cutなし。
旧中央3553 DAGから234/234研究依存の原SHA回復、1225追加2本。同1015後続Family/Out/Grid差分104研究＋1237原1本の103/105を回復（6 legacy-common原SHA一致含む）。未回収2件：X2ShortActualRowTable0411, X2ShortFullMenu0711。
同2件はContinuation-0711 CHECKPOINTS.tsv の roster-06.tar.gz SHA541d884f9d7e5c70c5f6ff04d45d4ea2a9ad9ad75ff2761e49e2ee1026e22353 に記録。現固定tree及びpath履歴にpart00/000・parts.sha256見つからず、個別原ソースも未回収。環境・保存不足であり数学的反例ではない。未探索別refや原環境から回復が必要。
原archive/member SHA一致の搬送のみ、元の幾何証明の再実行なし。全part Git blob pins BLOB-ARCHIVE-PARTS.tsv / DELTA-BLOB-ARCHIVE-PARTS.tsv。172原archiveを新stage Archivesに保持。ARCHIVES-LOCAL-SHA256.tsv。
raw8並列28/234で停止、隔離git read-only blob-fetch小試験6part19.581秒、batchで234+2全回復、差分103/105。実測batch-recover.log/delta-recover.log。手順recover.py/batch_recover.py/delta_recover.py。リモートGit書込みなし。
EarlyBalancedOwners100の欠落原objのみ旧source 7dfdd577…で正規再構成。旧object c31da60e0ed4e92021de68cc658717daaaf692ae16e73ab2b368198b374b4c24完全一致。strict2.266s/1764356KiB、audit1.027s/1721548、K1.929s/1482016、標準3。新数学成果ではない。
FullExit-INPUTS.tsv 3545実provider、228研究overlay、唯一旧標準差 Mathlib.Algebra.Module.Submodule.Union 旧d5706c67314b08bae7464f3be33c8bef725ab7b2cc3d833715dc68cb4a3ea740 →現2cafce15b674151b81a5c4a5ed3be23dc0967addffdd491e33767ba24dd8beec。新互換閉包試験。FullExit-INPUT-COMPANIONS.tsv と FullExitCanonical1/FIRST-PROVIDER.tsv 全3545及び全companionの実SHA一致保存。Lagrangeは親が取得 SHA20a711a061f5314c9228a4033e28f22ecc0a74e5b974768c1158428c119d4edb 旧一致。
FullExit0単一hardlink全overlay → Aesop private init未知宣言でimport失敗0.941s/2025116KiB。数学判定前。
FullExitCanonical1 research-only overlay＋正規std pathでAesop障害解消、strict7.314s/2569184KiB、2つのomega算術失敗（120と152）。Canonical2はこの2件だけ明示修正、結果下記。
次の唯一の出口 RectangularH3.X2.x2_long_marked_full_exit1550（同一raw、marked i,j、全Hall、実carry。条件付き幾何consumer）。型は各FullExit source全文に固定。次 h3-xinput-1630/L2-OriginalGeneric0/X2LongAlignedMarkedOriginalGeneric1550.lean、続いてDrafts/X2CommonMixedAlignedLongShift1630.lean、X2GridOfMixedAlignedLong1630.lean（すべて未検証）。OriginalGenericにはLagrange原SHA一致と最新FullExit受理物を合併。全長門・星無し・非整列の完全解決ではない。
非整列 underfill 候補（未検証） Drafts/X2LongUnderfillTail1716.lean SHA8ee509ac718cee5cfa72dcc64819f270827f50d9ad84ace0338630328ce29a9f。既受理 interval_full_carry_actual1338 の全長P（P=q*l+v,v>0）をJ区間切らずに利用、JP≤Kl。核を最後の未使用尾部および残り行へ制限する写像が単射：forward support＋tailゼロ→最終区間ゼロ→backward→全座標ゼロ。次 actual_root_roster1405、実線形check、tail card Kl−JP、rank-nullityで列独立。全行階数を列独立と混同しない。未受理。
## 検証ログとSHA
EarlyBalancedOwners100
- EarlyBalancedOwners100/EarlyBalancedOwners100.accepted 5a137c7921595ffd4abcb99ada25def9ffe11c1db52b2abb62964890693c7f4c
- EarlyBalancedOwners100/EarlyBalancedOwners100.guard.tsv 1f0106573a06d1a998e386c6b58b5c3c8e1b67ee52f8b58e67f873f80b02b18d
- EarlyBalancedOwners100/EarlyBalancedOwners100.kernel.log 8fc356f3b34df52c380c1200171263359b16c1540ab45b16e1debfc824dfc4c0
    wall=1.929 peakKiB=1482016 exit=0
- EarlyBalancedOwners100/EarlyBalancedOwners100.lean 7dfdd577c685fe21b996fa546da3df5e8b6183e456b630ae60b4a6317284c66b
- EarlyBalancedOwners100/EarlyBalancedOwners100.olean c31da60e0ed4e92021de68cc658717daaaf692ae16e73ab2b368198b374b4c24
- EarlyBalancedOwners100/EarlyBalancedOwners100.strict.log 180ae19c3ee2924299a1e81f5def557519ef1891f02495e1552d4d15ea132c91
    wall=2.266 peakKiB=1764356 exit=0
    wall=1.027 peakKiB=1721548 exit=0
    acceptance receipt present
FullExit0
- FullExit0/X2LongMarkedFullExit1550.guard.tsv dd34a521a71f6e0ed818e8cdf45f0da9e6c1fbab76a3d237ff022cce0127d2b8
- FullExit0/X2LongMarkedFullExit1550.lean b1eb1decb1a6686b7e611fb374fd6378b8bdefbf5e108cf8ce556a9eda20e224
- FullExit0/X2LongMarkedFullExit1550.strict.log 25c5f0d3daa33b2ffca0c575a002113dbe9a6366df35e660552176e3a3c1d1b6
    X2LongMarkedFullExit1550.lean:1:0: error: (interpreter) unknown declaration '_private.Aesop.Util.Basic.0.Aesop.initFn._@.Aesop.Util.Basic.4267802711._hygCtx._hyg.4'
    wall=0.941 peakKiB=2025116 exit=1
    acceptance receipt absent
FullExitCanonical1
- FullExitCanonical1/FIRST-PROVIDER.tsv 71852976cccb8c4721ec8737ab3b30a8ec7067b37f5b37b1772324bf03b59771
- FullExitCanonical1/X2LongMarkedFullExit1550.guard.tsv ad08560655510f5e333d7983fdf3cb70fecc443ac631840eead8cf5ce759a6be
- FullExitCanonical1/X2LongMarkedFullExit1550.lean b1eb1decb1a6686b7e611fb374fd6378b8bdefbf5e108cf8ce556a9eda20e224
- FullExitCanonical1/X2LongMarkedFullExit1550.strict.log 20f6dfa6816f88b0bf3365cc1a27af099db85651ff4a83b01b3b380703ac2329
    X2LongMarkedFullExit1550.lean:120:4: error: omega could not prove the goal:
    X2LongMarkedFullExit1550.lean:152:54: error: omega could not prove the goal:
    wall=7.314 peakKiB=2569184 exit=1
    acceptance receipt absent
FullExitCanonical2
- FullExitCanonical2/FIRST-PROVIDER.tsv 71852976cccb8c4721ec8737ab3b30a8ec7067b37f5b37b1772324bf03b59771
- FullExitCanonical2/X2LongMarkedFullExit1550.guard.tsv c376e5920569576bb949325f2fc59047854d33ac3e5ad91d0cc695f96bed534a
- FullExitCanonical2/X2LongMarkedFullExit1550.lean 89dab9a97fc18df0512be38b70ab243f6bbf5457e482e3a88936baa16807a4c5
- FullExitCanonical2/X2LongMarkedFullExit1550.strict.log e34664b45d05d1829882d47d2392e5695cf4a84aa1080cd2775d3c2855bf2dc9
    X2LongMarkedFullExit1550.lean:119:6: error: Type mismatch: After simplification, term
    X2LongMarkedFullExit1550.lean:120:4: error: 'change' tactic failed, pattern
    wall=6.829 peakKiB=2565868 exit=1
    acceptance receipt absent
RESTORE-1716.tsv: 3dc0497700eca038110d9024af886ac1f4f3ea400524acf19e984387aa1fb36c
DELTA-RESTORE-1716.tsv: 7cd0bcb91b044cb774e3684ae436d63977a3fcbf64b8e2c86cbf2cbb4348ce8e
BLOB-ARCHIVE-PARTS.tsv: 0fae192596c768f103603d8f154f3d6a19590d1ffee7e5c553fec7ca10e8f7c1
DELTA-BLOB-ARCHIVE-PARTS.tsv: 8ac78a13755af8e854d90e1af6f9f3ab22aa7a6b70d101f2acb81edf5e2c5868
FullExit-INPUTS.tsv: 0972158a33825d48149bfb6b06aa5c71d77b6f7309a039b133aaa18c5ce0194e
FullExit-INPUT-COMPANIONS.tsv: 2434b9306e5b3f8e17580ac75d948ccebbcba77e62154732808dd2a012b89924
OriginalGeneric-INPUTS.tsv: f16ddd706f74f9c7284151199e7074b5f8439b4bd083f5a3dd68c3509f2f4e5d
Family-INPUTS.tsv: 2a5488440144cf0844805c674c53fd2887431ef9d3d962abb72a00ac434afda9
Grid-INPUTS.tsv: 68895c6605447cc1423b3e3ebb156591f25a1d7473f3ee0334ebc4aab91ee36d
ARCHIVES-LOCAL-SHA256.tsv: 61854ce41a048841a76bc5300e3d99e4b49983adba9d7712f7bbcbcf73a3bbc0
