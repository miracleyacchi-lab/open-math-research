# F・§6.155–161 偶数約数枝の再開

原資料は `h3-migration-1716/V24/extract/Friedland-V24.tex` 2370行以降、(23)–(25)。特に計算核 `w∘Sum.inl` は同じ J 上、`priorTest1550` の補償係数も同じ点にあること。既受理の再走なし。

## 今回追加した実接続
- 既存 underfill AlignedFrame の hOrd を修正：元の定数 Fin 0,1 について omega を実行してから finite cases で同じ式を返す。原証人に基づく AlignedSource、AlignedJoin も接続。
- 真正接列の零次から各原側面の own/paired 余接を零にする `physical_own_plane1716`。同一 Φ・同一 Q の二方向の contraction（`physical_pair_Q_contraction1716`, `physical_pair_Q_frame_contraction1716`）、全 g の ζ は同一物理 z の局所枠座標（`physical_all_plane_Q1716`）。
- `physical_eq24_read1716`, `physical_eq24_source_read1716`：実接列の Eq.24 を同じ Y,t,v の original markedMoment に運ぶ。後者は source 埋込み J に沿う零延長で全物理点を維持する。
- `physical_dependency_source_velocity1716`：source J 上で同じ速度ならば、他平面の速度を変えても元の列の結合は変わらない。
- `physical_eq24_tail_zero1716`：同じ P,Y,ζ,元 prior 値で既受理 `joint_eq24_tail_zero1550` を実消費する。hW、同一物理普通列の消滅、追加尾テスト、hTail は引数に残る。単に同型型を宣言したものではない。
- 受理区分は各 .accepted と .strict.log/.kernel.log。候補・診断は受理と混ぜない。

## 旧依存復元
Tail は `EvenDivisorPrefixKernel1442` が参照する旧 `X2GenericRankOrbits0113` を取り戻した。A分担の原アーカイブ `h3-xinput-1716/Archives/Continuation-0113--Archives--Audit-0113.tar.gz` から正確な `Audit/Source/X2GenericRankOrbits0113.lean`（b8e48d05…）と原object（af7fc5cc…）のみ `ExactExtra` に選び、ContactOpen は既受理 8fff6d48…。中央の別版モジュールを一律上書きしない。旧F 13 source の原復元は `h3-recovery-1630/F-source-recovery-1706.tsv`。

## 最小の未供給事項
1. 箱Aの元の全原rosterで §6.156 の Q_g（pairMatrix の image=ker）、(24) の source と receiver の正確な cyclic label、真の t,Y,Z を選び、同じ raw ring 上で全ての局所開を交差。各受信先の先に殺す第三座標も同一点で一致させる。
2. hV/hW の原列、特に prior compensation を含む hC、および aligned/contiguous/境界等で本当に必要な全局所 rank を運び hRank。hC は同じ原接列の像で必要であり、任意の独立 quotient での消滅のみで代用しない。
3. `epsilon_tangent_grid1550` にすべてを実供給し `hHalf`。本回には unconditional GridSpan/公式cut はない。

## リプレイ
各受理ディレクトリの LEAN_PATH 順、先勝ち IMPORTS.tsv と SHA256SUMS を照合。ルート移行時は先頭 workspace 絶対パスだけ付け替える。ファイルの再受理を要求するのではなく受理済み objects/receipts を復元。未受理だけ次で試す（project workspace topから）。
```bash
D="$PWD/h3-root-1716/Divisor86" # submodule Tail/Aligned等の場合は実directory
S="$PWD/h3-recovery-1630"
export LEAN_PATH="$(cat "$D/LEAN_PATH")"
export LEAN_KERNEL_PATH="$LEAN_PATH"
export H3_LEAN_SHARED_LOCK="$S/lean.lock"
bash "$S/guarded_verify.sh" "$PWD/h3-toolchain-0330/lean-4.33.1-linux/bin" MODULE "$D"
```
必要な同ディレクトリ既受理依存のみ `$D:` を LEAN_PATH 冒頭へ加える。旧.olean 同名があれば先勝ち実選択を確認する。失敗logは判定の情報に限り、sorryAxが出た失敗を受理にしない。

## 17:33–35追加
- `original_third_frame1716` は実 z_i の一次独立からその順のまま第三枠を完成。任意の局所開のみから古い z_i の一次独立を断定していない。
- `physical_mixed_value1716` は一次係数の値恒等式。補償の像の証明では逆向きが必要なので、既受理の「零なら零」の結論を逆用しない。
- `physical_prior_correction_column1716` は双対消滅を元の像への所属へ戻して各 hC 列を供給。`physical_prior_WC1716` は全原ラベル W を行列に結合し actual hW と hC を導く。全 prior 読戻し hRead は同じ Φ に量化する。`physical_native_prior_WC1716` はその hRead を全原 Q/ζ と通常腕から構成する。
- `physical_source_V_kernel1716` R0 は行 index `b` と次元 `b` の shadow による型不一致のみ。候補ソースでは `jb` に変更。未受理として次回の最小検証へ。失敗ファイルを残す。
- 次段階は原 priorTest の全 receiver 共通非零開、hRank の物理合成。局所式、物理 hW/hC、第三枠補完を検証したことは hRank/full hHalf の証明ではない。
- `physical_native_prior_WC1716` R0 は普通腕の方向 match に `ArmIndex _ _ _ _` の遅延型変数が残ったため失敗。候補ソースでは `ArmIndex a B c r` と明示しベクトル変数を `ee` に改名済。共有cutoffに従い未再実行。最初にこれと hV 修正版だけ検証し、hRankへ。受理済みの `physical_prior_WC1716` は hRead を引数に取るので、native版の受理と混同しない。
