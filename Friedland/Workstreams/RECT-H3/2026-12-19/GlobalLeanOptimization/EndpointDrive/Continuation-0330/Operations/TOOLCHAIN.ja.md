# 固定環境の復旧（受理証明の再走ではない）

公式 Lean 4.33.1（819816b2e0a3bf405af45ae5c7af2491d8f5bee6）、Linux x86_64。
配布ファイル lean-4.33.1-linux.tar.zst（570405234 bytes）の
GitHub公開release digestとの照合：
890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
配布元 https://github.com/leanprover/lean4/releases/tag/v4.33.1 。
固定Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474。
Mathlib自身の `lean-toolchain`: 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71
Mathlib自身の `lake-manifest.json`: 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03
上流Mathlibのマニフェストと研究プロジェクトのマニフェストは別物。古い研究マニフェストや
オーバーレイのオブジェクトを代用品とみなさない。各レーンはimportの名前・順番・実物SHA照合が別途必要。

単一検証ロック、MemAvailable 4450000 KiB床、標準3公理、-j1 -M3350、
warningAsError、strict 22秒、独立leanchecker -v 17秒。
監査用宣言は同じオブジェクトのimportで照合し、strictログに監査時間を別行で記録。
`Smoke/` は空依存の環境確認であり研究定理を増やしていない。既受理ファイルも再走していない。
この試験では厳格0.252秒、監査0.204秒、独立0.312秒。
履歴: 時間計測用 /usr/bin/time が無いので Python rusage を使用。
leanchecker は Lean を子プロセスとして探すため公式配布binをPATHの先頭に固定。
キャッシュの解凍は読み取り専用ホームではなく、作業領域の MATHLIB_CACHE_DIR に限定。
