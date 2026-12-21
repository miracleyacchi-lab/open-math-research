# Wave11の第2欠損全域証明の原本を回収

正本は研究固定56748553760e7f19c5723eb2a4e84bb279fb7610にある Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave11/FinalChecks/GF5/SecondCompleted.lean とログ。同記録の RectangularH3.Four.strict_second は Strict と E=L+2、strict_through_second は Strict と E≤L+2 から現在と同じ文字通りの GridSpan を述べる。歴史ログには strict status=0、4.228秒、ピーク3,073,856KiB、標準3公理がある。

Friedland/LeanArchive/2026-12-16/Wave11 の VerifiedAddendum/FinalChecks の部品から次の3アーカイブを回収し元マニフェストとバイト列が一致。
- F42566-checked-gf5.tar.gz 04aecebc51b7b9774fe123f6a670e50ae34948d65c33a6c28831bbe753458cd4
- F42772-checked-gf5.tar.gz 68f6bd0803c89134d75a24e641f1e289bd1faf03c726b5f2b2fb41b39eb31887
- second-completed-checked.tar.gz 5ff3c7eb0e18ccf3d392d9fcf86c5240b4f6f91cb3c3e9a3706e387c3cfe2b6f

一致する原Targetのバイトと、重複を除いた原本内183モジュールの到達性を調べた（Wave11ClosureAudit2342.log）。終端の外部依存は NodalPlateau、SecondNormalOne、SmallModGrid および数個のMathlib／Init。アーカイブにoleanは含まれず、旧の個別チェックと今回の独立Kの両相受理を混同しない。旧全体アーカイブは変更せず、現在の根が証明済みとしては扱わない。現在のP30の実残存に対する同欠損の有限化を別に検証することで、歴史ルート全依存の再構築は今回の新しい出力の必須条件ではない。
