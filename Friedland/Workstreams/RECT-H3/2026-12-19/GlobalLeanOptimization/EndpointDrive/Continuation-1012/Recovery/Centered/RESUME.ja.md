# CENTEREDの旧消費経路：実行再開
選択済みの原オブジェクトは Continuation-0945/Recovery/Centered/OBJECTS.tsv の5件。
4選択とBandHelpersは元バイトを使い、幅ごとの証明を再実行しない。
必要な古い祖先 CenteredLiteralPlanBands → CenteredPaintRunReceipt →
CenteredPhysicalTicketRead / CenteredSamePlanRunGate のうち、今回 PLAN.txt の
下流から上流へ並べた実import順で、確認した未復旧の葉だけを実行した。
PLAN.txtの58件は今回の作業環境で見える候補の差分であり、P38の直接先端数でも
全課題の残り数でもない。選択済み原物で閉じる箇所は再走しない。

ソース・アーカイブ：
centered-singleton-restore-and-run.tar.gz
SHA-256 = 17126acd2fc2ef047deb81a58bf1958a7159fb420f336316b540fec0c6f3bff5。
Continuation-0945/Recovery/Centered/SOURCE-ARCHIVE-GIT-PINS.tsv に固定原パス。
その archive にはソースと再建手順のみ。元Git blobに照合した別の
CenteredAllPairedDelivery/verified-src.tar.gz にも .olean はなかった
（EXTRA-ARCHIVE-SEARCH.tsv）。同じアーカイブを再取得しない。

この回で受理した葉：CenteredRunCompression、CenteredTicketRunRead、
CenteredTicketPrefix、CenteredHistogram。次は CenteredHistogramLabels。
CenteredPhysicalTicketRead のもう一方の PrefixAudit 依存を先につなぐ。
