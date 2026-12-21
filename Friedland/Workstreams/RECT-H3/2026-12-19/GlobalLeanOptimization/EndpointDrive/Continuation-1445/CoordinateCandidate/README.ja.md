# 座標純積の補集合によるGale縮約（訂正添付14:57）
旧候補と別の実配置。trial.py は固定上流NPZを読み、固定seedごとに連結した支持W・非マーク座標純積・物理対P・全腕・実混合のランクを法1009で確認し、条件が揃った最初の候補のみ保存する。D8は大小の関係係数と同じラベル順を保つ。各代表の実配置の存在を取る旧D8GaleTwoSize1353、BandPilotGaleGlue1422を出口とする。
 
再現はこのディレクトリを従来の研究ワークスペースの直下 h3-publish-1445 内に置き、既存の h3-publish-1353 と h3-publish-1422 のNPZをハッシュ照合してから OPENBLAS_NUM_THREADS=1 python trial.py。BANDのLean入力は python normalize.py 0 4、python packnorm.py、python roster.py、python pairkernel.py → python splitpair.py。normalize.pyの4行非パック証明は打切り診断用で再実行不要。受理モジュールは実行前に各 log/*.accepted でソース・olean・厳格/独立ログをハッシュ照合する。replay.sh は既存環境と共有ガードの下で未受理単位だけを処理する。

必要なのは全17腕を同じ34自由座標の物理核に接続し、単一170×170縮約の単射性を供給したうえで標数0・大小の貼り合わせを消費すること。BAND大代表から従う小代表の160列を再検査しない。D8は同じ座標支持方式で57×114対、57腕、大/小代表を供給する。旧固定候補のN/H・逆積・既合格腕は新配置の成果に含めない。公式提出なし。
