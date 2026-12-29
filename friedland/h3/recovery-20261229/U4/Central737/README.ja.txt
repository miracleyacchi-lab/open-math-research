長方形 H3 U4　中央域の旧証明の再接続（前半）
基礎 Aspect736　74a4e036346e91579ef235ddff42104074e82f60
第24版 H3_V24_Proof38、Proof43 にある V24Flux、V24Offset、V24Receiver、V24Combine、V24Degree を現行環境で再検査。Proof43 の import Latest267 を Central737 に置換。V24Central.grid は元の Cert の仮定のもとで GridSpan を与える。残る小さい次数と境界の接続は別パッケージで扱う。Sums737 は 2z≤n(n−1) なら 0 から n−1 の部分集合で和 z を実現できることを証明。
Lift737 は既存の Parents418 と Join438 のオブジェクトから参照先を再帰的に選び、型と証明項を同じ環境のカーネルで再検査。1319 件を検査し、Central737.olean 自体を独立に leanchecker でも再検査。候補の入力ファイルとハッシュを objects737、inputs737.sha256 に記録。生成した .olean、実行ログ、検査記録、追加ソースとハッシュを同梱。
番号順に結合し whole.sha256 と照合。展開後 bash replay737.sh <Aspect736までの作業ディレクトリ>。第2引数 rebuild で証明の再取り込みを強制できる。公式定理のスコープ変更はない。
