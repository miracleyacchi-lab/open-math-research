# G29Small01Allowed の復元専用 overlay
元 .lean を編集しない。original SHA は SHA256SUMS の先頭。元停止の strict/log は stopped-original に保存。
同一の sideMask, classifyAllowed, Decidable instance を Base に移し、同じ述語を 11×192 + 96行の12証明に分け、元名・元型の checked_allowed を再構成。残りの定理/証明本文は元ソースを逐語保持。元の受理済み34ブロックおよび行0–63の判定を追加しない。既に復元済みOOLは同じshaとroleでskip。
replay.sh は Allowed の直前に before-allowed.modules を挿入し、元sourceの代わりに同名overlayを選択。共有lock・MemAvailable4,450,000KiB・Lean単一スレッド・3350MiB・各130秒を維持。復元依存はrestore-onlyとラベル付き、Receipt1本体だけは新規strict/独立の元ログ保存。停止した先行キューに重複する新workerなし。
