#!/bin/bash
set -euo pipefail
d=h3-publish-2232/G29/Next1224
exec 7<h3-g29-rehydrate/left32-continuation.lock
flock -n 7 || exit 75
while IFS= read -r m; do bash "$d/single.sh" "$m"; done < "$d/QUEUE"
