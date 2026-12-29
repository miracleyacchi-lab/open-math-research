#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Central737 working directory}" && pwd)
obj=Parents738
id=738
(cd "$src";sha256sum -c --quiet SHA256SUMS738;cd work;sha256sum -c --quiet *.PASS)
cd "$B"
if [ -d "$src/cache737/more" ];then mkdir -p cache737/more;cp -n "$src"/cache737/more/*.olean cache737/more/;fi
sha256sum -c --quiet "$src/inputs$id.sha256"
source ./env
sha256sum -c --quiet Sums737.PASS
cp "$src"/work/*.lean .
sed "s|^obj\s|obj\t$B/|" "$src/objects$id" > "paths$id"
if [ ! -s "$obj.PASS" ] || ! sha256sum -c --quiet "$obj.PASS" || [ "${2:-}" = rebuild ];then
  python guard.py lean --load-dynlib="$root/runtime/n.so" -j1 -Ddebug.skipKernelTC=false --run "Lift$id.lean" "paths$id" >"Lift$id.log" 2>&1
  python guard.py leanchecker -v "$obj" >"$obj.kernel" 2>&1
  grep -Fx "replaying $obj" "$obj.kernel"
  sha256sum "Lift$id.lean" "$obj.olean" >"$obj.PASS"
fi
read -r -a mods < "$src/ORDER$id"
bash check "${mods[@]}"
sha256sum -c --quiet Core738.PASS
