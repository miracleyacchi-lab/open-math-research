# Stock Lean 4.33.1 import and legacy migration audit
Toolchain source root: h3-recovery-tools/lean-4.33.1-linux/src/lean.
Commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Raw source hashes in
STOCK_TOOLCHAIN_SOURCE_SHA256SUMS; exact active object graph model in
stock-legacy-inventory.py/.log. No Lean or shared lock was used for census.

- Lean/Elab/Import.lean lines 147–157: command-line module root chooses
  exported env, ordinary root chooses private, import initializes extensions.
- Lean/Environment.lean 2114–2119 rejects non-module direct imports from
  a module root; 2121–2142 documents private transitive behavior; 2179–2190
  is the actual recursion and IR code. A non-module root ignores the
  public/private annotations and imports all transitive dependencies.
- Environment.lean 2250–2251 documents public theorem weakening under
  module export. This isn't an option for ordinary legacy modules.
  A legally private wrapper must import modular artifacts at its edge;
  changing only the consumer header cannot modularize the legacy closure.
  It would require converting/re-verifying the retained legacy import
  paths, not editing or relabeling olean files.

Inventory cross-check: a source header with module mode matched presence
of the actual resolved .olean.private artifact for all names in the
survey (zero mismatches/unresolved). Counts are current reachable nodes,
not the minimal number of source edits after future proof refactoring.
Latest A17Fourth+frozen high uses 998 legacy and 4,749 modular nodes. Of
its 217 additions over High+Direct, 216 are legacy (103,283,200 ordinary
object bytes), and 1 modular; the Direct wrapper is removed. Raw bytes
are not measured RSS. Frozen tree is unchanged.
