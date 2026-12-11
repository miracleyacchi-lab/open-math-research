"""Stage the remaining products of the retained (9,12) anchor only.
The original Local0 emitter and pinned factors are reused verbatim.
"""
import argparse
from pathlib import Path
from packed_audit import certs, read_source, read_local, emit_local0, lean_array, pack, P

PREFIX = 'ResearchVerification.Friedland.SquareH2.'

def emit_block(out, b, path):
    assert 0 <= b < 4
    emit_local0([out[b]], path)
    s = Path(path).read_text()
    assert s.count('D (0 : Fin 4)') == 1 and s.count('o 0 ') == 1
    s = s.replace('D (0 : Fin 4)', f'D ({b} : Fin 4)').replace('o 0 ', f'o {b} ')
    s = s.replace('OddHeadCore912PackedLocal0', f'OddHeadCore912PackedLocal{b}')
    # Public aliases for eventual final glue, without changing product proof bodies.
    for name in ('A', 'B', 'V', 'Q', 'R', 'zeroBorder'):
        old = f'private def {name} '
        assert s.count(old) == 1, name
        s = s.replace(old, f'def {name} ')
    Path(path).write_text(s)


def emit_stack(out, W, scode, path):
    ns = PREFIX + 'OddHeadCore912PackedStack'
    rows = [lean_array([pack(r, P) for r in x['R']]) for x in out]
    lines = [f'import {PREFIX}OddHeadCore912FixedData',
             f'import {PREFIX}PackedRectangular1009', '',
             'namespace ' + ns, 'open Matrix HeadCoreFactorPort PackedRectangular1009',
             'open OddHeadCore912Fixed', '',
             'private def residualRows : Array (Array ℕ) := #[' + ',\n  '.join(rows) + ']',
             'def R (b : Fin 4) : Matrix (Fin 33) (Fin 144) (ZMod 1009) :=',
             '  packedMatrix (residualRows[b.val]?.getD #[])',
             'def C : Matrix (Fin 102) (Fin 144) (ZMod 1009) :=',
             '  HeadCoreFiniteKernel.modM (coreMatrix (a:=9) (q:=4) (h:=4) (k:=6) D)',
             'def S : Matrix (Fin 144) (Fin 144) (ZMod 1009) :=',
             '  fun i j => match choose i with',
             '    | .inl u => C u j',
             '    | .inr (b,u) => R b u j', '',
             'private def Wrows : Array ℕ := ' + lean_array([pack(r,P) for r in W]),
             'def W : Matrix (Fin 144) (Fin 144) (ZMod 1009) := packedMatrix Wrows',
             'private def stackCodes : Array ℕ := ' + lean_array(scode),
             'private def stackCode (k : Fin 144) : ℕ := stackCodes[k.val]?.getD 0', '',
             'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
             'private theorem stackCodeOK (k : Fin 144) :',
             '    stackCode k = PackedProduct.packNat (base 144) (fun j => (S k j).val) := by',
             '  fin_cases k <;> decide +kernel', '',
             'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
             'private theorem stackRowsOK (i : Fin 144) :',
             '    rowCheck (1 : Matrix (Fin 144) (Fin 144) (ZMod 1009)) W stackCode i := by',
             '  unfold rowCheck', '  fin_cases i <;> decide +kernel', '',
             'theorem stackProduct : W * S = 1 := by',
             '  ext i j',
             '  exact (row_sound (1 : Matrix (Fin 144) (Fin 144) (ZMod 1009)) W S stackCode',
             '    stackCodeOK i (stackRowsOK i) j).symm', '',
             '#print axioms stackProduct', '', 'end ' + ns, '']
    Path(path).write_text('\n'.join(lines))


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--source'); g.add_argument('--local')
    ap.add_argument('--block', choices=('0','1','2','3','stack'), required=True)
    ap.add_argument('--emit', required=True)
    a = ap.parse_args()
    out, W, scode, _ = certs(*(read_source(a.source) if a.source else read_local(a.local)))
    if a.block == 'stack':
        emit_stack(out, W, scode, a.emit)
    else:
        emit_block(out, int(a.block), a.emit)
    print('STAGED_PACKED_BLOCK', a.block, Path(a.emit).stat().st_size)

if __name__ == '__main__':
    main()
