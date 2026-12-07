"""Direct-Jacobian controls using a single point and Strassen's 3x3x3 defect.

The modular deficient examples check the implementation; characteristic-zero
upper rank follows separately from the cited classical hypersurface theorem.
"""
from pathlib import Path
import hashlib, json, subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'audit/literal'
EXE = ROOT / 'audit/literal_jacobian'

def check(name, lines, expected):
    path = OUT / (name + '.txt')
    data = '\n'.join(lines) + '\n'
    path.write_text(data)
    result = subprocess.run([str(EXE), str(path)], capture_output=True, text=True)
    (OUT / (name + '_literal.log')).write_text(result.stdout + result.stderr)
    assert result.returncode == 2, (name, result.returncode)
    assert ' rank=' + str(expected) + ' ' in result.stdout, result.stdout
    return dict(name=name, expected_rank=expected, expected_exit_code=2,
                actual_exit_code=result.returncode, stdout=result.stdout,
                factor_sha256=hashlib.sha256(data.encode()).hexdigest())

if __name__ == '__main__':
    original = (OUT / 'near_8_9_1009.txt').read_text().splitlines()
    records = [check('negative_single_point_1009', ['8 9 1 1009', original[1]], 24)]
    for p in (1009, 1013):
        d = json.loads((ROOT / f'literature_core/hall_counterexample_{p}.json').read_text())
        assert d['prime'] == p
        factors = [x + y + z for x, y, z in zip(d['first_factors'], d['y'], d['z'])]
        records.append(check(f'negative_strassen_3_3_3_r4_{p}',
                             [f'3 3 4 {p}'] + [' '.join(map(str, row)) for row in factors], 26))
    (OUT / 'negative_controls.json').write_text(json.dumps(records, indent=2) + '\n')
    print(json.dumps(records, indent=2))
