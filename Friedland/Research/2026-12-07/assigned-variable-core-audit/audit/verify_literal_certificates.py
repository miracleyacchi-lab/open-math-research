"""Recheck all 13 positive literal certificates and 3 negative controls.

Only Python's standard library and a C++17 compiler are required. This driver
verifies recorded factor hashes and calls the literal Jacobian implementation;
it imports none of the reduced-system or NumPy code.
"""
from pathlib import Path
import hashlib, json, subprocess, tempfile

HERE = Path(__file__).resolve().parent

def verify(exe, path, sha256, expected_rank, expected_exit):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha256, path
    lines = data.decode().splitlines()
    a, m, r, p = map(int, lines[0].split())
    assert len(lines) == r + 1
    for line in lines[1:]:
        row = list(map(int, line.split()))
        assert len(row) == a + 2*m
        assert all(0 <= v < p for v in row)
        if expected_exit == 0:
            assert all(v < 2*a*m*m + 1 for v in row)
    result = subprocess.run([str(exe), str(path)], capture_output=True, text=True)
    assert result.returncode == expected_exit, (path, result.returncode, result.stderr)
    assert f' rank={expected_rank} ' in result.stdout, (path, result.stdout)
    print(result.stdout.rstrip(), flush=True)

if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='friedland_literal_') as directory:
        exe = Path(directory) / 'literal_jacobian'
        subprocess.run(['c++', '-O3', '-std=c++17', str(HERE/'literal_jacobian.cpp'), '-o', str(exe)], check=True)
        positive = 0
        for d in json.loads((HERE/'literal/results.json').read_text()):
            verify(exe, HERE/'literal'/(d['tag']+'.txt'), d['sha256'], d['a']*d['m']**2, 0)
            positive += 1
        for d in json.loads((HERE/'variable_validation/results.json').read_text()):
            q = d['parameters']
            verify(exe, HERE/'variable_validation'/d['factor_file'], d['factor_sha256'], 2*q['s']*q['m']**2, 0)
            positive += 1
        negative = 0
        for d in json.loads((HERE/'literal/negative_controls.json').read_text()):
            verify(exe, HERE/'literal'/(d['name']+'.txt'), d['factor_sha256'], d['expected_rank'], 2)
            negative += 1
        assert (positive, negative) == (13, 3)
        print('ALL_13_FULL_JACOBIANS_AND_3_NEGATIVE_CONTROLS_PASS')
