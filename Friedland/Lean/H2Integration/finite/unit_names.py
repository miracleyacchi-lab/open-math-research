"""Resolve a previously certified unit, including joined window proofs."""
import json
from pathlib import Path

def unit_name(key,suffix):
    name='Unit'+key+'_'+suffix
    report=Path(__file__).resolve().parents[1]/'records/integration'/('numeric'+key+'.json')
    if not report.exists():return name
    rec=json.loads(report.read_bytes())
    if rec['case']!=key:raise ValueError(key)
    if rec['window'] is not None:name='Check'+name
    if name not in rec['checks']:raise ValueError('Missing certified unit '+name)
    return name
