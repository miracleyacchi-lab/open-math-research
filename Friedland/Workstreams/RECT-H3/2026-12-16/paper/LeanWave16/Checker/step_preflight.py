#!/usr/bin/env python3
"""Conservative packaging preflight for the exact H3 child. Never checks Lean."""
import argparse
import json
from pathlib import Path
import re

ID = 'Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3'
PARENT = 'R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1'
IMPORT = 'OMAReductions.' + PARENT
TARGET = 'OMA.' + PARENT + '.H3'
CAP = 512 * 1024

def mask_literals(src):
    """Mask ordinary Lean strings/chars and recursively nested block comments."""
    chars = list(src); i = 0
    while i < len(src):
        start = i
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = len(src) if j < 0 else j
        elif src.startswith('/-', i):
            depth = 1
            i += 2
            while i < len(src) and depth:
                if src.startswith('/-', i):
                    depth += 1; i += 2
                elif src.startswith('-/', i):
                    depth -= 1; i += 2
                else:
                    i += 1
            if depth:
                raise ValueError('unclosed block comment')
        elif src[i] == '"':
            i += 1
            while i < len(src):
                if src[i] == '\\': i += 2; continue
                if src[i] == '"': i += 1; break
                i += 1
            else: raise ValueError('unclosed string')
        elif m := re.match(r"'(?:\\.|[^'\n\\])'",src[i:]) if src[i] == "'" else None:
            if i and (src[i-1].isalnum() or src[i-1] in "_'"):
                i += 1; continue
            i += len(m.group())
        else:
            i += 1
            continue
        for j in range(start, min(i,len(src))):
            if src[j] not in '\r\n': chars[j] = ' '
    return ''.join(chars)

def static_step(path):
    data = path.read_bytes()
    errors = []
    if len(data) > CAP:
        errors.append('raw byte cap exceeded')
    if path.name != ID + '.lean' or path.parent.name != 'proofs':
        errors.append('expected proofs/<exact H3 child id>.lean')
    try:
        code = mask_literals(data.decode('utf-8'))
    except ValueError as exc:
        return {'ok':False,'bytes':len(data),'cap':CAP,'errors':errors+[str(exc)]}
    head = next((l.strip() for l in code.splitlines() if l.strip()),'')
    if head != 'import ' + IMPORT:
        errors.append('missing exact first import')
    for line in code.splitlines():
        if match := re.match(r'^\s*((?:public\s+|private\s+)?import)\s+(.*)$',line):
            tokens=match.group(2).split()
            if match.group(1) != 'import' or not tokens or any(
                x != IMPORT and not (x=='Mathlib' or x.startswith('Mathlib.')) for x in tokens):
                errors.append('non-upstream/non-Mathlib import')
    declarations = re.findall(r'\btheorem\s+OMA\.(solution|disproof)\b',code)
    desired = r'\btheorem\s+OMA\.solution\s*:\s*'+re.escape(TARGET)+r'\s*:='
    if declarations != ['solution'] or not re.search(desired,code):
        errors.append('exact unique H3 step theorem header required')
    if re.search(r'(?m)^\s*#\w|\b(?:sorry|admit|native_decide|unsafe|axiom)\b',code):
        errors.append('placeholder or directive')
    for m in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?',code):
        if not m.group(3) or not m.group(2).isascii() or not m.group(2).isdigit() or not (
            m.group(1) in {'maxHeartbeats','maxRecDepth'} or m.group(1).startswith('synthInstance.')):
            errors.append('non-scoped or disallowed resource setting')
    return {'ok':not errors,'bytes':len(data),'cap':CAP,'errors':sorted(set(errors)),
            'scope':'packaging only; not official lint or kernel verification'}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('file',type=Path)
    r=static_step(ap.parse_args().file)
    print(json.dumps(r,ensure_ascii=False))
    return 0 if r['ok'] else 1

if __name__=='__main__': raise SystemExit(main())
