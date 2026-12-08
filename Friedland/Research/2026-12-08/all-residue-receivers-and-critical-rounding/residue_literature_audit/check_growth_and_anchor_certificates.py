"""Independent replay of fixed accepted growth/anchor certificates.

No author verifier imports, NumPy, random draws, configuration search, or
changes to author files. Each accepted source hash at both primes is checked;
one prime (1009) per literal configuration is independently recomputed.
"""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import json

from check_pooling_minors import unit, product_column, determinant_mod_p

BASE = Path(__file__).resolve().parent.parent
OUT = Path(__file__).parent


def read(path):
    raw = path.read_bytes()
    return json.loads(raw), sha256(raw).hexdigest()


def canonical_digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def rank_mod_p(rows, prime):
    a = [[x % prime for x in row] for row in rows]
    row = 0
    for col in range(len(a[0])):
        candidate = next((i for i in range(row, len(a)) if a[i][col]), None)
        if candidate is None:
            continue
        a[row], a[candidate] = a[candidate], a[row]
        inverse = pow(a[row][col], -1, prime)
        for i in range(row + 1, len(a)):
            multiplier = a[i][col] * inverse % prime
            if multiplier:
                for j in range(col + 1, len(a[0])):
                    a[i][j] = (a[i][j] - multiplier*a[row][j]) % prime
            a[i][col] = 0
        row += 1
        if row == len(a):
            break
    return row


def fixed_C_pattern(own, c):
    for j, pair in enumerate(own):
        assert pair['C'] == (unit(c,j) if j < c else [1]*c)


def growth_columns(config):
    a,b,c = config['dimensions']
    assert a == 3
    columns = []
    for p in config['C_only_pairs']:
        columns.extend(product_column(p['A'],p['B'],unit(c,k)) for k in range(c))
    for p in config['B_only_pairs']:
        columns.extend(product_column(p['A'],unit(b,j),p['C']) for j in range(b))
    base_count = len(columns)
    for p in config['A_only_probes']:
        columns.extend(product_column(unit(a,i),p['B'],p['C']) for i in range(a))
    return columns, base_count


def check_growth():
    source_folder = BASE/'residue_pooling_continuation'
    index, index_hash = read(source_folder/'GROWTH_ACCEPTED_INDEX.json')
    assert index_hash == '8101d55ac485222892075960609933412936b377e395850fecb68ae89085a009'
    accepted_paths = {}
    for shape in index['accepted_configurations']:
        for rec in shape['records']:
            source = source_folder/rec['path']
            data, file_hash = read(source)
            assert file_hash == rec['sha256']
            assert data['prime'] == rec['prime']
            assert data['determinant_mod_prime'] == rec['determinant_mod_prime']
            accepted_paths[(shape['kind'],shape['s'],shape['c_A'],rec['prime'])] = source
    assert len(accepted_paths) == 24
    records = []
    for kind in ['growth','dummy']:
        for s in [1,2]:
            for c in range(s+2,s+5):
                corrected = kind == 'dummy' and (s,c)==(2,4)
                if corrected:
                    p0 = BASE/'residue_pooling_continuation/growth_repairs'/f's{s}_c{c}_dummy_corrected_mod_1009.json'
                else:
                    p0 = BASE/'residue_pooling_continuation/growth_results'/f's{s}_c{c}_{kind}_mod_1009.json'
                assert p0 == accepted_paths[(kind,s,c,1009)]
                data, source_hash = read(p0)
                pair, pair_hash = read(Path(str(p0).replace('_1009.json','_1013.json')))
                cfg=data['configuration']
                assert pair['configuration']==cfg
                a,b,cfg_c=cfg['dimensions']
                assert (a,cfg_c)==(3,c)
                assert b==(6 if kind=='growth' else 3)
                assert len(cfg['C_only_pairs'])==(9 if kind=='growth' else 0)
                assert len(cfg['B_only_pairs'])==3+s
                fixed_C_pattern(cfg['B_only_pairs'],c)
                expected_E=3*c-6-2*s if kind=='growth' else 3*c-3-s
                assert len(cfg['A_only_probes'])==expected_E
                columns, base_count=growth_columns(cfg)
                assert len(columns)==a*b*c
                assert base_count+3*expected_E==a*b*c
                assert canonical_digest(columns)==data['integer_vectors_sha256']
                determinant=determinant_mod_p(columns,1009)
                assert determinant==data['determinant_mod_prime']!=0
                records.append({'s':s,'c':c,'kind':kind,'source':str(p0),
                                'source_sha256':source_hash,'paired_source_sha256':pair_hash,
                                'paired_configuration_equal':True,'order':a*b*c,
                                'initial_dimension_forced_by_square_minor':base_count,
                                'determinant_mod_1009':determinant,
                                'uses_explicit_retained_correction':corrected})
    old_path=BASE/'residue_pooling_continuation/growth_results/s2_c4_dummy_mod_1009.json'
    old,old_hash=read(old_path)
    cfg=old['configuration'];columns,base_count=growth_columns(cfg)
    assert cfg['B_only_pairs'][-1]['C']==[1]*4
    assert cfg['A_only_probes'][-1]['C']==[15]*4
    relation=[0]*36
    x=cfg['B_only_pairs'][-1]['A'];y=cfg['A_only_probes'][-1]['B']
    for i in range(3):
        for row in range(36):
            relation[row] += x[i]*columns[-3+i][row]
            relation[row] -= 15*y[i]*columns[12+i][row]
    assert relation==[0]*36
    old_rank=rank_mod_p(columns,1009)
    assert old_rank==old['full_rank']==35
    report={'status':'PASS','accepted_shapes':12,'independent_prime':1009,
            'index_sha256':index_hash,'source_hashes_checked':24,
            'paired_configuration_identity_checked_at_1013':True,'records':records,
            'retained_failure':{'path':str(old_path),'sha256':old_hash,
                                'independent_rank_mod_1009':old_rank,
                                'integer_column_dependence_checked':True},
            'scope':'Fixed finite certificates only. Uniform theorem requires separate symbolic growth proof.'}
    (OUT/'INDEPENDENT_GROWTH_CHECK.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'growth_status':report['status'],'shapes':12,'retained_failure_rank':old_rank}),flush=True)


def anchor_columns(cfg):
    a,b,c=cfg['dimensions'];columns=[]
    for p in cfg['own']:
        x,y,z=p['A'],p['B'],p['C']
        columns.extend(product_column(unit(a,i),y,z) for i in range(a))
        columns.extend(product_column(x,unit(b,j),z) for j in range(b))
        columns.extend(product_column(x,y,unit(c,k)) for k in range(c))
    for p in cfg['C_only']:
        columns.extend(product_column(p['A'],p['B'],unit(c,k)) for k in range(c))
    base_count=len(columns)
    for p in cfg['A_only']:
        columns.extend(product_column(unit(a,i),p['B'],p['C']) for i in range(a))
    return columns,base_count


def check_anchors():
    folder=BASE/'residue_receiver_continuation'
    index,index_hash=read(folder/'ANCHOR_CERTIFICATE_INDEX.json')
    assert index_hash=='50f8ba732c9c67a13dd13546ddc5d270b515a2dfe29736851539a1ebc42af214'
    grouped=defaultdict(dict)
    for rec in index['selected']:
        key=(rec['s'],rec['n'],rec['h'],rec['c'])
        path=folder/rec['path'];data,file_hash=read(path)
        assert file_hash==rec['sha256']
        assert data['prime']==rec['prime']
        assert rec['prime'] not in grouped[key]
        grouped[key][rec['prime']]=(data,file_hash,path,rec)
    expected_shapes={(s,n,h,c) for s in [1,2] for n in [2,3,4] for h in [0,1,2] for c in range(s+2,s+5)}
    assert set(grouped)==expected_shapes
    records=[]; minor_count=0
    for key,paired in sorted(grouped.items()):
        assert set(paired)=={1009,1013}
        data,file_hash,path,index_rec=paired[1009]
        assert data['configuration']==paired[1013][0]['configuration']
        cfg=data['configuration'];s,n,h,c=key;a,b,c1=cfg['dimensions']
        assert (a,b,c1)==(3,2*n+s+2+h,c)
        tau=3+s;p=3*n-3;D=3*b*c-tau*(b+c+1)-p*c
        assert len(cfg['own'])==tau
        assert len(cfg['C_only'])==p
        assert cfg['signed_corank']==D>=0
        fixed_C_pattern(cfg['own'],c)
        thresholds=sorted({0,D//3,(D+2)//3})
        assert cfg['thresholds']==thresholds
        assert [r['E'] for r in data['threshold_records']]==thresholds
        columns,base_count=anchor_columns(cfg);details=[]
        for r in data['threshold_records']:
            e=r['E'];rank_expected=3*b*c-max(D-3*e,0)
            ci,ri=r['minor_columns'],r['minor_rows']
            assert len(ci)==len(ri)==len(set(ci))==len(set(ri))==rank_expected
            assert r['rank']==r['expected_rank']==rank_expected
            current=columns[:base_count+3*e]
            assert all(0<=j<len(current) for j in ci)
            assert all(0<=i<3*b*c for i in ri)
            matrix=[[col[i] for col in current] for i in range(3*b*c)]
            assert canonical_digest(matrix)==r['integer_matrix_sha256']
            minor=[[current[j][i] for j in ci] for i in ri]
            determinant=determinant_mod_p(minor,1009)
            assert determinant==r['minor_determinant_mod_prime']!=0
            details.append({'E':e,'minor_order':rank_expected,'determinant_mod_1009':determinant})
            minor_count+=1
        records.append({'s':s,'n':n,'h':h,'c':c,'b':b,'D':D,
                        'source':str(path),'source_sha256':file_hash,
                        'paired_source_sha256':paired[1013][1],
                        'paired_configuration_equal':True,'selection':index_rec['selection'],
                        'minors':details})
    report={'status':'PASS','index_sha256':index_hash,'source_hashes_checked':108,
            'accepted_shapes':len(records),'independent_prime':1009,
            'independently_recomputed_threshold_minors':minor_count,
            'new_parameter_tests':0,'records':records,
            'scope':'Every selected shape checked, at its saved E0/floor/ceil thresholds; independent scalar actual-matrix reconstruction. Infinite claim is separately reviewed.'}
    (OUT/'INDEPENDENT_ANCHOR_CHECK.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['status','accepted_shapes','source_hashes_checked','independently_recomputed_threshold_minors','new_parameter_tests']}),flush=True)


if __name__=='__main__':
    check_growth()
    check_anchors()
