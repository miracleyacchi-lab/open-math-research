import zipfile,json,re
z=zipfile.ZipFile('SquareH2-Recovered.zip')
D=json.loads(z.read('receipts.json'))
C=json.load(open('report.json'))['cases']
common=set(json.load(open('sizes.json'))['common'])
def src(k):return z.read('proof/'+k+'.lean').decode()
def visit(k):
 if k in seen or k in common:return
 seen.add(k)
 for d in D[k]['dependencies']:visit(d)
 print(k,len(src(k)),re.findall(r'^(?:def|theorem) (\w+)',src(k),re.M)[:4])
seen=set()
visit(C['10_36']['root'])
