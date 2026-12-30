import hashlib, re, sys
from pathlib import Path
root=Path(__file__).resolve().parent
pattern=re.compile(r'^(LEVELS|TYPE|VALUE) (\S+) ',re.M)
def read(n):
 p=root/n
 t=p.read_text()
 m=list(pattern.finditer(t))
 assert len(m)==99,(n,len(m))
 return {tuple(x.groups()):t[x.end():m[i+1].start() if i+1<len(m) else len(t)].rstrip() for i,x in enumerate(m)}
a=read('challenge.canon'); b=read('solution.canon')
assert a.keys()==b.keys(),(a.keys()-b.keys(),b.keys()-a.keys())
all_ok=True
for k in a:
 x,y=a[k],b[k]
 if x==y:
  print('MATCH',*k,hashlib.sha256(x.encode()).hexdigest())
 else:
  print('MISMATCH',*k)
  all_ok=False
  # output exact mismatch files to analyze
  name='-'.join(k)
  (root/(name+'-challenge.txt')).write_text(x)
  (root/(name+'-solution.txt')).write_text(y)
print('EXACT_CANONICAL_EQUALITY',all_ok)
sys.exit(not all_ok)
