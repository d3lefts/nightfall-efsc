from pathlib import Path
import re,json,hashlib
root=Path(__file__).resolve().parent.parent
for name,vendor in [('source-blobs.json',False),('abc-source-blobs.json',True)]:
 d=json.loads((root/'receipts'/name).read_text()); failures=[]
 for n,v in d.items():
  p=(root/'vendor'/'abc' if vendor else root)/(n.replace('.','/')+'.lean')
  s=p.read_text()
  repairs=json.loads((root/'receipts/target-module-repairs.json').read_text())
  for old,new in reversed(repairs.get(p.relative_to(root).as_posix(), [])):
   assert s.count(new)==1,(n,new)
   s=s.replace(new,old,1)
  assert s.startswith('module\n\n')
  s=s[len('module\n\n'):]
  block='\n\n@[expose] public section\n'+('set_option autoImplicit false\nset_option maxSynthPendingDepth 3\nset_option linter.concreteInstances false\n' if vendor else '')
  assert s.count(block)==1,(n,s.count(block))
  s=s.replace(block,'',1)
  s=re.sub(r'^public import ','import ',s,flags=re.M)
  if not vendor and n=='IntegerDiagonalSearch':
   s=re.sub(r'^(def encodedPredicate|instance encodedPredicateDecidable|theorem existsCode|def decodeValid|def searchEncodable)',r'private \1',s,flags=re.M)
  b=s.encode();h=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
  expected=v['sha'] if vendor else v
  if h!=expected:failures.append((n,h,expected))
 print(name,len(d),'original Git blob identities recovered;',len(failures),'mismatches')
 assert not failures,failures
