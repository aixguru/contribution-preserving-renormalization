import json, hashlib, sys
from pathlib import Path
from collections import Counter
sys.setrecursionlimit(15000)

class Export:
    def __init__(self,path):
        self.names={0:()}
        self.levels={0:("zero",)}
        self.exprs={}
        self.hashes={}
        self.decls={}
        self.type_ids={}
        for line in open(path):
            r=json.loads(line)
            if 'in' in r:
                i=r['in']
                k='str' if 'str' in r else 'num'
                v=r[k]
                self.names[i]=self.names[v['pre']]+((k,v.get('str',v.get('i'))),)
            elif 'il' in r:
                i=r['il']
                k=next(k for k in r if k!='il')
                v=r[k]
                if k=='param': self.levels[i]=(k,self.names[v])
                elif k=='succ': self.levels[i]=(k,self.levels[v])
                elif k in ('max','imax'): self.levels[i]=(k,*[self.levels[j] for j in v])
                elif k=='zero': self.levels[i]=('zero',)
                else: raise ValueError(r)
            elif 'ie' in r:
                i=r['ie']; k=next(k for k in r if k!='ie'); v=r[k]
                if k=='const': attrs=(self.names[v['name']],tuple(self.levels[j] for j in v['us'])); children=()
                elif k=='sort': attrs=(self.levels[v],); children=()
                elif k=='app': attrs=(); children=(('fn',v['fn']),('arg',v['arg']))
                elif k in ('lam','forallE'): attrs=(self.names[v['name']],v['binderInfo']); children=(('type',v['type']),('body',v['body']))
                elif k=='letE': attrs=(self.names[v['name']],v.get('nondep')); children=tuple((x,v[x]) for x in ('type','value','body'))
                elif k=='proj': attrs=(self.names[v['typeName']],v['idx']); children=(('struct',v['struct']),)
                elif k=='mdata': attrs=(v.get('data'),); children=(('expr',v['expr']),)
                elif k in ('bvar','natVal','strVal'): attrs=(v,); children=()
                else: raise ValueError(r)
                self.exprs[i]=(k,attrs,children)
                self.hashes[i]=hashlib.sha256(repr((k,attrs,tuple((n,self.hashes[j]) for n,j in children))).encode()).digest()
            elif 'meta' in r: continue
            else:
                k=next(iter(r)); v=r[k]
                values=[(k,v)] if k!='inductive' else [(x,w) for x in ('types','ctors','recs') for w in v[x]]
                for kind,val in values:
                    n=self.name(val['name'])
                    self.decls[n]=(kind, val)
    def name(self,i): return '.'.join(str(p[1]) for p in self.names[i])
    def desc(self,e):
        k,attrs,ch=self.exprs[e]
        if k=='const': return 'const '+'.'.join(str(p[1]) for p in attrs[0])+repr(attrs[1])
        return repr((k,attrs))
def diff(a,b,i,j,limit=45):
    visited=set(); results=[]
    def go(i,j,path):
        if len(results)>=limit or (i,j) in visited or a.hashes[i]==b.hashes[j]:return
        visited.add((i,j))
        ak,aa,ac=a.exprs[i];bk,ba,bc=b.exprs[j]
        if ak!=bk or aa!=ba or tuple(x[0] for x in ac)!=tuple(x[0] for x in bc):
            results.append((path,a.desc(i),b.desc(j)))
            if ak!=bk or len(ac)!=len(bc):return
        for (n,u),(m,v) in zip(ac,bc):
            if n==m:go(u,v,path+'.'+n)
    go(i,j,'type')
    return results
a=Export(sys.argv[1]);b=Export(sys.argv[2]);cfg=json.load(open('comparator.json'))
for n in cfg['theorem_names']+cfg['definition_names']:
    ak,ad=a.decls[n];bk,bd=b.decls[n];at=ad['type'];bt=bd['type']
    levels_a=[a.name(i) for i in ad['levelParams']];levels_b=[b.name(i) for i in bd['levelParams']]
    print('TARGET',n,'MATCH',a.hashes[at]==b.hashes[bt] and levels_a==levels_b,'UNIVERSES',levels_a,levels_b)
    for p,x,y in diff(a,b,at,bt):print(' ',p,'\n    challenge:',x,'\n    solution: ',y)
    if n in cfg['definition_names'] and 'value' in ad and 'value' in bd:
        vd=diff(a,b,ad['value'],bd['value'],limit=8)
        print('  DEFINITION BODY MATCH',a.hashes[ad['value']]==b.hashes[bd['value']])
        for p,x,y in vd:print(' ',p,'\n    challenge:',x,'\n    solution: ',y)
print('EXPORTS COUNTS',len(a.decls),len(b.decls))
for n in sorted(a.decls.keys()&b.decls.keys()):
    if not n.startswith('Wells.ContributionField.'):continue
    ak,ad=a.decls[n];bk,bd=b.decls[n]
    if a.hashes[ad['type']]!=b.hashes[bd['type']]:
        print('LOCAL TYPE DIFF',n)
        for p,x,y in diff(a,b,ad['type'],bd['type'],limit=3):print(' ',p,x,y)
print('LOCAL CHALLENGE-ONLY NAMES',[n for n in sorted(a.decls.keys()-b.decls.keys()) if n.startswith('Wells.ContributionField.')])
