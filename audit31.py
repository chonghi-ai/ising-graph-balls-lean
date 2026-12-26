#!/usr/bin/env python3
"""Read the Lean kernel inventory, check dependency closures and index declarations."""
from pathlib import Path
from collections import Counter, defaultdict
import csv, json, os, re, sys
from hashlib import sha256
base=Path(__file__).resolve().parent
def readtsv(path):
    with open(path,encoding='utf-8',newline='') as f: return list(csv.DictReader(f,delimiter='\t'))
os.chdir(sys.argv[1] if len(sys.argv)>1 else '.')
def verify(test,msg):
    if not test: raise SystemExit('FAILED '+str(msg))
def table(file,headers,rows):
    with open(file,'w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(headers)
        w.writerows(rows)
all_constants=json.loads(Path('inventory.json').read_text())
x=[r for r in all_constants if r['module'].startswith('IsingGraphBalls_B')]
aux=[r for r in all_constants if r['module'].startswith('Integration')]
d={r['name']:r for r in x}
p='IsingGraphBalls.'
m0='IsingGraphBalls_B'
mods=[m0+('%02d'%n) for n in [*range(1,9),10,*range(16,32)]]
verify(len(x)==len(d) and {i['module'] for i in x}==set(mods),'module coverage')
allowed={'Classical.choice','Quot.sound','propext'}
verify(set(a for r in x for a in r['axioms'])==allowed,'axioms')
for r in x:
    verify(set(r['deps'])<=d.keys() and set(r['in_type'])<=set(r['deps']),r['name'])
def closure(n,types=False):
    todo=[n]
    seen=set()
    while todo:
        k=todo.pop()
        if k in seen: continue
        seen.add(k)
        todo.extend(d[k]['in_type' if types and (k==n or d[k]['theorem']) else 'deps'])
    return seen
# Match source declarations to compiled constants, including private names.
idx=defaultdict(list)
for r in x:
    if r['theorem']: idx[r['module'],r['user'].split('.')[-1]].append(r)
index={}
stats=[]
imports={}
tests=['Integration'+str(n) for n in range(21,32)]
verify(len(all_constants)==len(x)+len(aux) and all(r['module'] in tests and set(r['axioms'])<=allowed for r in aux),'test constants')
for m in mods:
    code=Path(m+'.lean').read_text()
    imports[m]=re.findall(r'^import (IsingGraphBalls_B\d+)',code,re.M)
    verify(all(k in mods[:mods.index(m)] for k in imports[m]),m+' import order')
    verify(not re.search(r'(?m)^\s*(?:private\s+)?(?:axiom|unsafe|sorry|admit)\b|\b(?:sorry|admit|native_decide|sorryAx)\b',code),m+' placeholders')
    group=[r for r in x if r['module']==m]
    count=priv=0
    for no,line in enumerate(code.splitlines(),1):
        h=re.match(r'^(?:@\[.*?\]\s*)?(?:private |protected |noncomputable )?(?:theorem|lemma)\s+(\S+)',line)
        if h is None: continue
        name=h[1]
        match=[r for r in idx[m,name.split('.')[-1]] if r['user'].endswith('.'+name)]
        verify(len(match)==1,(m,no,name))
        r=match[0]
        verify(r['name'] not in index and r['type'],(m,no,name,'already indexed or missing type'))
        index[r['name']]=(m,no)
        count+=1
        priv+=int(r['name']!=r['user'])
    stats.append([m,len(code.splitlines()),count,priv,len(group),sum(r['theorem'] for r in group),','.join(imports[m])])
todo=[mods[-1]]
seen=set()
while todo:
    m=todo.pop()
    if m not in seen:
        seen.add(m)
        todo.extend(imports[m])
verify(seen==set(mods),'B31 transitive imports')
table('modules.tsv',['module','lines','named','private','constants','theorem_constants','imports'],stats)
sq=p+'Gibbs.SquareEstimate'
fc=p+'Slow.FiniteSetCriterion'
hd=p+'HighDim.'
hfc=hd+'FiniteSetCriterion'
def flags(c): return ('S' if sq in c else '')+('FC2' if fc in c else '')+('FCD' if hfc in c else '') or '-'
def names():
    for n,(m,no) in index.items():
        r=d[n]
        c=closure(n)
        yield [m,no,r['user'],n,flags(closure(n,True)),flags(c),len(c),','.join(sorted(r['axioms'])),' '.join(r['type'].split())]
table('theorems.tsv',['module','line','user_name','kernel_name','type_symbols','closure_symbols','closure_size','axioms','type'],names())
# Symbols are references. Check hypotheses separately by inspecting types.
checks=[]
def check(root,symbols='-',need='',avoid=''):
    n=p+root
    verify(n in index,root)
    c=closure(n)
    verify(flags(c)==symbols,(root,'expected '+symbols,'got '+flags(c)))
    for s in need.split(): verify(p+s in c,(root,'missing',s))
    for s in avoid.split(): verify(p+s in d and p+s not in c,(root,'unexpected or unknown',s))
    checks.append([root,flags(closure(n,True)),symbols,len(c),len(set(c)&index.keys()),need,avoid,'OK'])

q=hd+'Quantum.'


# Input identities and regression controls. Old evidence is never used as an inventory.
old={r['kernel_name']:r for r in readtsv(base/'signatures.tsv')}
now={r['kernel_name']:r for r in readtsv('theorems.tsv')}
verify(len(old)==1863 and set(old)=={n for n,r in now.items() if r['module']!=mods[-1]},'inherited names')
deltas=[]
for k,row in old.items():
    fresh={**now[k],'type_sha256':sha256(now[k]['type'].encode()).hexdigest()}
    for col,v in row.items():
        if v!=fresh[col]: deltas.append((k,col,v,fresh[col]))
verify(not deltas,('statement or closure differences',len(deltas),deltas[:5]))
for r in readtsv(base/'expectations.tsv'):
    check(r['root'],r['symbols'],r['required'],r['excluded'])
verify(len(checks)==275,'parent checks')
check('Final.fast','S','V6.classical_fast V6.quantum_linear V6.quantum_fast')
check('Final.transfer','-','Davies.fixed_boundary')
check('Final.slow','FC2','V6.classical_slow V6.quantum_slow Final.transfer')
check('Final.phase','SFC2','V6.theorem_one V6.corollary_four V6.joint_phase')
check('Final.coefficients','-','V6.family_criterion Sharpness.endpoint_not_attained Sharpness.optimal_least')
check('Final.delay_two','-','HighDim.rate_two')
check('Final.diagonal','-','HighDim.Quantum.diagonal_comparison HighDim.Quantum.fixed_boundary','Davies.fixed_boundary')
discard='Slow.explicit_lower Slow.section_four Davies.ball_lower Davies.fixed_boundary'
check('Final.sections_four_five','FCD','HighDim.static_bounds HighDim.explicit_lower Final.diagonal',discard)
check('Final.no_minus_polylog','FCD','HighDim.Quantum.beats_power HighDim.explicit_lower HighDim.Quantum.log_volume_le',discard)
check('Final.obstructions','FCD','Final.no_minus_polylog HighDim.Quantum.no_polylog HighDim.Quantum.no_polynomial',discard)
verify({p+t[0] for t in checks if t[0].startswith('Final.')}=={k for k,(m,_) in index.items() if m==mods[-1]},'B31 roots')
verify(len({r[0] for r in checks})==len(checks),'duplicate checkpoint')
table('checks.tsv',['root','type_symbols','closure_symbols','closure_size','named_count','required','excluded','status'],checks)
def meaning(v):
    k=v['user_name'].removeprefix(p)
    special={
        'Gibbs.zero_beta_square':'proved at beta = 0',
        'Gibbs.eq3_implies_eq2':'square bound is a conclusion from the set estimate',
        'Gibbs.square_iff_set':'equivalence of square and set estimates',
        'Gibbs.include_radius_zero':'square bound for positive radii supplied',
        'V6.square_from_positive_radii':'square bound for positive radii supplied',
        'Dynamics.rapid_beta_zero':'square bound proved internally at beta = 0',
        'V6.beta_zero':'square bound proved internally at beta = 0',
        'Audit.statics_v4':'positive-radius square assumption written out',
        'Audit.slow_v4':'2D IsLUB assumption written out'}
    return special.get(k,{'S':'square bound supplied','FC2':'2D finite-set criterion supplied',
       'SFC2':'fast-region square implication and 2D criterion supplied',
       'FCD':'dimension-dependent finite-set criterion supplied'}[v['closure_symbols']])
table('inputs.tsv',['theorem','type_symbols','closure_symbols','interpretation','module','line'],
    [[v['user_name'],v['type_symbols'],v['closure_symbols'],meaning(v),v['module'],v['line']] for v in now.values() if v['closure_symbols']!='-'])
local_tags=['Gibbs.SetEstimate','Dynamics.Influence','Dynamics.Relaxed','Slow.AtOrAbove',
    'HighDim.AtOrAbove','WeightedHistory.MatrixWordBound','WeightedPinching.Criterion']
verify(all(p+k in d for k in local_tags),'local symbols')
def refs(c): return ' '.join(k for k in local_tags if p+k in c)
table('intermediates.tsv',['name','local_symbols_in_type','local_symbols_in_closure'],
    [[r['user_name'],refs(closure(n,True)),refs(closure(n))] for n,r in now.items()])
tested=[]
for test in tests:
    code=Path(test+'.lean').read_text()
    verify(not re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b',code),test)
    tested.append([test,len(re.findall(r'(?m)^example ',code)),sum(r['module']==test for r in aux)])
verify(sum(row[1] for row in tested)==222,'integration examples')
table('integrations.tsv',['module','examples','exported_constants'],tested)
print('Research modules',len(mods),'test modules',len(tests),'examples',sum(row[1] for row in tested))
print('Source theorems',len(index),'private',sum(r[3] for r in stats),'project constants',len(x),'test constants',len(aux))
print('Research theorem constants',sum(r['theorem'] for r in x),'allowed axioms',sorted(allowed))
print('Inherited names, types, symbol flags, closure sizes matched:',len(old))
print('Dependency checkpoints',len(checks),'named requirements',sum(bool(r[5]) for r in checks))
print('Input symbol groups, type/closure',Counter((v['type_symbols'],v['closure_symbols']) for v in now.values()))


# Match every public row to the proof inventory without requiring manuscript files.
paper=readtsv(base/'paper.tsv')
required={'T1','L2','L3','C4','P5','L6','P7'}|{f'E{i:02}' for i in range(1,16)}
verify(len(paper)==22 and {r['id'] for r in paper}==required,'result coverage')
verify(len({r['label'] for r in paper})==22,'label coverage')
joined=[]
for row in paper:
    keys=row['roots'].split()
    verify(keys and len(keys)==len(set(keys)),row['id'])
    group=set()
    for key in keys:
        k=p+key
        verify(k in now and now[k]['user_name']==k,key)
        group.update(closure(k))
        entry=now[k]
        joined.append([row['id'],key,entry['module'],entry['line'],entry['type_symbols'],entry['closure_symbols']])
    verify(flags(group)==row['symbols'],(row['id'],flags(group)))
table('paper_roots.tsv',['id','theorem','module','line','type_symbols','closure_symbols'],joined)
print('Paper map verified against inventory. 7 results, 15 equations,',len(joined),'declaration links.')
# A kernel replay covers modules, whereas the inventory is a separate command.
log=Path('logs')
verify({f.stem for f in log.glob('*.build')}=={f.stem for f in log.glob('*.replay')}==set(mods+tests),'log set')
for mod in mods+tests:
    verify(not re.search('warning:|error:',(log/(mod+'.build')).read_text()),mod+' build')
    verify(('replaying '+mod) in (log/(mod+'.replay')).read_text().splitlines(),mod+' replay')
    verify(mod+' compiled in ' in (log/'build.txt').read_text() and mod+' replay OK' in (log/'replay.txt').read_text(),mod+' exit')
verify('Checked '+str(len(all_constants))+' project constants' in (log/'Inventory31.log').read_text(),'inventory')
verify(len(list(Path('.').glob('*.olean')))==len(mods+tests) or not any(Path('.').glob('*.olean')),'output modules')
print('Build and kernel replay records checked:',len(mods+tests),'modules.')
