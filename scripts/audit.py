#!/usr/bin/env python3
"""Independent exact checks on the two normal presentations and the length-53 code.
Reads data as JSON. No material from the ZIP is executed.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, isqrt, lcm, prod
import hashlib
import json
from pathlib import Path
import sys
import zipfile


def bits(xs):
    return sum(int(x) << j for j,x in enumerate(xs))


def rank(rows):
    a={}
    for v in rows:
        while v:
            i=v.bit_length()
            if i not in a:
                a[i]=v
                break
            v ^= a[i]
    return len(a)


def rational(v):
    x=list(map(Fraction,v))
    d=lcm(*(t.denominator for t in x))
    return [int(t*d) for t in x],d


def norm(v,d):
    h=gcd(d,*v)
    return [x//h for x in v],d//h


def mul(x,y,P):
    a,b=x
    c,d=y
    n=len(P)-1
    assert P[n]==1
    t=[0]*(2*n-1)
    for i,f in enumerate(a):
        if f:
            for j,g in enumerate(c):
                t[i+j]+=f*g
    for i in reversed(range(n,len(t))):
        if t[i]:
            for j,q in enumerate(P[:-1]):
                t[i-n+j]-=t[i]*q
    return norm(t[:n],b*d)


def plus(x,j):
    a,b=x
    return [a[0]+j*b]+a[1:],b


def eval_poly(x,coeff,P):
    t=([0]*(len(P)-1),1)
    for j in coeff:
        t=plus(mul(t,x,P),j)
    return t


def product(xs,P,constant=1):
    t=([constant]+[0]*(len(P)-2),1)
    for v in xs:
        t=mul(t,v,P)
    return t


def square(s,P):
    y=rational(s)
    return mul(y,y,P)


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def character(p,a):
    x=pow(a,(p-1)//2,p)
    assert x in (1,p-1)
    return int(x!=1)


def samples(rows,m,P):
    out=[]
    for p,w,v in rows:
        if isinstance(w,int):
            w=[w]
        assert prime(p) and len(set(w))==len(w)
        for x in w:
            assert sum(a*pow(x,i,p) for i,a in enumerate(reversed(P)))%p==0
        assert [character(p,x+j) for x in w for j in range(m)]==v
        out.append(bits(v))
    return out


def normal(kind):
    data=get(kind+'_normal_certificate.json')
    common=get('COMMON_CLASSES_EXACT.json')[kind]
    short=get(kind+'_SHORT_NORMS.json')
    m,n,P=(data[k] for k in ('m','n','P'))
    assert P==([1,-197,-9264,-90252] if n==3 else [1,100,3258,34844,26309])
    q=list(map(int,data['field_polynomial_ascending']))
    assert len(q)==1+factorial(n)
    roots=list(map(rational,data['roots_power_basis']))
    assert len(roots)==len({(tuple(v),d) for v,d in roots})==n
    for x in roots:
        assert not any(eval_poly(x,P,q)[0])
    factors=[plus(x,j) for x in roots for j in range(m)]
    assert all(any(v) for v,d in factors)
    mask=[]
    for row in data['relations']:
        support=row['factor_indexes']
        mask.append(sum(1<<j for j in support))
        assert product([factors[j] for j in support],q)==square(row['square_root_power_basis'],q)
    rows=samples(data['samples'],m,P)
    assert rank(mask)==len(mask)==m*n-rank(rows)
    assert all((u&v).bit_count()%2==0 for u in rows for v in mask)
    for h in data['subset_orders']:
        select=sum(((1<<m)-1)<<(k*m) for k in h['root_subset'])
        assert rank(v&select for v in rows)==h['log2']
    for row in common:
        a=product([factors[j] for j in row['positions']],q,row['constant'])
        assert a==square(row['square_root_power_basis'],q)
    constants=[row['constant'] for row in common]
    assert rank(bits(character(p,c) for c in constants) for p,w,v in data['samples'])==len(common)
    for j,N in enumerate(short['norms']):
        assert N==(-1)**n*sum(a*(-j)**k for k,a in enumerate(reversed(P)))
        assert product([plus(x,j) for x in roots],q)==([N]+[0]*(len(q)-2),1)
    A=short['short_norm_relation_basis']
    for row in A:
        assert all(t in constants for t in row['constant_factors'])
        s=prod(short['norms'][k] for k in row['positions'])*prod(row['constant_factors'])
        assert s==row['integer_square_root']**2
    # Rank of the combined block images after quotienting by the common classes.
    masks=[bits((u>>j)&1 for u in rows) for j in range(m*n)]
    C=[bits(character(p,c) for p,w,v in data['samples']) for c in constants]
    assert rank(C)==len(C)
    diag=[bits(sum((u>>(i*m+j))&1 for i in range(n))%2 for u in rows) for j in range(m)]
    for i in range(n):
        S=masks[i*m:(i+1)*m]
        assert rank(S+C)==rank(S)
    single=rank(masks[:m])-rank(C)
    total=rank(masks)-rank(C)
    image=rank(diag+C)-rank(C)
    assert n*single-total==single-image==len(A)
    return dict(degree=len(q)-1,all_samples=len(rows),full_rank=rank(rows),checked_squares=len(mask),
                common_squares=len(C),single_reduced=single,total_reduced=total,
                norm_reduced=image,short_relations=len(A))


def bounded(signs, k):
    """Signed compositions of n with parts < k. signs[n-1] = 1."""
    partial=[1]  # cumulative sums, starting with the empty composition
    for j,w in enumerate(signs,1):
        mass=w*(partial[-1]-(partial[j-k] if j>=k else 0))
        partial.append(partial[-1]+mass)
    return 2*mass  # two initial signs


def run_spectrum(space):
    import csv
    path,=[s for s in archive.namelist() if s.endswith('/LOCAL_MAXIMUM_CUBIC.csv')]
    lines=list(csv.DictReader(archive.read(path).decode('utf-8').splitlines()))
    assert [int(r['threshold']) for r in lines]==list(range(1,55))
    acc=[0]*55
    for w in space:
        assert w.bit_count()%2==0
        # A change before coordinate j flips all the signs on the suffix.
        signs=[(-1)**((w>>j).bit_count()%2) for j in range(1,54)]
        for k in range(1,55):
            acc[k]+=bounded(signs,k)
    counts=[]
    for k,line in enumerate(lines,1):
        q,r=divmod(acc[k],len(space))
        assert not r and q==int(line['below_code_fourier'])==int(line['below_code_syndrome'])
        assert bounded([1]*53,k)==int(line['below_iid'])
        counts.append(q)
    assert counts[-3]==counts[-2]==2**41-2 and counts[-1]==2**41
    return counts


def code():
    a=get('CUBIQUE_53_RELATIONS.json')
    b=get('LOCAL_CODE_LAW.json')
    rows=samples(a['lower_character_samples'],53,a['polynomial'])
    dual=[sum(1<<j for j in row['positions']) for row in a['relations']]
    assert rank(rows)==41 and rank(dual)==12
    assert all((x&y).bit_count()%2==0 for x in rows for y in dual)
    space=[0]
    for v in dual:
        space += [w^v for w in space]
    dist=Counter(w.bit_count() for w in space)
    assert dict(dist)=={int(k):v for k,v in b['dual_weight_distribution'].items()}
    assert rank(v for v in space if v.bit_count()<=4)==4
    weights=[]
    for j in range(54):
        total=sum(mult*sum((-1)**k*comb(w,k)*comb(53-w,j-k) for k in range(j+1))
                  for w,mult in dist.items())
        q,r=divmod(total,4096)
        assert not r
        weights.append(q)
    assert weights==b['code_weight_counts'] and sum(weights)==2**41
    assert weights[0]+weights[-1]==2
    for k,(a1,a2) in enumerate(b['central_moments'],1):
        assert sum((2*j-53)**k*u for j,u in enumerate(weights))*a2==a1*(2**(41+k))
    return dict(strict_run_counts=run_spectrum(space),samples=len(rows),primal=rank(rows),dual_dimension=rank(dual),words=sum(weights),
                dual_weights=dict(sorted(dist.items())),monochromatic=2,
                basis_weight=sum(m.bit_count() for m in dual))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    src=Path(sys.argv[1])
    inputs=json.loads(Path('docs/source.json').read_text())
    sha=hashlib.sha256(src.read_bytes()).hexdigest()
    assert sha==next(x['sha256'] for x in inputs['files'] if x['filename']==src.name)
    archive=zipfile.ZipFile(src)
    def get(f):
        names=[s for s in archive.namelist() if s.endswith('/'+f)]
        assert len(names)==1
        return json.loads(archive.read(names[0]))
    print(json.dumps(dict(source_sha256=sha,code=code(),cubic=normal('cubic'),
                          quartic=normal('quartic')),indent=2))
