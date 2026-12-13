"""Finite checks for the fixed point and tensor product tests.

Python 3.10+ standard library only. These finite groups are test data.
No assertion about realizability, transcendence, or historical priority.
ChatGPT/Codex did the technical work, directed by Willy Nilsson.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product, combinations


def check(ok, *msg):
    if not ok:
        raise ValueError(msg)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def independent_rows(mat):
    pivots={}
    for k,row in enumerate(mat):
        r=list(map(Q,row))
        for j,(b,_) in pivots.items():
            if r[j]:
                r=list(sub(r,[r[j]*x for x in b]))
        j=next((i for i,n in enumerate(r) if n),None)
        if j is not None:
            pivots[j]=([x/r[j] for x in r],k)
    return [k for _,k in pivots.values()]


def rank(mat):
    return len(independent_rows(mat))


def compose(a,b):
    return tuple(a[j] for j in b)


def orbit(gens):
    found=set(gens)
    todo=list(gens)
    while todo:
        a=todo.pop()
        for b in gens:
            d=compose(a,b)
            if d not in found:
                found.add(d)
                todo.append(d)
    return sorted(found)


def fano():
    def apply(t,i):
        return (t[0] if i&1 else 0) ^ (t[1] if i&2 else 0) ^ (t[2] if i&4 else 0)
    return sorted({tuple(apply(g,i)-1 for i in range(1,8))
                   for g in permutations(range(1,8),3) if g[0]^g[1]^g[2]})


def rotate(n):
    return tuple((i+1)%n for i in range(n))


class Model:
    def __init__(self,group):
        self.G=sorted(group)
        self.n=len(group)
        self.all=range(self.n)
        self.one=frozenset({0})
        index={a:i for i,a in enumerate(self.G)}
        self.mul=[[index[compose(a,b)] for b in self.G] for a in self.G]
        check(self.mul[0]==list(self.all))
        self.inv=[r.index(0) for r in self.mul]

    def generated(self,s):
        gens=frozenset(s)
        found={0}
        todo=[0]
        while todo:
            x=todo.pop()
            for a in gens:
                b=self.mul[a][x]
                if b not in found:
                    found.add(b)
                    todo.append(b)
        return frozenset(found)

    def involutions(self):
        M=self.mul
        seen=set()
        for c in self.all:
            if M[c][c]!=0 or c in seen:
                continue
            conj={M[g][M[c][self.inv[g]]] for g in self.all}
            seen.update(conj)
            n=self.generated(conj)
            n0=self.generated(M[c][a] for a in conj)
            check(len(n)//len(n0) in (1,2))
            yield c,n,n0

    def subgroups(self):
        todo=[self.one]
        seen=set(todo)
        while todo:
            h=todo.pop()
            for g in self.all:
                if g not in h:
                    k=self.generated(h|{g})
                    if k not in seen:
                        seen.add(k)
                        todo.append(k)
        return sorted(seen,key=lambda h:(-len(h),sorted(h)))

    @lru_cache(maxsize=None)
    def action(self,h):
        cosets=[]
        coset={}
        for g in self.all:
            if g in coset:
                continue
            for u in h:
                coset[self.mul[g][u]]=len(cosets)
            cosets.append(g)
        check(len(cosets)*len(h)==self.n)
        return tuple(tuple(coset[self.mul[g][u]] for u in cosets) for g in self.all)

    @lru_cache(maxsize=None)
    def chi(self,h):
        return tuple(sum(i==j for i,j in enumerate(a)) for a in self.action(h))

    def simple_count(self,h,k):
        # H-orbits on G/K, independently of character inner products
        a=self.action(k)
        found=set()
        m=0
        for i in a[0]:
            if i not in found:
                found.update(a[g][i] for g in h)
                m+=1
        return m

    def direct(self,h,c):
        # Matrix of P_c S_g on invariant zero-sum vectors in orbit-sum
        # coordinates. Entries here use no character data.
        a=self.action(h)
        cp=a[c]
        parts=[tuple(sorted({i,cp[i]})) for i in a[0] if i<=cp[i]]
        return [tuple(sum(col[a[g][i]] for i in block) for g in self.all)
                for block in parts[1:] for col in
                [{i:(Q(1,len(block)) if i in block else
                     -Q(1,len(parts[0])) if i in parts[0] else Q(0)) for i in a[0]}]]

    def test(self,name,subs=None):
        subs=self.subgroups() if subs is None else subs
        one=(1,)*self.n
        ch={h:self.chi(h) for h in subs}
        doubles=0
        @lru_cache(maxsize=None)
        def count(h,k):
            m=self.simple_count(h,k)
            check(dot(self.chi(h),self.chi(k))==m*self.n,'factors',h,k)
            return m
        extra=[]
        for c,n,n0 in self.involutions():
            C={h:self.generated(h|n0) for h in subs}
            T={h:self.generated(h|n) for h in subs}
            v={h:sub(add(sub(ch[h],self.chi(C[h])),self.chi(T[h])),one) for h in subs}
            b={h:tuple(Q(ch[h][g]+ch[h][self.mul[c][g]],2)-1 for g in self.all) for h in subs}
            r={h:(Q(ch[h][0]-ch[h][c],2),)+b[h] for h in subs}
            for h in subs:
                check(sum(ch[h])==self.n)
                check(ch[h][0]==1 or min(ch[h])==0)
                diag=self.direct(h,c)
                check(len(diag)==b[h][0])
                direct=tuple(sum(row[g] for row in diag) for g in self.all)
                check(direct==b[h],name,'trace',h,c)
                if ch[h][c]:
                    check(C[h]==T[h] and v[h]==sub(ch[h],one))
            gram=[[count(h,k)-count(C[h],C[k])+count(T[h],T[k])-1
                   for k in subs] for h in subs]
            for i,h in enumerate(subs):
                for j,k in enumerate(subs):
                    check(dot(v[h],v[k])==gram[i][j]*self.n,name,'gram',c)
                    check((b[h]==b[k])==(v[h]==v[k]))
                    if min(ch[h][0],ch[k][0])>1:
                        if C[h]==T[h] and C[k]==T[k]:
                            check((rank([b[h],b[k]])==2)==(ch[h]!=ch[k]))
                        check((rank([r[h],r[k]])==2)==(r[h]!=r[k]))
                    doubles+=1
            cmp=[b[h]+v[h] for h in subs]
            check(rank(cmp)==rank(b.values())==rank(v.values())==rank(gram))
            gv=[[gram[i][j]+r[h][0]*r[k][0] for j,k in enumerate(subs)]
                for i,h in enumerate(subs)]
            check(rank(gv)==rank(r.values()))
            if name=='V4' and c==0:
                x=[b[h] for h in subs if len(h)==2]
                check(len(x)==3 and add(add(x[0],x[1]),x[2])==b[self.one])
                check(all(rank(s)==3 for s in combinations(x+[b[self.one]],3)))
            if name=='S3' and c!=0:
                for h in subs:
                    if len(h)==2:
                        check(b[self.one]==add(b[h],b[h]) and b[h][0]==1)
                        check(rank([r[self.one],r[h]])==2)
            extra.append((c,rank(gram),rank(gv)))
        print(name,'order',self.n,'actions',len(subs),'ordered pair checks',doubles,
              'triples (c, regulator rank, residue rank)',extra)
        return doubles


def main():
    v4=orbit([(1,0,3,2),(2,3,0,1)])
    tests={'C4':orbit([rotate(4)]),'V4':v4,'C6':orbit([rotate(6)]),
           'S3':list(permutations(range(3))),
           'D8':orbit([rotate(4),(0,3,2,1)]),
           'A4':orbit([(1,2,0,3),(1,0,3,2)]),'S4':list(permutations(range(4)))}
    total=0
    for name,g in tests.items():
        total+=Model(g).test(name)
    m=Model(fano())
    check(m.n==168)
    line={0,1,2}
    h=frozenset(g for g in m.all if m.G[g][0]==0)
    k=frozenset(g for g in m.all if {m.G[g][i] for i in line}==line)
    check(h!=k and len(h)==len(k)==24 and m.chi(h)==m.chi(k))
    check(all({m.mul[t][m.mul[g][m.inv[t]]] for g in h}!=k for t in m.all))
    total+=m.test('GL(3,2)',[m.one,h,k,h&k,frozenset(m.all)])
    print('PASS. Ordered pair checks',total,'including conjugate and coincident actions.')


if __name__=='__main__':
    main()

