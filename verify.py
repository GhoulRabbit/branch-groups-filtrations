"""Discrete regression checks for Uniform dimension in finite quotients.
Python >=3.10, standard library. The limiting arguments are in the paper.
"""
from fractions import Fraction
from itertools import permutations,product

def check(b):
    if not b:
        raise ArithmeticError("finite check failed")

def compose(a,b):
    return tuple(a[x] for x in b)

def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))

def conj(g,x):
    return compose(compose(g,x),inverse(g))

def comm(a,b):
    return compose(conj(a,b),inverse(b))

def sign(a):
    return sum(x>y for i,x in enumerate(a) for y in a[i+1:])%2

def cycles(a):
    visited=set()
    for i in range(len(a)):
        if i in visited:
            continue
        v,orbit=i,[]
        while v not in visited:
            visited.add(v)
            orbit.append(v)
            v=a[v]
        yield orbit

def binary(height):
    if height == 0:
        return [(0,)]
    lower=binary(height-1)
    w=len(lower[0])
    return [tuple(x+e*w for x in a)+tuple(x+(1-e)*w for x in b)
            for a,b,e in product(lower,lower,range(2))]

def orbit_average():
    cases=0
    for j in range(3):
        # Uniform fibers over the previous level, classified by their permutation.
        towers={}
        for lift in binary(j+1):
            key=tuple(x//2 for x in lift[::2])
            towers.setdefault(key,[]).append(lift)
        for a,lifts in towers.items():
            for orb in cycles(a):
                for v in orb:
                    for leaf in (2*v,2*v+1):
                        total=sum(Fraction(1,len(c)) for b in lifts for c in cycles(b) if leaf in c)
                        check(total/len(lifts)==Fraction(3,4*len(orb)))
                        cases+=1
    return cases

S=list(permutations(range(3)))
one=S[0]
def quotient_counts():
    # A twisted swap or coordinatewise conjugation on S3 x S3.
    # Restrict to the whole product, the sign fiber product, and A3 x A3.
    total=0
    SS=list(product(S,repeat=2))
    groups=[SS, [u for u in SS if sign(u[0])==sign(u[1])],
            [u for u in SS if sign(u[0])==sign(u[1])==0]]
    maps=[lambda x:x, lambda x:tuple(map(sign,x)),
          lambda x:(sign(x[0])+sign(x[1]))%2, lambda x:0]
    for (a,b),flip in product(SS,range(2)):
        def auto(x):
            c,d=x if not flip else x[::-1]
            return conj(a,c),conj(b,d)
        for H in groups:
            check(set(map(auto,H))==set(H))
            fixed=sum(auto(h)==h for h in H)
            check(fixed<=6**(2-flip))
            for project in maps:
                quotient={project(h):project(auto(h)) for h in H}
                check(all(quotient[project(h)]==project(auto(h)) for h in H))
                check(sum(x==y for x,y in quotient.items())<=fixed)
                total+=1
    return total

def collisions():
    count=0
    for r in range(1,13):
        rows=[]
        T=1
        for n in range(1,8):
            size=T*2**(2*(r*r+r+1)).bit_length()
            B=[j*r*T for j in range(r)]
            C=[(r*r+i)*T for i in range(r)]
            rows.append((size,B,C))
            T=size
        for n,(L,B,C) in enumerate(rows):
            for j,i in product(range(r),repeat=2):
                shift=C[i]-B[j]
                check(0<shift<L)
                hits=[(m,x,y) for m,(t,b,c) in enumerate(rows)
                      for x in range(r) for y in range(r) if (c[y]-b[x]-shift)%t==0]
                check(hits==[(n,j,i)])
                count+=1
    return count

def local_commutators():
    # A cyclic shift with nontrivial sections, and conjugated lamps in S3.
    count=0
    for r in range(2,7):
        size=2*(r*r+r+1)+1
        generators=[S[(j*3+1)%6] for j in range(r)]
        sections=[S[(j*j+3*j+1)%6] for j in range(size)]
        def shift(x,n):
            x=list(x)
            for _ in range(n):
                y=[conj(g,u) for g,u in zip(sections,x)]
                x=y[-1:]+y[:-1]
            for _ in range(-n):
                y=x[1:]+x[:1]
                x=[conj(inverse(g),u) for g,u in zip(sections,y)]
            return x
        def lamp(g):
            return [g]+[one]*(size-1)
        def assemble(off):
            v=[one]*size
            for j,g in enumerate(generators):
                v=list(map(compose,v,shift(lamp(g),off[j])))
            return v
        B=[r*j for j in range(r)]
        C=[r*r+i for i in range(r)]
        u,v=assemble(B),assemble(C)
        for j,i in product(range(r),repeat=2):
            z=list(map(comm,u,shift(v,B[j]-C[i])))
            check(shift(z,-B[j])==lamp(comm(generators[j],generators[i])))
            count+=1
    return count

def cylinders():
    count=0
    for d in range(2,10):
        for i in range(1,317):
            alpha=Fraction(i,317)
            x=alpha
            mass=0
            for h in range(1,15):
                a=int(x*d)
                x=d*x-a
                mass+=Fraction(a,d**h)
                check(0<=alpha-mass<=Fraction(1,d**h))
                count+=1
    return count

if __name__=='__main__':
    print("Conditional orbit means:",orbit_average())
    print("Invariant subgroup and quotient tests:",quotient_counts())
    print("Unique translated intersections:",collisions())
    print("Twisted commutator reconstructions:",local_commutators())
    print("Boundary truncation tests:",cylinders())
    print("All finite checks passed.")
