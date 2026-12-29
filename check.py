"""Exact regression for the labelled partition certificate. No file or network I/O."""
from itertools import permutations, product
from math import comb

# Ordinary coefficients keyed by decreasing powers of a,b,c.
ORBIT = {
    (0,0,0):1228, (2,2,0):1144390, (4,0,0):3725,
    (1,0,0):18750, (2,2,1):19934548, (4,1,0):32691,
    (1,1,0):294154, (2,2,2):35461607, (4,1,1):126812,
    (1,1,1):4479343, (3,0,0):21113, (4,2,0):17956,
    (2,0,0):46585, (3,1,0):243795, (5,0,0):303,
    (2,1,0):640612, (3,1,1):2143831, (5,1,0):1374,
    (2,1,1):10285805, (3,2,0):318053, (6,0,0):9,
    (3,2,1):2038074, (3,3,0):32224
}

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

def layer(d):
    return [(x,a,b,d-x-a-b) for x in range(d+1)
            for a in range(d+1-x) for b in range(d+1-x-a)]

def add(p,q):
    return (p[0]+q[0],p[1]+q[1],p[2]+q[2],p[3]+q[3])

def lower(t,i):
    return t[:i]+(t[i]-1,)+t[i+1:]

def multiply(p,q):
    ans = {}
    for u,a in p.items():
        for v,b in q.items():
            w = add(u,v)
            ans[w] = ans.get(w,0) + a*b
    return ans

def det(rows):
    # Laplace expansion, independent of the Lean elimination.
    if not rows:
        return 1
    return sum((-1)**i * v * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,v in enumerate(rows[0]))

def delta(p,q,d,tag):
    require(len(p)==len(q)==comb(d+3,3),tag)
    m = min(p[t]-q[t] for t in layer(d))
    require(m>0,(tag,m))
    return m

def main():
    zero = (0,0,0,0)
    f = {u:ORBIT[tuple(sorted(u[1:],reverse=True))] for u in layer(6)}
    require(len(f)==84 and min(f.values())==9 and len(ORBIT)==23,'support')
    deriv = {zero:f}
    for d in range(1,7):
        for t in layer(d):
            i = next(j for j in range(4) if t[j])
            prev = deriv[lower(t,i)]
            deriv[t] = {lower(u,i):u[i]*v for u,v in prev.items() if u[i]}
            require(set(deriv[t])==set(layer(6-d)),t)
    units = layer(1)[::-1]
    require(units[0]==(1,0,0,0),'order')
    for s in layer(4):
        a = [[deriv[add(add(s,i),j)][zero] for j in units] for i in units]
        for k in range(1,5):
            v = det([r[:k] for r in a[:k]])
            require((-1)**(k-1)*v>0,(s,k,v))
    print('support',len(f),'Hessians',len(layer(4)),'leading signs + - + -')
    expected = [(10,2860,486),(62,13640,4860),(224,36960,29160),
                (620,74400,116640),(1548,130032,291600)]
    for d in range(2,7):
        gaps = []
        for u in layer(d):
            target = multiply(f,deriv[u])
            for s in product(*(range(i+1) for i in u)):
                if s in (zero,u):
                    continue
                t = tuple(i-j for i,j in zip(u,s))
                if d<6 and not u[0] and all(i*j==0 for i,j in zip(s,t)):
                    continue
                gaps.append(delta(multiply(deriv[s],deriv[t]),target,12-d,(s,t)))
        row = (len(gaps),len(gaps)*comb(15-d,3),min(gaps))
        require(row==expected[d-2],row)
        print('order',d,'ordered splits, comparisons, minimum:',*row)
    square = multiply(f,f)
    triples = sorted({u for shape in [(4,1,1),(3,2,1),(2,2,2)]
                      for u in permutations(shape)})
    require(triples==[(i,j,6-i-j) for i in range(1,5) for j in range(1,6-i)],triples)
    terminal = []
    for i,j,k in triples:
        p = multiply(deriv[(0,i,0,0)],deriv[(0,0,j,0)])
        p = multiply(p,deriv[(0,0,0,k)])
        q = multiply(square,deriv[(0,i,j,k)])
        terminal.append(delta(p,q,12,(i,j,k)))
    require(len(terminal)==10 and min(terminal)==5870195712,terminal)
    print('terminal triples, comparisons, minimum:',len(terminal),len(terminal)*455,min(terminal))
    def axis(i,j,k):
        return deriv[(0,i,j,k)][(6-i-j-k,0,0,0)]
    left = axis(2,2,2)**2*axis(0,0,0)
    right = axis(2,2,0)*axis(2,0,2)*axis(0,2,2)
    gap,rem = divmod(left-right,64)
    require(rem==0 and gap==45515674029048372 and 100*left>103*right>0,'triangle')
    bad = axis(1,0,0)*axis(0,1,0)-axis(0,0,0)*axis(1,1,0)
    require(bad==-9658612,'unrestricted merge')
    print('triangle L, R, gap/64:',left,right,gap)
    print('unrestricted merge difference:',bad)
    print('All integer regressions passed.')

if __name__ == '__main__':
    main()
