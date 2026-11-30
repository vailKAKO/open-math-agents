"""Independent integer resultants and finite-field Hasse and gcd checks."""
from math import comb
from pathlib import Path
import json
import re
import time

if not __debug__:
    raise RuntimeError("Symbolic verification requires Python assertions enabled.")

import mpmath
import sympy as sp

if sp.__version__ != "1.14.0" or mpmath.__version__ != "1.3.0":
    raise RuntimeError("Install the exact versions in requirements-symbolic.txt.")

ROOT = Path(__file__).resolve().parent
x, u, e, a, b, c, t = sp.symbols("x u e a b c t")
EXCEPTIONS = {2, 3, 7, 11, 131, 193, 599, 3541, 8009}


def hasse(f, order):
    return sp.expand(f.subs(x, x + u)).coeff(u, order)


def same(left, right):
    assert sp.expand(left - right) == 0, (left, right)


def symbolic():
    z = sp.symbols("z0:5")
    general = x**5 + sum(z[i]*x**i for i in range(5))
    shifted = general.subs(x, x+e)
    for i in range(6):
        same(hasse(shifted, i), hasse(general, i).subs(x, x+e))
    Q = x**5 - a*x**3 + b*x**2 - c*x
    same(hasse(Q, 1), 5*x**4 - 3*a*x**2 + 2*b*x - c)
    same(hasse(Q, 2), 10*x**3 - 3*a*x + b)
    same(hasse(Q, 3), 10*x**2 - a)
    Q0 = Q.subs(a, 0)
    z1 = sp.factor(sp.resultant(Q0, hasse(Q0, 1), x))
    z2 = sp.factor(sp.resultant(Q0, hasse(Q0, 2), x))
    same(z1, -c**2*(27*b**4 + 256*c**3))
    same(z2, -b*(729*b**4 + 10000*c**3))
    zero_det = 27*10000 - 256*729
    assert zero_det == 2**4*3**3*193 and 10**4 - 4**4*3**3 == 2**4*193
    v = sp.symbols("v")
    U = Q.subs({a:10, b:v, c:v-9})
    normalize = {a:10*t*t, b:v*t**3, c:(v-9)*t**4}
    for i in range(4):
        same(hasse(Q, i).subs(normalize).subs(x, t*x), t**(5-i)*hasse(U, i))
    U = U.subs(v,b)
    C = x**3 + x**2 - 9*x + b-9
    same(U, x*(x-1)*C)
    R = sp.resultant(C, hasse(C,1), x)
    S = -sp.resultant(C, hasse(U,2), x)
    same(R, 27*b*b - 320*b - 2304)
    same(S, 729*b**3 - 18620*b*b + 68400*b + 648000)
    whole1 = sp.factor(sp.resultant(U, hasse(U,1), x))
    whole2 = sp.factor(sp.resultant(U, hasse(U,2), x))
    same(whole1, -(b-9)**2*(b-16)**2*R)
    same(whole2, -b*(b-20)*S)
    L = 20801*b - 343620
    same((9980-729*b)*R + 27*S, 16*L)
    certificate = 2**4*3**7*7**3*8009
    same((27*(20801*b+343620)-320*20801)*L - 20801**2*R, certificate)
    raw = int(sp.resultant(R,S,b))
    assert raw == -256*certificate
    cells = [[9,11,int(S.subs(b,9))], [16,4,int(S.subs(b,16))],
             [int(R.subs(b,0)),int(R.subs(b,20)),raw]]
    factors = [[{int(p):k for p,k in sp.factorint(abs(n)).items()} for n in row] for row in cells]
    assert {p for row in factors for cell in row for p in cell} | set(sp.factorint(zero_det)) == EXCEPTIONS
    p5 = general
    for i in (4,3,2,1):
        assert sp.Poly(hasse(p5,i) - z[i], x, *z, modulus=5).is_zero
        p5 = p5.subs(z[i], 0)
    return dict(centered_zero_resultants=[str(z1),str(z2)], zero_determinant=zero_det,
                full_unit_resultants=[str(whole1),str(whole2)], R=str(R), S=str(S),
                cell_integer=cells, cell_factor=factors, raw_resultant=raw,
                lean_signed_identity=certificate, characteristic_five="H4,H3,H2,H1 reduce successively to z4,z3,z2,z1")


def coeffs(expr):
    return [int(sp.expand(expr).coeff(x, i)) for i in range(6)]


def witness_rows(p, coeff, witnesses):
    def eval_hasse(i, v):
        return sum(comb(j,i)*coeff[j]*pow(v,j-i,p) for j in range(i,6)) % p
    return [[i,w % p,eval_hasse(0,w),eval_hasse(i,w)] for i,w in enumerate(witnesses)]


def field_gcd_degrees(p, coeff):
    f = sum(co*x**i for i,co in enumerate(coeff))
    return [int(sp.degree(sp.gcd(f,hasse(f,i),x,modulus=p),x)) for i in range(5)]


def paper_elimination():
    v = sp.symbols("v")
    f = x**2*(x-1)*(x-v)*(x-(4-v))
    same(hasse(f,4).subs(x,1),0)
    resultants = []
    for alpha,beta in [(1,1),(4-v,v),(v,1),(1,v),(v,v)]:
        first = sp.cancel(hasse(f,2).subs(x,alpha)/alpha)
        second = hasse(f,3).subs(x,beta)
        resultants.append(int(sp.resultant(first,second,v)))
    assert resultants == [16,32036,386,256,-524]
    g = x**5 - a*x**4 + b*x**3 - c*x**2
    d2,d3,d4 = [sp.resultant(g,hasse(g,i),x) for i in (2,3,4)]
    same(d2,100*a**3*c**4-24*a*a*b*b*c**3-459*a*b*c**4+98*b**3*c**3+729*c**5)
    same(d3,96*a**3*b*b*c-18*a*a*b**4-480*a*b**3*c+81*b**5+1000*b*b*c*c)
    same(d4,4*a**5-25*b*a**3+125*c*a*a)
    matrices = [
        sp.Matrix([[98,729],[81,1000]]),
        sp.Matrix([[100,729],[4,125]]),
        sp.Matrix([[2,-9],[4,-25]]),
    ]
    vals = [int(m.det()) for m in matrices]
    assert vals == [11*3541,2**4*599,-2*7]
    return dict(three_nonzero_witness_resultants=resultants,
                zero_witness_determinants_in_a_b_c_order=vals)


def boundaries():
    source = (ROOT / "src/QuinticBoundaryAudit.lean").read_text()
    cases = re.findall(r"apply ofEvaluations \(F := ZMod (\d+)\) ((?:\d+ ){5}\d+)", source)
    records = []
    assert len(cases) == 9 and {int(p) for p,_ in cases} == EXCEPTIONS
    for text, params in cases:
        p = int(text)
        A,B,D,r,s,t = map(int,params.split())
        coeff = [0,D,B,A,0,1]
        assert sp.isprime(p) and sum(coeff) % p == 0
        rows = witness_rows(p, coeff, [0,r,s,t,0])
        assert all(v == h == 0 for _,_,v,h in rows)
        gcds = field_gcd_degrees(p, coeff)
        assert all(d >= 1 for d in gcds)
        records.append(dict(p=p, coefficients_constant_first=coeff, derivative_rows=rows, gcd_degrees=gcds))
    return records


def paper_examples():
    examples = [
        (2,"printed",x**5-x**4,(0,0,0,1)),
        (3,"printed",x**5+x**4,(0,0,0,1)),
        (3,"replacement",x**5-x**3,(0,0,1,0)),
        (7,"printed",x**5-3*x**4+2*x**3,(0,0,1,2)),
        (11,"printed expanded",x**5-10*x**3-3*x**2,(0,-3,-3,0)),
        (11,"printed factored",x**2*(x+1)*(x+3)*(x-4),(0,-3,-3,0)),
        (131,"printed witnesses",x**5-5*x**4+26*x**3-22*x**2,(0,4-49,49,1)),
        (131,"corrected witnesses",x**5-5*x**4+26*x**3-22*x**2,(0,49,49,1)),
        (193,"printed witnesses",x**5-5*x**4+10*x**3-6*x**2,(0,4-161,161,1)),
        (193,"corrected witnesses",x**5-5*x**4+10*x**3-6*x**2,(0,161,1,1)),
        (599,"printed",x**5+5*x**4-4*x**2,(0,-269,0,-1)),
        (3541,"printed",x**5-10*x**3-9*x**2,(0,1567,-1,0)),
        (8009,"printed",x**5-5*x**4-3309*x**3+3313*x**2,(0,4-2113,2113,1)),
    ]
    records = []
    expected_failures = {(3,"printed"):[4],(11,"printed expanded"):[2,3],
                         (131,"printed witnesses"):[2],(193,"printed witnesses"):[2,3]}
    for p,kind,f,w in examples:
        cs = coeffs(f)
        rows = witness_rows(p, cs, [0,*w])
        failures = [i for i,_,v,h in rows if v or h]
        assert failures == expected_failures.get((p,kind),[]), (p,kind,rows)
        gcds = field_gcd_degrees(p, cs)
        if p == 3 and kind == "printed":
            assert gcds[4] == 0
        elif p == 11 and kind == "printed expanded":
            assert gcds[2] == gcds[3] == 0
        else:
            assert min(gcds) >= 1
        records.append(dict(p=p, text=kind, polynomial=str(f), derivative_rows=rows,
                            incorrect_witness_orders=failures, gcd_degrees=gcds))
    return records


if __name__ == "__main__":
    start = time.monotonic()
    result = dict(sympy=sp.__version__, symbolic=symbolic(), paper_elimination=paper_elimination(),
                  audit=boundaries(), paper=paper_examples())
    result["seconds"] = round(time.monotonic()-start,3)
    print(json.dumps(result,ensure_ascii=False,indent=2))
