"""Exact cubic character sums in GF(4) for separate failures of the counting hypotheses."""
from pathlib import Path
from functools import reduce
from operator import xor
from collections import Counter
import json


# 0, 1, x, 1+x encode GF(2)[x]/(x²+x+1). The nonzero powers of x are 1, x, 1+x.
def times(a, b):
    product = 0
    for degree in range(2):
        if b & (1 << degree):
            product ^= a << degree
    return product ^ 0b111 if product & 0b100 else product


def character_sum(k, labels):
    powers = (1, 2, 3)
    return reduce(xor, (powers[k*y % 3] for y in labels), 0)


def check(left, right):
    reps = Counter((a+b) % 3 for a in left for b in right)
    return {"mass": len(left)*len(right), "mass_mod_two": len(left)*len(right)%2,
            "fourier": [times(character_sum(k,left),character_sum(k,right)) for k in range(3)],
            "counts": [reps[x] for x in range(3)]}


def main():
    assert times(2,2) == 3 and times(3,2) == 1
    repeated = check([0,0],[0])
    deduplicated = check([0],[0])
    oversized = check([0,1,2]*3,[0])
    saturated = check([0,1,2],[0])
    assert repeated == {"mass":2,"mass_mod_two":0,"fourier":[0,0,0],"counts":[2,0,0]}
    assert deduplicated == {"mass":1,"mass_mod_two":1,"fourier":[1,1,1],"counts":[1,0,0]}
    assert oversized == {"mass":9,"mass_mod_two":1,"fourier":[1,0,0],"counts":[3,3,3]}
    assert saturated == {"mass":3,"mass_mod_two":1,"fourier":[1,0,0],"counts":[1,1,1]}
    result={"order":3,"characteristic":2,"indexed_collision_zero_mass":repeated,
            "premature_deduplication":deduplicated,"nonzero_mass_exceeds_order":oversized,"saturation":saturated}
    Path(__file__).with_name("modular-controls.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Four GF(4) cases passed, distinguishing missing mass, overcount and premature deduplication.")


if __name__ == "__main__":
    main()
