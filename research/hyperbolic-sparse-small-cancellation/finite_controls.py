#!/usr/bin/env python3
"""Enumerate a noncommutative finite-factor example using ordinary free-product normal forms."""
from collections import Counter, deque
from itertools import permutations
import json

PERM = tuple(permutations(range(3)))
MUL = tuple(tuple(PERM.index(tuple(a[b[j]] for j in range(3))) for b in PERM) for a in PERM)
INV = tuple(row.index(0) for row in MUL)
NONIDENTITY = range(1, 6)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def reduced(syllables):
    word = []
    for tag, val in syllables:
        if val == 0:
            continue
        if word and word[-1][0] == tag:
            _, left = word.pop()
            val = MUL[left][val]
        if val:
            word.append((tag, val))
    return tuple(word)


def inverse(word):
    return tuple((tag, INV[val]) for tag,val in reversed(word))


def weak(left, right):
    return not left or not right or (left[-1][0],INV[left[-1][1]]) != right[0]


def cyclic(word):
    return len(word) <= 1 or weak(word,word)


def tagged_conjugate(word, tag, a):
    return reduced(((tag,a),)+word+((tag,INV[a]),))


def split(rotation, first):
    tag, b = rotation[0]
    end = MUL[b][INV[first]]
    return ((tag,first),)+rotation[1:]+(((tag,end),) if end else ())


def controls():
    relators = tuple(tuple(((j if not r or j == 0 else j+31),1+((2*j+r) % 5))
                           for j in range(32)) for r in range(2))
    require(set(t for t,_ in relators[0]) & set(t for t,_ in relators[1]) == {0}, "single shared factor")
    seeds = relators+tuple(map(inverse,relators))
    catalogue = set()
    for word in seeds:
        for j in range(32):
            rotation = word[j:]+word[:j]
            for a in NONIDENTITY:
                w = split(rotation,a)
                require(reduced(w) == w and cyclic(w), "split is a weak cyclic normal form")
                catalogue.add(w)
    require(Counter(map(len,catalogue)) == {32:128,33:512}, "all orientations, rotations, and endpoints")

    # Enumerate using group multiplication without consulting the split parametrization.
    seen = set(seeds)
    queue = deque(seeds)
    conjugations = weak_results = 0
    while queue:
        w = queue.popleft()
        for t in range(63):
            for a in NONIDENTITY:
                wrapped = tagged_conjugate(w,t,a)
                conjugations += 1
                if cyclic(wrapped):
                    weak_results += 1
                    if wrapped not in seen:
                        seen.add(wrapped)
                        require(len(seen) <= 2000, "unexpected unbounded orbit in control")
                        queue.append(wrapped)
    require(seen == catalogue and all(inverse(w) in seen for w in seen), "independent symmetrization orbit")

    # In a weak factorization the last left syllable may change within its factor.
    # Its factor still occurs at the same position; preceding syllables are unchanged.
    prefix_owner = {}
    candidates = 0
    for idx,w in enumerate(sorted(seen)):
        for k,(t,b) in enumerate(w,1):
            for a in NONIDENTITY:
                prefix = w[:k-1]+((t,a),)
                seam = MUL[INV[a]][b]
                tail = (((t,seam),) if seam else ())+w[k:]
                require(weak(prefix,tail) and reduced(prefix+tail)==w, "realized weak prefix")
                old = prefix_owner.setdefault(prefix,idx)
                if old != idx:
                    prefix_owner[prefix] = -1
                candidates += 1
    lengths = Counter(len(p) for p,owner in prefix_owner.items() if owner == -1)
    require(lengths == {1:315}, "nonempty common weak prefixes")

    rotation = relators[0]
    tag,b = rotation[0]
    a = next(i for i in NONIDENTITY if MUL[b][INV[i]] != MUL[INV[i]][b])
    right,wrong = MUL[b][INV[a]],MUL[INV[a]][b]
    correct = split(rotation,a)
    switched = correct[:-1]+((tag,wrong),)
    require(tagged_conjugate(rotation,tag,MUL[a][INV[b]]) == correct and switched not in seen,
            "noncommuting endpoint order")
    prefix = ((0,1),(1,2),(2,3))
    x = next(i for i in NONIDENTITY if MUL[3][i] != 0)
    suffix = ((2,x),)
    merged = reduced(prefix+suffix)
    require(weak(prefix,suffix) and merged[:2] == prefix[:2] and merged != prefix and len(merged)==3,
            "three-syllable weak prefix with an altered final value")
    require(not weak(prefix,inverse(prefix)) and reduced(prefix+inverse(prefix))==(), "inverse multiplier seam")
    require(weak(prefix,((3,1),)) and reduced(prefix+((3,1),))[:3]==prefix, "different-factor seam")
    common = next(t for t in NONIDENTITY if t not in {w[0][1] for w in relators})
    witness = ((0,common),)
    tails = [reduced(inverse(witness)+w) for w in relators]
    require(all(weak(witness,u) and reduced(witness+u)==w for u,w in zip(tails,relators)),
            "one nonliteral piece in distinct original relators")
    return {"factor_group":"S3 in lexicographic permutation order, product a composed with b",
            "factor_count":63,"source_relator_count":2,"shared_factor":0,
            "split_normal_forms":{str(n):sum(len(w)==n for w in seen) for n in (32,33)},
            "one_syllable_conjugations":conjugations,"weakly_cyclic_outputs_with_multiplicity":weak_results,
            "realized_nonempty_weak_prefix_factorizations":candidates,
            "distinct_nonempty_piece_length_histogram":{str(k):n for k,n in lengths.items()},
            "noncommuting_endpoint":{"b":b,"a":a,"b_times_inverse_a":right,"inverse_a_times_b":wrong},
            "length_three_seam":{"prefix":prefix,"suffix":suffix,"product":merged},
            "nonliteral_one_syllable_piece":witness,"orders_present":[2,3]}


if __name__ == "__main__":
    print(json.dumps(controls(),indent=2))
