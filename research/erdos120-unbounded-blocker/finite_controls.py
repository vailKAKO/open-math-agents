#!/usr/bin/env python3
"""Exact rational tests of slope sampling, budgets and the native affine guards."""
from fractions import Fraction as Q
import json


def check(condition, message):
    if not condition:
        raise ValueError(message)


def stage(m, a, b):
    return 1 <= m * abs(a) and abs(a) <= m and abs(b) <= m


def covers(holes, value):
    return any(lo < value < hi for lo, hi in holes)


def union_length(intervals):
    total, right = Q(0), None
    for lo, hi in sorted(intervals):
        if lo < hi:
            start = lo if right is None else max(lo, right)
            total += max(Q(0), hi - start)
            right = hi if right is None else max(right, hi)
    return total


def bad_slope_length(holes):
    # For a >= 1 subsequent probes cannot re-enter a bounded hole above its supremum.
    intervals, point = [], 4
    while point < max(hi for _, hi in holes):
        intervals.extend((max(Q(1), lo / point), min(Q(2), hi / point)) for lo, hi in holes)
        point *= 2
    return union_length(intervals)


def controls():
    slopes = [Q(1), Q(5,4), Q(3,2), Q(7,4), Q(2)]
    radius = Q(1,128)
    holes = [(4 * a - radius, 4 * a + radius) for a in slopes]
    miss = Q(9,8)
    volume = union_length(holes)
    check(volume == Q(5,64) and all(covers(holes, 4*a) for a in slopes), "sampled hits")
    check(not covers(holes, 4*miss) and 8*miss > max(hi for _, hi in holes), "all later probes")
    expected_bad = bad_slope_length(holes)
    check(expected_bad == Q(1,64) and expected_bad <= volume/2, "bad-slope union")
    check(all(stage(2,a,0) for a in slopes+[miss]) and stage(2, Q(-1,2), -2)
          and not stage(2, Q(-49,100), -2) and not stage(2, Q(1,2), Q(201,100)), "stage bounds")
    check(all(not stage(m,0,0) for m in range(9)) and not stage(0,1,0), "zero scale and zero stage")
    check(Q(0)*4+Q(1,2) == Q(0)*8+Q(1,2), "zero scale collapses different points")
    prefix = [sum((Q(1,4*2**n) for n in range(k)), Q(0)) for k in range(13)]
    check(all(s == Q(1,2)-Q(1,2**(k+1)) for k,s in enumerate(prefix)), "geometric tail")
    small, endpoint, large = [(Q(4),Q(5))], [(Q(4),Q(6))], [(Q(7,2),Q(17,2))]
    check(bad_slope_length(small) == Q(1,4) and bad_slope_length(endpoint) == Q(1,2),
          "strict numerical threshold")
    check(large[0][0] < 4 and large[0][1] > 8 and bad_slope_length(large) == 1, "large-hole continuum")
    return {
        "sampled_slopes":list(map(str, slopes)), "sampled_open_hole_volume":str(volume),
        "full_pattern_bad_slopes_in_unit_interval_volume":str(expected_bad),
        "omitted_slope":str(miss), "omitted_slope_first_value":str(4*miss),
        "tail_lower_bound":str(8*miss), "largest_hole_endpoint":str(holes[-1][1]),
        "geometric_prefix_lengths":list(map(str, prefix)),
        "budgets":[{"hole_volume":str(union_length(h)), "bad_slope_volume":str(bad_slope_length(h))}
                   for h in (small,endpoint,large)],
        "negative_stage_endpoint":["-1/2","-2"], "zero_scale_stages_checked":list(range(9)),
    }


if __name__ == "__main__":
    print(json.dumps(controls(), indent=2))
