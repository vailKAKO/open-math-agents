"""Reconstruct the affine line incidences and a neighboring positive peeling instance."""

from collections import Counter
from fractions import Fraction
import json


def main():
    # Represent a nonvertical real affine line by its (integer) slope and intercept.
    lines = {(a, 100000 * group + 100 * b)
             for group in range(5) for a in range(80) for b in range(80)}
    by_part = []
    incidences = []
    for part in range(4):
        x = 100 * part
        special = {(x + 1, a * (x + 1) + 100000 * part + 100 * b)
                   for a in range(80) for b in range(80)}
        ordinary = {(x, 100000 * group + 100 * k)
                    for group in range(5) if group != part for k in range(320)}
        points = special | ordinary
        assert len(special) == 6400 and len(points) == 7680
        point_degree = Counter()
        forced = 0
        for slope, intercept in lines:
            intersections = [(t, slope * t + intercept) for t in (x, x + 1)
                             if (t, slope * t + intercept) in points]
            assert len(intersections) == 1
            visit, = intersections
            point_degree[visit] += 1
            if 100000 * part <= intercept < 100000 * (part + 1):
                assert visit in special
                forced += 1
        assert forced == len(special) and all(point_degree[p] == 1 for p in special)
        assert sum(point_degree.values()) == len(lines)
        exactly_one = sum(deg == 1 for deg in point_degree.values())
        by_part.append(dict(card=len(points), populated=len(point_degree), private_track_points=len(special),
                            all_degree_one_points=exactly_one, max_degree=max(point_degree.values())))
        incidences.append((points, point_degree))

    for i in range(3):
        assert max(x for x, y in incidences[i][0]) < min(x for x, y in incidences[i + 1][0])
    n, c = 7680, Fraction(5, 9216)
    degree, density, retained = c * n / 4, c * n * n, c * n * n / 4
    assert 0 < c <= 1 and density == len(lines) == 32000 and degree == Fraction(25, 24)
    remaining = sum(intercept >= 400000 for slope, intercept in lines)
    assert remaining == 6400 < retained == 8000

    # Keep exactly the used points of each part and all lines at degree threshold one.
    nearby = Fraction(4, n)
    assert nearby == Fraction(1, 1920) and nearby * n / 4 == 1
    assert nearby * n * n == 30720 <= len(lines) and nearby * n * n / 4 == 7680 <= len(lines)
    for points, degree_table in incidences:
        assert len(degree_table) >= 1 and min(degree_table.values()) == 1
        assert set(degree_table).issubset(points)
        # Every original line/part trace was checked above and its point entered this table.
    vertical = {(0, 100000 + k * 100) for k in range(5)}
    assert len(vertical) == 5 and vertical.issubset(incidences[0][0])
    assert all(incidences[0][1][p] == 80 for p in vertical)
    print(json.dumps(dict(lines=len(lines), line_part_incidence_checks=4 * len(lines), by_part=by_part,
        private_track_points=4 * 6400, retained_ceiling=remaining, lower_required=int(retained),
        min_degree=str(degree), native_no_five_violation=sorted(vertical),
        neighboring_positive_control=dict(c=str(nearby),degree=1,required_lines=7680,actual=len(lines),
                                         support_sizes=[len(table) for _, table in incidences])), indent=2))


if __name__ == '__main__':
    main()
