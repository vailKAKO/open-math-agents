#!/usr/bin/env python3
"""Recount four-entry prefixes and diagnostic fixtures, and reproduce the timing extrapolations."""
import itertools
import json
from pathlib import Path


def subs(values):
    for size in range(len(values) + 1):
        yield from itertools.combinations(values, size)


def diagnostic(values):
    b = values[-2]
    tail = values[:-2]
    floors = [1, 14, 33 + (b >= 158), 60 + (b >= 158), 87 + (b >= 158), 117, 129]
    failed = [k for k, (a, lower) in enumerate(zip(tail, floors), 1) if a < lower]
    subset_failures = {len(B) for B in subs(tail) if B and max(B) < floors[len(B) - 1]}
    assert set(failed) == subset_failures
    sums = {}
    witness = None
    for subset in subs(values):
        value = sum(subset)
        if witness is None and value in sums:
            witness = (sums[value], subset, value)
        sums[value] = subset
    total = sum(values)
    squares = sum(a * a for a in values)
    above = sum(a >= 96 for a in values)
    return dict(values=values, native=(min(values) >= 1 and values[-1] == 160 and
                b >= 156 and len(set(values)) == 9 and total >= 511 and squares >= 87381 and above >= 2),
                sum=total, sum_squares=squares, at_least_96=above, failed_ranks=failed,
                distinct_sums=len(sums), collision=witness)


def four_entry_counts():
    result = {}
    for b in range(156, 160):
        counts = []
        for min_third, min_fourth in ((128, 105), (129, 117)):
            accepted = {(a, d) for a in range(min_third, b) for d in range(min_fourth, a)
                        if len({sum(items) for items in subs((160, b, a, d))}) == 16}
            counts.append(len(accepted))
        result[b] = counts
    assert list(result.values()) == [[994, 648], [1044, 686], [1095, 725], [1147, 765]]
    return result


def extrapolate():
    data = json.loads((Path(__file__).resolve().parent / "verification/budget-sample.json").read_bytes())
    methods = ("tuned", "window", "median", "flagged")
    rows = data["rows"]
    assert len(rows) == len({tuple(row["prefix"]) for row in rows}) == 16
    assert sum(x["population"] for x in rows) == 2824
    result = {}
    for label, weight in (("row_count", None), ("depth_six", "d6"), ("terminal_checks", "k2"),
                          ("depth_seven", "d7"), ("lane_area", "area")):
        totals = {method: 0 for method in (*methods, "best_observed")}
        for row in rows:
            factor = row["population"] if weight is None else row["total_"+weight] / row[weight]
            observed = {method: row["seconds"][method] for method in methods}
            observed["best_observed"] = min(observed.values())
            for method, seconds in observed.items():
                totals[method] += factor * seconds
        result[label] = {key: round(value, 3) for key, value in totals.items()}
    assert result == data["reported_projections"]
    return result


def main():
    fixtures = {key: diagnostic(vals) for key, vals in {
        "low_second":[11,13,40,70,90,125,145,156,160],
        "rank_passing_collision":[98,99,100,101,102,117,129,156,160],
        "gap_three":[10,16,33,68,94,120,138,157,160], "gap_two":[10,16,33,68,94,120,138,158,160],
        "outside_second_cut":[98,99,100,101,102,117,129,155,160],
        "published_161":[77,117,137,148,154,157,159,160,161],
    }.items()}
    assert [(f["native"], f["failed_ranks"]) for f in fixtures.values()] == [
        (True,[2]), (True,[]), (True,[]), (True,[3]), (False,[]), (False,[])]
    assert fixtures["rank_passing_collision"]["collision"]
    assert fixtures["published_161"]["distinct_sums"] == 512
    print(json.dumps({"prefix_counts_old_new":four_entry_counts(), "fixtures":fixtures,
                      "search_only_projections_seconds":extrapolate()}, indent=2))


if __name__ == "__main__":
    main()
