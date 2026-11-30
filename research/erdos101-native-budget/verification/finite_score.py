"""Check the score comparison for every maximizer in a small finite range."""

from collections import Counter
from fractions import Fraction
from itertools import product
import json


def enumerate_scores():
    thresholds = tuple(map(Fraction, ("0", "1/4", "1/2", "1", "3/2", "2", "3")))
    counts = Counter()
    for vertex_count in range(4):
        vertex_sets = range(1 << vertex_count)
        for edge_count in range(4):
            # Tuple entries are indexed edges. Empty and repeated supports are allowed.
            for supports in product(vertex_sets, repeat=edge_count):
                counts["support_families"] += 1
                retained = {
                    vertices: tuple(edge for edge in supports if edge & ~vertices == 0)
                    for vertices in vertex_sets
                }
                for cost in thresholds:
                    scores = {
                        vertices: len(edges) - cost * vertices.bit_count()
                        for vertices, edges in retained.items()
                    }
                    best = max(scores.values())
                    winners = [vertices for vertices, score in scores.items() if score == best]
                    counts["family_threshold_pairs"] += 1
                    if len(winners) > 1:
                        counts["tied_maxima"] += 1
                    for vertices in winners:
                        counts["maximizing_vertex_sets"] += 1
                        edges = retained[vertices]
                        if len(edges) < edge_count - cost * vertex_count:
                            raise AssertionError("A maximizer failed the retained mass bound")
                        for index in range(vertex_count):
                            point = 1 << index
                            if vertices & point:
                                degree = sum(bool(edge & point) for edge in edges)
                                difference = best - scores[vertices ^ point]
                                if difference != degree - cost or degree < cost:
                                    raise AssertionError("A maximizer failed the vertex erasure comparison")
    return dict(counts)


if __name__ == "__main__":
    print(json.dumps(enumerate_scores(), sort_keys=True))
