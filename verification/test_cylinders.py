"""Small graph checks independent of the layer inequalities in the Lean proof."""
from itertools import combinations_with_replacement
import unittest


def neighbors(m, n):
    """Use consecutive row numbers within each successive cycle."""
    if m < 3 or n < 1:
        raise ValueError("A simple cycle and a nonempty path are required")
    graph = [set() for _ in range(m * n)]
    for v in range(m * n):
        j, i = divmod(v, m)
        for u in [j * m + (i + 1) % m, v + m]:
            if u < m * n:
                graph[u].add(v)
                graph[v].add(u)
    return graph


def legal(k, graph, labels):
    if len(graph) != len(labels) or any(a < 0 or a > k + 1 for a in labels):
        return False
    for a, adjacent in zip(labels, graph):
        if a < k:
            positive = [labels[u] for u in adjacent if labels[u] > 0]
            if a + sum(positive) < k + len(positive):
                return False
    return True


def first_feasible(k, m, n, limit):
    graph = neighbors(m, n)
    for weight in range(limit + 1):
        for units in combinations_with_replacement(range(m * n), weight):
            labels = [0] * (m * n)
            for v in units:
                labels[v] += 1
            if legal(k, graph, labels):
                return weight
    return None


class CylinderTests(unittest.TestCase):
    def test_rounded_bound(self):
        # Check every weight through the proposed integer bound, including smaller ones.
        for k in (1, 2, 3):
            for m in (3, 4, 5):
                for n in (1, 2):
                    with self.subTest(k=k, m=m, n=n):
                        bound = (k + 1) * m * n // 5 + 1
                        expected = bound if (k, m, n) in {(1, 3, 1), (1, 4, 2)} else None
                        self.assertEqual(first_feasible(k, m, n, bound), expected)

    def test_three_layers(self):
        for k, m in [(1, 3), (2, 3), (1, 4)]:
            self.assertIsNone(first_feasible(k, m, 3, (k + 1) * m * 3 // 5 + 1))

    def test_long_family(self):
        for m in (3, 4, 7, 11):
            graph = neighbors(m, 4)
            for t in (0, 1, 2, 19, 10**8):
                k = 11 * t + 1
                ends, inside = [3 * t + 1] * m, [2 * t + 1] * m
                labels = ends + inside + inside + ends
                self.assertTrue(legal(k, graph, labels))
                self.assertEqual(5 * sum(labels) - 4 * m * (k + 1), m * (6 * t + 12))

    def test_missing_support(self):
        graph = neighbors(4, 2)
        self.assertTrue(legal(1, graph, [2, 0, 0, 0, 0, 0, 2, 0]))
        self.assertFalse(legal(1, graph, [2, 0, 0, 0, 0, 0, 1, 0]))
        self.assertFalse(legal(2, neighbors(3, 1), [2, 0, 0]))
        self.assertTrue(legal(2, neighbors(3, 1), [3, 0, 0]))


if __name__ == "__main__":
    unittest.main()
