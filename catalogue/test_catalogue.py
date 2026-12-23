import json, re, unittest
from collections import Counter
from pathlib import Path

CAT = json.loads(Path(__file__).with_name("twist-works.json").read_text())
W = CAT["works"]
NUM = [w for w in W if isinstance(w["no"], int)]
pages = lambda w: w["page"] if isinstance(w["page"], list) else [w["page"]]


class Catalogue(unittest.TestCase):
    def test_keys_unique(self):
        self.assertEqual(len({w["key"] for w in W}), len(W))

    def test_numbers_cover_1_to_112(self):
        self.assertEqual({w["no"] for w in NUM}, set(range(1, 113)))

    def test_only_61_to_67_reused(self):  # the book's own numbering clash
        dup = {n for n, c in Counter(w["no"] for w in NUM).items() if c > 1}
        self.assertEqual(dup, set(range(61, 68)))

    def test_finish_name_matches_number(self):
        for w in W:
            self.assertEqual(w["finish"], CAT["finishes"].get(str(w["finish_no"])), w["key"])

    def test_book_correspondences(self):  # "No. a <-> No. b" tables, pp. 9, 10, 12, 13, 17
        fin = {(w["family"], w["no"]): w["finish_no"] for w in NUM}
        std = [1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
        cases = {("A.1/3", 17): std[:6], ("A.1/3-star", 27): std, ("A.3/8-offset", 39): std,
                 ("A.1/4", 50): std[:8], ("A.1/4-offset", 60): std[:8]}
        for (fam, start), seq in cases.items():
            self.assertEqual([fin[fam, start + i] for i in range(len(seq))], seq, fam)

    def test_units_well_formed(self):
        for w in W:
            u = w["unit"]
            if u and u["n"] is not None:
                self.assertTrue(3 <= u["n"] <= 11, w["key"])
                self.assertIsInstance(u["offset"], bool)

    def test_pages_in_book(self):
        for w in W:
            self.assertTrue(all(1 <= p <= 71 for p in pages(w)), w["key"])

    def test_no_source_text(self):  # classifications only: no Japanese quoted from the book
        self.assertIsNone(re.search(r"[\u3040-\u30ff\u4e00-\u9fff]", json.dumps(CAT, ensure_ascii=False)))

    def test_rim_trend_fits_540_over_n_minus_90(self):
        d = CAT["trends"]["rim_protrusion_deg"]["data"]
        self.assertTrue(all(540 / int(n) - 90 == v for n, v in d.items()))


if __name__ == "__main__":
    unittest.main()
