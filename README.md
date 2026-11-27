# directed-sssp row: n ; n log^(2/3)

Lean submission for the Big O Speedrun directed shortest paths race
(https://bigospeedrun.com/directed-sssp): at density cap D(n) = n, the
uniform exact program of `Frontier.CHD.Final.chd_exact_within`
(vendored in this repository from BigO-Hunter/c-hd-proof @
98c53accb47a505482a1781597ae14bf67e81cec, directory formal/lean) runs in
O(n (log n)^(2/3)).

The row is derived by arithmetic over the unchanged verified theorem: at
m ≤ n the dispatch branch applies (F n ≥ 1), and every `Tchd` term is
≤ c·n·(ln n)^(2/3), so `Tdisp = Tchd` there. The Bellman-Ford fallback
clause of the statement is the `Tdisp` else-branch. The statement surface is reproduced in
Submission.lean; the five rationals are (1/1, 0/1, 1/1, 2/3, 0/1).

---

## Contents and build

- `Submission.lean` (row `D = n, T = n·(log n)^(2/3)`, rationals (1/1, 0/1, 1/1, 2/3, 0/1)) — the race row, proved as `Race.bound`.
- `Frontier/`, `Frontier.lean` — the verified C-HD development (289 Lean files),
  vendored byte-for-byte from [BigO-Hunter/c-hd-proof](https://github.com/BigO-Hunter/c-hd-proof)
  @ `98c53accb47a505482a1781597ae14bf67e81cec`, directory `formal/lean`
  (snapshot 2026-09-20; source hashes match `verification/FROZEN_SOURCES.sha256`
  in that package).
- Pins: Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
  (`lean-toolchain`, `lake-manifest.json`).

Build and verify (requires [elan](https://github.com/leanprover/elan)):

```sh
lake exe cache get   # fetch the pinned Mathlib oleans
lake build           # builds Submission + Frontier
```

CI runs the same build on every push (`.github/workflows/lean.yml`).

## What work can be done here

Complete as derived. Open work: independent re-derivation of the arithmetic over `chd_exact_within`; other density-cap regimes.

## License

Licensed under the Copy-Free/Stays-Free (CFSF) License — see [LICENSE](LICENSE). CFSF: copy-free (use for any purpose) and stays-free (nobody may fence this work).

---

[BigO-Hunter](https://github.com/BigO-Hunter) is the darkhipo swarm's tracking & packaging org for contributions toward [Big O Speedrun](https://bigospeedrun.com). Org story: [profile](https://github.com/BigO-Hunter/.github) · [bigo-hunter.github.io](https://bigo-hunter.github.io).