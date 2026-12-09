# 0/1 Knapsack Blitz — exact batch solver

Reads a batch of 0/1 knapsack cases and writes the exact optimum
value for each one. Scoring is net CPU time among exact solvers,
so the program spends its budget on the cheapest exact method
that fits each case:

- Tiny cases are answered inline (subset enumeration or a small
  capacity DP) without paying to compile the heavy machinery.
- Cases where everything fits return the value sum directly.
- Larger cases first shrink through reduced-cost core reduction:
  items are ordered by efficiency, a greedy-plus-swaps lower
  bound is computed, and items provably in or out of every
  optimal solution are fixed, leaving a small core.
- The core is then solved by whichever exact method the cost
  model predicts cheapest — capacity/value DP, meet-in-the-middle
  over packed subset frontiers, a Pareto frontier pass, or a
  bitset when all items share one efficiency ratio.
- Equal-weight groups are trimmed to the items that can matter
  (at most `cap // w` of weight `w`, largest values first) with
  a top-k selection instead of a full sort.
- Every expensive probe runs under a deterministic work budget
  with an exact fallback behind it, so worst-case time stays
  bounded on adversarial inputs.

The heavy solver functions are compiled lazily on first use, so
batches settled by the inline paths never pay their compile
cost. Output is deterministic: identical input, identical bytes.

## Run

```
python3 main.py input.in output.out
```

With no arguments the program reads the first `*.in` file in
`/input` and writes the matching file under `/output`.
