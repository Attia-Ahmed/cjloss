# CJLOSS sharpness: the improved low-density attack fails above density 1/c₀′

Lean 4 proof of the converse of Coster–Joux–LaMacchia–Odlyzko–Schnorr–Stern, "Improved low-density
subset sum algorithms" (Comput. Complexity 2 (1992)), Theorem 3.1, for their lattice
`L′ = ⟨(uᵢ, N aᵢ), (½, …, ½, N s)⟩`: for every density `d > 1/c₀′ ≈ 0.9408`, for almost all weights
`a ∈ [1, ⌊2^{n/d}⌋]ⁿ`, no 0/1 vector `e` (of any weight) and no scaling constant `N` make the planted
vector `(e − ½, 0)` a shortest nonzero vector of `L′(a, ∑ eᵢaᵢ)`. Here
`c₀′ = inf_{s>0} (log₂ θ(s) + s/(4 ln 2)) = 1.0628…`.

- `CJLOSS/Challenge.lean`: the definitions and the statement (with `sorry`).
- `CJLOSS/Solution.lean`: the proof. Main steps: `PaperResults.hfam_of_leaves_omega` (the second-moment
  family at radius `ω n`, here `ω = 1/4`), `PaperResults.theorem1'` (w.h.p. a nonzero relation
  `∑ yᵢaᵢ = 0` with `4∑ yᵢ² < n`), `CJLOSS.almost_no_above_critical_density`.
- `LagariasOdlyzko/Solution.lean`: unchanged copy of the Lagarias–Odlyzko sharpness proof
  (commit `47c6249`), whose local limit theorem and counting lemmas are reused.
- `comparator.json`: the theorem checked by Comparator.

Lean `v4.35.0-rc4`, Mathlib `f0469b25`. Build with `lake exe cache get && lake build`.
`#print axioms CJLOSS.almost_no_above_critical_density` gives `propext`, `Classical.choice`,
`Quot.sound`.

Licence: Apache 2.0.
