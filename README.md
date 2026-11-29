# CJLOSS sharpness: the improved low-density attack fails above density 1/c₀′

Lean 4 proof of the converse of Coster–Joux–LaMacchia–Odlyzko–Schnorr–Stern, "Improved low-density
subset sum algorithms" (Comput. Complexity 2 (1992)), Theorem 3.1, for their lattice
`L′ = ⟨(uᵢ, N aᵢ), (½, …, ½, N s)⟩`: for every density `d > 1/c₀′ ≈ 0.9408`, for almost all weights
`a ∈ [1, ⌊2^{n/d}⌋]ⁿ`, no 0/1 vector `e` (of any weight) and no scaling constant `N` make the planted
vector `(e − ½, 0)` a shortest nonzero vector of `L′(a, ∑ eᵢaᵢ)`. Here
`c₀′ = inf_{s>0} (log₂ θ(s) + s/(4 ln 2)) = 1.0628…`.

The companion result for the original Lagarias–Odlyzko lattice is in A. Ahmed, Cryptology ePrint
Archive, Paper 2026/3090, https://eprint.iacr.org/2026/3090.

- `CJLOSS/Challenge.lean`: the definitions and the statement (with `sorry`).
- `CJLOSS/Solution.lean`: the proof. Main steps: `PaperResults.hfam_of_leaves_omega` (the second-moment
  family at radius `ω n`, here `ω = 1/4`), `PaperResults.theorem1'` (w.h.p. a nonzero relation
  `∑ yᵢaᵢ = 0` with `4∑ yᵢ² < n`), `CJLOSS.almost_no_above_critical_density`.
- `LagariasOdlyzko/Solution.lean`: unchanged copy of the Lagarias–Odlyzko sharpness proof
  (commit `47c6249`), whose local limit theorem and counting lemmas are reused.
- `CJLOSS/FamilyChallenge.lean`: the statement (with `sorry`) of Theorem F for the shift family
  of lattices `L_u(a, N, t) = ⟨(uᵢ, N aᵢ), (u, N t)⟩`, `u ∈ ℝⁿ`, `N ∈ ℝ` (the `ℤ`-span in
  `ℝⁿ × ℝ`; `u = 0` is Lagarias–Odlyzko, `u = (½, …, ½)` is CJLOSS): for `ω ∈ (0, ½]`,
  `d > 1/c(ω)`, `ε > 0` there is `δ ∈ (0, ω)` such that, for all large `n`, outside a set of at most
  `η Bⁿ` weights `a ∈ [1, B]ⁿ`, `B = ⌊2^{n/d}⌋`, for every `u`, every `N` and every `e ∈ ℤⁿ` with
  `‖e − u‖² ≥ (ω − δ)n`, the planted vector `(e − u, 0)` is not a shortest nonzero vector and at
  least `2 · 2^{(c(ω) − 1/d − ε)n}` nonzero vectors are strictly shorter. Here
  `c(ω) = inf_{s>0} (log₂ θ(s) + sω/ln 2)` with the unshifted theta function.
- `CJLOSS/Family.lean`: the proof of Theorem F (`CJLOSS.Family.almost_no_above_critical_density`),
  Theorem F′ (`CJLOSS.Family.almost_no_all_shifts`: for `d > 1/c(¼)`, for almost all `a`, every
  shift `u` and every `N`, at most `e^{−2δn} 2ⁿ` vectors `e ∈ {0,1}ⁿ` have `‖e − u‖² < (¼ − δ)n`,
  and every other `e ∈ {0,1}ⁿ` satisfies the conclusion of Theorem F), and the two specialisations
  `CJLOSS.Family.lagariasOdlyzko_of_family` and `CJLOSS.Family.cjloss_of_family`, whose statements
  are exactly those of `LagariasOdlyzko.almost_no_above_critical_density` and
  `CJLOSS.almost_no_above_critical_density`.
- `comparator.json`: the CJLOSS theorem checked by Comparator; `comparator-family.json`: Theorem F.

CJLOSS §5 (Proposition 5.1 and the remarks after it) already bounds the lattice points near a
shifted vector by `2ⁿ e^{n(α − ¼)}`, considers the shift `(β, …, β)`, and observes that `0.9408`
cannot be improved by polynomially many choices of the last row. Theorem F is the uniform version:
almost all weights, every real shift and scaling, one exceptional set of weights for all of them.

Lean `v4.35.0-rc4`, Mathlib `f0469b25`. Build with `lake exe cache get && lake build`.
`#print axioms` for `CJLOSS.almost_no_above_critical_density`,
`CJLOSS.Family.almost_no_above_critical_density`, `CJLOSS.Family.almost_no_all_shifts`,
`CJLOSS.Family.lagariasOdlyzko_of_family` and `CJLOSS.Family.cjloss_of_family` gives `propext`,
`Classical.choice`, `Quot.sound`.

Licence: Apache 2.0.
