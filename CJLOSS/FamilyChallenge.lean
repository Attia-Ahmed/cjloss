/-
Copyright 2026 Attia Ahmed.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# The shift family of subset-sum lattices: one "almost no" theorem

Lagarias–Odlyzko [LO85, (2.4)] and Coster–Joux–LaMacchia–Odlyzko–Schnorr–Stern [CJLOSS92, §3]
attack a subset-sum instance `(a, t)`, `t = ∑ eᵢ aᵢ`, by looking for a planted vector in a lattice
of the following shape. For a shift `u ∈ ℝⁿ`, a scaling constant `N ∈ ℝ` and `t ∈ ℤ`, let
`L_u(a, N, t) ⊆ ℝⁿ × ℝ` be the `ℤ`-span of `b_i = (u_i, N aᵢ)` (`u_i` the `i`-th unit vector)
and `b_{n+1} = (u, N t)`. For real `u` and `N` this is a subgroup of `ℝⁿ × ℝ` that need not be
discrete; for `u = 0` or `u = (½, …, ½)` and integer `N` it is the usual lattice. It contains the
planted vector `P_u(e) = (e − u, 0) = ∑ eᵢ bᵢ − b_{n+1}`.
Lagarias–Odlyzko is `u = 0` (with `N = −1`), CJLOSS's `L′` is `u = (½, …, ½)`.

Every integer relation `∑ yᵢ aᵢ = 0` gives the vector `(y, 0)` of every member of the family. This
file states that, above the critical density `1/c(ω)`, for almost every weight vector
`a ∈ [1, B]ⁿ`, `B = ⌊2^{n/d}⌋`, there are so many short relations that for *every* shift `u`, every
`N` and every integer vector `e` with `‖e − u‖² ≥ (ω − δ)n`, the planted vector is not a shortest
nonzero vector, and indeed at least `2 · 2^{(c(ω) − 1/d − ε)n}` nonzero vectors of the span are
strictly shorter. The shift `u` may depend on `a`, but is fixed before `e`. Here
`c(ω) = inf_{s > 0} (log₂ θ(s) + s ω / ln 2)` with the unshifted theta function
`θ(s) = ∑_{k ∈ ℤ} e^{−s k²}`; `c(1/2) = 1.5472…` is LO's `c₀` and `c(1/4) = 1.0628…` is CJLOSS's
`c₀′`. The exceptional set of weights does not depend on `u`, `N` or `e`.

*References:*
* [LO85] Lagarias, J. C., and Odlyzko, A. M. (1985). "Solving low-density subset sum problems."
  *Journal of the ACM* 32(1). [doi:10.1145/2455.2461](https://doi.org/10.1145/2455.2461)
* [CJLOSS92] Coster, M. J., Joux, A., LaMacchia, B. A., Odlyzko, A. M., Schnorr, C.-P., and
  Stern, J. (1992). "Improved low-density subset sum algorithms." *Computational Complexity* 2.
  [doi:10.1007/BF01201999](https://doi.org/10.1007/BF01201999)
-/

@[expose] public section

namespace CJLOSS.Family

/-- The basis of `L_u(a, N, t)`, as vectors in `ℝⁿ × ℝ`: `b_i = (u_i, N aᵢ)` for `i ≤ n`
(`u_i` the `i`-th unit vector) and `b_{n+1} = (u, N t)`. -/
noncomputable def basis {n : ℕ} (u : Fin n → ℝ) (N : ℝ) (a : Fin n → ℤ) (t : ℤ) :
    Fin n ⊕ Unit → (Fin n → ℝ) × ℝ
  | .inl i => (Pi.single i 1, N * a i)
  | .inr _ => (u, N * t)

/-- The subgroup `L_u(a, N, t) ⊆ ℝⁿ × ℝ`: the `ℤ`-span of `basis u N a t` (a lattice when it is
discrete, e.g. for rational `u` and `N`). -/
noncomputable def lattice {n : ℕ} (u : Fin n → ℝ) (N : ℝ) (a : Fin n → ℤ) (t : ℤ) :
    Submodule ℤ ((Fin n → ℝ) × ℝ) :=
  Submodule.span ℤ (Set.range (basis u N a t))

/-- The subset-sum target `t(a, e) = ∑ eᵢ aᵢ`. -/
def target {n : ℕ} (a e : Fin n → ℤ) : ℤ := ∑ i, e i * a i

/-- The planted vector `P_u(e) = (e − u, 0)`. It equals `∑ eᵢ bᵢ − b_{n+1}`, so it lies in
`lattice u N a (target a e)`. -/
noncomputable def planted {n : ℕ} (u : Fin n → ℝ) (e : Fin n → ℤ) : (Fin n → ℝ) × ℝ :=
  (fun i => (e i : ℝ) - u i, 0)

/-- The squared Euclidean norm on `ℝⁿ × ℝ`. -/
noncomputable def sqNorm {n : ℕ} (v : (Fin n → ℝ) × ℝ) : ℝ := (∑ i, v.1 i ^ 2) + v.2 ^ 2

/-- The planted vector is *a* shortest nonzero vector of `L_u(a, N, t(a, e))`: no nonzero vector
of the span is strictly shorter. Ties are allowed, as in the Lagarias–Odlyzko and CJLOSS
statements. -/
def PlantedIsShortest {n : ℕ} (u : Fin n → ℝ) (N : ℝ) (a e : Fin n → ℤ) : Prop :=
  ∀ w ∈ lattice u N a (target a e), w ≠ 0 → sqNorm (planted u e) ≤ sqNorm w

/-- At least `K` distinct nonzero vectors of the span `L_u(a, N, t(a, e))` are strictly shorter
than the planted vector. (Stated with a finite set of witnesses, so it makes sense even when the
span is not discrete.) -/
def ManyShorter {n : ℕ} (K : ℝ) (u : Fin n → ℝ) (N : ℝ) (a e : Fin n → ℤ) : Prop :=
  ∃ S : Finset ((Fin n → ℝ) × ℝ), K ≤ S.card ∧
    ∀ w ∈ S, w ∈ lattice u N a (target a e) ∧ w ≠ 0 ∧ sqNorm w < sqNorm (planted u e)

/-- The Jacobi theta function `θ(s) = ∑_{k ∈ ℤ} e^{-s k²}` (for `s > 0`). -/
noncomputable def theta (s : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-s * (k : ℝ) ^ 2)

/-- The constant `c(ω) = inf_{s > 0} (log₂ θ(s) + s ω / ln 2)`. `c(1/2) = 1.5472…` is the `c₀` of
[LO85, (5.1)] and `c(1/4) = 1.0628…` is the `c₀′` of [CJLOSS92, §3]. -/
noncomputable def cOmega (ω : ℝ) : ℝ :=
  ⨅ s : Set.Ioi (0 : ℝ), (Real.logb 2 (theta s) + s * ω / Real.log 2)

/-- The sample space of the weights: `a ∈ [1, B]ⁿ`. -/
def sampleBox (n B : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) B

/--
**Theorem F: "almost no" for the whole shift family.**

Fix `ω ∈ (0, 1/2]`, a density `d > 1/c(ω)` and `ε > 0`. There is `δ ∈ (0, ω)` such that for every
`η > 0` and all large `n`, with `B = ⌊2^{n/d}⌋`, there is a set `E ⊆ [1, B]ⁿ` of at most `η Bⁿ`
weight vectors such that for every `a ∈ [1, B]ⁿ` outside `E`, every shift `u ∈ ℝⁿ`, every `N ∈ ℝ`
and every `e ∈ ℤⁿ` with `‖e − u‖² ≥ (ω − δ) n`:
(i) the planted vector `(e − u, 0)` is not a shortest nonzero vector of `L_u(a, N, ∑ eᵢ aᵢ)`, and
(ii) at least `2 · 2^{(c(ω) − 1/d − ε) n}` distinct nonzero vectors of that `ℤ`-span are strictly
shorter than it.
-/
theorem almost_no_above_critical_density (ω d ε : ℝ) (hω : 0 < ω) (hω2 : ω ≤ 1 / 2)
    (hd : 1 / cOmega ω < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ω ∧ ∀ η > 0, ∀ᶠ n in Filter.atTop,
      ∃ E ⊆ sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊,
        (E.card : ℝ) ≤ η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n ∧
        ∀ a ∈ sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊, a ∉ E →
          ∀ (u : Fin n → ℝ) (N : ℝ) (e : Fin n → ℤ),
            (ω - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℝ) - u i) ^ 2 →
              ¬ PlantedIsShortest u N a e ∧
                ManyShorter (2 * (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * (n : ℝ))) u N a e := by
  sorry

end CJLOSS.Family
