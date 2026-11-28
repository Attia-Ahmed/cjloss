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
# Coster–Joux–LaMacchia–Odlyzko–Schnorr–Stern: sharpness of the improved low-density attack

Coster, Joux, LaMacchia, Odlyzko, Schnorr and Stern [CJLOSS92, §3] attack a subset-sum instance
`(a, s)`, `s = ∑ eᵢ aᵢ` with `e ∈ {0,1}ⁿ` of any weight, by finding a shortest vector of the lattice
`L′` spanned by `b_i = (u_i, N aᵢ)` (`u_i` the `i`-th unit vector) and `b′_{n+1} = (½, …, ½, N s)`.
It contains `ê′ = (e − ½, 0)`, with `‖ê′‖² = n/4` whatever the weight of `e` (the source writes
`‖ê′‖² ≤ ¼n`). Their Theorem 3.1
shows that for density `d = n / log₂ max aᵢ < 1/c₀′ = 0.9408…` a single call to a lattice oracle
"almost always" solves the instance, where
`c₀′ = 1.0628… = log₂ e · min_{u > 0} (u/4 + ln θ(e^{−u}))` [CJLOSS92, (3.8) ff.].

This file states the converse, "almost no", direction for the lattice itself: above density
`1/c₀′`, for almost every weight vector `a ∈ [1, B]ⁿ` with `B = ⌊2^{n/d}⌋`, *no* 0/1 vector `e`
(of any weight) and *no* choice of the scaling constant `N` makes `ê′` a shortest nonzero vector of
`L′`.

We work with `2L′ ⊆ ℤⁿ × ℤ`: scaling by 2 turns the basis into `(2u_i, N′ aᵢ)`,
`(1, …, 1, N′ s)` with `N′ = 2N`, and `ê′` into `(2e − 1, 0)`. Scaling does not change which
vectors are shortest. We allow every integer `N′`, which covers every positive integer
`N > ½√n` of CJLOSS.

Scope. CJLOSS's algorithm first ensures `|t − 2s| ≥ ½ max aᵢ` (`t = ∑ aᵢ`), splitting the instance
into two instances with `n − 1` weights if it fails [CJLOSS92, (3.4)–(3.6)]. The statement below is
about `L′(a, s)` for the original instance; it says nothing directly about the two derived ones.

*References:*
* [CJLOSS92] Coster, M. J., Joux, A., LaMacchia, B. A., Odlyzko, A. M., Schnorr, C.-P., and
  Stern, J. (1992). "Improved low-density subset sum algorithms." *Computational Complexity* 2.
  [doi:10.1007/BF01201999](https://doi.org/10.1007/BF01201999)
-/

@[expose] public section

namespace CJLOSS

/-- The basis of `2L′` [CJLOSS92, §3], as vectors in `ℤⁿ × ℤ`: `2b_i = (2u_i, N aᵢ)` for `i ≤ n`
and `2b′_{n+1} = (1, …, 1, N s)` (here `N` stands for CJLOSS's `2N`). -/
def basis {n : ℕ} (a : Fin n → ℤ) (N s : ℤ) : Fin n ⊕ Unit → (Fin n → ℤ) × ℤ
  | .inl i => (Pi.single i 2, N * a i)
  | .inr _ => (fun _ => 1, N * s)

/-- The lattice `2L′ ⊆ ℤⁿ × ℤ` spanned by `basis a N s`. -/
def lattice {n : ℕ} (a : Fin n → ℤ) (N s : ℤ) : Submodule ℤ ((Fin n → ℤ) × ℤ) :=
  Submodule.span ℤ (Set.range (basis a N s))

/-- The subset-sum target `s(a, e) = ∑ eᵢ aᵢ` [CJLOSS92, Thm 3.1]. -/
def target {n : ℕ} (a e : Fin n → ℤ) : ℤ := ∑ i, e i * a i

/-- The planted vector `2ê′ = (2e − 1, 0)` [CJLOSS92, §3]. It equals
`∑ eᵢ (2b_i) − 2b′_{n+1}`, so it lies in `lattice a N (target a e)`. -/
def planted {n : ℕ} (e : Fin n → ℤ) : (Fin n → ℤ) × ℤ := (fun i => 2 * e i - 1, 0)

/-- The squared Euclidean norm on `ℤⁿ × ℤ`. -/
def sqNorm {n : ℕ} (v : (Fin n → ℤ) × ℤ) : ℤ := (∑ i, v.1 i ^ 2) + v.2 ^ 2

/-- The planted vector is *a* shortest nonzero vector of `2L′(a, N, s(a, e))`: no nonzero
lattice vector is strictly shorter. Ties are allowed, so this is the weakest reading of "the
lattice oracle returns `ê′`" (CJLOSS's condition (3.1) asks that no `x̂ ∉ {0, ±ê′}` has
`‖x̂‖ ≤ ‖ê′‖`, which implies this). -/
def PlantedIsShortest {n : ℕ} (a : Fin n → ℤ) (N : ℤ) (e : Fin n → ℤ) : Prop :=
  ∀ w ∈ lattice a N (target a e), w ≠ 0 → sqNorm (planted e) ≤ sqNorm w

/-- The Jacobi theta function `θ(s) = ∑_{k ∈ ℤ} e^{-s k²}` (for `s > 0`). -/
noncomputable def theta (s : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-s * (k : ℝ) ^ 2)

/-- The constant `c₀′ = inf_{s > 0} (log₂ θ(s) + s · (1/4) / ln 2) = 1.0628…` of [CJLOSS92, §3]:
there `c₀′ = (log₂ e) · δ(u₀)` with `δ(u) = u/4 + ln θ(e^{−u})`, minimised at `u₀ = 1.8132…`;
CJLOSS use `2^{c₀′n}` as an upper bound for the number of lattice points in the ball of radius
`½√n`. By the saddle-point bound and its converse it is also
`lim (1/n) log₂ #{x ∈ ℤⁿ : ‖x‖² ≤ n/4}` (this limit is not stated in [CJLOSS92]). The critical
density is `1/c₀′ = 0.9408…`. -/
noncomputable def c₀' : ℝ :=
  ⨅ s : Set.Ioi (0 : ℝ), (Real.logb 2 (theta s) + s * (1 / 4) / Real.log 2)

/-- The sample space of the weights: `a ∈ [1, B]ⁿ` (CJLOSS: `0 < aᵢ ≤ A`). -/
def sampleBox (n B : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) B

open Classical in
/--
**The "almost no" direction for the CJLOSS lattice.**

For every density `d > 1/c₀′ = 0.9408…`, every `η > 0` and all large `n`, among the weight vectors
`a ∈ [1, B]ⁿ`, `B = ⌊2^{n/d}⌋`, at most a fraction `η` admit some scaling constant `N` and some
`e ∈ {0,1}ⁿ` for which the planted vector `(2e − 1, 0)` is a shortest nonzero vector of the lattice
`2L′(a, N, ∑ eᵢ aᵢ)`.
-/
theorem almost_no_above_critical_density (d : ℝ) (hd : 1 / c₀' < d) :
    ∀ η > 0, ∀ᶠ n in Filter.atTop,
      (((sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊).filter fun a =>
          ∃ N : ℤ, ∃ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧ PlantedIsShortest a N e).card : ℝ) ≤
        η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n := by
  sorry

end CJLOSS
