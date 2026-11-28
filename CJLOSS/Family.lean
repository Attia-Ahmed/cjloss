/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license.
Authors: Attia Ahmed
-/
module

public import Mathlib
public import CJLOSS.Solution

/-!
# The shift family of subset-sum lattices: proofs

Proof of `CJLOSS.Family.almost_no_above_critical_density` (Theorem F of `CJLOSS.FamilyChallenge`):
for every shift `u ∈ ℝⁿ`, every scaling `N ∈ ℝ` and every integer vector `e` with
`‖e − u‖² ≥ (ω − δ) n`, the planted vector `(e − u, 0)` of `L_u(a, N, ∑ eᵢ aᵢ)` has at least
`2 · 2^{(c(ω) − 1/d − ε) n}` strictly shorter nonzero vectors, for almost all `a ∈ [1, ⌊2^{n/d}⌋]ⁿ`.

The input is `PaperResults.hfam_of_leaves_omega` (the second-moment family of short relations at
radius `ω n`, from `CJLOSS.Solution`). Every relation `∑ yᵢ aᵢ = 0` gives the vector `(y, 0)` of
every member of the family, independently of `u`, `N` and the target; Chebyshev's inequality then
gives the exceptional set.

* `CJLOSS.Family.almost_no_above_critical_density`: Theorem F.
* `CJLOSS.Family.card_close_le`: for every `u ∈ ℝⁿ`, at most `e^{−2δn} 2ⁿ` vectors `e ∈ {0,1}ⁿ`
  have `‖e − u‖² < (1/4 − δ) n` (an exponential-moment bound with `cosh x ≤ e^{x²/2}`).
* `CJLOSS.Family.almost_no_all_shifts`: Theorem F′, all shifts at once for 0/1 vectors.
* `CJLOSS.Family.lagariasOdlyzko_of_family`, `CJLOSS.Family.cjloss_of_family`: the conclusions of
  `LagariasOdlyzko.almost_no_above_critical_density` (`u = 0`, `N = −1`, `ω = 1/2`) and
  `CJLOSS.almost_no_above_critical_density` (`u = (½, …, ½)`, `ω = 1/4`, scaled by 2), derived
  from Theorem F.

No `sorry`, no `axiom`, no `native_decide`.
-/

@[expose] public section

/-! ## The Challenge definitions (stated first, as in the Challenge) -/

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

/-! ## Proofs -/

open Finset

/-- The `0/1` vectors `{0,1}ⁿ ⊆ ℤⁿ`. -/
def zeroOneVectors (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => ({0, 1} : Finset ℤ)

/-- `e^{−2v²} + e^{−2(1−v)²} ≤ 2 e^{−1/2}`: with `t = v − ½` the left side is
`2 e^{−1/2 − 2t²} cosh 2t`, and `cosh x ≤ e^{x²/2}`. -/
theorem two_point_le (v : ℝ) :
    Real.exp (-2 * ((0 : ℤ) - v) ^ 2) + Real.exp (-2 * ((1 : ℤ) - v) ^ 2) ≤
      2 * Real.exp (-1 / 2) := by
  set t := v - 1 / 2
  have hc := Real.cosh_le_exp_half_sq (2 * t)
  rw [Real.cosh_eq] at hc
  have h1 : -2 * (((0 : ℤ) : ℝ) - v) ^ 2 = (-1 / 2 - 2 * t ^ 2) + -(2 * t) := by
    simp only [t]; push_cast; ring
  have h2 : -2 * (((1 : ℤ) : ℝ) - v) ^ 2 = (-1 / 2 - 2 * t ^ 2) + 2 * t := by
    simp only [t]; push_cast; ring
  have h3 : Real.exp (-1 / 2) = Real.exp (-1 / 2 - 2 * t ^ 2) * Real.exp ((2 * t) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, Real.exp_add, Real.exp_add]
  have hp := Real.exp_pos (-1 / 2 - 2 * t ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left hc hp.le]

/-- Few `0/1` vectors are close to any shift: for every `u ∈ ℝⁿ` and every `δ`, at most
`e^{−2δn} 2ⁿ` vectors `e ∈ {0,1}ⁿ` have `‖e − u‖² < (1/4 − δ) n`. (Exponential moment:
`∑_e e^{2(n/4 − δn − ‖e − u‖²)} ≤ e^{−2δn} 2ⁿ` by `two_point_le`.) -/
theorem card_close_le (n : ℕ) (u : Fin n → ℝ) (δ : ℝ) :
    (((zeroOneVectors n).filter fun e => ∑ i, ((e i : ℝ) - u i) ^ 2 < (1 / 4 - δ) * n).card : ℝ) ≤
      Real.exp (-2 * δ * n) * 2 ^ n := by
  set f : (Fin n → ℤ) → ℝ := fun e =>
    Real.exp (2 * ((1 / 4 - δ) * n)) * ∏ i, Real.exp (-2 * ((e i : ℝ) - u i) ^ 2) with hf
  have hf' : ∀ e, f e = Real.exp (2 * ((1 / 4 - δ) * n - ∑ i, ((e i : ℝ) - u i) ^ 2)) := by
    intro e
    rw [hf]; dsimp only
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [← Finset.mul_sum]; ring
  have hcard : (((zeroOneVectors n).filter fun e =>
      ∑ i, ((e i : ℝ) - u i) ^ 2 < (1 / 4 - δ) * n).card : ℝ) ≤ ∑ e ∈ zeroOneVectors n, f e := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    calc _ ≤ ∑ e ∈ (zeroOneVectors n).filter
          (fun e => ∑ i, ((e i : ℝ) - u i) ^ 2 < (1 / 4 - δ) * n), f e := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [Finset.mem_filter] at he
          rw [hf', Nat.cast_one]
          exact Real.one_le_exp (by linarith [he.2])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ => by rw [hf']; exact (Real.exp_pos _).le)
  refine hcard.trans ?_
  have hprod : ∑ e ∈ zeroOneVectors n, f e = Real.exp (2 * ((1 / 4 - δ) * n)) *
      ∏ i : Fin n, ∑ k ∈ ({0, 1} : Finset ℤ), Real.exp (-2 * ((k : ℝ) - u i) ^ 2) := by
    rw [hf, ← Finset.mul_sum, Finset.prod_univ_sum]
    rfl
  rw [hprod]
  have hpt : ∀ i : Fin n, ∑ k ∈ ({0, 1} : Finset ℤ), Real.exp (-2 * ((k : ℝ) - u i) ^ 2) ≤
      2 * Real.exp (-1 / 2) := by
    intro i
    rw [Finset.sum_pair (by decide)]
    exact two_point_le (u i)
  have hP : ∏ i : Fin n, ∑ k ∈ ({0, 1} : Finset ℤ), Real.exp (-2 * ((k : ℝ) - u i) ^ 2) ≤
      ∏ _i : Fin n, 2 * Real.exp (-1 / 2) :=
    Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (fun i _ => hpt i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hP
  have hE : Real.exp (2 * ((1 / 4 - δ) * n)) * Real.exp (-1 / 2) ^ n = Real.exp (-2 * δ * n) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  calc Real.exp (2 * ((1 / 4 - δ) * n)) *
        ∏ i : Fin n, ∑ k ∈ ({0, 1} : Finset ℤ), Real.exp (-2 * ((k : ℝ) - u i) ^ 2)
      ≤ Real.exp (2 * ((1 / 4 - δ) * n)) * (2 ^ n * Real.exp (-1 / 2) ^ n) :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = Real.exp (-2 * δ * n) * 2 ^ n := by rw [← hE]; ring

/-- The Challenge's `c(ω)` is `PaperResults.cOmega ω`. -/
theorem cOmega_eq (ω : ℝ) : cOmega ω = PaperResults.cOmega ω := rfl

/-- A relation `∑ yᵢ aᵢ = 0` gives the vector `(y, 0)` of `L_u(a, N, t)`, for all `u`, `N`, `t`. -/
theorem relation_mem_lattice {n : ℕ} (u : Fin n → ℝ) (N : ℝ) (a : Fin n → ℤ) (t : ℤ)
    (y : Fin n → ℤ) (hy : ∑ i, y i * a i = 0) :
    ((fun i => (y i : ℝ)), (0 : ℝ)) ∈ lattice u N a t := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim y (fun _ => 0), ?_⟩
  rw [Fintype.sum_sum_type]
  have hyR : ∑ i, (y i : ℝ) * a i = 0 := by exact_mod_cast hy
  ext j
  · simp [basis, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Sum.elim_inl, Sum.elim_inr, basis]
    simp only [zsmul_eq_mul, Int.cast_zero, zero_mul, sum_const_zero, add_zero]
    rw [show ∑ i, (y i : ℝ) * (N * a i) = N * ∑ i, (y i : ℝ) * a i by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, hyR, mul_zero]

/-- The planted vector lies in its lattice: `P_u(e) = ∑ eᵢ bᵢ − b_{n+1}`. -/
theorem planted_mem_lattice {n : ℕ} (u : Fin n → ℝ) (N : ℝ) (a e : Fin n → ℤ) :
    planted u e ∈ lattice u N a (target a e) := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim e (fun _ => -1), ?_⟩
  rw [Fintype.sum_sum_type]
  ext j
  · simp [basis, planted, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, sub_eq_add_neg]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Sum.elim_inl, Sum.elim_inr, basis,
      planted, target]
    simp only [zsmul_eq_mul, Finset.univ_unique, Finset.sum_singleton]
    push_cast
    have : ∑ i, (e i : ℝ) * (N * a i) = N * ∑ i, (e i : ℝ) * a i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]; ring

/-- Many strictly shorter nonzero vectors (`K > 0`) rule out a shortest planted vector. -/
theorem not_plantedIsShortest_of_manyShorter {n : ℕ} {K : ℝ} (hK : 0 < K) {u : Fin n → ℝ}
    {N : ℝ} {a e : Fin n → ℤ} (h : ManyShorter K u N a e) : ¬ PlantedIsShortest u N a e := by
  obtain ⟨S, hS, hSw⟩ := h
  have : 0 < S.card := by exact_mod_cast lt_of_lt_of_le hK hS
  obtain ⟨w, hw⟩ := Finset.card_pos.1 this
  obtain ⟨hwL, hw0, hwlt⟩ := hSw w hw
  intro hP
  exact absurd (hP w hwL hw0) (not_le.2 hwlt)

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
  classical
  have hc := PaperResults.cOmega_pos hω
  have hdpos : 0 < d := lt_trans (one_div_pos.2 hc) hd
  obtain ⟨δ, hδ, hδω, hfam⟩ :=
    PaperResults.hfam_of_leaves_omega PaperResults.latticeLLT ω d ε hω hω2 hc hd hε
  refine ⟨δ, hδ, hδω, fun η hη => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hfam (2 * d) (by positivity) η hη
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ ⌈2 * d⌉₊, fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn₁ : 2 * d ≤ (n : ℝ) := Nat.ceil_le.1 (le_of_max_le_right hn)
  set x : ℝ := (2 : ℝ) ^ ((n : ℝ) / (2 * d)) with hx
  have hx2 : (2 : ℝ) ≤ x := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (2 * d) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hsq : (2 : ℝ) ^ ((n : ℝ) / d) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
    push_cast
    ring
  have hlow : (2 : ℝ) ^ ((n : ℝ) / (2 * d)) ≤ (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) := by
    rw [← hx, hsq]
    have := Nat.lt_floor_add_one (x ^ 2)
    nlinarith
  have hup : (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) :=
    Nat.floor_le (by positivity)
  set B := ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ with hB
  obtain ⟨F, hF, μ, hμ, hsum, hvar⟩ := hN₀ n hn₀ B hlow hup
  have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hbox : sampleBox n B = PaperResults.loBox n B := rfl
  refine ⟨(sampleBox n B).filter fun a => (PaperResults.relCount F a : ℝ) < μ / 2,
    filter_subset _ _, ?_, ?_⟩
  · have hcheb := PaperResults.card_lt_half_mean_le (PaperResults.loBox n B)
      (fun a => (PaperResults.relCount F a : ℝ)) μ hμpos.le
      (by rw [PaperResults.card_loBox]; push_cast; exact hsum)
    rw [PaperResults.card_loBox] at hcheb
    push_cast at hcheb
    rw [hbox]
    have hμ2 : 0 < μ ^ 2 := by positivity
    have : (((PaperResults.loBox n B).filter
        (fun a => (PaperResults.relCount F a : ℝ) < μ / 2)).card : ℝ) * μ ^ 2 ≤
        (η * (B : ℝ) ^ n) * μ ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hμ2
  · intro a ha haE u N e he
    have hX : μ / 2 ≤ (PaperResults.relCount F a : ℝ) := by
      by_contra h
      exact haE (mem_filter.2 ⟨ha, not_le.1 h⟩)
    have hK : 0 < 2 * (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * (n : ℝ)) := by positivity
    have hM : ManyShorter (2 * (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * (n : ℝ))) u N a e := by
      let emb : (Fin n → ℤ) → (Fin n → ℝ) × ℝ := fun y => ((fun i => (y i : ℝ)), (0 : ℝ))
      have hinj : Function.Injective emb := by
        intro y z h
        funext i
        have := congrFun (congrArg Prod.fst h) i
        simp only [emb] at this
        exact_mod_cast this
      refine ⟨(F.filter fun y => ∑ i, y i * a i = 0).image emb, ?_, ?_⟩
      · rw [card_image_of_injective _ hinj]
        have : (PaperResults.relCount F a : ℝ) =
            ((F.filter fun y => ∑ i, y i * a i = 0).card : ℝ) := by
          simp only [PaperResults.relCount]
        rw [← this]
        rw [cOmega_eq] at hK ⊢
        linarith
      · intro w hw
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
        obtain ⟨hyF, hya⟩ := mem_filter.1 hy
        obtain ⟨hy0, -, hyn⟩ := hF y hyF
        refine ⟨relation_mem_lattice u N a _ y hya, fun h0 => hy0 (hinj (h0.trans ?_)), ?_⟩
        · simp only [emb, Int.cast_zero, Pi.zero_apply]; rfl
        · have hP : sqNorm (planted u e) = ∑ i, ((e i : ℝ) - u i) ^ 2 := by
            simp [sqNorm, planted]
          have hW : sqNorm (emb y) = ((∑ i, y i ^ 2 : ℤ) : ℝ) := by
            simp [sqNorm, emb]
          rw [hP, hW]
          linarith
    exact ⟨not_plantedIsShortest_of_manyShorter hK hM, hM⟩

open Classical in
/--
**Theorem F′: all shifts at once, balanced regime.**

Fix a density `d > 1/c(1/4) = 0.9408…` and `ε > 0`. There is `δ ∈ (0, 1/4)` such that for every
`η > 0` and all large `n` there is a set `E` of at most `η Bⁿ` weight vectors `a ∈ [1, B]ⁿ`,
`B = ⌊2^{n/d}⌋`, such that for every `a ∉ E`, every shift `u ∈ ℝⁿ` (which may depend on `a`
and is fixed before `e`) and every `N ∈ ℝ`: the set
`C_u = {e ∈ {0,1}ⁿ : ‖e − u‖² < (1/4 − δ) n}` has at most `e^{−2δn} 2ⁿ` elements;
every `e ∈ {0,1}ⁿ` outside `C_u` satisfies (i) and (ii) of Theorem F; hence at most
`e^{−2δn} 2ⁿ` vectors `e ∈ {0,1}ⁿ` make the planted vector shortest or have fewer than
`2 · 2^{(c(1/4) − 1/d − ε) n}` strictly shorter nonzero vectors.
-/
theorem almost_no_all_shifts (d ε : ℝ) (hd : 1 / cOmega (1 / 4) < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ η > 0, ∀ᶠ n in Filter.atTop,
      ∃ E ⊆ sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊,
        (E.card : ℝ) ≤ η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n ∧
        ∀ a ∈ sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊, a ∉ E → ∀ (u : Fin n → ℝ) (N : ℝ),
          (((zeroOneVectors n).filter fun e =>
              ∑ i, ((e i : ℝ) - u i) ^ 2 < (1 / 4 - δ) * n).card : ℝ) ≤
              Real.exp (-2 * δ * n) * 2 ^ n ∧
          (∀ e ∈ zeroOneVectors n, (1 / 4 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℝ) - u i) ^ 2 →
            ¬ PlantedIsShortest u N a e ∧
              ManyShorter (2 * (2 : ℝ) ^ ((cOmega (1 / 4) - 1 / d - ε) * (n : ℝ))) u N a e) ∧
          (((zeroOneVectors n).filter fun e => PlantedIsShortest u N a e ∨
              ¬ ManyShorter (2 * (2 : ℝ) ^ ((cOmega (1 / 4) - 1 / d - ε) * (n : ℝ))) u N a e).card :
                ℝ) ≤ Real.exp (-2 * δ * n) * 2 ^ n := by
  obtain ⟨δ, hδ, hδω, hF⟩ :=
    almost_no_above_critical_density (1 / 4) d ε (by norm_num) (by norm_num) hd hε
  refine ⟨δ, hδ, hδω, fun η hη => ?_⟩
  filter_upwards [hF η hη] with n hn
  obtain ⟨E, hE, hcard, hgood⟩ := hn
  refine ⟨E, hE, hcard, fun a ha haE u N => ⟨card_close_le n u δ,
    fun e _ he => hgood a ha haE u N e he, le_trans ?_ (card_close_le n u δ)⟩⟩
  exact_mod_cast card_le_card fun e he => by
    rw [mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    by_contra hc
    obtain ⟨h1, h2⟩ := hgood a ha haE u N e (not_lt.1 hc)
    rcases he.2 with h | h
    exacts [h1 h, h h2]

/-! ## The Lagarias–Odlyzko and CJLOSS theorems as members of the family -/

/-- The map `ℤⁿ × ℤ → ℝⁿ × ℝ`, `v ↦ c v`. -/
noncomputable def scaleL (n : ℕ) (c : ℝ) : ((Fin n → ℤ) × ℤ) →ₗ[ℤ] ((Fin n → ℝ) × ℝ) where
  toFun v := (fun i => c * v.1 i, c * v.2)
  map_add' v w := by ext <;> simp [mul_add]
  map_smul' k v := by ext <;> simp [zsmul_eq_mul] <;> ring

/-- `‖c v‖² = c² ‖v‖²`. -/
theorem sqNorm_scaleL {n : ℕ} (c : ℝ) (v : (Fin n → ℤ) × ℤ) :
    sqNorm (scaleL n c v) = c ^ 2 * (((∑ i, v.1 i ^ 2) + v.2 ^ 2 : ℤ) : ℝ) := by
  simp only [sqNorm, scaleL, LinearMap.coe_mk, AddHom.coe_mk]
  push_cast
  rw [mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

/-- `L_0(a, −1, M)` is the image of the Lagarias–Odlyzko lattice `L(a, M)`. -/
theorem lattice_le_map_lagariasOdlyzko {n : ℕ} (a : Fin n → ℤ) (M : ℤ) :
    lattice 0 (-1) a M ≤ (LagariasOdlyzko.lattice a M).map (scaleL n 1) := by
  rw [lattice, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rcases j with i | _
  · refine ⟨LagariasOdlyzko.basis a M (.inl i), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    ext k
    · by_cases h : k = i
      · subst h; simp [scaleL, basis, LagariasOdlyzko.basis]
      · simp [scaleL, basis, LagariasOdlyzko.basis, Pi.single_apply, h]
    · simp [scaleL, basis, LagariasOdlyzko.basis]
  · refine ⟨-LagariasOdlyzko.basis a M (.inr ()), neg_mem (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
    ext k <;> simp [scaleL, basis, LagariasOdlyzko.basis]

/-- `L_{(½,…,½)}(a, N/2, s)` is the image of CJLOSS's `2L′(a, N, s)` under `v ↦ v/2`. -/
theorem lattice_le_map_cjloss {n : ℕ} (a : Fin n → ℤ) (N s : ℤ) :
    lattice (fun _ => 1 / 2) ((N : ℝ) / 2) a s ≤ (CJLOSS.lattice a N s).map (scaleL n (1 / 2)) := by
  rw [lattice, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rcases j with i | _
  · refine ⟨CJLOSS.basis a N s (.inl i), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    ext k
    · by_cases h : k = i
      · subst h; simp [scaleL, basis, CJLOSS.basis]
      · simp [scaleL, basis, CJLOSS.basis, Pi.single_apply, h]
    · simp [scaleL, basis, CJLOSS.basis]; ring
  · refine ⟨CJLOSS.basis a N s (.inr ()), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    ext k
    · simp [scaleL, basis, CJLOSS.basis]
    · simp [scaleL, basis, CJLOSS.basis]; ring

open Classical in
/-- Corollary (LO): `u = 0`, `N = −1`, `ω = 1/2` give the conclusion of
`LagariasOdlyzko.almost_no_above_critical_density`. -/
theorem lagariasOdlyzko_of_family (d : ℝ) (hd : 1 / LagariasOdlyzko.c₀ < d) :
    ∃ δ > 0, ∀ η > 0, ∀ᶠ n in Filter.atTop,
      (((LagariasOdlyzko.sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊).filter fun a =>
          ∃ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧ (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, (e i : ℝ) ∧
            LagariasOdlyzko.PlantedIsShortest a e).card : ℝ) ≤
        η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n := by
  obtain ⟨δ, hδ, -, hF⟩ :=
    almost_no_above_critical_density (1 / 2) d 1 (by norm_num) le_rfl hd one_pos
  refine ⟨δ, hδ, fun η hη => ?_⟩
  filter_upwards [hF η hη] with n hn
  obtain ⟨E, -, hcard, hgood⟩ := hn
  refine le_trans ?_ hcard
  exact_mod_cast card_le_card fun a ha => by
    obtain ⟨haB, e, he, hw, hP⟩ := mem_filter.1 ha
    by_contra haE
    have hee : ∀ i, ((e i : ℝ) - (0 : Fin n → ℝ) i) ^ 2 = e i := fun i => by
      rcases he i with h | h <;> simp [h]
    have hw' : (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℝ) - (0 : Fin n → ℝ) i) ^ 2 := by
      simp only [hee]; exact_mod_cast hw
    refine (hgood a haB haE 0 (-1) e hw').1 fun w hwL hw0 => ?_
    obtain ⟨v, hv, rfl⟩ := lattice_le_map_lagariasOdlyzko a _ hwL
    have hv0 : v ≠ 0 := by rintro rfl; exact hw0 (map_zero _)
    have hle := hP v hv hv0
    have hpl : planted 0 e = scaleL n 1 ((e, 0) : (Fin n → ℤ) × ℤ) := by
      ext i <;> simp [planted, scaleL]
    rw [hpl, sqNorm_scaleL, sqNorm_scaleL]
    have : ((LagariasOdlyzko.sqNorm ((e, 0) : (Fin n → ℤ) × ℤ) : ℤ) : ℝ) ≤
        (LagariasOdlyzko.sqNorm v : ℝ) := by exact_mod_cast hle
    exact mul_le_mul_of_nonneg_left this (by positivity)

open Classical in
/-- Corollary (CJLOSS): `u = (½, …, ½)`, `ω = 1/4`, scaled by 2, give the conclusion of
`CJLOSS.almost_no_above_critical_density`. -/
theorem cjloss_of_family (d : ℝ) (hd : 1 / CJLOSS.c₀' < d) :
    ∀ η > 0, ∀ᶠ n in Filter.atTop,
      (((CJLOSS.sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊).filter fun a =>
          ∃ N : ℤ, ∃ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧
            CJLOSS.PlantedIsShortest a N e).card : ℝ) ≤
        η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n := by
  obtain ⟨δ, hδ, -, hF⟩ :=
    almost_no_above_critical_density (1 / 4) d 1 (by norm_num) (by norm_num) hd one_pos
  intro η hη
  filter_upwards [hF η hη] with n hn
  obtain ⟨E, -, hcard, hgood⟩ := hn
  refine le_trans ?_ hcard
  exact_mod_cast card_le_card fun a ha => by
    obtain ⟨haB, N, e, he, hP⟩ := mem_filter.1 ha
    by_contra haE
    have hee : ∀ i, ((e i : ℝ) - (fun _ => (1 / 2 : ℝ)) i) ^ 2 = 1 / 4 := fun i => by
      rcases he i with h | h <;> simp [h] <;> norm_num
    have hw' : (1 / 4 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℝ) - (fun _ => (1 / 2 : ℝ)) i) ^ 2 := by
      simp only [hee, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [n.cast_nonneg (α := ℝ)]
    refine (hgood a haB haE (fun _ => 1 / 2) ((N : ℝ) / 2) e hw').1 fun w hwL hw0 => ?_
    obtain ⟨v, hv, rfl⟩ := lattice_le_map_cjloss a N _ hwL
    have hv0 : v ≠ 0 := by rintro rfl; exact hw0 (map_zero _)
    have hle := hP v hv hv0
    have hpl : planted (fun _ => 1 / 2) e = scaleL n (1 / 2) (CJLOSS.planted e) := by
      ext i
      · simp [planted, scaleL, CJLOSS.planted]; ring
      · simp [planted, scaleL, CJLOSS.planted]
    rw [hpl, sqNorm_scaleL, sqNorm_scaleL]
    have : ((CJLOSS.sqNorm (CJLOSS.planted e) : ℤ) : ℝ) ≤ (CJLOSS.sqNorm v : ℝ) := by
      exact_mod_cast hle
    exact mul_le_mul_of_nonneg_left this (by positivity)

/-- Theorem F at `ω = 1/4`, `d = 1/c(1/4) + 1`, `ε = 1`: the hypotheses can be met. -/
example : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ η > 0, ∀ᶠ n in Filter.atTop,
      ∃ E ⊆ sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / (1 / cOmega (1 / 4) + 1))⌋₊,
        (E.card : ℝ) ≤ η * (⌊(2 : ℝ) ^ ((n : ℝ) / (1 / cOmega (1 / 4) + 1))⌋₊ : ℝ) ^ n ∧
        ∀ a ∈ sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / (1 / cOmega (1 / 4) + 1))⌋₊, a ∉ E →
          ∀ (u : Fin n → ℝ) (N : ℝ) (e : Fin n → ℤ),
            (1 / 4 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℝ) - u i) ^ 2 →
              ¬ PlantedIsShortest u N a e ∧
                ManyShorter (2 * (2 : ℝ) ^ ((cOmega (1 / 4) - 1 / (1 / cOmega (1 / 4) + 1) - 1) *
                  (n : ℝ))) u N a e :=
  almost_no_above_critical_density (1 / 4) _ 1 (by norm_num) (by norm_num) (by linarith) one_pos

end CJLOSS.Family
