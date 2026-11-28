/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license.
Authors: Attia Ahmed
-/
module

public import Mathlib
public import LagariasOdlyzko.Solution

/-!
# Sharpness of the CJLOSS improved low-density attack

Coster, Joux, LaMacchia, Odlyzko, Schnorr and Stern (Comput. Complexity 2, 1992, Thm 3.1) show that
a lattice oracle almost always solves subset sum below density `1/c₀′ = 0.9408…`, using the lattice
`L′` with the row `(½, …, ½, N s)`. This file proves the converse for the lattice: above `1/c₀′`,
for almost all weights, the planted vector `(e − ½, 0)` is not a shortest vector of `L′`, for any
0/1 vector `e` and any `N`.

The proof reuses the second-moment machinery of `LagariasOdlyzko.Solution` (the local limit
theorem `PaperResults.latticeLLT`, the type-class counts and the pair estimates), run at the
radius `ω = 1/4` instead of `1/2`:

* `PaperResults.hfam_of_leaves_omega`: the second-moment family at a general radius `ω ≤ 1/2`.
* `PaperResults.theorem1'`: for `d > 1/c(1/4)`, w.h.p. over `a ∈ [1, B]ⁿ`, there is a nonzero
  integer relation `∑ yᵢ aᵢ = 0` with `∑ yᵢ = 0` and `4 ∑ yᵢ² < n`.
* `CJLOSS.almost_no_above_critical_density`: the Challenge statement.

No `sorry`, no `axiom`, no `native_decide`.
-/

@[expose] public section

/-! ## The Challenge definitions (stated first, as in the Challenge) -/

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

end CJLOSS

open Finset

namespace PaperResults

section HfamOmega

open Real

/-- `c(ω) > 0` for every `ω > 0` (as `loC0_pos` for `ω = 1/2`). -/
theorem cOmega_pos {ω : ℝ} (hω : 0 < ω) : 0 < cOmega ω := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have key : ∀ s : Set.Ioi (0 : ℝ), min 1 (ω / 2) ≤ fOmega ω s := by
    rintro ⟨s, hs⟩
    rw [Set.mem_Ioi] at hs
    simp only [fOmega]
    have hθ1 := one_le_theta hs
    have hlogb0 : 0 ≤ Real.logb 2 (theta s) := Real.logb_nonneg (by norm_num) hθ1
    have hlin : 0 ≤ s * ω / Real.log 2 := by positivity
    by_cases h : s ≤ 1 / 2
    · have hI : Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by
        ext k; simp only [mem_Icc, mem_insert, mem_singleton]; omega
      have hK1 : thetaK s 1 = Real.exp (-s * ((-1 : ℤ) : ℝ) ^ 2) +
          (Real.exp (-s * ((0 : ℤ) : ℝ) ^ 2) + Real.exp (-s * ((1 : ℤ) : ℝ) ^ 2)) := by
        rw [thetaK, hI, sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have he := Real.add_one_le_exp (-s)
      have hθ2 : 2 ≤ theta s := by
        refine le_trans ?_ (thetaK_le_theta hs 1)
        rw [hK1]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]; norm_num
        linarith
      have : 1 ≤ Real.logb 2 (theta s) := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hθ2
      linarith [min_le_left 1 (ω / 2)]
    · push Not at h
      have : ω / 2 ≤ s * ω / Real.log 2 := by
        rw [le_div_iff₀ hl2]; nlinarith
      linarith [min_le_right 1 (ω / 2)]
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  have h := le_ciInf key
  have hm : 0 < min 1 (ω / 2) := lt_min one_pos (by linarith)
  have e : cOmega ω = ⨅ s : Set.Ioi (0 : ℝ), fOmega ω s := rfl
  rw [e]; linarith

/-- `exists_params` for a general radius `ω`. -/
theorem exists_params_omega (ω d ε : ℝ) (hω : 0 < ω) (hc0 : 0 < cOmega ω)
    (hd : 1 / cOmega ω < d) (hε : 0 < ε) :
    0 < d ∧ ∃ ε₁ > 0, 3 * ε₁ ≤ ε ∧ 0 < cOmega ω - 2 * ε₁ - 1 / d ∧
      ∃ s > 0, ∃ K : ℕ, 1 ≤ K ∧ qK s K < ω ∧
        Real.log 2 * (cOmega ω - ε₁) ≤ Real.log (thetaK s K) + s * qK s K := by
  have hdpos : 0 < d := lt_trans (by positivity) hd
  have hgap : 1 / d < cOmega ω := by
    rw [div_lt_iff₀ hc0] at hd
    rw [div_lt_iff₀ hdpos]; linarith [mul_comm d (cOmega ω)]
  refine ⟨hdpos, ?_⟩
  set ε₁ : ℝ := min (ε / 3) ((cOmega ω - 1 / d) / 3) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by linarith) (by linarith)
  have hε₁a : ε₁ ≤ ε / 3 := min_le_left _ _
  have hε₁b : ε₁ ≤ (cOmega ω - 1 / d) / 3 := min_le_right _ _
  have hd' : 0 < 1 / d := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨ε₁, hε₁pos, by linarith, by linarith, ?_⟩
  obtain ⟨s, hs, K, hqK, hH⟩ :=
    exists_saddle hω (ε := Real.log 2 * ε₁) (by positivity)
  have hH' : Real.log 2 * (cOmega ω - ε₁) ≤ Real.log (thetaK s K) + s * qK s K := by
    rw [mul_sub]; exact hH
  refine ⟨s, hs, K, ?_, hqK, hH'⟩
  by_contra hK0
  have hK0 : K = 0 := by omega
  subst hK0
  have ht : thetaK s 0 = 1 := by simp [thetaK]
  have hq : qK s 0 = 0 := by simp [qK, momK]
  rw [ht, hq, Real.log_one] at hH'
  have : 0 < cOmega ω - ε₁ := by linarith
  nlinarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- `hfam_of_leaves` with the radius `1/2` replaced by any `ω ∈ (0, 1/2]` and `c₀` by `c(ω)`:
`δ = (ω - Q_K(s))/2` and `F = typeClass n K (roundCnt s K n)`. -/
theorem hfam_of_leaves_omega (hLLT : LatticeLLT) (ω d ε : ℝ) (hω : 0 < ω) (hω2 : ω ≤ 1 / 2)
    (hc0 : 0 < cOmega ω) (hd : 1 / cOmega ω < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ω ∧
    ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      ∃ F : Finset (Fin n → ℤ),
        (∀ y ∈ F, y ≠ 0 ∧ ∑ i, y i = 0 ∧ ((∑ i, y i ^ 2 : ℤ) : ℝ) < (ω - δ) * n) ∧
        ∃ μ : ℝ, 4 * (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * n) ≤ μ ∧
          ∑ a ∈ loBox n B, (relCount F a : ℝ) = μ * (B : ℝ) ^ n ∧
          4 * (∑ a ∈ loBox n B, (relCount F a : ℝ) ^ 2 - μ ^ 2 * (B : ℝ) ^ n) ≤
            η * μ ^ 2 * (B : ℝ) ^ n := by
  obtain ⟨hdpos, ε₁, hε₁, hε₁ε, hα, s, hs, K, hK, hqK, hH⟩ := exists_params_omega ω d ε hω hc0 hd hε
  have hq0 := qK_nonneg s K
  refine ⟨(ω - qK s K) / 2, by linarith, by linarith, ?_⟩
  intro D hD η hη
  have hdne : d ≠ 0 := hdpos.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- constants
  set x : ℝ := min η 1 / 12 with hxdef
  have hx : 0 < x := div_pos (lt_min hη one_pos) (by norm_num)
  have hx1 : x ≤ 1 / 12 := by
    have := min_le_right η 1; simp only [hxdef]; linarith
  have hxη : 12 * x ≤ η := by
    have := min_le_left η 1; simp only [hxdef]; linarith
  set π₁ : ℝ := gibbs s K 1 with hπ₁
  have hπ₁pos : 0 < π₁ := gibbs_pos s K 1
  set σ : ℝ := π₁ / 2 with hσ
  have hσpos : 0 < σ := by positivity
  set A : ℝ := (2 * (K : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 with hA
  have hApos : 0 < A := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  set x₁ : ℝ := x / 4 with hx₁
  have hx₁0 : 0 ≤ x₁ := by positivity
  have hx₁1 : x₁ ≤ 1 := by linarith
  obtain ⟨C₁, N₁, hN1⟩ := relN1_ge hLLT s K hK hσpos
  obtain ⟨ξ₀, hξ₀, C₂, N₂, hN2⟩ := relN2_le hLLT s hs K hK
  set ξ : ℝ := min ξ₀ (σ * x₁ / (2 * A)) with hξdef
  have hξ : 0 < ξ := lt_min hξ₀ (by positivity)
  obtain ⟨Nc, hNc⟩ := card_typeClass_ge s hs K (Real.log 2 * ε₁) (by positivity)
  obtain ⟨Na, hNa⟩ := card_atypical_le s hs K ξ hξ
  obtain ⟨Nr1, hNr1⟩ := eventually_rpow_third_le C₁ (x / 16) (by positivity)
  obtain ⟨Nr2, hNr2⟩ := eventually_rpow_third_le C₂ (x / 16) (by positivity)
  obtain ⟨NB, hNB⟩ := eventually_mul_le_two_rpow (1 / D) (by positivity) 1
  set α : ℝ := cOmega ω - 2 * ε₁ - 1 / d with hαdef
  obtain ⟨Nα, hNα⟩ := eventually_mul_le_two_rpow α hα (4 / x)
  obtain ⟨Nε, hNε⟩ := eventually_mul_le_two_rpow (ε / 3) (by positivity) 8
  refine ⟨N₁ + N₂ + Nc + Na + Nr1 + Nr2 + NB + Nα + Nε + 2 + ⌈2 / π₁⌉₊ + ⌈2 / x⌉₊,
    fun n hn B hB1 hB2 => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hnπ : 2 / π₁ ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / π₁⌉₊ ≤ n by omega))
  have hnx : 2 / x ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / x⌉₊ ≤ n by omega))
  have hπn : 2 ≤ π₁ * n := by rw [div_le_iff₀ hπ₁pos] at hnπ; linarith
  have hxn : 2 ≤ x * n := by rw [div_le_iff₀ hx] at hnx; linarith
  -- the type class
  set c : ℤ → ℕ := roundCnt s K n with hcdef
  set F : Finset (Fin n → ℤ) := typeClass n K c with hFdef
  obtain ⟨-, hSq, hlow⟩ := roundCnt_spec s K n
  have hcsym : ∀ k, c (-k) = c k := roundCnt_neg s K n
  have h1mem : (1 : ℤ) ∈ Icc (-(K : ℤ)) K := by simp only [mem_Icc]; constructor <;> omega
  have hc1 : σ * n ≤ (c 1 : ℝ) := by have := hlow 1 h1mem; simp only [hσ]; linarith
  have hc1one : 1 ≤ c 1 := by
    have : (1 : ℝ) ≤ c 1 := by simp only [hσ] at hc1; linarith
    exact_mod_cast this
  set Sn : ℝ := typeSq s K n with hSndef
  have hSneq : Sn = ∑ k ∈ Icc (-(K : ℤ)) K, (c k : ℝ) * (k : ℝ) ^ 2 := rfl
  have hSnle : Sn ≤ n / 2 := by
    have := mul_le_mul_of_nonneg_left hqK.le hnpos.le
    have := mul_le_mul_of_nonneg_left hω2 hnpos.le
    linarith
  have hSnge : (c 1 : ℝ) ≤ Sn := by
    rw [hSneq]
    calc (c 1 : ℝ) = (c 1 : ℝ) * ((1 : ℤ) : ℝ) ^ 2 := by simp
      _ ≤ _ := single_le_sum (f := fun k : ℤ => (c k : ℝ) * (k : ℝ) ^ 2)
          (fun k _ => by positivity) h1mem
  have hSnpos : 0 < Sn := by have := mul_pos hσpos hnpos; linarith
  have hFspec := fun y (hy : y ∈ F) => typeClass_spec n K c hcsym y hy
  set g : ℝ := 1 / √(2 * π * (Sn / 12)) with hgdef
  have hgpos : 0 < g := by rw [hgdef]; positivity
  have hg2 : 3 / n ≤ g ^ 2 := by
    have h3 : (1 / √(2 * π * (Sn / 12))) ^ 2 = 1 / (2 * π * (Sn / 12)) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hgdef, h3, div_le_div_iff₀ hnpos (by positivity)]
    have := mul_le_mul Real.pi_le_four hSnle hSnpos.le (by norm_num)
    linarith
  have hg1n : 1 / n ≤ g := by
    by_contra hlt
    push Not at hlt
    have h1 : g * g < (1 / n) * (1 / n) := mul_self_lt_mul_self hgpos.le hlt
    have h2 : (1 / (n : ℝ)) * (1 / n) ≤ 3 / n := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hnpos]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 3 * n by linarith) hnpos.le
      linarith
    have : g ^ 2 = g * g := sq g
    linarith
  -- the box
  have hBn : n ≤ B := by
    have h := hNB n (by omega)
    have e : (1 / D) * (n : ℝ) = n / D := by ring
    rw [e, one_mul] at h
    exact_mod_cast h.trans hB1
  have hBpos : (0 : ℝ) < B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    linarith
  set b : ℝ := (B : ℝ) ^ (n - 2) with hbdef
  have hb : 0 < b := pow_pos hBpos _
  have hB1' : (B : ℝ) ^ (n - 1) = b * B := by rw [hbdef, ← pow_succ]; congr 1; omega
  have hBn' : (B : ℝ) ^ n = b * B ^ 2 := by rw [hbdef, ← pow_add]; congr 1; omega
  set V : ℝ := (B : ℝ) ^ n with hVdef
  have hV : 0 < V := by rw [hBn']; exact mul_pos hb (pow_pos hBpos 2)
  have hu1 := hNr1 n (by omega)
  have hu2 := hNr2 n (by omega)
  -- first moment, per y (A9)
  have hgy : ∀ y ∈ F, gaussBox (col y) = g := by
    intro y hy
    have e : ∑ i, ((col y i 0 : ℤ) : ℝ) ^ 2 = Sn := by
      rw [hSneq]; simpa [col] using (hFspec y hy).2.1
    rw [gaussBox_one_eq (col y) (by rw [e]; exact hSnpos), e]
  have hN1' : ∀ y ∈ F, b * B * g * (1 - x / 16) ≤ (relN1 B y : ℝ) := by
    intro y hy
    have h := hN1 n (by omega) B hBn hc1 y hy
    rw [hgy y hy, hB1'] at h
    have hbg : 0 ≤ b * B * g := mul_nonneg (mul_nonneg hb.le hBpos.le) hgpos.le
    linarith [mul_le_mul_of_nonneg_right hu1 hbg]
  -- typical pairs (A8)
  have hTyp : ∀ y ∈ F, ∀ y' ∈ F, IsTypical n K c ξ y y' →
      (relN2 B y y' : ℝ) ≤ (1 + x) * ((relN1 B y : ℝ) * relN1 B y') / V := by
    intro y hy y' hy' ht
    have h := hN2 n (by omega) ξ (min_le_left _ _) B hBn y hy y' hy' ht
    rw [← hbdef] at h
    have hin := typical_inner_le n K c hcsym ξ y y' hy hy' ht
    rw [← hA] at hin
    set P : ℝ := ∑ i, (y i : ℝ) * y' i with hPdef
    have hAξ : A * ξ ≤ σ * x₁ / 2 := by
      calc A * ξ ≤ A * (σ * x₁ / (2 * A)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hApos.le
        _ = σ * x₁ / 2 := by field_simp
    have hPabs : |P| ≤ σ * x₁ / 2 * n := by
      have h1 : |P| * n ≤ (σ * x₁ / 2 * n) * n := by
        have : A * ξ * (n : ℝ) ^ 2 ≤ σ * x₁ / 2 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hAξ (by positivity)
        linarith [hin]
      exact le_of_mul_le_mul_right h1 hnpos
    have hP : P ^ 2 ≤ x₁ / (1 + x₁) * Sn ^ 2 := by
      have hq : x₁ ^ 2 / 4 ≤ x₁ / (1 + x₁) := aux_q hx₁0 hx₁1
      have hσS : (σ * n) ^ 2 ≤ Sn ^ 2 := pow_le_pow_left₀ (mul_nonneg hσpos.le hnpos.le) (hc1.trans hSnge) 2
      calc P ^ 2 = |P| ^ 2 := (sq_abs P).symm
        _ ≤ (σ * x₁ / 2 * n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hPabs 2
        _ = x₁ ^ 2 / 4 * (σ * n) ^ 2 := by ring
        _ ≤ x₁ ^ 2 / 4 * Sn ^ 2 := mul_le_mul_of_nonneg_left hσS (by positivity)
        _ ≤ x₁ / (1 + x₁) * Sn ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    obtain ⟨hdet, hG⟩ := pair_gauss_le hSnpos hx₁0 hP
    rw [← hgdef] at hG
    have hG2 : gaussBox (pairMat y y') = 1 / (2 * π * √((Sn * Sn - P ^ 2) / 144)) := by
      have e0 : ∑ i, ((pairMat y y' i 0 : ℤ) : ℝ) ^ 2 = Sn := by
        rw [hSneq]; simpa [pairMat] using (hFspec y hy).2.1
      have e1 : ∑ i, ((pairMat y y' i 1 : ℤ) : ℝ) ^ 2 = Sn := by
        rw [hSneq]; simpa [pairMat] using (hFspec y' hy').2.1
      have e2 : ∑ i, ((pairMat y y' i 0 : ℤ) : ℝ) * (pairMat y y' i 1 : ℤ) = P := by
        simp [pairMat, hPdef]
      rw [gaussBox_two_eq _ (by rw [e0, e1, e2]; exact hdet), e0, e1, e2]
    rw [hG2] at h
    set G2 : ℝ := 1 / (2 * π * √((Sn * Sn - P ^ 2) / 144)) with hG2def
    have hG2pos : 0 < G2 :=
      div_pos one_pos (mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos hdet (by norm_num))))
    have hstep1 : (relN2 B y y' : ℝ) ≤ b * G2 * (1 + x / 16) := by
      have : 0 ≤ b * G2 := mul_nonneg hb.le hG2pos.le
      linarith [mul_le_mul_of_nonneg_right hu2 this]
    have hstep2 : b * G2 * (1 + x / 16) ≤ b * ((1 + x₁) * g ^ 2) * (1 + x / 16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hb.le) (by linarith)
    have hZ : 0 ≤ b * B * g * (1 - x / 16) := by
      have : 0 ≤ 1 - x / 16 := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hBpos.le) hgpos.le) this
    have hprod : (b * B * g * (1 - x / 16)) ^ 2 ≤ (relN1 B y : ℝ) * relN1 B y' := by
      rw [sq]; exact mul_le_mul (hN1' y hy) (hN1' y' hy') hZ (hZ.trans (hN1' y hy))
    have hpoly : (1 + x₁) * (1 + x / 16) ≤ (1 + x) * (1 - x / 16) ^ 2 := by
      simp only [hx₁]; exact aux_poly hx.le hx1
    rw [hBn', le_div_iff₀ (mul_pos hb (pow_pos hBpos 2))]
    calc (relN2 B y y' : ℝ) * (b * B ^ 2)
        ≤ b * ((1 + x₁) * g ^ 2) * (1 + x / 16) * (b * B ^ 2) :=
          mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (mul_pos hb (pow_pos hBpos 2)).le
      _ = (b * B * g) ^ 2 * ((1 + x₁) * (1 + x / 16)) := by ring
      _ ≤ (b * B * g) ^ 2 * ((1 + x) * (1 - x / 16) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = (1 + x) * (b * B * g * (1 - x / 16)) ^ 2 := by ring
      _ ≤ (1 + x) * ((relN1 B y : ℝ) * relN1 B y') :=
          mul_le_mul_of_nonneg_left hprod (by linarith)
  -- atypical, non-diagonal pairs (A5)
  have hAtyp : ∀ y ∈ F, ∀ y' ∈ F, ¬ (y' = y ∨ y' = -y) → (relN2 B y y' : ℝ) ≤ b := by
    intro y hy y' hy' hd
    have hS : ∑ i, y i ^ 2 = ∑ i, y' i ^ 2 := by
      have h1 := (hFspec y hy).2.1
      have h2 := (hFspec y' hy').2.1
      have : ((∑ i, y i ^ 2 : ℤ) : ℝ) = ((∑ i, y' i ^ 2 : ℤ) : ℝ) := by
        push_cast; rw [h1, h2]
      exact_mod_cast this
    have hy0 : y ≠ 0 := (hFspec y hy).2.2.2 hK hc1one
    obtain ⟨i₀, i₁, hm⟩ : ∃ i j, y i * y' j - y j * y' i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hd (eq_or_eq_neg_of_minors y y' hy0 hS hcon)
    have h := card_two_relations_le B y y' i₀ i₁ hm
    have h' : (relN2 B y y' : ℝ) ≤ ((B ^ (n - 2) : ℕ) : ℝ) := by
      unfold relN2; exact_mod_cast h
    rw [hbdef]; push_cast at h'; exact h'
  -- diagonal pairs
  have hDiag : ∀ y y' : Fin n → ℤ, (relN2 B y y' : ℝ) ≤ relN1 B y := by
    intro y y'
    have : relN2 B y y' ≤ relN1 B y := card_le_card fun a ha => by
      simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
    exact_mod_cast this
  -- sums
  set S1 : ℝ := ∑ y ∈ F, (relN1 B y : ℝ) with hS1def
  set Fc : ℝ := (F.card : ℝ) with hFcdef
  have hFc0 : 0 ≤ Fc := Nat.cast_nonneg _
  have hS1 : Fc * (b * B * g * (1 - x / 16)) ≤ S1 := by
    have := sum_le_sum hN1'
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hFc := hNc n (by omega)
  have hFbig : (2 : ℝ) ^ ((cOmega ω - 2 * ε₁) * n) ≤ Fc := by
    refine le_trans ?_ hFc
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hH hnpos.le]
  have hsplit2 : (2 : ℝ) ^ ((cOmega ω - 2 * ε₁) * n) = (2 : ℝ) ^ (α * n) * (2 : ℝ) ^ ((n : ℝ) / d) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hαdef]; field_simp; ring
  have hA2 := hNα n (by omega)
  have hFB : 4 / x * n * B ≤ Fc := by
    calc 4 / x * n * B ≤ (2 : ℝ) ^ (α * n) * (2 : ℝ) ^ ((n : ℝ) / d) :=
          mul_le_mul hA2 hB2 hBpos.le (by positivity)
      _ = (2 : ℝ) ^ ((cOmega ω - 2 * ε₁) * n) := hsplit2.symm
      _ ≤ Fc := hFbig
  have hgx : (1 / (n : ℝ)) * (1 / 2) ≤ g * (1 - x / 16) :=
    mul_le_mul hg1n (by linarith) (by norm_num) hgpos.le
  have hS1low : Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2)) ≤ S1 := by
    refine le_trans ?_ hS1
    have : Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2)) ≤ Fc * (b * B) * (g * (1 - x / 16)) :=
      mul_le_mul_of_nonneg_left hgx (mul_nonneg hFc0 (mul_nonneg hb.le hBpos.le))
    linarith [show Fc * (b * B) * (g * (1 - x / 16)) = Fc * (b * B * g * (1 - x / 16)) by ring]
  have h2V : 2 * V ≤ x * S1 := by
    rw [hBn']
    have h1 : x * (Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2))) ≤ x * S1 :=
      mul_le_mul_of_nonneg_left hS1low hx.le
    have h2 : 2 * (b * B ^ 2) ≤ x * (Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2))) := by
      have hxF : 4 * n * B ≤ x * Fc := by
        have := mul_le_mul_of_nonneg_left hFB hx.le
        rwa [show x * (4 / x * n * B) = 4 * n * B by field_simp] at this
      have e : x * (Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2))) = (x * Fc) * (b * B) / (2 * n) := by
        field_simp
      rw [e, le_div_iff₀ (mul_pos two_pos hnpos)]
      linarith [mul_le_mul_of_nonneg_right hxF (mul_nonneg hb.le hBpos.le)]
    linarith
  have hS1pos : 0 < S1 := pos_of_mul_pos_right (by linarith) hx.le
  have hmean : 2 * S1 ≤ x * S1 ^ 2 / V := by
    rw [le_div_iff₀ hV]; linarith [mul_le_mul_of_nonneg_left h2V hS1pos.le]
  have hcount : (((F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2).card : ℝ) * b ≤
      x * S1 ^ 2 / V := by
    have hat : (n : ℝ) ^ 2 * (((F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2).card : ℝ)
        ≤ Fc ^ 2 := hNa n (by omega)
    set At : ℝ := (((F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2).card : ℝ)
    rw [le_div_iff₀ hV, hBn']
    have hZ0 : 0 ≤ b * B * g * (1 - x / 16) := by
      have : 0 ≤ 1 - x / 16 := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hBpos.le) hgpos.le) this
    have hS1sq : (Fc * (b * B * g * (1 - x / 16))) ^ 2 ≤ S1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hFc0 hZ0) hS1 2
    have hk : 1 ≤ x * (n : ℝ) ^ 2 * g ^ 2 * (1 - x / 16) ^ 2 := by
      have h1 : 3 ≤ n * g ^ 2 := by rw [div_le_iff₀ hnpos] at hg2; linarith
      have h2 : 1 / 2 ≤ (1 - x / 16) ^ 2 := aux_half hx.le hx1
      have h3 : 6 ≤ (x * n) * (n * g ^ 2) := by
        have := mul_le_mul hxn h1 (by norm_num) (by linarith); linarith
      have := mul_le_mul h3 h2 (by norm_num) (by linarith)
      linarith
    calc At * b * (b * B ^ 2) = (n ^ 2 * At) * (b * B) ^ 2 / n ^ 2 := by field_simp
      _ ≤ Fc ^ 2 * (b * B) ^ 2 / n ^ 2 := by gcongr
      _ ≤ Fc ^ 2 * (b * B) ^ 2 / n ^ 2 * (x * n ^ 2 * g ^ 2 * (1 - x / 16) ^ 2) :=
          le_mul_of_one_le_right (by positivity) hk
      _ = x * (Fc * (b * B * g * (1 - x / 16))) ^ 2 := by field_simp
      _ ≤ x * S1 ^ 2 := mul_le_mul_of_nonneg_left hS1sq hx.le
  refine ⟨F, ?_, S1 / V, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hsum, hsq, -, hne⟩ := hFspec y hy
    refine ⟨hne hK hc1one, hsum, ?_⟩
    push_cast
    rw [hsq, ← hSneq]
    linarith [mul_lt_mul_of_pos_left (show qK s K / 2 < ω / 2 by linarith) hnpos]
  · have hE : (2 : ℝ) ^ (α * n) =
        (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * n) * (2 : ℝ) ^ ((ε - 2 * ε₁) * n) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hαdef]; ring
    have hE2 : (2 : ℝ) ^ ((ε / 3) * n) ≤ (2 : ℝ) ^ ((ε - 2 * ε₁) * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith) hnpos.le)
    have h8 := hNε n (by omega)
    have hFα : (2 : ℝ) ^ (α * n) * B ≤ Fc := by
      calc (2 : ℝ) ^ (α * n) * B ≤ (2 : ℝ) ^ (α * n) * (2 : ℝ) ^ ((n : ℝ) / d) :=
            mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = _ := hsplit2.symm
        _ ≤ Fc := hFbig
    have hμ : (2 : ℝ) ^ (α * n) ≤ S1 / V * (2 * n) := by
      rw [hBn', div_mul_eq_mul_div, le_div_iff₀ (mul_pos hb (pow_pos hBpos 2))]
      have e : Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2)) * (2 * n) = Fc * (b * B) := by
        field_simp
      linarith [mul_le_mul_of_nonneg_right hFα (mul_nonneg hb.le hBpos.le),
        mul_le_mul_of_nonneg_right hS1low (by linarith : (0 : ℝ) ≤ 2 * n)]
    have : 4 * (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * n) * (2 * n) ≤ S1 / V * (2 * n) := by
      calc 4 * (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * n) * (2 * n)
          = (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * n) * (8 * n) := by ring
        _ ≤ (2 : ℝ) ^ ((cOmega ω - 1 / d - ε) * n) * (2 : ℝ) ^ ((ε - 2 * ε₁) * n) :=
            mul_le_mul_of_nonneg_left (h8.trans hE2) (by positivity)
        _ = (2 : ℝ) ^ (α * n) := hE.symm
        _ ≤ S1 / V * (2 * n) := hμ
    exact le_of_mul_le_mul_right this (by linarith)
  · rw [sum_relCount_eq]; exact (div_mul_cancel₀ S1 hV.ne').symm
  · rw [sum_relCount_sq_eq]
    have hsp := second_moment_split F (fun y => -y) (fun y => (relN1 B y : ℝ))
      (fun y y' => (relN2 B y y' : ℝ)) (IsTypical n K c ξ) V b x hV hb.le hx.le
      (fun y _ => Nat.cast_nonneg _) (fun y _ y' _ _ => hDiag y y')
      (fun y hy y' hy' _ ht => hTyp y hy y' hy' ht) (fun y hy y' hy' hd _ => hAtyp y hy y' hy' hd)
      hcount hmean
    rw [← hS1def] at hsp
    have e1 : (S1 / V) ^ 2 * V = S1 ^ 2 / V := by field_simp
    have e2 : η * (S1 / V) ^ 2 * V = η * (S1 ^ 2 / V) := by field_simp
    have e3 : (1 + 3 * x) * S1 ^ 2 / V = S1 ^ 2 / V + 3 * x * (S1 ^ 2 / V) := by ring
    rw [e1, e2]
    have hQ : 0 ≤ S1 ^ 2 / V := div_nonneg (sq_nonneg _) hV.le
    linarith [mul_le_mul_of_nonneg_right hxη hQ]

end HfamOmega

section Theorem1'Proof

open Classical in
/-- **Note 08, Theorem 1′** (relation form). Fix `d > 1/c(1/4) = 0.9408…`. For every `D > 0` and
`η > 0`, for all large `n` and all `B` with `2^{n/D} ≤ B ≤ 2^{n/d}`, at most `η Bⁿ` of the weight
vectors `a ∈ [1, B]ⁿ` have no nonzero `y ∈ ℤⁿ` with `∑ yᵢ = 0`, `∑ yᵢ aᵢ = 0` and `4 ∑ yᵢ² < n`. -/
theorem theorem1' (d : ℝ) (hd : 1 / cjC0 < d) :
    ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      (((loBox n B).filter fun a => ¬ ∃ y : Fin n → ℤ, y ≠ 0 ∧ ∑ i, y i = 0 ∧
          ∑ i, y i * a i = 0 ∧ 4 * ∑ i, y i ^ 2 < (n : ℤ)).card : ℝ) ≤ η * (B : ℝ) ^ n := by
  obtain ⟨δ, hδ, -, hfam⟩ := hfam_of_leaves_omega latticeLLT (1 / 4) d 1 (by norm_num)
    (by norm_num) (cOmega_pos (by norm_num)) hd one_pos
  intro D hD η hη
  obtain ⟨N₀, hN⟩ := hfam D hD η hη
  refine ⟨N₀, fun n hn B hB1 hB2 => ?_⟩
  obtain ⟨F, hF, μ, hμ, hsum, hvar⟩ := hN n hn B hB1 hB2
  have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hsub : ((loBox n B).filter fun a => ¬ ∃ y : Fin n → ℤ, y ≠ 0 ∧ ∑ i, y i = 0 ∧
          ∑ i, y i * a i = 0 ∧ 4 * ∑ i, y i ^ 2 < (n : ℤ)) ⊆
      (loBox n B).filter (fun a => (relCount F a : ℝ) < μ / 2) := by
    intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    by_contra hlt
    push Not at hlt
    apply ha.2
    have hpos : 0 < relCount F a := by
      have : (0 : ℝ) < relCount F a := lt_of_lt_of_le (by positivity) hlt
      exact_mod_cast this
    obtain ⟨y, hy⟩ := card_pos.1 hpos
    rw [mem_filter] at hy
    obtain ⟨hy0, hysum, hynorm⟩ := hF y hy.1
    refine ⟨y, hy0, hysum, hy.2, ?_⟩
    have hδn : 0 ≤ δ * (n : ℝ) := by positivity
    have h4 : ((4 * ∑ i, y i ^ 2 : ℤ) : ℝ) < n := by push_cast at hynorm ⊢; linarith
    exact_mod_cast h4
  have hcheb := card_lt_half_mean_le (loBox n B) (fun a => (relCount F a : ℝ)) μ hμpos.le
    (by rw [card_loBox]; push_cast; exact hsum)
  rw [card_loBox] at hcheb
  push_cast at hcheb
  have hb := card_le_card hsub
  have hb' : (((loBox n B).filter fun a => ¬ ∃ y : Fin n → ℤ, y ≠ 0 ∧ ∑ i, y i = 0 ∧
          ∑ i, y i * a i = 0 ∧ 4 * ∑ i, y i ^ 2 < (n : ℤ)).card : ℝ) ≤
      ((loBox n B).filter (fun a => (relCount F a : ℝ) < μ / 2)).card := by exact_mod_cast hb
  have hμ2 : 0 < μ ^ 2 := by positivity
  have : (((loBox n B).filter (fun a => (relCount F a : ℝ) < μ / 2)).card : ℝ) * μ ^ 2 ≤
      (η * (B : ℝ) ^ n) * μ ^ 2 := by linarith
  have := le_of_mul_le_mul_right this hμ2
  linarith

end Theorem1'Proof

end PaperResults

/-! ## The Challenge theorem, proved -/

namespace CJLOSS

open Finset

/-- A relation `∑ yᵢ aᵢ = 0` gives the lattice vector `(2y, 0)`, for every `N` and `s`. -/
theorem relation_mem_lattice {n : ℕ} (a : Fin n → ℤ) (N s : ℤ) (y : Fin n → ℤ)
    (hy : ∑ i, y i * a i = 0) : ((2 : ℤ) • y, (0 : ℤ)) ∈ lattice a N s := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim y (fun _ => 0), ?_⟩
  rw [Fintype.sum_sum_type]
  ext j
  · simp [basis, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    ring
  · have h2 : ∑ i, y i * (N * a i) = N * ∑ i, y i * a i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have h3 : N * ∑ i, y i * a i = 0 := by rw [hy, mul_zero]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Sum.elim_inl,
      Sum.elim_inr, basis, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [h2, h3]

/-- The planted vector has squared norm `n` for every 0/1 vector `e`. -/
theorem sqNorm_planted {n : ℕ} (e : Fin n → ℤ) (he : ∀ i, e i = 0 ∨ e i = 1) :
    sqNorm (planted e) = n := by
  have h : ∀ i, (2 * e i - 1) ^ 2 = 1 := fun i => by rcases he i with h | h <;> simp [h]
  simp [sqNorm, planted, h]

/-- The planted vector lies in its lattice: `planted e = ∑ eᵢ (2bᵢ) − 2b′_{n+1}`. -/
theorem planted_mem_lattice {n : ℕ} (a : Fin n → ℤ) (N : ℤ) (e : Fin n → ℤ) :
    planted e ∈ lattice a N (target a e) := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim e (fun _ => -1), ?_⟩
  rw [Fintype.sum_sum_type]
  ext j
  · simp [basis, planted, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    ring
  · simp [basis, planted, target, Prod.snd_sum, mul_sum]
    rw [← sum_neg_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by ring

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
  have hd' : 1 / PaperResults.cjC0 < d := hd
  have hdpos : 0 < d := lt_trans (one_div_pos.2 (PaperResults.cOmega_pos (by norm_num))) hd'
  intro η hη
  obtain ⟨N₀, hN₀⟩ := PaperResults.theorem1' d hd' (2 * d) (by positivity) η hη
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
  refine le_trans ?_ (hN₀ n hn₀ _ hlow hup)
  have hbox : sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ =
      PaperResults.loBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ := rfl
  rw [hbox]
  exact_mod_cast Finset.card_le_card fun a ha => by
    rw [Finset.mem_filter] at ha ⊢
    obtain ⟨haB, N, e, he, hP⟩ := ha
    refine ⟨haB, fun ⟨y, hy0, _, hya, hyn⟩ => ?_⟩
    have hw0 : ((2 : ℤ) • y, (0 : ℤ)) ≠ 0 := by
      intro h
      apply hy0
      funext i
      have := congrFun (congrArg Prod.fst h) i
      simp at this
      simpa using this
    have hle := hP _ (relation_mem_lattice a N (target a e) y hya) hw0
    rw [sqNorm_planted e he] at hle
    have h2 : sqNorm ((2 : ℤ) • y, (0 : ℤ)) = 4 * ∑ i, y i ^ 2 := by
      simp only [sqNorm, Pi.smul_apply, smul_eq_mul]
      rw [mul_sum]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact sum_congr rfl fun i _ => by ring
    rw [h2] at hle
    omega

end CJLOSS
