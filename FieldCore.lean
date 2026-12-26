module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

public import Mathlib.Analysis.InnerProductSpace.Calculus

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.LocallyConvex.HahnBanach

/-! Core ledger, path and ultraviolet shell lemmas of the V4 contribution-field
adapter, extended with V2 continuum Taylor and heat-kernel estimates,
finite graph incidence, and actual conditional distribution extension and
gluing on Mathlib test-function spaces. The full field-theoretic graphwise
seminorm and scaling estimates are not yet proved. -/

@[expose] public section

namespace Wells.ContributionField.Internal

open scoped BigOperators

/-- Gross unsigned contribution: labels are not quotiented or removed. -/
def gross {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, a i

/-- Inversion of normalized magnitudes, including zero-valued entries. -/
theorem normalized_reconstruction {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (h : gross s a ≠ 0) (i : ι) :
    gross s a * (a i / gross s a) = a i := by
  field_simp [h]

/-- The nonzero ledger has unit normalized mass. -/
theorem normalized_mass {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h : gross s a ≠ 0) :
    (∑ i ∈ s, a i / gross s a) = 1 := by
  rw [← Finset.sum_div]
  change gross s a / gross s a = 1
  exact div_self h

/-- A zero gross ledger cannot conceal a nonzero nonnegative magnitude. -/
theorem zero_gross_entries {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : gross s a = 0) :
    ∀ i ∈ s, a i = 0 := by
  intro i hi
  have hle : a i ≤ gross s a := Finset.single_le_sum ha hi
  rw [h] at hle
  exact le_antisymm hle (ha i hi)

/-- Directed scalar sum is reconstructed with every labeled orientation. -/
theorem directed_reconstruction {ι : Type*} (s : Finset ι)
    (a u : ι → ℝ) (h : gross s a ≠ 0) :
    (∑ i ∈ s, u i * a i) =
      gross s a * (∑ i ∈ s, u i * (a i / gross s a)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, normalized_reconstruction s a h i]

/-- Ordered binary histories, with false = +1 and true = −1. -/
def displacement : List Bool → ℤ
  | [] => 0
  | b :: bs => (if b then -1 else 1) + displacement bs

/-- The defining displacement law D = n - 2k, for the full path. -/
theorem displacement_count (w : List Bool) :
    displacement w = (w.length : ℤ) - 2 * (w.count true : ℤ) := by
  induction w with
  | nil => simp [displacement]
  | cons b bs ih =>
    cases b <;> simp [displacement, ih] <;> omega

/-- Reverse complement of the full history, not merely of the endpoint. -/
def phaseMirror (w : List Bool) : List Bool := w.reverse.map not

theorem displacement_append (a b : List Bool) :
    displacement (a ++ b) = displacement a + displacement b := by
  induction a with
  | nil => simp [displacement]
  | cons x xs ih => simp [displacement, ih, Int.add_assoc]

theorem mirror_involution (w : List Bool) :
    phaseMirror (phaseMirror w) = w := by
  simp [phaseMirror, List.map_reverse, List.map_map, Function.comp_def]

theorem mirror_displacement (w : List Bool) :
    displacement (phaseMirror w) = -displacement w := by
  induction w with
  | nil => simp [phaseMirror, displacement]
  | cons b bs ih =>
    simp only [phaseMirror, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, displacement_append, displacement]
    change displacement (phaseMirror bs) + ((if !b then -1 else 1) + 0) =
      -((if b then -1 else 1) + displacement bs)
    rw [ih]
    cases b <;> simp <;> omega

/-- Common refinement: every labeled factor belongs to exactly one of the
four intersection classes. Empty classes contribute the unit. -/
theorem common_refinement {ι M : Type*} [CommMonoid M] (s : Finset ι)
    (a b : ι → Bool) (f : ι → M) :
    (∏ i ∈ s, f i) =
      (∏ i ∈ s, if a i = false ∧ b i = false then f i else 1) *
      (∏ i ∈ s, if a i = false ∧ b i = true then f i else 1) *
      (∏ i ∈ s, if a i = true ∧ b i = false then f i else 1) *
      (∏ i ∈ s, if a i = true ∧ b i = true then f i else 1) := by
  calc
    _ = ∏ i ∈ s,
      (if a i = false ∧ b i = false then f i else 1) *
      (if a i = false ∧ b i = true then f i else 1) *
      (if a i = true ∧ b i = false then f i else 1) *
      (if a i = true ∧ b i = true then f i else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        cases ha : a i <;> cases hb : b i <;> simp [ha, hb]
    _ = _ := by simp only [Finset.prod_mul_distrib]

/-- Quartic incidence identity: superficial degree for arbitrary integer counts. -/
theorem quartic_degree (V I E : ℤ) (h : 4 * V = 2 * I + E) :
    2 * I - 4 * (V - 1) = 4 - E := by omega

/-- Insertions whose total field-plus-derivative weight is at most four
per vertex cannot increase the superficial local degree. -/
theorem weighted_degree_bound (V I E D : ℤ)
    (h : 2 * I + E + D ≤ 4 * V) :
    2 * I + D - 4 * (V - 1) ≤ 4 - E := by omega

/-- Higher-valence two-vertex, two-edge negative control. This is a counting
identity, not a proof of a nonzero Feynman amplitude. -/
theorem higher_valence_growth (n : ℤ) (h : 4 < n) : n < 2*n - 4 := by omega

/-- Exact raw-minus-jet relation at every shell (no finite-depth truncation). -/
theorem exact_shell_identity (r : ℝ) (hr : 0 < r) (w : ℕ)
    (raw jet g : ℕ → ℝ)
    (h : ∀ n, raw n = jet n + (r^n)^(w+1) * g n) :
    ∀ n, (raw n - jet n) / (r^n)^w = r^n * g n := by
  intro n
  rw [h, add_sub_cancel_left, pow_succ]
  have hn : (r^n)^w ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ne_of_gt hr))
  field_simp [hn]
  <;> ring

/-- A geometric majorant controls every labeled shell, including the
nonintegral effective exponent from the annular scaling estimate, provided
a geometric ratio and uniform bound have been established. -/
theorem shell_geometric_majorant (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (f : ℕ → ℝ) (h : ∀ n, |f n| ≤ C * r^n) :
    Summable (fun n : ℕ => |f n|) := by
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) h
    ((summable_geometric_of_lt_one hr hr1).mul_left C)

/-- For a uniform bounded Taylor remainder, *all* shells are absolutely
summable. The analytic Taylor factorization and uniform bound are hypotheses;
the theorem does not infer them from the phase labels. -/
theorem all_shell_absolute_summability (r C : ℝ) (hr : 0 < r)
    (hr1 : r < 1) (hC : 0 ≤ C) (w : ℕ) (raw jet g : ℕ → ℝ)
    (h : ∀ n, raw n = jet n + (r^n)^(w+1) * g n)
    (hg : ∀ n, |g n| ≤ C) :
    Summable (fun n : ℕ => |(raw n - jet n) / (r^n)^w|) := by
  have hs : Summable (fun n : ℕ => C * r^n) :=
    (summable_geometric_of_lt_one hr.le hr1).mul_left C
  apply Summable.of_nonneg_of_le (fun n => abs_nonneg _) _ hs
  intro n
  rw [exact_shell_identity r hr w raw jet g h n, abs_mul,
    abs_of_nonneg (pow_nonneg hr.le _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hg n) (pow_nonneg hr.le _)


/-! V2: continuum estimates and distribution extension -/

/-- A norm-valued geometric majorant controls the infinite signed sum and
gives an explicit bound on the sum of absolute magnitudes. -/
theorem geometric_norm_sum_bound {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] (q C : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (f : ℕ → F) (h : ∀ n, ‖f n‖ ≤ C * q^n) :
    Summable (fun n : ℕ => ‖f n‖) ∧ Summable f ∧
      ‖∑' n, f n‖ ≤ C / (1 - q) := by
  have hgeom := (summable_geometric_of_lt_one hq hq1).mul_left C
  have hs : Summable (fun n : ℕ => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hgeom
  refine ⟨hs, hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  calc
    (∑' n, ‖f n‖) ≤ ∑' n : ℕ, C * q^n := hs.tsum_le_tsum h hgeom
    _ = C / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1, div_eq_mul_inv]

/-- At any rescaling depth m, the outer shells retain their original indices
and the inner shells retain their full infinite tail. Both regions are
controlled by their own geometric ratio. This is the two-region scaling
estimate once their analytic majorants have been established. -/
theorem two_region_scaling_bound (q r B A D : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r) (hr1 : r < 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (_hD : 0 ≤ D)
    (m : ℕ) (f : ℕ → ℝ)
    (outer : ∀ i < m, ‖f i‖ ≤ A * B^m * q^(m-1-i))
    (inner : ∀ j, ‖f (j+m)‖ ≤ D * B^m * r^j) :
    Summable f ∧ ‖∑' i, f i‖ ≤ (A / (1-q) + D / (1-r)) * B^m := by
  have htail := geometric_norm_sum_bound r (D * B^m) hr hr1
      (fun j => f (j+m)) inner
  have hs : Summable f := (summable_nat_add_iff m).mp htail.2.1
  have houter : ‖∑ i ∈ Finset.range m, f i‖ ≤ A * B^m / (1-q) := by
    calc
      ‖∑ i ∈ Finset.range m, f i‖ ≤ ∑ i ∈ Finset.range m, ‖f i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, A * B^m * q^(m-1-i) :=
        Finset.sum_le_sum (fun i hi => outer i (Finset.mem_range.mp hi))
      _ = ∑ i ∈ Finset.range m, A * B^m * q^i :=
        Finset.sum_range_reflect (fun i => A * B^m * q^i) m
      _ ≤ ∑' i : ℕ, A * B^m * q^i :=
        ((summable_geometric_of_lt_one hq hq1).mul_left (A * B^m)).sum_le_tsum _
          (fun i _ => mul_nonneg (mul_nonneg hA (pow_nonneg hB _)) (pow_nonneg hq _))
      _ = A * B^m / (1-q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1, div_eq_mul_inv]
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add m]
  calc
    ‖(∑ i ∈ Finset.range m, f i) + ∑' i, f (i+m)‖ ≤
        ‖∑ i ∈ Finset.range m, f i‖ + ‖∑' i, f (i+m)‖ := norm_add_le _ _
    _ ≤ A * B^m / (1-q) + D * B^m / (1-r) := add_le_add houter htail.2.2
    _ = _ := by ring

/-- The finite cutoff is eliminated only through an exact prefix/tail
identity. No shell in the infinite sum is assigned zero by truncation. -/
theorem exact_shell_prefix_tail (f : ℕ → ℝ) (h : Summable f) (m : ℕ) :
    (∑ i ∈ Finset.range m, f i) + (∑' j, f (j+m)) = ∑' i, f i := by
  exact h.sum_add_tsum_nat_add m


/-- Actual Taylor convergence on a ray: the remainder is obtained from
the differentiability hypothesis, not supplied as a factorization.
The finite Taylor polynomial remains a separate term. -/
theorem smooth_ray_taylor_convergence (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (w : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (w + 1 : ℕ) f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, |(f (r^n) - taylorWithinEval f w (Set.Icc 0 1) 0 (r^n)) /
        (r^n)^w| ≤ C * r^n) ∧
      Summable (fun n : ℕ =>
        |(f (r^n) - taylorWithinEval f w (Set.Icc 0 1) 0 (r^n)) / (r^n)^w|) := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := w) hf
  have hmajor : ∀ n : ℕ, |(f (r^n) - taylorWithinEval f w (Set.Icc 0 1) 0 (r^n)) /
        (r^n)^w| ≤ max C 0 * r^n := by
    intro n
    have hpos := pow_pos hr n
    have hrem := hC (r^n) ⟨hpos.le, pow_le_one₀ hr.le hr1.le⟩
    rw [Real.norm_eq_abs, sub_zero] at hrem
    have hden : 0 < (r^n)^w := pow_pos hpos w
    rw [abs_div, abs_of_nonneg hden.le]
    calc
      _ ≤ (C * (r^n)^(w+1)) / (r^n)^w := div_le_div_of_nonneg_right hrem hden.le
      _ = C * r^n := by
        rw [pow_succ]
        field_simp [hden.ne']
      _ ≤ max C 0 * r^n := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
  exact ⟨max C 0, le_max_right _ _, hmajor,
    shell_geometric_majorant r (max C 0) hr.le hr1 _ hmajor⟩

open Set TopologicalSpace
open scoped Distributions

/-- Actual Mathlib distribution construction from all labeled shell
functionals. On each compact support, the uniform majorant is a finite
supremum of the standard derivative seminorms, times a geometric sequence.
Continuity in the test-function LF topology is proved rather than assumed. -/
theorem distribution_of_geometric_shells {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (A : ℕ → 𝓓'(Ω, ℝ))
    (hbound : ∀ (K : Compacts E) (hK : (K : Set E) ⊆ Ω),
      ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E, ℝ)) (j : ℕ),
        ‖A j (TestFunction.ofSupportedIn hK f)‖ ≤
          (C * (s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f) * r^j) :
    ∃ T : 𝓓'(Ω, ℝ), ∀ f : 𝓓(Ω, ℝ),
      Summable (fun j => ‖A j f‖) ∧ T f = ∑' j, A j f := by
  have hsum : ∀ f : 𝓓(Ω, ℝ), Summable (fun j => ‖A j f‖) := by
    intro f
    let K : Compacts E := ⟨tsupport f, f.hasCompactSupport⟩
    have hK : (K : Set E) ⊆ Ω := f.tsupport_subset
    let g : 𝓓_{K}(E, ℝ) := ContDiffMapSupportedIn.of_support_subset f.contDiff subset_closure
    have hg : TestFunction.ofSupportedIn hK g = f := by ext x; rfl
    obtain ⟨s, C, _, h⟩ := hbound K hK
    have hh := h g
    rw [hg] at hh
    exact (geometric_norm_sum_bound r _ hr hr1 (fun j => A j f) hh).1
  let total : 𝓓(Ω, ℝ) → ℝ := fun f => ∑' j, A j f
  have hadd : ∀ f g, total (f + g) = total f + total g := by
    intro f g
    simp only [total, map_add]
    exact (hsum f).of_norm.tsum_add (hsum g).of_norm
  have hsmul : ∀ (c : ℝ) f, total (c • f) = c • total f := by
    intro c f
    simp only [total, map_smul, smul_eq_mul]
    exact tsum_mul_left
  have hcont : ∀ (K : Compacts E) (hK : (K : Set E) ⊆ Ω),
      Continuous (total ∘ TestFunction.ofSupportedIn hK) := by
    intro K hK
    obtain ⟨s, C, hC, h⟩ := hbound K hK
    let B : 𝓓_{K}(E, ℝ) →L[ℝ] ℝ :=
      ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ (total ∘ TestFunction.ofSupportedIn hK)
        (by
          intro f g
          change total (TestFunction.ofSupportedInCLM ℝ hK (f+g)) =
            total (TestFunction.ofSupportedInCLM ℝ hK f) + total (TestFunction.ofSupportedInCLM ℝ hK g)
          rw [map_add, hadd])
        (by
          intro c f
          change total (TestFunction.ofSupportedInCLM ℝ hK (c • f)) =
            c • total (TestFunction.ofSupportedInCLM ℝ hK f)
          rw [map_smul, hsmul])
        (by
          refine ⟨s, C/(1-r), div_nonneg hC (sub_nonneg.mpr hr1.le), ?_⟩
          intro f
          change ‖∑' j, A j (TestFunction.ofSupportedIn hK f)‖ ≤ _
          have hb := (geometric_norm_sum_bound r _ hr hr1
            (fun j => A j (TestFunction.ofSupportedIn hK f)) (h f)).2.2
          convert hb using 1
          ring)
    exact B.continuous
  let T : 𝓓'(Ω, ℝ) := TestFunction.mkCLM ℝ total hadd hsmul hcont
  exact ⟨T, fun f => ⟨hsum f, rfl⟩⟩

/-- Extension of a punctured-region distribution with an outside-shell term,
an infinite sequence of corrected shell terms, and an independent finite
localResponse response. Agreement on punctured test functions is obtained from the
partition identity and vanishing of the localResponse response there. -/
theorem distribution_extension_from_shell_partition {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω U : Opens E}
    (_hU : U ≤ Ω) (u : 𝓓'(U, ℝ)) (outer localResponse : 𝓓'(Ω, ℝ))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (A : ℕ → 𝓓'(Ω, ℝ))
    (hbound : ∀ (K : Compacts E) (hK : (K : Set E) ⊆ Ω),
      ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E, ℝ)) (j : ℕ),
        ‖A j (TestFunction.ofSupportedIn hK f)‖ ≤
          (C * (s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f) * r^j)
    (partition : ∀ f : 𝓓(U, ℝ),
      u f = outer (TestFunction.monoCLM ℝ f) +
        ∑' j, A j (TestFunction.monoCLM ℝ f))
    (hlocal : ∀ f : 𝓓(U, ℝ), localResponse (TestFunction.monoCLM ℝ f) = 0) :
    ∃ R : 𝓓'(Ω, ℝ),
      (∀ f : 𝓓(Ω, ℝ), Summable (fun j => ‖A j f‖) ∧
        R f = outer f + (∑' j, A j f) + localResponse f) ∧
      ∀ f : 𝓓(U, ℝ), R (TestFunction.monoCLM ℝ f) = u f := by
  obtain ⟨S, hS⟩ := distribution_of_geometric_shells r hr hr1 A hbound
  let R := outer + S + localResponse
  refine ⟨R, ?_, ?_⟩
  · intro f
    refine ⟨(hS f).1, ?_⟩
    change outer f + S f + localResponse f = _
    rw [(hS f).2]
  · intro f
    change outer _ + S _ + localResponse _ = _
    rw [(hS _).2, hlocal f, add_zero, partition f]


/-- Two continuous extensions agreeing on every test in U have difference
zero on each test supported in U. Thus the difference is supported in
the excluded coincidence locus Ω \ U. -/
theorem extension_difference_vanishes_off_locus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω U : Opens E}
    (hU : U ≤ Ω) (R₁ R₂ : 𝓓'(Ω, ℝ))
    (h : ∀ g : 𝓓(U, ℝ),
      R₁ (TestFunction.monoCLM ℝ g) = R₂ (TestFunction.monoCLM ℝ g))
    (f : 𝓓(Ω, ℝ)) (hf : tsupport f ⊆ U) :
    (R₁ - R₂) f = 0 := by
  let g : 𝓓(U, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hf⟩
  have hg : (TestFunction.monoCLM ℝ g : 𝓓(Ω, ℝ)) = f := by
    ext x
    change ((TestFunction.monoCLM ℝ g : 𝓓(Ω, ℝ)) : E → ℝ) x = f x
    rw [TestFunction.monoCLM_apply]
    simp [hU, g]
  change R₁ f - R₂ f = 0
  rw [← hg, h, sub_self]

/-- A finite jet with a right inverse defines a lossless split of the test
into a zero-jet remainder and the separately retained jet response. -/
theorem finite_jet_lossless_split {X J : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup J] [Module ℝ J]
    (jet : X →ₗ[ℝ] J) (liftJet : J →ₗ[ℝ] X)
    (hj : ∀ a, jet (liftJet a) = a) (f : X) :
    jet (f - liftJet (jet f)) = 0 ∧ f = (f - liftJet (jet f)) + liftJet (jet f) := by
  constructor
  · rw [map_sub, hj, sub_self]
  · exact (sub_add_cancel _ _).symm

/-- If a local response annihilates all zero-jet tests, it factors through
the actual finite labeled coordinates; each coefficient is evaluated on its
own lifted unit jet. The zero-jet vanishing condition is explicit. -/
theorem finite_jet_local_factorization {X ι : Type*} [AddCommGroup X]
    [Module ℝ X] [Fintype ι] [DecidableEq ι]
    (jet : X →ₗ[ℝ] (ι → ℝ)) (liftJet : (ι → ℝ) →ₗ[ℝ] X)
    (hj : ∀ a, jet (liftJet a) = a)
    (D : X →ₗ[ℝ] ℝ) (hzero : ∀ f, jet f = 0 → D f = 0) (f : X) :
    D f = ∑ i : ι, D (liftJet (Pi.single i 1)) * jet f i := by
  have hz := hzero (f - liftJet (jet f)) (finite_jet_lossless_split jet liftJet hj f).1
  have heq : D f = D (liftJet (jet f)) := by
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hcoord : jet f = ∑ i : ι, (jet f i) • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    D f = D (liftJet (jet f)) := heq
    _ = D (liftJet (∑ i : ι, (jet f i) • Pi.single i (1 : ℝ))) :=
      congrArg (fun a => D (liftJet a)) hcoord
    _ = _ := by simp [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Every configuration off the total collision diagonal lies in an active
separation chart. The chart is the binary equality history of one vertex
class, and both sides are proven nonempty. -/
theorem separation_chart_cover {V P : Type*} (x : V → P)
    (h : ∃ i j, x i ≠ x j) :
    ∃ a : V → Bool, (∃ i, a i = true) ∧ (∃ j, a j = false) ∧
      ∀ i j, a i ≠ a j → x i ≠ x j := by
  classical
  obtain ⟨i₀, j₀, hij⟩ := h
  let a : V → Bool := fun i => decide (x i = x i₀)
  refine ⟨a, ⟨i₀, by simp [a]⟩, ⟨j₀, by simp [a, Ne.symm hij]⟩, ?_⟩
  intro i j hab hxy
  apply hab
  simp [a, hxy]

/-- On a chart overlap all distinct common-refinement blocks are separated.
No original vertex is excluded, including blocks with no vertices. -/
theorem common_refinement_separates {V P : Type*} (x : V → P)
    (a b : V → Bool)
    (ha : ∀ i j, a i ≠ a j → x i ≠ x j)
    (hb : ∀ i j, b i ≠ b j → x i ≠ x j)
    (i j : V) (h : (a i, b i) ≠ (a j, b j)) : x i ≠ x j := by
  intro hx
  apply h
  exact Prod.ext (not_not.mp (fun hn => ha i j hn hx))
    (not_not.mp (fun hn => hb i j hn hx))

/-- Incidence of a labeled edge list; parallel edges and self-loops are
retained. A self-loop counts twice at its vertex. -/
def labeledIncidence {V E : Type*} [DecidableEq V]
    (edges : Finset E) (src dst : E → V) (v : V) : ℕ :=
  ∑ e ∈ edges, ((if src e = v then 1 else 0) + (if dst e = v then 1 else 0))

/-- The handshaking identity is derived from labeled endpoints, not inserted
as a power-counting hypothesis. -/
theorem labeled_incidence_total {V E : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset E) (src dst : E → V) :
    (∑ v : V, labeledIncidence edges src dst v) = 2 * edges.card := by
  simp only [labeledIncidence]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, mul_comm]

/-- For all finite labeled quartic graphs, incidence yields 4 minus external
leg count, regardless of graph size or loop depth. -/
theorem quartic_degree_from_labeled_graph {V E : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset E) (src dst : E → V) (external : V → ℕ)
    (h : ∀ v, labeledIncidence edges src dst v + external v = 4) :
    (2 : ℤ) * edges.card - 4 * ((Fintype.card V : ℤ) - 1) =
      4 - (↑(∑ v : V, external v) : ℤ) := by
  have hn : 2 * edges.card + ∑ v : V, external v = 4 * Fintype.card V := by
    rw [← labeled_incidence_total edges src dst, ← Finset.sum_add_distrib]
    simp [h, mul_comm]
  have hz : (2 : ℤ) * edges.card + (↑(∑ v : V, external v) : ℤ) =
      4 * Fintype.card V := by exact_mod_cast hn
  omega


/-- Uniform Taylor remainder for actual compactly supported smooth tests
in any real normed space, along every ray with norm at most one. The
constant is the standard derivative seminorm, not a pointwise postulate. -/
theorem uniform_test_taylor_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Compacts E) (f : 𝓓_{K}(E, F)) (w : ℕ)
    (v : E) (hv : ‖v‖ ≤ 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (t • v) - taylorWithinEval (fun s : ℝ => f (s • v)) w (Icc 0 1) 0 t‖ ≤
      (ContDiffMapSupportedIn.seminorm ℝ E F ⊤ K (w+1)) f * t^(w+1) / w.factorial := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : ℝ → F := (f : E → F) ∘ L
  have hg : ContDiff ℝ (w+1 : ℕ) g :=
    (f.contDiff.of_le (by simp)).comp L.contDiff
  have hder : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (w+1) g (Icc 0 1) y‖ ≤
        (ContDiffMapSupportedIn.seminorm ℝ E F ⊤ K (w+1)) f := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt hy,
      iteratedDeriv_eq_iteratedFDeriv]
    change ‖iteratedFDeriv ℝ (w+1) ((f : E → F) ∘ L) y (fun _ => 1)‖ ≤ _
    rw [L.iteratedFDeriv_comp_right f.contDiff y (by simp)]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hl : L 1 = v := by simp [L]
    simp only [hl]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (w+1) (f : E → F) (L y)‖ *
          ∏ _i : Fin (w+1), ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ‖iteratedFDeriv ℝ (w+1) (f : E → F) (L y)‖ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)
      _ ≤ _ := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
  have hrem := taylor_mean_remainder_bound (n := w) hg.contDiffOn ht hder
  have he : g = fun s : ℝ => f (s • v) := by
    funext s
    simp [g, L, Function.comp_def]
  rw [he] at hrem
  simpa using hrem


/-- For all finite labeled graphs carrying local interaction vertices
of weight at most four, the derivative-inclusive degree cannot exceed
four minus total external valence. -/
theorem weighted_degree_from_labeled_graph {V E : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset E) (src dst : E → V) (external derivatives : V → ℕ)
    (h : ∀ v, labeledIncidence edges src dst v + external v + derivatives v ≤ 4) :
    (2 : ℤ) * edges.card + (↑(∑ v : V, derivatives v) : ℤ) -
      4 * ((Fintype.card V : ℤ) - 1) ≤ 4 - (↑(∑ v : V, external v) : ℤ) := by
  have hn : 2 * edges.card + (∑ v : V, external v) + (∑ v : V, derivatives v) ≤
      4 * Fintype.card V := by
    rw [← labeled_incidence_total edges src dst, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _v : V, 4 := Finset.sum_le_sum (fun v _ => h v)
      _ = _ := by simp [mul_comm]
  have hz : (2 : ℤ) * edges.card + (↑(∑ v : V, external v) : ℤ) +
      (↑(∑ v : V, derivatives v) : ℤ) ≤ 4 * Fintype.card V := by exact_mod_cast hn
  omega

open LineDeriv

/-- Every finite-order directional derivative of the Dirac distribution
vanishes on tests whose support excludes its point. The full sequence of
directions remains in the local contributor label. -/
theorem local_delta_derivative_vanishes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (x : E) (k : ℕ) (dirs : Fin k → E)
    (f : 𝓓(Ω, ℝ)) (hf : x ∉ tsupport f) :
    (∂^{dirs} (Distribution.delta x : 𝓓'(Ω, ℝ))) f = 0 := by
  induction k generalizing f with
  | zero =>
    change f x = 0
    exact image_eq_zero_of_notMem_tsupport hf
  | succ k ih =>
    change (∂_{dirs 0} (∂^{Fin.tail dirs} (Distribution.delta x : 𝓓'(Ω, ℝ)))) f = 0
    simp only [Distribution.lineDerivOp_apply_apply, map_neg, neg_eq_zero]
    exact ih (Fin.tail dirs) _ (fun hx => hf (tsupport_fderiv_apply_subset ℝ (dirs 0) hx))

/-- All directional local responses of a finite labeled family vanish
away from the collision point, with no restriction to distinct labels. -/
theorem local_response_family_vanishes {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (x : E) (s : Finset ι) (k : ι → ℕ)
    (dirs : ∀ i, Fin (k i) → E) (c : ι → ℝ)
    (f : 𝓓(Ω, ℝ)) (hf : x ∉ tsupport f) :
    ((∑ i ∈ s, c i • (∂^{dirs i} (Distribution.delta x : 𝓓'(Ω, ℝ)))) : 𝓓'(Ω, ℝ)) f = 0 := by
  classical
  simp [local_delta_derivative_vanishes x _ _ f hf]


open MeasureTheory

/-- Dimensionless mass factor in the four-dimensional heat-kernel
representation after inverse proper-time substitution. -/
noncomputable def heatMassFactor (a : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 0, Real.exp (-u - a/u)

/-- The actual mass-deformed exponential is integrable and dominated by
the massless integrable kernel; this is a continuum integral, not sampling. -/
theorem heat_mass_factor_bound (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => Real.exp (-u-a/u)) (Ioi 0) ∧
    0 ≤ heatMassFactor a ∧ heatMassFactor a ≤ 1 := by
  have hle : (fun u : ℝ => Real.exp (-u-a/u)) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun u : ℝ => Real.exp (-u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg ha (le_of_lt hu)))
  have hmeas : Measurable (fun u : ℝ => Real.exp (-u-a/u)) := by fun_prop
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u-a/u)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mono' hmeas.aestronglyMeasurable (by
      filter_upwards [hle] with u hu
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using hu)
  refine ⟨hint, integral_nonneg (fun u => (Real.exp_pos _).le), ?_⟩
  unfold heatMassFactor
  rw [← integral_exp_neg_Ioi_zero]
  exact integral_mono_ae hint (integrableOn_exp_neg_Ioi 0) hle

/-- The four-dimensional radial kernel in inverse proper-time coordinates.
The massless inverse-square factor is explicit, while the mass dependence
is retained in the integral. The connection to a Bessel kernel is not used
as a hypothesis in the estimates below. -/
noncomputable def heatRadialKernel (m d : ℝ) : ℝ :=
  heatMassFactor (m^2*d^2/4) / (4 * Real.pi^2 * d^2)

/-- Actual nonnegative continuum propagator upper bound away from zero. -/
theorem heat_radial_inverse_square_bound (m d : ℝ) (hd : 0 < d) :
    0 ≤ heatRadialKernel m d ∧
      heatRadialKernel m d ≤ 1 / (4 * Real.pi^2 * d^2) := by
  have h := heat_mass_factor_bound (m^2*d^2/4) (by positivity)
  have hp : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 4 * Real.pi^2 * d^2 := by positivity
  exact ⟨div_nonneg h.2.1 hden.le, div_le_div_of_nonneg_right h.2.2 hden.le⟩

/-- Exact inverse-square rescaling bound for all positive scales and
positive separation distances; this establishes the zeroth-order scaling
majorant for the defined heat-integral kernel. -/
theorem heat_radial_scaling_bound (m d scale : ℝ) (hd : 0 < d) (hscale : 0 < scale) :
    scale^2 * heatRadialKernel m (scale*d) ≤ 1 / (4 * Real.pi^2 * d^2) := by
  have h := (heat_radial_inverse_square_bound m (scale*d) (mul_pos hscale hd)).2
  calc
    _ ≤ scale^2 * (1 / (4 * Real.pi^2 * (scale*d)^2)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg scale)
    _ = _ := by
      field_simp [Real.pi_ne_zero, hd.ne', hscale.ne']

/-- No massive factor is discarded: at m=0 the actual integral equals one
and the expression reduces exactly to the massless inverse-square kernel. -/
theorem heat_radial_massless (d : ℝ) :
    heatRadialKernel 0 d = 1 / (4*Real.pi^2*d^2) := by
  have h0 : heatMassFactor 0 = 1 := by
    unfold heatMassFactor
    simp only [zero_div, sub_zero]
    exact integral_exp_neg_Ioi_zero
  simp only [heatRadialKernel, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, h0]


/-- Full labeled finite product of separated radial propagators: every edge
contributes its factor, parallel edges remain separate, and the estimate
holds for any finite size. This controls zeroth-order cross-edge factors,
not the distributions on partial collision diagonals. -/
theorem labeled_separated_kernel_scaling {ι : Type*} (edges : Finset ι)
    (mass dist : ι → ℝ) (scale : ℝ) (hs : 0 < scale)
    (hd : ∀ e ∈ edges, 0 < dist e) :
    scale^(2*edges.card) * (∏ e ∈ edges, heatRadialKernel (mass e) (scale*dist e)) ≤
      ∏ e ∈ edges, 1 / (4 * Real.pi^2 * (dist e)^2) := by
  calc
    _ = ∏ e ∈ edges, scale^2 * heatRadialKernel (mass e) (scale*dist e) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀
      (fun e he => mul_nonneg (sq_nonneg _) (heat_radial_inverse_square_bound _ _
        (mul_pos hs (hd e he))).1)
      (fun e he => heat_radial_scaling_bound (mass e) (dist e) scale (hd e he) hs)


/-- Construct and uniquely glue actual distributions on a finite set of
labeled charts, from a partition of unity and the overlap compatibility
identity. The geometric construction of those test localization maps
is an explicit prerequisite. -/
theorem finite_chart_distribution_glue {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {Ω : Opens E}
    (chart : ι → Opens E) (T : ∀ i, 𝓓'(chart i, ℝ))
    (loc : ∀ i, 𝓓(Ω, ℝ) →L[ℝ] 𝓓(chart i, ℝ))
    (split : ∀ i, ι → (𝓓(chart i, ℝ) →L[ℝ] 𝓓(chart i, ℝ)))
    (hPartition : ∀ f : 𝓓(Ω, ℝ), (∑ j : ι,
      (TestFunction.monoCLM ℝ (loc j f) : 𝓓(Ω, ℝ))) = f)
    (hSplit : ∀ i (g : 𝓓(chart i, ℝ)), (∑ j : ι, split i j g) = g)
    (hCompat : ∀ i j (g : 𝓓(chart i, ℝ)),
      T j (loc j (TestFunction.monoCLM ℝ g)) = T i (split i j g)) :
    ∃! G : 𝓓'(Ω, ℝ), ∀ i (g : 𝓓(chart i, ℝ)),
      G (TestFunction.monoCLM ℝ g) = T i g := by
  classical
  let total : 𝓓(Ω, ℝ) → ℝ := fun f => ∑ j : ι, T j (loc j f)
  have hadd (f g : 𝓓(Ω, ℝ)) : total (f + g) = total f + total g := by
    simp [total, map_add, Finset.sum_add_distrib]
  have hsmul (c : ℝ) (f : 𝓓(Ω, ℝ)) : total (c • f) = c • total f := by
    simp [total, map_smul, smul_eq_mul, Finset.mul_sum]
  have hcont : Continuous total := by
    exact continuous_finsetSum _ (fun j _ => (T j).continuous.comp (loc j).continuous)
  let G : 𝓓'(Ω, ℝ) := TestFunction.mkCLM ℝ total hadd hsmul
    (fun K hK => hcont.comp (TestFunction.continuous_ofSupportedIn hK))
  have heval (f : 𝓓(Ω, ℝ)) : G f = ∑ j : ι, T j (loc j f) := rfl
  have hG : ∀ i (g : 𝓓(chart i, ℝ)), G (TestFunction.monoCLM ℝ g) = T i g := by
    intro i g
    calc
      _ = ∑ j : ι, T j (loc j (TestFunction.monoCLM ℝ g)) := heval _
      _ = ∑ j : ι, T i (split i j g) := Finset.sum_congr rfl (fun j _ => hCompat i j g)
      _ = T i g := by rw [← map_sum, hSplit]
  refine ⟨G, hG, ?_⟩
  intro G' hG'
  apply ContinuousLinearMap.ext
  intro f
  calc
    G' f = G' (∑ j : ι, TestFunction.monoCLM ℝ (loc j f)) := by rw [hPartition]
    _ = ∑ j : ι, T j (loc j f) := by rw [map_sum]; exact Finset.sum_congr rfl (fun j _ => hG' j (loc j f))
    _ = G f := (heval f).symm

/-- If two extensions agree off a collision locus, localizing a zero-jet
test ever closer to it does not change their difference. A proven
geometrically shrinking bound on the localized difference forces it to
vanish. The existence and seminorm estimates for the cutoffs are explicit
premises of this analytic step. -/
theorem extension_difference_zero_from_localization {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω U : Opens E}
    (hU : U ≤ Ω) (R₁ R₂ : 𝓓'(Ω, ℝ))
    (h : ∀ g : 𝓓(U, ℝ),
      R₁ (TestFunction.monoCLM ℝ g) = R₂ (TestFunction.monoCLM ℝ g))
    (f : 𝓓(Ω, ℝ)) (g : ℕ → 𝓓(Ω, ℝ))
    (hoff : ∀ n, tsupport (f - g n) ⊆ U)
    (q C : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (hshrink : ∀ n, ‖(R₁ - R₂) (g n)‖ ≤ C*q^n) :
    (R₁ - R₂) f = 0 := by
  have heq : ∀ n, (R₁ - R₂) f = (R₁ - R₂) (g n) := by
    intro n
    have hz := extension_difference_vanishes_off_locus hU R₁ R₂ h (f - g n) (hoff n)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have ht : Filter.Tendsto (fun n : ℕ => C*q^n) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1)
  have hz : ‖(R₁ - R₂) f‖ ≤ 0 := ge_of_tendsto ht
    (Filter.Eventually.of_forall (fun n => by rw [heq n]; exact hshrink n))
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))


open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Positive inverse proper-time moments, retaining the entire mass factor. -/
noncomputable def massLaplaceMoment (k : ℕ) (m s : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, t^k * Real.exp (-s*t-m^2/(4*t))

theorem exponential_moment_integrable (k : ℕ) (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t^k * Real.exp (-s*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
    (b := s) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k) : -1 < (k : ℝ)) (by norm_num) hs
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

theorem exponential_moment_integral (k : ℕ) (s : ℝ) (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, t^k * Real.exp (-s*t)) = (k.factorial : ℝ) / s^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ)+1) (r := s) (by positivity) hs
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  rw [show (k : ℝ) + 1 = ((k+1 : ℕ) : ℝ) by push_cast; ring] at h
  simp only [Real.rpow_natCast, ← neg_mul, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm]
  exact h

theorem mass_laplace_moment_bound (k : ℕ) (m s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t^k * Real.exp (-s*t-m^2/(4*t))) (Ioi 0) ∧
      0 ≤ massLaplaceMoment k m s ∧ massLaplaceMoment k m s ≤ (k.factorial : ℝ) / s^(k+1) := by
  have hle : (fun t : ℝ => t^k * Real.exp (-s*t-m^2/(4*t))) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t^k * Real.exp (-s*t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
      (pow_nonneg ht.le _)
  have hmeas : Measurable (fun t : ℝ => t^k * Real.exp (-s*t-m^2/(4*t))) := by fun_prop
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t^k * Real.exp (-s*t-m^2/(4*t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  have hint := (exponential_moment_integrable k s hs).mono' hmeas.aestronglyMeasurable (by
    filter_upwards [hle, hnon] with t ht hn
    change |t^k * Real.exp (-s*t-m^2/(4*t))| ≤ _
    rw [abs_of_nonneg hn]
    exact ht)
  refine ⟨hint, integral_nonneg_of_ae hnon, ?_⟩
  rw [← exponential_moment_integral k s hs]
  exact integral_mono_ae hint (exponential_moment_integrable k s hs) hle

theorem mass_laplace_moment_hasDerivAt (k : ℕ) (m s : ℝ) (hs : 0 < s) :
    HasDerivAt (massLaplaceMoment k m) (-massLaplaceMoment (k+1) m s) s := by
  let F := fun z t : ℝ => t^k * Real.exp (-z*t-m^2/(4*t))
  let D := fun z t : ℝ => -(t^(k+1)*Real.exp (-z*t-m^2/(4*t)))
  have hFm : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun z => (show Measurable (F z) by dsimp [F]; fun_prop).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (D s) (volume.restrict (Ioi 0)) :=
    (show Measurable (D s) by dsimp [D]; fun_prop).aestronglyMeasurable
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Ioi (s/2),
      ‖D z t‖ ≤ t^(k+1)*Real.exp (-(s/2)*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have ht' : 0 < t := ht
    have hz' : s/2 < z := hz
    rw [show ‖D z t‖ = t^(k+1)*Real.exp (-z*t-m^2/(4*t)) by
      dsimp [D]; rw [abs_neg, abs_of_nonneg (by positivity)]]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg ht'.le _)
    calc
      _ ≤ -z*t := sub_le_self _ (by positivity)
      _ ≤ -(s/2)*t := mul_le_mul_of_nonneg_right (by linarith) ht'.le
  have hd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Ioi (s/2),
      HasDerivAt (F · t) (D z t) z := by
    filter_upwards [] with t
    intro z hz
    have h := (((((hasDerivAt_id z).neg.mul_const t).sub_const (m^2/(4*t))).exp).const_mul (t^k))
    convert h using 1 <;> dsimp [F, D, id] <;> simp only [pow_succ] <;> ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (Ioi_mem_nhds (show s/2 < s by linarith)) hFm
    (mass_laplace_moment_bound k m s hs).1 hDm hb
    (exponential_moment_integrable (k+1) (s/2) (by positivity)) hd
  have hh := H.2
  dsimp [F, D] at hh
  rw [integral_neg] at hh
  exact hh

theorem mass_laplace_moment_iteratedDeriv (n k : ℕ) (m s : ℝ) (hs : 0 < s) :
    iteratedDeriv n (massLaplaceMoment k m) s = (-1 : ℝ)^n * massLaplaceMoment (k+n) m s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (massLaplaceMoment k m) =ᶠ[𝓝 s]
        (fun z => (-1 : ℝ)^n * massLaplaceMoment (k+n) m z) :=
      (eventually_gt_nhds hs).mono fun z hz => ih z hz
    rw [iteratedDeriv_succ, he.deriv_eq,
      ((mass_laplace_moment_hasDerivAt (k+n) m s hs).const_mul ((-1 : ℝ)^n)).deriv]
    rw [pow_succ]
    ring_nf

theorem heat_radial_laplace_identity (m d : ℝ) (hd : 0 < d) :
    heatRadialKernel m d = massLaplaceMoment 0 m (d^2) / (4*Real.pi^2) := by
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u-(m^2*d^2/4)/u)) 0 (show 0 < d^2 by positivity)
  simp only [mul_zero, smul_eq_mul] at h
  have he : (fun t : ℝ => Real.exp (-(d^2*t)-(m^2*d^2/4)/(d^2*t))) =
      (fun t : ℝ => Real.exp (-d^2*t-m^2/(4*t))) := by
    funext t
    congr 1
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [hd.ne', ht]
  rw [he] at h
  simp only [heatRadialKernel, heatMassFactor, massLaplaceMoment, pow_zero, one_mul]
  rw [h]
  ring


/-- Each radial differentiation history has its own coefficient, radial
power and untouched mass moment. Zero coefficients are kept. -/
structure RadialContributor where
  coeff : ℝ
  power : ℕ
  moment : ℕ

noncomputable def radialLeft (a : RadialContributor) : RadialContributor :=
  ⟨a.coeff * a.power, a.power-1, a.moment⟩

noncomputable def radialRight (a : RadialContributor) : RadialContributor :=
  ⟨-2*a.coeff, a.power+1, a.moment+1⟩

noncomputable def radialStep (xs : List RadialContributor) : List RadialContributor :=
  xs.flatMap fun a => [radialLeft a, radialRight a]

noncomputable def radialLedger : ℕ → List RadialContributor
  | 0 => [⟨1, 0, 0⟩]
  | n+1 => radialStep (radialLedger n)

noncomputable def radialEval (m d : ℝ) (a : RadialContributor) : ℝ :=
  a.coeff * d^a.power * massLaplaceMoment a.moment m (d^2)

noncomputable def radialLedgerEval (m d : ℝ) (xs : List RadialContributor) : ℝ :=
  (xs.map (radialEval m d)).sum

/-- Exact history count: both product-rule children remain, even when zero. -/
theorem radial_step_count (xs : List RadialContributor) :
    (radialStep xs).length = 2*xs.length := by
  induction xs with
  | nil => simp [radialStep]
  | cons a xs ih => simp [radialStep] at ih ⊢; omega

theorem radial_ledger_count (n : ℕ) : (radialLedger n).length = 2^n := by
  induction n with
  | zero => simp [radialLedger]
  | succ n ih => rw [radialLedger, radial_step_count, ih, pow_succ]; omega

/-- Actual derivative of a single retained term, including the zero branch. -/
theorem radial_contributor_hasDerivAt (m d : ℝ) (hd : 0 < d) (a : RadialContributor) :
    HasDerivAt (fun z => radialEval m z a)
      (radialEval m d (radialLeft a) + radialEval m d (radialRight a)) d := by
  have hpow := ((hasDerivAt_id d).pow a.power).const_mul a.coeff
  have hm := (mass_laplace_moment_hasDerivAt a.moment m (d^2) (by positivity)).comp d
    ((hasDerivAt_id d).pow 2)
  convert hpow.mul hm using 1
  · rfl
  · simp only [radialEval, radialLeft, radialRight, Function.comp_apply, Pi.pow_apply, Pi.mul_apply, id_eq,
      Nat.reduceSub, Nat.cast_ofNat, pow_one, pow_succ]
    ring

/-- Differentiate a ledger exactly, with no quotienting or cancellation of labels. -/
theorem radial_step_hasDerivAt (m d : ℝ) (hd : 0 < d) (xs : List RadialContributor) :
    HasDerivAt (fun z => radialLedgerEval m z xs) (radialLedgerEval m d (radialStep xs)) d := by
  induction xs with
  | nil => simpa [radialLedgerEval, radialStep] using hasDerivAt_const d (0 : ℝ)
  | cons a xs ih =>
    have h := (radial_contributor_hasDerivAt m d hd a).add ih
    convert h using 1
    · rfl
    · simp [radialLedgerEval, radialStep, add_assoc]

/-- Every order is an actual iterated radial derivative of the original
heat-integral kernel, not a formal differentiation rule alone. -/
theorem heat_radial_iteratedDeriv_ledger (n : ℕ) (m d : ℝ) (hd : 0 < d) :
    iteratedDeriv n (heatRadialKernel m) d =
      radialLedgerEval m d (radialLedger n)/(4*Real.pi^2) := by
  induction n generalizing d with
  | zero => simpa [radialLedgerEval, radialLedger, radialEval] using heat_radial_laplace_identity m d hd
  | succ n ih =>
    have he : iteratedDeriv n (heatRadialKernel m) =ᶠ[𝓝 d]
      (fun z => radialLedgerEval m z (radialLedger n)/(4*Real.pi^2)) :=
      (eventually_gt_nhds hd).mono fun z hz => ih z hz
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact ((radial_step_hasDerivAt m d hd (radialLedger n)).div_const _).deriv

/-- Each nonzero history has the correct homogeneity; histories of zero
coefficient stay in the ledger without needing an artificial exponent. -/
theorem radial_ledger_degree (n : ℕ) (a : RadialContributor) (ha : a ∈ radialLedger n) :
    a.coeff = 0 ∨ 2*a.moment = n+a.power := by
  induction n generalizing a with
  | zero =>
    simp [radialLedger] at ha
    subst a
    exact Or.inr (by decide)
  | succ n ih =>
    rw [radialLedger, radialStep, List.mem_flatMap] at ha
    obtain ⟨b, hb, ha⟩ := ha
    have h := ih b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases h with h | h
      · left; simp [radialLeft, h]
      · by_cases hp : b.power = 0
        · left; simp [radialLeft, hp]
        · right; simp only [radialLeft]; omega
    · rcases h with h | h
      · left; simp [radialRight, h]
      · right; simp only [radialRight]; omega

noncomputable def radialWeight (a : RadialContributor) : ℝ :=
  |a.coeff| * a.moment.factorial

theorem radial_contributor_scale_bound (n : ℕ) (m d : ℝ) (hd : 0 < d)
    (a : RadialContributor) (ha : a ∈ radialLedger n) :
    |radialEval m d a| ≤ radialWeight a / d^(n+2) := by
  rcases radial_ledger_degree n a ha with h | h
  · simp [radialEval, radialWeight, h]
  have H := (mass_laplace_moment_bound a.moment m (d^2) (by positivity))
  rw [radialEval, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hd.le _), abs_of_nonneg H.2.1]
  calc
    _ ≤ |a.coeff| *d^a.power*((a.moment.factorial : ℝ)/(d^2)^(a.moment+1)) :=
      mul_le_mul_of_nonneg_left H.2.2 (by positivity)
    _ = radialWeight a / d^(n+2) := by
      rw [radialWeight, ← pow_mul, show 2*(a.moment+1) = a.power+(n+2) by omega, pow_add]
      field_simp [hd.ne']

theorem radial_ledger_scale_bound (n : ℕ) (m d : ℝ) (hd : 0 < d) :
    |radialLedgerEval m d (radialLedger n)| ≤ ((radialLedger n).map radialWeight).sum / d^(n+2) := by
  generalize hx : radialLedger n = xs
  have H : ∀ a ∈ xs, |radialEval m d a| ≤ radialWeight a / d^(n+2) := by
    intro a ha
    exact radial_contributor_scale_bound n m d hd a (hx.symm ▸ ha)
  clear hx
  induction xs with
  | nil => simp [radialLedgerEval]
  | cons a xs ih =>
    simp only [radialLedgerEval, List.map_cons, List.sum_cons] at *
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add (H a (by simp))
      (ih (fun b hb => H b (by simp [hb]))))

/-- Actual all-order radial ultraviolet bound with every history retained. -/
theorem heat_radial_all_order_bound (n : ℕ) (m d : ℝ) (hd : 0 < d) :
    |iteratedDeriv n (heatRadialKernel m) d| ≤
      ((radialLedger n).map radialWeight).sum / (4*Real.pi^2*d^(n+2)) := by
  rw [heat_radial_iteratedDeriv_ledger n m d hd, abs_div, abs_of_pos (by positivity : 0 < 4*Real.pi^2)]
  calc
    _ ≤ (((radialLedger n).map radialWeight).sum / d^(n+2))/(4*Real.pi^2) :=
      div_le_div_of_nonneg_right (radial_ledger_scale_bound n m d hd) (by positivity)
    _ = _ := by ring

/-- A scale-uniform differentiated edge estimate, for all positive
relative separations and all derivative orders. -/
theorem heat_radial_derivative_scaling (n : ℕ) (m d scale : ℝ) (hd : 0 < d)
    (hs : 0 < scale) :
    scale^(n+2) * |iteratedDeriv n (heatRadialKernel m) (scale*d)| ≤
      ((radialLedger n).map radialWeight).sum / (4*Real.pi^2*d^(n+2)) := by
  calc
    _ ≤ scale^(n+2) * (((radialLedger n).map radialWeight).sum /
      (4*Real.pi^2*(scale*d)^(n+2))) := mul_le_mul_of_nonneg_left
        (heat_radial_all_order_bound n m (scale*d) (mul_pos hs hd)) (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp [Real.pi_ne_zero, hs.ne', hd.ne']

/-- Every labeled edge keeps its mass and its radial derivative order.
This is a separated-edge estimate, not a collision-diagonal extension. -/
theorem labeled_differentiated_edge_scaling {ι : Type*} (edges : Finset ι)
    (mass dist : ι → ℝ) (orders : ι → ℕ) (scale : ℝ) (hs : 0 < scale)
    (hd : ∀ e ∈ edges, 0 < dist e) :
    scale^(∑ e ∈ edges, (orders e+2)) *
      (∏ e ∈ edges, |iteratedDeriv (orders e) (heatRadialKernel (mass e)) (scale*dist e)|) ≤
      ∏ e ∈ edges, ((radialLedger (orders e)).map radialWeight).sum /
        (4*Real.pi^2*(dist e)^(orders e+2)) := by
  calc
    _ = ∏ e ∈ edges, scale^(orders e+2) *
        |iteratedDeriv (orders e) (heatRadialKernel (mass e)) (scale*dist e)| := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun e he => mul_nonneg (by positivity) (abs_nonneg _))
      (fun e he => heat_radial_derivative_scaling (orders e) (mass e) (dist e) scale (hd e he) hs)



/-! V4: actual mixed spatial and graph-chart derivatives and integrated shell bounds. -/

open Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology RealInnerProductSpace ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A labeled occurrence is selected, not a distinct vector: repetitions remain. -/
def linearSelections : List E → List (E × List E)
  | [] => []
  | w::ws => (w,ws) :: (linearSelections ws).map (fun p => (p.1,w::p.2))

noncomputable def linearProduct (x : E) (ws : List E) : ℝ :=
  (ws.map fun w => ⟪x,w⟫).prod

noncomputable def linearSelectionEval (x v : E) (ws : List E) : ℝ :=
  ((linearSelections ws).map fun p => ⟪v,p.1⟫ * linearProduct x p.2).sum

theorem linear_selection_count (ws : List E) : (linearSelections ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [linearSelections, ih]

theorem linear_selection_degree (ws : List E) (p : E × List E)
    (hp : p ∈ linearSelections ws) : p.2.length + 1 = ws.length := by
  induction ws generalizing p with
  | nil => simp [linearSelections] at hp
  | cons w ws ih =>
    simp only [linearSelections, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩
    · rfl
    · have h := ih q hq
      simp only [List.length_cons]
      omega

theorem linear_selection_eval_cons (x v w : E) (ws : List E) :
    linearSelectionEval x v (w::ws) =
      ⟪v,w⟫ * linearProduct x ws + ⟪x,w⟫ * linearSelectionEval x v ws := by
  simp only [linearSelectionEval, linearSelections, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_apply, linearProduct, List.prod_cons]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, List.map_cons, List.prod_cons]
  ring

theorem affine_line_hasDerivAt (x v : E) :
    HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

theorem linear_product_hasDerivAt (x v : E) (ws : List E) :
    HasDerivAt (fun t : ℝ => linearProduct (x+t • v) ws)
      (linearSelectionEval x v ws) 0 := by
  induction ws with
  | nil => simpa [linearProduct, linearSelectionEval, linearSelections] using
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | cons w ws ih =>
    have h := (affine_line_hasDerivAt x v).inner ℝ (hasDerivAt_const (0 : ℝ) w)
    have hm := h.mul ih
    rw [linear_selection_eval_cons]
    convert hm using 1
    · funext t; simp [linearProduct]
    · simp [linearProduct]

theorem norm_square_line_hasDerivAt (x v : E) :
    HasDerivAt (fun t : ℝ => ‖x+t • v‖^2) (2*⟪x,v⟫) 0 := by
  have h := (affine_line_hasDerivAt x v).inner ℝ (affine_line_hasDerivAt x v)
  convert h using 1
  · funext t
    rw [real_inner_self_eq_norm_sq]
  · simp [real_inner_comm v x]
    ring

/-- Every term stores its own coefficient, list of linear factors, and moment. -/
structure SpatialContributor (E : Type*) where
  coeff : ℝ
  linear : List E
  moment : ℕ

noncomputable def spatialContributorEval (m : ℝ) (x : E) (a : SpatialContributor E) : ℝ :=
  a.coeff * linearProduct x a.linear * massLaplaceMoment a.moment m (‖x‖^2)

noncomputable def spatialContributorStep (v : E) (a : SpatialContributor E) :
    List (SpatialContributor E) :=
  ⟨-2*a.coeff, v::a.linear, a.moment+1⟩ ::
    (linearSelections a.linear).map (fun p => ⟨a.coeff*⟪v,p.1⟫,p.2,a.moment⟩)

noncomputable def spatialStep (v : E) (xs : List (SpatialContributor E)) :
    List (SpatialContributor E) :=
  xs.flatMap (spatialContributorStep v)

noncomputable def spatialLedger (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    List E → List (SpatialContributor E)
  | [] => [⟨1,[],0⟩]
  | v::vs => spatialStep v (spatialLedger E vs)

noncomputable def spatialEval (m : ℝ) (x : E) (xs : List (SpatialContributor E)) : ℝ :=
  (xs.map (spatialContributorEval m x)).sum

theorem spatial_child_count (v : E) (a : SpatialContributor E) :
    (spatialContributorStep v a).length = 1 + a.linear.length := by
  simp [spatialContributorStep, linear_selection_count, Nat.add_comm]

theorem spatial_step_eval (m : ℝ) (x v : E) (a : SpatialContributor E) :
    spatialEval m x (spatialContributorStep v a) =
      -2*a.coeff * (⟪x,v⟫ * linearProduct x a.linear) *
        massLaplaceMoment (a.moment+1) m (‖x‖^2) +
      a.coeff * linearSelectionEval x v a.linear * massLaplaceMoment a.moment m (‖x‖^2) := by
  simp only [spatialEval, spatialContributorStep, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_apply, spatialContributorEval, linearProduct, List.prod_cons]
  congr 1
  rw [linearSelectionEval, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, spatialContributorEval, linearProduct]
  ring

theorem spatial_contributor_hasDerivAt (m : ℝ) (x v : E) (hx : x ≠ 0)
    (a : SpatialContributor E) :
    HasDerivAt (fun t : ℝ => spatialContributorEval m (x+t • v) a)
      (spatialEval m x (spatialContributorStep v a)) 0 := by
  have hMM : HasDerivAt (massLaplaceMoment a.moment m)
      (-massLaplaceMoment (a.moment+1) m (‖x‖^2)) (‖x+(0 : ℝ) • v‖^2) := by
    simpa using mass_laplace_moment_hasDerivAt a.moment m (‖x‖^2) (by positivity)
  have hM := hMM.comp (0 : ℝ) (norm_square_line_hasDerivAt x v)
  have hP := (linear_product_hasDerivAt x v a.linear).const_mul a.coeff
  have h := hP.mul hM
  rw [spatial_step_eval]
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, zero_smul, add_zero]
    ring

theorem spatial_step_hasDerivAt (m : ℝ) (x v : E) (hx : x ≠ 0)
    (xs : List (SpatialContributor E)) :
    HasDerivAt (fun t : ℝ => spatialEval m (x+t • v) xs)
      (spatialEval m x (spatialStep v xs)) 0 := by
  induction xs with
  | nil => simpa [spatialEval, spatialStep] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons a xs ih =>
    have h := (spatial_contributor_hasDerivAt m x v hx a).add ih
    convert h using 1
    · rfl
    · simp [spatialEval, spatialStep]

noncomputable def spatialHeatKernel (m : ℝ) (x : E) : ℝ :=
  massLaplaceMoment 0 m (‖x‖^2) / (4*Real.pi^2)

/-- Ordinary iterated mixed directional derivative, in the stated order. -/
noncomputable def mixedDerivative (f : E → ℝ) : List E → E → ℝ
  | [], x => f x
  | v::vs, x => deriv (fun t : ℝ => mixedDerivative f vs (x+t • v)) 0

theorem spatial_heat_kernel_identity (m : ℝ) (x : E) (hx : x ≠ 0) :
    spatialHeatKernel m x = heatRadialKernel m ‖x‖ := by
  symm
  exact heat_radial_laplace_identity m ‖x‖ (norm_pos_iff.mpr hx)

theorem spatial_mixed_derivative_ledger (m : ℝ) (vs : List E) (x : E) (hx : x ≠ 0) :
    mixedDerivative (spatialHeatKernel m) vs x =
      spatialEval m x (spatialLedger E vs)/(4*Real.pi^2) := by
  induction vs generalizing x with
  | nil => simp [mixedDerivative, spatialHeatKernel, spatialEval, spatialLedger,
      spatialContributorEval, linearProduct]
  | cons v vs ih =>
    have hne : ∀ᶠ t : ℝ in 𝓝 0, x+t • v ≠ 0 := by
      have hc : Continuous (fun t : ℝ => x+t • v) := by fun_prop
      have h₀ : {y : E | y ≠ 0} ∈ 𝓝 (x+(0 : ℝ) • v) := by
        simpa using (isOpen_ne.mem_nhds hx : {y : E | y ≠ 0} ∈ 𝓝 x)
      exact hc.continuousAt.preimage_mem_nhds h₀
    have he : (fun t : ℝ => mixedDerivative (spatialHeatKernel m) vs (x+t • v)) =ᶠ[𝓝 0]
        (fun t : ℝ => spatialEval m (x+t • v) (spatialLedger E vs)/(4*Real.pi^2)) :=
      hne.mono fun t ht => ih (x+t • v) ht
    rw [mixedDerivative, he.deriv_eq]
    exact ((spatial_step_hasDerivAt m x v hx (spatialLedger E vs)).div_const _).deriv

theorem spatial_ledger_degree (vs : List E) (a : SpatialContributor E)
    (ha : a ∈ spatialLedger E vs) : 2*a.moment = vs.length + a.linear.length := by
  induction vs generalizing a with
  | nil => simp [spatialLedger] at ha; subst a; simp
  | cons v vs ih =>
    rw [spatialLedger, spatialStep, List.mem_flatMap] at ha
    obtain ⟨b,hb,ha⟩ := ha
    have H := ih b hb
    simp only [spatialContributorStep, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨p,hp,rfl⟩
    · simp only [List.length_cons]; omega
    · have h := linear_selection_degree b.linear p hp
      simp only [List.length_cons]; omega

noncomputable def spatialWeight (a : SpatialContributor E) : ℝ :=
  |a.coeff| * ((a.linear.map fun w => ‖w‖).prod) * a.moment.factorial

theorem linear_product_bound (x : E) (ws : List E) :
    |linearProduct x ws| ≤ ‖x‖^ws.length * (ws.map fun w => ‖w‖).prod := by
  induction ws with
  | nil => simp [linearProduct]
  | cons w ws ih =>
    change |⟪x,w⟫ * linearProduct x ws| ≤ ‖x‖^(ws.length+1) * (‖w‖ * (ws.map fun w => ‖w‖).prod)
    rw [abs_mul]
    calc
      _ ≤ (‖x‖ * ‖w‖) * (‖x‖^ws.length * (ws.map fun w => ‖w‖).prod) :=
        mul_le_mul (abs_real_inner_le_norm x w) ih (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem linear_norm_product_nonneg (ws : List E) : 0 ≤ (ws.map fun w => ‖w‖).prod := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg (norm_nonneg _) ih

theorem spatial_contributor_bound (m : ℝ) (x : E) (hx : x ≠ 0) (vs : List E)
    (a : SpatialContributor E) (ha : a ∈ spatialLedger E vs) :
    |spatialContributorEval m x a| ≤ spatialWeight a / ‖x‖^(vs.length+2) := by
  have hd := norm_pos_iff.mpr hx
  have H := mass_laplace_moment_bound a.moment m (‖x‖^2) (by positivity)
  have hdegree := spatial_ledger_degree vs a ha
  rw [spatialContributorEval, abs_mul, abs_mul, abs_of_nonneg H.2.1]
  calc
    _ ≤ |a.coeff| * (‖x‖^a.linear.length * (a.linear.map fun w => ‖w‖).prod) *
        (↑a.moment.factorial / (‖x‖^2)^(a.moment+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (linear_product_bound x a.linear) (abs_nonneg _))
        H.2.2 H.2.1 (mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg hd.le _) (linear_norm_product_nonneg _)))
    _ = _ := by
      rw [spatialWeight, ← pow_mul,
        show 2*(a.moment+1)=a.linear.length+(vs.length+2) by omega, pow_add]
      field_simp [hd.ne']

theorem spatial_ledger_bound (m : ℝ) (x : E) (hx : x ≠ 0) (vs : List E) :
    |spatialEval m x (spatialLedger E vs)| ≤
      ((spatialLedger E vs).map spatialWeight).sum / ‖x‖^(vs.length+2) := by
  generalize hg : spatialLedger E vs = xs
  have H : ∀ a ∈ xs, |spatialContributorEval m x a| ≤ spatialWeight a / ‖x‖^(vs.length+2) :=
    fun a ha => spatial_contributor_bound m x hx vs a (hg.symm ▸ ha)
  clear hg
  induction xs with
  | nil => simp [spatialEval]
  | cons a xs ih =>
    simp only [spatialEval, List.map_cons, List.sum_cons] at *
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add (H a (by simp))
      (ih (fun b hb => H b (by simp [hb]))))

theorem spatial_mixed_derivative_bound (m : ℝ) (x : E) (hx : x ≠ 0) (vs : List E) :
    |mixedDerivative (spatialHeatKernel m) vs x| ≤
      ((spatialLedger E vs).map spatialWeight).sum / (4*Real.pi^2*‖x‖^(vs.length+2)) := by
  rw [spatial_mixed_derivative_ledger m vs x hx, abs_div, abs_of_pos (by positivity : 0 < 4*Real.pi^2)]
  calc
    _ ≤ (((spatialLedger E vs).map spatialWeight).sum / ‖x‖^(vs.length+2))/(4*Real.pi^2) :=
      div_le_div_of_nonneg_right (spatial_ledger_bound m x hx vs) (by positivity)
    _ = _ := by ring


/-- The selected occurrence and each remaining occurrence come from the input list. -/
theorem linear_selection_members (ws : List E) (p : E × List E)
    (hp : p ∈ linearSelections ws) :
    p.1 ∈ ws ∧ ∀ w ∈ p.2, w ∈ ws := by
  induction ws generalizing p with
  | nil => simp [linearSelections] at hp
  | cons w ws ih =>
    simp only [linearSelections, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩
    · exact ⟨by simp, fun z hz => List.mem_cons_of_mem _ hz⟩
    · obtain ⟨h1,h2⟩ := ih q hq
      refine ⟨by simp [h1], ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz ⊢
      exact hz.imp id (h2 z)

theorem spatial_ledger_moment_le (vs : List E) (a : SpatialContributor E)
    (ha : a ∈ spatialLedger E vs) : a.moment ≤ vs.length := by
  induction vs generalizing a with
  | nil => simp [spatialLedger] at ha; subst a; simp
  | cons v vs ih =>
    rw [spatialLedger, spatialStep, List.mem_flatMap] at ha
    obtain ⟨b,hb,ha⟩ := ha
    have h := ih b hb
    simp only [spatialContributorStep, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨p,hp,rfl⟩ <;> simp only [List.length_cons] <;> omega

theorem spatial_step_count_bound (v : E) (xs : List (SpatialContributor E)) (B : ℕ)
    (h : ∀ a ∈ xs, a.linear.length+1 ≤ B) : (spatialStep v xs).length ≤ B*xs.length := by
  induction xs with
  | nil => simp [spatialStep]
  | cons a xs ih =>
    change ((spatialContributorStep v a) ++ spatialStep v xs).length ≤ B*(xs.length+1)
    rw [List.length_append, spatial_child_count, Nat.mul_succ]
    exact Nat.add_le_add (by simpa [Nat.add_comm] using h a (by simp))
      (ih fun b hb => h b (by simp [hb])) |>.trans_eq (Nat.add_comm _ _)

theorem spatial_ledger_count_bound (vs : List E) : (spatialLedger E vs).length ≤ vs.length.factorial := by
  induction vs with
  | nil => simp [spatialLedger]
  | cons v vs ih =>
    have h : ∀ a ∈ spatialLedger E vs, a.linear.length+1 ≤ vs.length+1 := by
      intro a ha
      have h1 := spatial_ledger_degree vs a ha
      have h2 := spatial_ledger_moment_le vs a ha
      omega
    rw [spatialLedger, List.length_cons, Nat.factorial_succ]
    exact (spatial_step_count_bound v (spatialLedger E vs) (vs.length+1) h).trans (Nat.mul_le_mul_left _ ih)

theorem spatial_ledger_uniform_coeff (vs : List E) (hv : ∀ v ∈ vs, ‖v‖ ≤ 1)
    (a : SpatialContributor E) (ha : a ∈ spatialLedger E vs) :
    |a.coeff| ≤ (2 : ℝ)^vs.length ∧ ∀ w ∈ a.linear, ‖w‖ ≤ 1 := by
  induction vs generalizing a with
  | nil => simp [spatialLedger] at ha; subst a; simp
  | cons v vs ih =>
    rw [spatialLedger, spatialStep, List.mem_flatMap] at ha
    obtain ⟨b,hb,ha⟩ := ha
    obtain ⟨hC,hL⟩ := ih (fun w hw => hv w (by simp [hw])) b hb
    have hv₁ := hv v (by simp)
    simp only [spatialContributorStep, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨p,hp,rfl⟩
    · constructor
      · simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), List.length_cons, pow_succ]
        linarith
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | h
        · exact hv₁
        · exact hL w h
    · obtain ⟨h1,h2⟩ := linear_selection_members b.linear p hp
      constructor
      · simp only [abs_mul, List.length_cons, pow_succ]
        have hi : |⟪v,p.1⟫| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans (mul_le_one₀ hv₁ (norm_nonneg _) (hL _ h1))
        calc
          _ ≤ |b.coeff| := mul_le_of_le_one_right (abs_nonneg _) hi
          _ ≤ _ := hC.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) vs.length])
      · exact fun w hw => hL w (h2 w hw)

theorem linear_norm_product_le_one (ws : List E) (h : ∀ w ∈ ws, ‖w‖ ≤ 1) :
    (ws.map fun w => ‖w‖).prod ≤ 1 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_le_one₀ (h w (by simp)) (linear_norm_product_nonneg _) (ih fun z hz => h z (by simp [hz]))

theorem spatial_uniform_weight_bound (vs : List E) (hv : ∀ v ∈ vs, ‖v‖ ≤ 1)
    (a : SpatialContributor E) (ha : a ∈ spatialLedger E vs) :
    spatialWeight a ≤ (2 : ℝ)^vs.length * vs.length.factorial := by
  obtain ⟨hc,hL⟩ := spatial_ledger_uniform_coeff vs hv a ha
  have hn := linear_norm_product_nonneg a.linear
  have hL' := linear_norm_product_le_one a.linear hL
  have hf : (a.moment.factorial : ℝ) ≤ vs.length.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (spatial_ledger_moment_le vs a ha))
  rw [spatialWeight]
  exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hL').trans hc) hf (by positivity) (by positivity)

theorem spatial_uniform_sum_bound (vs : List E) (hv : ∀ v ∈ vs, ‖v‖ ≤ 1) :
    ((spatialLedger E vs).map spatialWeight).sum ≤ (2 : ℝ)^vs.length * (vs.length.factorial : ℝ)^2 := by
  have H := spatial_ledger_count_bound vs
  let B : ℝ := (2 : ℝ)^vs.length * vs.length.factorial
  have h : ∀ a ∈ spatialLedger E vs, spatialWeight a ≤ B :=
    fun a ha => spatial_uniform_weight_bound vs hv a ha
  generalize hg : spatialLedger E vs = xs at H h ⊢
  have Hsum : (xs.map spatialWeight).sum ≤ xs.length * B := by
    clear H hg
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
  calc
    _ ≤ (vs.length.factorial : ℝ)*B :=
      Hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr H) (by dsimp [B]; positivity))
    _ = _ := by dsimp [B]; ring

/-- A single bound uniform over all sequences of unit-ball directions. -/
theorem spatial_mixed_derivative_uniform_bound (m : ℝ) (x : E) (hx : x ≠ 0) (vs : List E)
    (hv : ∀ v ∈ vs, ‖v‖ ≤ 1) :
    |mixedDerivative (spatialHeatKernel m) vs x| ≤
      ((2 : ℝ)^vs.length * (vs.length.factorial : ℝ)^2) / (4*Real.pi^2*‖x‖^(vs.length+2)) := by
  exact (spatial_mixed_derivative_bound m x hx vs).trans
    (div_le_div_of_nonneg_right (spatial_uniform_sum_bound vs hv) (by positivity))



/-- Existence of the next mixed line derivative at every nonzero separation. -/
theorem spatial_mixed_hasDerivAt (m : ℝ) (vs : List E) (x v : E) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => mixedDerivative (spatialHeatKernel m) vs (x+t • v))
      (mixedDerivative (spatialHeatKernel m) (v::vs) x) 0 := by
  have hc : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  have hne : ∀ᶠ t : ℝ in 𝓝 0, x+t • v ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using hx)
  have he : (fun t : ℝ => mixedDerivative (spatialHeatKernel m) vs (x+t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => spatialEval m (x+t • v) (spatialLedger E vs)/(4*Real.pi^2)) :=
    hne.mono fun t ht => spatial_mixed_derivative_ledger m vs (x+t • v) ht
  rw [spatial_mixed_derivative_ledger m (v::vs) x hx]
  exact ((spatial_step_hasDerivAt m x v hx (spatialLedger E vs)).div_const _).congr_of_eventuallyEq he

section Graph
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An edge occurrence has its own affine map, mass and ordered derivative directions.
A list of these records distinguishes parallel and coinciding edges. -/
structure ChartEdge (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  mass : ℝ
  linearMap : E →L[ℝ] F
  offset : F
  dirs : List F

noncomputable def chartEdgeEval (x : E) (a : ChartEdge E F) : ℝ :=
  mixedDerivative (spatialHeatKernel a.mass) a.dirs (a.linearMap x + a.offset)

def chartEdgeStep (v : E) (a : ChartEdge E F) : ChartEdge E F :=
  {a with dirs := a.linearMap v :: a.dirs}

noncomputable def chartStateEval (x : E) (xs : List (ChartEdge E F)) : ℝ :=
  (xs.map (chartEdgeEval x)).prod

def chartStateSafe (x : E) (xs : List (ChartEdge E F)) : Prop :=
  ∀ a ∈ xs, a.linearMap x + a.offset ≠ 0

/-- Exact product rule on a list: choose every edge occurrence once. -/
def chartAssignments (v : E) : List (ChartEdge E F) → List (List (ChartEdge E F))
  | [] => []
  | a::xs => (chartEdgeStep v a :: xs) :: (chartAssignments v xs).map (fun ys => a::ys)

def chartStep (v : E) (xs : List (List (ChartEdge E F))) : List (List (ChartEdge E F)) :=
  xs.flatMap (chartAssignments v)

def chartLedger (xs : List (ChartEdge E F)) : List E → List (List (ChartEdge E F))
  | [] => [xs]
  | v::vs => chartStep v (chartLedger xs vs)

noncomputable def chartLedgerEval (x : E) (xs : List (List (ChartEdge E F))) : ℝ :=
  (xs.map (chartStateEval x)).sum

theorem chart_edge_hasDerivAt (x v : E) (a : ChartEdge E F)
    (ha : a.linearMap x + a.offset ≠ 0) :
    HasDerivAt (fun t : ℝ => chartEdgeEval (x+t • v) a)
      (chartEdgeEval x (chartEdgeStep v a)) 0 := by
  have h := spatial_mixed_hasDerivAt a.mass a.dirs (a.linearMap x+a.offset) (a.linearMap v) ha
  convert h using 1
  · funext t
    simp only [chartEdgeEval, map_add, map_smul]
    rw [add_right_comm]
  · rfl

theorem chart_assignments_count (v : E) (xs : List (ChartEdge E F)) :
    (chartAssignments v xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [chartAssignments, ih]

theorem chart_assignment_length (v : E) (xs ys : List (ChartEdge E F))
    (hy : ys ∈ chartAssignments v xs) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [chartAssignments] at hy
  | cons a xs ih =>
    simp only [chartAssignments, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨zs,hz,rfl⟩
    · rfl
    · simp [ih zs hz]

theorem chart_assignment_safe (x v : E) (xs ys : List (ChartEdge E F))
    (hx : chartStateSafe x xs) (hy : ys ∈ chartAssignments v xs) :
    chartStateSafe x ys := by
  induction xs generalizing ys with
  | nil => simp [chartAssignments] at hy
  | cons a xs ih =>
    have hhead := hx a (by simp)
    have htail : chartStateSafe x xs := fun b hb => hx b (by simp [hb])
    simp only [chartAssignments, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨zs,hz,rfl⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hhead
      · exact htail b hb
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hhead
      · exact ih zs htail hz b hb

theorem chart_state_hasDerivAt (x v : E) (xs : List (ChartEdge E F))
    (hx : chartStateSafe x xs) :
    HasDerivAt (fun t : ℝ => chartStateEval (x+t • v) xs)
      (chartLedgerEval x (chartAssignments v xs)) 0 := by
  induction xs with
  | nil => simpa [chartStateEval, chartAssignments, chartLedgerEval] using
      hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | cons a xs ih =>
    have h := (chart_edge_hasDerivAt x v a (hx a (by simp))).mul
      (ih (fun b hb => hx b (by simp [hb])))
    convert h using 1
    · rfl
    · simp only [chartLedgerEval, chartAssignments, List.map_cons, List.sum_cons, List.map_map,
        zero_smul, add_zero, chartStateEval, List.prod_cons]
      congr 1
      rw [← List.sum_map_mul_left]
      congr 1

theorem chart_step_hasDerivAt (x v : E) (xs : List (List (ChartEdge E F)))
    (hx : ∀ ys ∈ xs, chartStateSafe x ys) :
    HasDerivAt (fun t : ℝ => chartLedgerEval (x+t • v) xs)
      (chartLedgerEval x (chartStep v xs)) 0 := by
  induction xs with
  | nil => simpa [chartLedgerEval, chartStep] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons ys xs ih =>
    have h := (chart_state_hasDerivAt x v ys (hx ys (by simp))).add
      (ih fun zs hz => hx zs (by simp [hz]))
    convert h using 1
    · rfl
    · simp [chartLedgerEval, chartStep]

theorem chart_ledger_safe (x : E) (xs : List (ChartEdge E F)) (vs : List E)
    (hx : chartStateSafe x xs) (ys : List (ChartEdge E F)) (hy : ys ∈ chartLedger xs vs) :
    chartStateSafe x ys := by
  induction vs generalizing ys with
  | nil => simp [chartLedger] at hy; simpa [hy] using hx
  | cons v vs ih =>
    rw [chartLedger, chartStep, List.mem_flatMap] at hy
    obtain ⟨zs,hz,hy⟩ := hy
    exact chart_assignment_safe x v zs ys (ih zs hz) hy

theorem chart_state_eventually_safe (x v : E) (xs : List (ChartEdge E F))
    (hx : chartStateSafe x xs) :
    ∀ᶠ t : ℝ in 𝓝 0, chartStateSafe (x+t • v) xs := by
  induction xs with
  | nil => exact Filter.Eventually.of_forall (by simp [chartStateSafe])
  | cons a xs ih =>
    have hhead := hx a (by simp)
    have hc : Continuous (fun t : ℝ => a.linearMap (x+t • v)+a.offset) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, a.linearMap (x+t • v)+a.offset ≠ 0 :=
      hc.continuousAt.eventually_ne (by simpa using hhead)
    filter_upwards [he, ih (fun b hb => hx b (by simp [hb]))] with t ht hs
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ht
    · exact hs b hb

/-- Actual mixed derivative of the whole finite graph in affine coordinates,
with no replacement by a product of preassigned derivatives. -/
theorem chart_mixed_derivative_ledger (x : E) (xs : List (ChartEdge E F)) (vs : List E)
    (hx : chartStateSafe x xs) :
    mixedDerivative (fun y => chartStateEval y xs) vs x =
      chartLedgerEval x (chartLedger xs vs) := by
  induction vs generalizing x with
  | nil => simp [mixedDerivative, chartLedgerEval, chartLedger]
  | cons v vs ih =>
    have he : (fun t : ℝ => mixedDerivative (fun y => chartStateEval y xs) vs (x+t • v)) =ᶠ[𝓝 0]
        (fun t : ℝ => chartLedgerEval (x+t • v) (chartLedger xs vs)) :=
      (chart_state_eventually_safe x v xs hx).mono fun t ht => ih (x+t • v) ht
    rw [mixedDerivative, he.deriv_eq]
    exact (chart_step_hasDerivAt x v (chartLedger xs vs)
      (fun ys hy => chart_ledger_safe x xs vs hx ys hy)).deriv

theorem chart_ledger_state_length (xs : List (ChartEdge E F)) (vs : List E)
    (ys : List (ChartEdge E F)) (hy : ys ∈ chartLedger xs vs) : ys.length = xs.length := by
  induction vs generalizing ys with
  | nil => simp [chartLedger] at hy; simp [hy]
  | cons v vs ih =>
    rw [chartLedger, chartStep, List.mem_flatMap] at hy
    obtain ⟨zs,hz,hy⟩ := hy
    exact (chart_assignment_length v zs ys hy).trans (ih zs hz)

theorem chart_step_count (v : E) (xs : List (List (ChartEdge E F))) (L : ℕ)
    (h : ∀ ys ∈ xs, ys.length = L) : (chartStep v xs).length = L*xs.length := by
  induction xs with
  | nil => simp [chartStep]
  | cons ys xs ih =>
    change ((chartAssignments v ys) ++ chartStep v xs).length = L*(xs.length+1)
    rw [List.length_append, chart_assignments_count, h ys (by simp), ih (fun zs hz => h zs (by simp [hz])),
      Nat.mul_succ, Nat.add_comm]

/-- The complete product-rule graph ledger has exactly E^n ordered histories. -/
theorem chart_ledger_count (xs : List (ChartEdge E F)) (vs : List E) :
    (chartLedger xs vs).length = xs.length^vs.length := by
  induction vs with
  | nil => simp [chartLedger]
  | cons v vs ih =>
    rw [chartLedger, chart_step_count v (chartLedger xs vs) xs.length
      (fun ys hy => chart_ledger_state_length xs vs ys hy), ih, List.length_cons, pow_succ, Nat.mul_comm]


/-- Every edge has a positive, common relative-separation lower bound on this chart. -/
def chartSeparated (x : E) (ρ : ℝ) (xs : List (ChartEdge E F)) : Prop :=
  ∀ a ∈ xs, ρ ≤ ‖a.linearMap x + a.offset‖

noncomputable def chartEdgeWeight (a : ChartEdge E F) : ℝ :=
  ((spatialLedger F a.dirs).map spatialWeight).sum / (4*Real.pi^2)

noncomputable def chartStateWeight (xs : List (ChartEdge E F)) : ℝ :=
  (xs.map chartEdgeWeight).prod

def chartStateOrder (xs : List (ChartEdge E F)) : ℕ :=
  (xs.map fun a => a.dirs.length+2).sum

theorem chart_assignment_order (v : E) (xs ys : List (ChartEdge E F))
    (hy : ys ∈ chartAssignments v xs) :
    chartStateOrder ys = chartStateOrder xs + 1 := by
  induction xs generalizing ys with
  | nil => simp [chartAssignments] at hy
  | cons a xs ih =>
    simp only [chartAssignments, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨zs,hz,rfl⟩
    · simp [chartStateOrder, chartEdgeStep]; omega
    · simp [chartStateOrder] at ih ⊢
      have h := ih zs hz
      omega

theorem chart_ledger_order (xs : List (ChartEdge E F)) (vs : List E)
    (ys : List (ChartEdge E F)) (hy : ys ∈ chartLedger xs vs) :
    chartStateOrder ys = chartStateOrder xs + vs.length := by
  induction vs generalizing ys with
  | nil => simp [chartLedger] at hy; simp [hy]
  | cons v vs ih =>
    rw [chartLedger, chartStep, List.mem_flatMap] at hy
    obtain ⟨zs,hz,hy⟩ := hy
    rw [chart_assignment_order v zs ys hy, ih zs hz, List.length_cons]
    omega

theorem chart_assignment_separated (x v : E) (ρ : ℝ) (xs ys : List (ChartEdge E F))
    (hx : chartSeparated x ρ xs) (hy : ys ∈ chartAssignments v xs) :
    chartSeparated x ρ ys := by
  induction xs generalizing ys with
  | nil => simp [chartAssignments] at hy
  | cons a xs ih =>
    have hhead := hx a (by simp)
    have htail : chartSeparated x ρ xs := fun b hb => hx b (by simp [hb])
    simp only [chartAssignments, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨zs,hz,rfl⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hhead
      · exact htail b hb
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hhead
      · exact ih zs htail hz b hb

theorem chart_ledger_separated (x : E) (ρ : ℝ) (xs : List (ChartEdge E F)) (vs : List E)
    (hx : chartSeparated x ρ xs) (ys : List (ChartEdge E F)) (hy : ys ∈ chartLedger xs vs) :
    chartSeparated x ρ ys := by
  induction vs generalizing ys with
  | nil => simp [chartLedger] at hy; simpa [hy] using hx
  | cons v vs ih =>
    rw [chartLedger, chartStep, List.mem_flatMap] at hy
    obtain ⟨zs,hz,hy⟩ := hy
    exact chart_assignment_separated x v ρ zs ys (ih zs hz) hy

theorem spatial_weight_nonneg (a : SpatialContributor E) : 0 ≤ spatialWeight a := by
  unfold spatialWeight
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (linear_norm_product_nonneg _)) (by positivity)

theorem chart_edge_weight_nonneg (a : ChartEdge E F) : 0 ≤ chartEdgeWeight a := by
  unfold chartEdgeWeight
  apply div_nonneg _ (by positivity)
  generalize hh : spatialLedger F a.dirs = xs
  clear hh
  induction xs with
  | nil => simp
  | cons b xs ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (spatial_weight_nonneg b) ih

theorem chart_edge_separated_bound (x : E) (ρ : ℝ) (hρ : 0 < ρ) (a : ChartEdge E F)
    (ha : ρ ≤ ‖a.linearMap x+a.offset‖) :
    |chartEdgeEval x a| ≤ chartEdgeWeight a / ρ^(a.dirs.length+2) := by
  have hd := hρ.trans_le ha
  have h := spatial_mixed_derivative_bound a.mass (a.linearMap x+a.offset) (norm_pos_iff.mp hd) a.dirs
  unfold chartEdgeEval chartEdgeWeight
  calc
    _ ≤ ((spatialLedger F a.dirs).map spatialWeight).sum /
        (4*Real.pi^2*‖a.linearMap x+a.offset‖^(a.dirs.length+2)) := h
    _ = (((spatialLedger F a.dirs).map spatialWeight).sum / (4*Real.pi^2)) /
        ‖a.linearMap x+a.offset‖^(a.dirs.length+2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (chart_edge_weight_nonneg a) (by positivity)
      (pow_le_pow_left₀ hρ.le ha _)

theorem chart_state_separated_bound (x : E) (ρ : ℝ) (hρ : 0 < ρ) (xs : List (ChartEdge E F))
    (hx : chartSeparated x ρ xs) :
    |chartStateEval x xs| ≤ chartStateWeight xs / ρ^(chartStateOrder xs) := by
  induction xs with
  | nil => simp [chartStateEval, chartStateOrder, chartStateWeight]
  | cons a xs ih =>
    have hb := chart_edge_separated_bound x ρ hρ a (hx a (by simp))
    have ht := ih (fun b hb => hx b (by simp [hb]))
    simp only [chartStateEval, chartStateWeight, chartStateOrder, List.map_cons, List.prod_cons, List.sum_cons] at *
    rw [abs_mul, pow_add]
    calc
      _ ≤ (chartEdgeWeight a / ρ^(a.dirs.length+2)) *
        ((List.map chartEdgeWeight xs).prod / ρ^((List.map (fun a => a.dirs.length+2) xs).sum)) :=
          mul_le_mul hb ht (abs_nonneg _) (div_nonneg (chart_edge_weight_nonneg a) (by positivity))
      _ = _ := by ring

/-- For an arbitrary affine chart with every edge uniformly separated by ρ,
the complete mixed graph derivative has the exact common power of ρ. -/
theorem chart_mixed_derivative_separated_bound (x : E) (ρ : ℝ) (hρ : 0 < ρ)
    (xs : List (ChartEdge E F)) (vs : List E) (hx : chartSeparated x ρ xs) :
    |mixedDerivative (fun y => chartStateEval y xs) vs x| ≤
      ((chartLedger xs vs).map chartStateWeight).sum / ρ^(chartStateOrder xs+vs.length) := by
  have hs : chartStateSafe x xs := fun a ha => norm_pos_iff.mp (hρ.trans_le (hx a ha))
  rw [chart_mixed_derivative_ledger x xs vs hs]
  have H : ∀ ys ∈ chartLedger xs vs, |chartStateEval x ys| ≤
      chartStateWeight ys / ρ^(chartStateOrder xs+vs.length) := by
    intro ys hy
    have hh := chart_state_separated_bound x ρ hρ ys (chart_ledger_separated x ρ xs vs hx ys hy)
    rwa [chart_ledger_order xs vs ys hy] at hh
  generalize hg : chartLedger xs vs = zs at H ⊢
  clear hg
  induction zs with
  | nil => simp [chartLedgerEval]
  | cons a zs ih =>
    simp only [chartLedgerEval, List.map_cons, List.sum_cons] at *
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add (H a (by simp))
      (ih (fun b hb => H b (by simp [hb]))))



theorem chart_state_weight_nonneg (xs : List (ChartEdge E F)) : 0 ≤ chartStateWeight xs := by
  induction xs with
  | nil => simp [chartStateWeight]
  | cons a xs ih =>
    simp only [chartStateWeight, List.map_cons, List.prod_cons] at *
    exact mul_nonneg (chart_edge_weight_nonneg a) ih

theorem chart_ledger_weight_nonneg (xs : List (ChartEdge E F)) (vs : List E) :
    0 ≤ ((chartLedger xs vs).map chartStateWeight).sum := by
  generalize h : chartLedger xs vs = ys
  clear h
  induction ys with
  | nil => simp
  | cons a ys ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (chart_state_weight_nonneg a) ih

open scoped Distributions

/-- The actual ray-Taylor corrected integrand: each differentiated graph
contributor is retained inside the exact graph derivative. -/
noncomputable def chartShellIntegrand {K : Compacts E} (f : 𝓓_{K}(E, ℝ))
    (xs : List (ChartEdge E F)) (vs : List E) (w : ℕ) (t : ℝ) (v : E) : ℝ :=
  mixedDerivative (fun y => chartStateEval y xs) vs (t • v) *
    (f (t • v) - taylorWithinEval (fun s : ℝ => f (s • v)) w (Icc 0 1) 0 t)

/-- An integrated geometrically decaying majorant on a single separated shell.
The shell measure, separation, and measurability are explicit geometric and
analytic inputs. The derivative bound and the Taylor remainder are derived. -/
theorem chart_taylor_shell_integral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S) (hfin : μ S < ∞)
    (dir : α → E) (K : Compacts E) (f : 𝓓_{K}(E, ℝ))
    (xs : List (ChartEdge E F)) (vs : List E) (w D : ℕ)
    (t c B : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hdegree : chartStateOrder xs + vs.length ≤ D+w)
    (hvol : μ.real S ≤ B*t^D)
    (hdir : ∀ a ∈ S, ‖dir a‖ ≤ 1)
    (hsep : ∀ a ∈ S, chartSeparated (t • dir a) (c*t) xs)
    (hmeas : AEStronglyMeasurable
      (fun a => chartShellIntegrand f xs vs w t (dir a)) (μ.restrict S)) :
    IntegrableOn (fun a => chartShellIntegrand f xs vs w t (dir a)) S μ ∧
    ‖∫ a in S, chartShellIntegrand f xs vs w t (dir a) ∂μ‖ ≤
      (B * (((chartLedger xs vs).map chartStateWeight).sum /
        c^(chartStateOrder xs+vs.length)) *
        ((ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K (w+1)) f / w.factorial)) * t := by
  let p := chartStateOrder xs + vs.length
  let C := ((chartLedger xs vs).map chartStateWeight).sum / c^p
  let P := (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K (w+1)) f / w.factorial
  have hC : 0 ≤ C := div_nonneg (chart_ledger_weight_nonneg xs vs) (by positivity)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpt : ∀ a ∈ S, ‖chartShellIntegrand f xs vs w t (dir a)‖ ≤ C*P*t^(w+1)/t^p := by
    intro a ha
    have hg := chart_mixed_derivative_separated_bound (t • dir a) (c*t)
      (mul_pos hc ht) xs vs (hsep a ha)
    have hr := uniform_test_taylor_bound K f w (dir a) (hdir a ha) t ⟨ht.le,ht1⟩
    have hg' : |mixedDerivative (fun y => chartStateEval y xs) vs (t • dir a)| ≤ C/t^p := by
      dsimp [C, p]
      rw [mul_pow] at hg
      simpa only [div_div] using hg
    have hr' : |f (t • dir a) - taylorWithinEval
        (fun s : ℝ => f (s • dir a)) w (Icc 0 1) 0 t| ≤ P*t^(w+1) := by
      rw [Real.norm_eq_abs] at hr
      dsimp [P]
      convert hr using 1
      ring
    rw [chartShellIntegrand, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (C/t^p)*(P*t^(w+1)) :=
        mul_le_mul hg' hr' (abs_nonneg _) (div_nonneg hC (by positivity))
      _ = _ := by ring
  haveI : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfin⟩
  have hi : IntegrableOn (fun a => chartShellIntegrand f xs vs w t (dir a)) S μ :=
    (integrable_const (C*P*t^(w+1)/t^p)).mono' hmeas (by
      filter_upwards [ae_restrict_mem hS] with a ha
      exact hpt a ha)
  refine ⟨hi, ?_⟩
  have hpow : t^(w+1+D) ≤ t^(p+1) :=
    pow_le_pow_of_le_one ht.le ht1 (by dsimp [p]; omega)
  calc
    _ ≤ (C*P*t^(w+1)/t^p) * μ.real S := norm_setIntegral_le_of_norm_le_const hfin hpt
    _ ≤ (C*P*t^(w+1)/t^p) * (B*t^D) :=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = B*C*P*t^(w+1+D)/t^p := by rw [pow_add]; ring
    _ ≤ B*C*P*t^(p+1)/t^p := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = (B*C*P)*t := by rw [pow_succ]; field_simp [ht.ne']



/-- Every shell remains in the sum. The Taylor order and shell-volume dimension
give a genuine geometric majorant, conditional on the stated chart geometry
and measurability. -/
theorem chart_taylor_shell_series {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (S : ℕ → Set α) (dir : ℕ → α → E)
    (K : Compacts E) (f : 𝓓_{K}(E, ℝ))
    (xs : List (ChartEdge E F)) (vs : List E) (w D : ℕ)
    (r c B : ℝ) (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hdegree : chartStateOrder xs + vs.length ≤ D+w)
    (hS : ∀ j, MeasurableSet (S j)) (hfin : ∀ j, μ j (S j) < ∞)
    (hvol : ∀ j, (μ j).real (S j) ≤ B*(r^j)^D)
    (hdir : ∀ j a, a ∈ S j → ‖dir j a‖ ≤ 1)
    (hsep : ∀ j a, a ∈ S j → chartSeparated ((r^j) • dir j a) (c*r^j) xs)
    (hmeas : ∀ j, AEStronglyMeasurable
      (fun a => chartShellIntegrand f xs vs w (r^j) (dir j a)) ((μ j).restrict (S j))) :
    (∀ j, IntegrableOn (fun a => chartShellIntegrand f xs vs w (r^j) (dir j a)) (S j) (μ j)) ∧
    Summable (fun j => ‖∫ a in S j, chartShellIntegrand f xs vs w (r^j) (dir j a) ∂μ j‖) ∧
    ‖∑' j, ∫ a in S j, chartShellIntegrand f xs vs w (r^j) (dir j a) ∂μ j‖ ≤
      (B * (((chartLedger xs vs).map chartStateWeight).sum /
        c^(chartStateOrder xs+vs.length)) *
        ((ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K (w+1)) f / w.factorial)) / (1-r) := by
  have H := fun j => chart_taylor_shell_integral_bound (μ j) (S j) (hS j) (hfin j)
    (dir j) K f xs vs w D (r^j) c B (pow_pos hr _) (pow_le_one₀ hr.le hr1.le) hc hB hdegree
    (hvol j) (hdir j) (hsep j) (hmeas j)
  have h := geometric_norm_sum_bound r _ hr.le hr1
    (fun j => ∫ a in S j, chartShellIntegrand f xs vs w (r^j) (dir j a) ∂μ j) (fun j => (H j).2)
  exact ⟨fun j => (H j).1, h.1, h.2.2⟩


end Graph



/-! V5: nested metric collision charts, lossless displacement coordinates,
Lebesgue volume and geometrically derived multiscale edge bounds. -/

open Set Filter TopologicalSpace MeasureTheory
open scoped BigOperators Topology ENNReal
section Collision
variable {V P : Type*} [MetricSpace P]

/-- All labeled short displacement links enter the threshold graph, including
distinct coinciding labels. No nearest-neighbor selection is used. -/
def collisionGraph (x : V → P) (ρ : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ dist (x i) (x j) ≤ ρ
  symm := ⟨by intro i j h; exact ⟨Ne.symm h.1, by simpa [dist_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

def phaseConnected (x : V → P) (ρ : ℝ) (i j : V) : Prop :=
  (collisionGraph x ρ).Reachable i j

theorem phase_connected_equivalence (x : V → P) (ρ : ℝ) :
    Equivalence (phaseConnected x ρ) := by
  exact ⟨fun i => SimpleGraph.Reachable.refl i,
    fun h => SimpleGraph.Reachable.symm h, fun h g => SimpleGraph.Reachable.trans h g⟩

theorem phase_connected_mono (x : V → P) {a b : ℝ} (hab : a ≤ b)
    {i j : V} (h : phaseConnected x a i j) : phaseConnected x b i j := by
  apply SimpleGraph.Reachable.mono _ h
  intro i j hij
  exact ⟨hij.1, hij.2.trans hab⟩

theorem phase_connected_of_dist_le (x : V → P) (ρ : ℝ) {i j : V}
    (h : dist (x i) (x j) ≤ ρ) : phaseConnected x ρ i j := by
  by_cases he : i = j
  · subst j; exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (show (collisionGraph x ρ).Adj i j from ⟨he,h⟩)

theorem phase_cross_block_separation (x : V → P) (ρ : ℝ) {i j : V}
    (h : ¬ phaseConnected x ρ i j) : ρ < dist (x i) (x j) := by
  exact lt_of_not_ge (fun hd => h (phase_connected_of_dist_le x ρ hd))

theorem collision_walk_displacement_bound (x : V → P) (ρ : ℝ) {i j : V}
    (p : (collisionGraph x ρ).Walk i j) :
    dist (x i) (x j) ≤ (p.length : ℝ)*ρ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    calc
      _ ≤ dist (x u) (x v) + dist (x v) (x w) := dist_triangle _ _ _
      _ ≤ ρ + (p.length : ℝ)*ρ := add_le_add h.2 ih
      _ = _ := by simp [SimpleGraph.Walk.length_cons, Nat.cast_add]; ring

theorem phase_cluster_diameter [Fintype V] (x : V → P) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {i j : V} (h : phaseConnected x ρ i j) :
    dist (x i) (x j) ≤ (Fintype.card V : ℝ)*ρ := by
  obtain ⟨p,hp⟩ := SimpleGraph.Reachable.exists_isPath h
  exact (collision_walk_displacement_bound x ρ p).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.length_lt.le) hρ)

theorem phase_nested (x : V → P) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {a b : ℕ} (hab : a ≤ b) {i j : V}
    (h : phaseConnected x (r^b) i j) : phaseConnected x (r^a) i j := by
  exact phase_connected_mono x (pow_le_pow_of_le_one hr hr1 hab) h

theorem phase_eventual_separation [Fintype V] (x : V → P) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) {i j : V} (hij : x i ≠ x j) :
    ∃ k : ℕ, ¬ phaseConnected x (r^k) i j := by
  have hlim : Tendsto (fun k : ℕ => (Fintype.card V : ℝ)*r^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (Fintype.card V : ℝ)
  have he : ∀ᶠ k : ℕ in atTop, (Fintype.card V : ℝ)*r^k < dist (x i) (x j) :=
    hlim.eventually (eventually_lt_nhds (dist_pos.mpr hij))
  obtain ⟨k,hk⟩ := he.exists
  exact ⟨k, fun h => (not_lt_of_ge (phase_cluster_diameter x _ (pow_nonneg hr.le _) h)) hk⟩

/-- Exact collision detection: no coinciding vertex is removed. -/
theorem phase_all_depths_iff_collision [Fintype V] (x : V → P) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i j : V) :
    (∀ k : ℕ, phaseConnected x (r^k) i j) ↔ x i = x j := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨k,hk⟩ := phase_eventual_separation x r hr hr1 hn
    exact hk (h k)
  · intro h k
    exact phase_connected_of_dist_le x _ (by rw [h, dist_self]; positivity)

/-- A finite separation index or a permanent-collision label. -/
noncomputable def phaseSeparationCode (x : V → P) (r : ℝ) (i j : V) : Option ℕ := by
  classical
  exact if h : ∃ k : ℕ, ¬ phaseConnected x (r^k) i j then some (Nat.find h) else none

theorem phase_code_reconstruct (x : V → P) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (i j : V) (k : ℕ) :
    phaseConnected x (r^k) i j ↔
      match phaseSeparationCode x r i j with
      | none => True
      | some d => k < d := by
  classical
  by_cases h : ∃ k : ℕ, ¬ phaseConnected x (r^k) i j
  · rw [phaseSeparationCode, dif_pos h]
    change phaseConnected x (r^k) i j ↔ k < Nat.find h
    constructor
    · intro hk
      by_contra hn
      have hd : Nat.find h ≤ k := by omega
      exact Nat.find_spec h (phase_nested x r hr hr1 hd hk)
    · intro hk
      by_contra hn
      exact (not_lt_of_ge (Nat.find_min' h hn)) hk
  · rw [phaseSeparationCode, dif_neg h]
    change phaseConnected x (r^k) i j ↔ True
    exact ⟨fun _ => trivial, fun _ => by_contra fun hn => h ⟨k,hn⟩⟩

theorem phase_code_none_iff_collision [Fintype V] (x : V → P) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i j : V) :
    phaseSeparationCode x r i j = none ↔ x i = x j := by
  rw [← phase_all_depths_iff_collision x r hr hr1 i j]
  classical
  unfold phaseSeparationCode
  split
  · rename_i h
    simp only [Option.some_ne_none, false_iff, not_forall]
    exact h
  · rename_i h
    simp only [true_iff]
    exact fun k => by_contra fun hk => h ⟨k,hk⟩

/-- Separation depth supplies two-sided metric bounds, inherited from the
threshold hierarchy rather than posited as an edge scaling assumption. -/
theorem phase_separation_bracket [Fintype V] (x : V → P) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i j : V) (d : ℕ)
    (h : phaseSeparationCode x r i j = some (d+1)) :
    r^(d+1) < dist (x i) (x j) ∧ dist (x i) (x j) ≤ (Fintype.card V : ℝ)*r^d := by
  have h1 := phase_code_reconstruct x r hr.le hr1.le i j (d+1)
  have h2 := phase_code_reconstruct x r hr.le hr1.le i j d
  rw [h] at h1 h2
  exact ⟨phase_cross_block_separation x _ (fun hc => (Nat.lt_irrefl _ (h1.mp hc))),
    phase_cluster_diameter x _ (pow_nonneg hr.le _) (h2.mpr (Nat.lt_succ_self d))⟩

end Collision
section Parent
variable {P : Type*} [MetricSpace P] {n : ℕ}

/-- The least numbered vertex in the entire threshold component. -/
noncomputable def phaseRepresentative (x : Fin n → P) (ρ : ℝ) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j => phaseConnected x ρ i j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl i⟩⟩

theorem phase_representative_connected (x : Fin n → P) (ρ : ℝ) (i : Fin n) :
    phaseConnected x ρ i (phaseRepresentative x ρ i) := by
  classical
  have h := Finset.min'_mem (Finset.univ.filter (fun j => phaseConnected x ρ i j))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl i⟩⟩
  exact (Finset.mem_filter.mp h).2

theorem phase_representative_le (x : Fin n → P) (ρ : ℝ) (i j : Fin n)
    (h : phaseConnected x ρ i j) : phaseRepresentative x ρ i ≤ j := by
  classical
  exact Finset.min'_le _ _ (by simp [h])

theorem phase_representative_eq_iff (x : Fin n → P) (ρ : ℝ) (i j : Fin n) :
    phaseRepresentative x ρ i = phaseRepresentative x ρ j ↔ phaseConnected x ρ i j := by
  constructor
  · intro h
    exact (phase_connected_equivalence x ρ).trans (phase_representative_connected x ρ i)
      ((phase_connected_equivalence x ρ).symm (h ▸ phase_representative_connected x ρ j))
  · intro h
    have hi := phase_representative_connected x ρ i
    have hj := phase_representative_connected x ρ j
    exact le_antisymm
      (phase_representative_le x ρ i _ ((phase_connected_equivalence x ρ).trans h hj))
      (phase_representative_le x ρ j _ ((phase_connected_equivalence x ρ).trans
        ((phase_connected_equivalence x ρ).symm h) hi))

theorem phase_rep_monotone (x : Fin n → P) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (i : Fin n) {a b : ℕ} (hab : a ≤ b) :
    phaseRepresentative x (r^a) i ≤ phaseRepresentative x (r^b) i := by
  exact phase_representative_le x _ _ _ (phase_nested x r hr hr1 hab (phase_representative_connected x _ _))

theorem phase_rep_self_persists (x : Fin n → P) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (i : Fin n) {a b : ℕ} (hab : a ≤ b) (ha : phaseRepresentative x (r^a) i = i) :
    phaseRepresentative x (r^b) i = i := by
  have h := phase_rep_monotone x r hr hr1 i hab
  rw [ha] at h
  exact le_antisymm (phase_representative_le x _ i i (SimpleGraph.Reachable.refl i)) h

theorem phase_rep_eventually_self (x : Fin n → P) (hx : Function.Injective x)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (i : Fin n) :
    ∃ k : ℕ, phaseRepresentative x (r^k) i = i := by
  classical
  have he : ∀ j : Fin n, ∃ k : ℕ, j ≠ i → ¬ phaseConnected x (r^k) i j := by
    intro j
    by_cases hij : j = i
    · exact ⟨0, by simp [hij]⟩
    · obtain ⟨k,hk⟩ := phase_eventual_separation x r hr hr1
        (show x i ≠ x j from fun h => hij (hx h.symm))
      exact ⟨k, fun _ => hk⟩
  choose d hd using he
  let k := Finset.univ.sup d
  refine ⟨k, ?_⟩
  by_contra h
  have hcon := phase_representative_connected x (r^k) i
  have hle : d (phaseRepresentative x (r^k) i) ≤ k := Finset.le_sup (f := d) (Finset.mem_univ _)
  exact hd _ h (phase_nested x r hr.le hr1.le hle hcon)

noncomputable def phaseBirth (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i : Fin n) : ℕ :=
  Nat.find (phase_rep_eventually_self x hx r hr hr1 i)

theorem phase_birth_exact (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i : Fin n) (k : ℕ) :
    phaseRepresentative x (r^k) i = i ↔ phaseBirth x hx r hr hr1 i ≤ k := by
  constructor
  · exact Nat.find_min' (phase_rep_eventually_self x hx r hr hr1 i)
  · intro h
    exact phase_rep_self_persists x r hr.le hr1.le i h
      (Nat.find_spec (phase_rep_eventually_self x hx r hr hr1 i))

/-- The last component representative before a vertex becomes its own
representative. For an already separate coarsest root the parent is itself. -/
noncomputable def phaseParent (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i : Fin n) : Fin n :=
  if phaseBirth x hx r hr hr1 i = 0 then i
  else phaseRepresentative x (r^(phaseBirth x hx r hr hr1 i-1)) i

theorem phase_parent_le (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i : Fin n) : phaseParent x hx r hr hr1 i ≤ i := by
  unfold phaseParent
  split
  · exact le_rfl
  · exact phase_representative_le x _ i i (SimpleGraph.Reachable.refl i)

theorem phase_parent_connected_before_birth (x : Fin n → P) (hx : Function.Injective x)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (i : Fin n) (k : ℕ)
    (hk : k < phaseBirth x hx r hr hr1 i) :
    phaseConnected x (r^k) i (phaseParent x hx r hr hr1 i) ∧ phaseParent x hx r hr hr1 i < i := by
  have h0 : phaseBirth x hx r hr hr1 i ≠ 0 := by omega
  rw [phaseParent, if_neg h0]
  have hl : k ≤ phaseBirth x hx r hr hr1 i-1 := by omega
  have hcon := phase_representative_connected x (r^(phaseBirth x hx r hr hr1 i-1)) i
  refine ⟨phase_nested x r hr.le hr1.le hl hcon, ?_⟩
  apply lt_of_le_of_ne (phase_representative_le x _ i i (SimpleGraph.Reachable.refl i))
  intro he
  have h := (phase_birth_exact x hx r hr hr1 i _).mp he
  omega

theorem phase_parent_displacement_bound (x : Fin n → P) (hx : Function.Injective x)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (i : Fin n)
    (h : phaseBirth x hx r hr hr1 i ≠ 0) :
    dist (x i) (x (phaseParent x hx r hr hr1 i)) ≤
      (n : ℝ)*r^(phaseBirth x hx r hr hr1 i-1) := by
  have H := (phase_parent_connected_before_birth x hx r hr hr1 i
    (phaseBirth x hx r hr hr1 i-1) (by omega)).1
  simpa using phase_cluster_diameter x _ (by positivity) H

end Parent

section DisplacementVolume
variable {n D : ℕ}

/-- A root retains its absolute coordinate; a non-root retains its
displacement from its earlier parent. No vertex coordinate is deleted. -/
def parentDisplacement (p : Fin n → Fin n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if p i = i then x i else x i - x (p i)

noncomputable def parentMatrix (p : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then 1 else 0) - (if p i ≠ i ∧ p i = j then 1 else 0)

theorem parent_matrix_lower (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    (parentMatrix p).IsLowerTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_lt hij
  have hn : p i ≠ j := fun h => (not_lt_of_ge (h ▸ hp i)) hij
  simp [parentMatrix, hne, hn]

theorem parent_matrix_det (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    (parentMatrix p).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (parent_matrix_lower p hp)]
  simp [parentMatrix]

theorem parent_matrix_action (p : Fin n → Fin n) (x : Fin n → ℝ) :
    (parentMatrix p).mulVecLin x = parentDisplacement p x := by
  ext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, parentDisplacement]
  simp only [parentMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  by_cases h : p i = i
  · simp [h]
  · simp [h]

/-- Inverse existence and uniqueness from the actual determinant, not a
postulated Jacobian. This retains root and all displacement coordinates. -/
theorem parent_displacement_bijective (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    Function.Bijective (parentDisplacement p) := by
  have hdet : LinearMap.det (parentMatrix p).mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin, parent_matrix_det p hp]
    norm_num
  let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  convert e.bijective using 1
  funext x
  rw [show e x = (parentMatrix p).mulVecLin x from LinearMap.equivOfIsUnitDet_apply _ _]
  exact (parent_matrix_action p x).symm

theorem parent_displacement_preserves_volume (p : Fin n → Fin n)
    (hp : ∀ i, p i ≤ i) : MeasurePreserving (parentDisplacement p) := by
  have hdet : (parentMatrix p).det ≠ 0 := by rw [parent_matrix_det p hp]; norm_num
  have H : MeasurePreserving (fun x => (parentMatrix p).mulVecLin x) := by
    refine ⟨(parentMatrix p).mulVecLin.continuous_on_pi.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, parent_matrix_det p hp]
    simp
  convert H using 1
  funext x
  exact (parent_matrix_action p x).symm

/-- Coordinate-first representation of D-dimensional vertex positions. -/
def phaseCoordinateDisplacement (p : Fin n → Fin n) (X : Fin D → Fin n → ℝ) :
    Fin D → Fin n → ℝ := fun d => parentDisplacement p (X d)

theorem phase_coordinate_bijective (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    Function.Bijective (phaseCoordinateDisplacement (D := D) p) := by
  have h := parent_displacement_bijective p hp
  constructor
  · intro X Y hXY
    funext d
    exact h.1 (congrFun hXY d)
  · intro Y
    choose X hX using fun d => h.2 (Y d)
    exact ⟨X, funext hX⟩

theorem phase_coordinate_preserves_volume (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    MeasurePreserving (phaseCoordinateDisplacement (D := D) p) := by
  exact volume_preserving_pi (fun _ => parent_displacement_preserves_volume p hp)

def displacementBox (p : Fin n → Fin n) (R : Fin n → ℝ) :
    Set (Fin D → Fin n → ℝ) :=
  phaseCoordinateDisplacement p ⁻¹' Icc (fun _ i => -R i) (fun _ i => R i)

theorem displacement_box_measurable (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (R : Fin n → ℝ) : MeasurableSet (displacementBox (D := D) p R) := by
  exact measurableSet_Icc.preimage (phase_coordinate_preserves_volume (D := D) p hp).measurable

/-- Exact multiscale box volume in original vertex coordinates, with
one radius for each retained root or displacement occurrence. -/
theorem displacement_box_volume (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (R : Fin n → ℝ) :
    volume (displacementBox (D := D) p R) =
      (∏ i : Fin n, ENNReal.ofReal (2*R i))^D := by
  have h := phase_coordinate_preserves_volume (D := D) p hp
  unfold displacementBox
  rw [← Measure.map_apply h.measurable measurableSet_Icc, h.map_eq, ← pi_univ_Icc, volume_pi_pi]
  simp only [Real.volume_Icc_pi, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Each displacement radius has its own scale power. The exact volume
is the product of ALL these factors, not the smallest-scale approximation. -/
theorem displacement_box_multiscale_volume (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i) (r : ℝ) (hr : 0 ≤ r) (k : Fin n → ℕ) :
    volume (displacementBox (D := D) p (fun i => A i*r^(k i))) =
      (∏ i : Fin n, ENNReal.ofReal (2*A i))^D *
        (ENNReal.ofReal r)^(D*(∑ i : Fin n, k i)) := by
  rw [displacement_box_volume p hp]
  have he : ∀ i : Fin n, ENNReal.ofReal (2*(A i*r^(k i))) =
      ENNReal.ofReal (2*A i)*(ENNReal.ofReal r)^(k i) := by
    intro i
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hA i)), ENNReal.ofReal_pow hr]
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul]
  rw [Nat.mul_comm D]

end DisplacementVolume


section Forest
variable {P : Type*} [MetricSpace P] {n : ℕ}

/-- Parent links are active precisely before the child's first singleton-
representative depth. Both orientations of every link are retained. -/
noncomputable def phaseForest (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (j = phaseParent x hx r hr hr1 i ∧ k < phaseBirth x hx r hr hr1 i) ∨
    (i = phaseParent x hx r hr hr1 j ∧ k < phaseBirth x hx r hr hr1 j)
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by
    intro i h
    obtain ⟨he,hk⟩ := h.elim id id
    exact (ne_of_lt (phase_parent_connected_before_birth x hx r hr hr1 i k hk).2) he.symm⟩

theorem phase_forest_edge_connected (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (k : ℕ) {i j : Fin n}
    (h : (phaseForest x hx r hr hr1 k).Adj i j) :
    phaseConnected x (r^k) i j := by
  rcases h with ⟨rfl,hk⟩ | ⟨rfl,hk⟩
  · exact (phase_parent_connected_before_birth x hx r hr hr1 i k hk).1
  · exact (phase_connected_equivalence x (r^k)).symm
      (phase_parent_connected_before_birth x hx r hr hr1 j k hk).1

theorem phase_forest_reachable_connected (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (k : ℕ) {i j : Fin n}
    (h : (phaseForest x hx r hr hr1 k).Reachable i j) :
    phaseConnected x (r^k) i j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons h p ih =>
    exact (phase_connected_equivalence x _).trans (phase_forest_edge_connected x hx r hr hr1 k h) ih

theorem phase_forest_reaches_rep (x : Fin n → P) (hx : Function.Injective x) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (k : ℕ) (i : Fin n) :
    (phaseForest x hx r hr hr1 k).Reachable i (phaseRepresentative x (r^k) i) := by
  have hAux : ∀ a : ℕ, ∀ i : Fin n, i.val = a →
      (phaseForest x hx r hr hr1 k).Reachable i (phaseRepresentative x (r^k) i) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro i hi
      by_cases he : phaseRepresentative x (r^k) i = i
      · rw [he]
      · have hk : k < phaseBirth x hx r hr hr1 i := by
          by_contra hn
          exact he ((phase_birth_exact x hx r hr hr1 i k).mpr (by omega))
        obtain ⟨hc,hlt⟩ := phase_parent_connected_before_birth x hx r hr hr1 i k hk
        let j := phaseParent x hx r hr hr1 i
        have hj : j.val < a := by rw [← hi]; exact hlt
        have hstep : (phaseForest x hx r hr hr1 k).Adj i j := Or.inl ⟨rfl,hk⟩
        have heq := (phase_representative_eq_iff x (r^k) i j).mpr hc
        rw [heq]
        exact hstep.reachable.trans (ih j.val hj j rfl)
  exact hAux i.val i rfl

/-- Parent links recover every cluster at every depth. Non-tree displacement
links remain in the threshold graph; the tree is an invertible coordinate
choice rather than a replacement for the full contributor ledger. -/
theorem phase_forest_recovers_hierarchy (x : Fin n → P) (hx : Function.Injective x)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (k : ℕ) (i j : Fin n) :
    (phaseForest x hx r hr hr1 k).Reachable i j ↔ phaseConnected x (r^k) i j := by
  constructor
  · exact phase_forest_reachable_connected x hx r hr hr1 k
  · intro h
    have hi := phase_forest_reaches_rep x hx r hr hr1 k i
    have hj := phase_forest_reaches_rep x hx r hr hr1 k j
    rw [(phase_representative_eq_iff x (r^k) i j).mpr h] at hi
    exact hi.trans hj.symm

end Forest


section MeasurableCharts
variable {P : Type*} [MetricSpace P] {n D : ℕ}

/-- A finite union over all labeled graph certificates proves closedness
of the threshold connectivity region, including its boundary. -/
theorem phase_connected_closed (ρ : ℝ) (i j : Fin n) :
    IsClosed {x : Fin n → P | phaseConnected x ρ i j} := by
  let T : Type := {G : SimpleGraph (Fin n) // G.Reachable i j}
  have he : {x : Fin n → P | phaseConnected x ρ i j} =
      ⋃ G : T, ⋂ e : {e : Fin n × Fin n // G.val.Adj e.1 e.2},
        {x : Fin n → P | dist (x e.val.1) (x e.val.2) ≤ ρ} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨⟨collisionGraph x ρ,h⟩, fun e => e.property.2⟩
    · rintro ⟨G,hG⟩
      apply SimpleGraph.Reachable.mono _ G.property
      intro a b hab
      exact ⟨G.val.ne_of_adj hab, hG ⟨(a,b),hab⟩⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro G
  apply isClosed_iInter
  intro e
  exact isClosed_le ((continuous_apply e.val.1).dist (continuous_apply e.val.2)) continuous_const

theorem phase_representative_characterization (x : Fin n → P) (ρ : ℝ) (i a : Fin n) :
    phaseRepresentative x ρ i = a ↔
      phaseConnected x ρ i a ∧ ∀ j : Fin n, j < a → ¬ phaseConnected x ρ i j := by
  constructor
  · intro h
    refine ⟨h ▸ phase_representative_connected x ρ i, ?_⟩
    intro j hj hc
    have hle := phase_representative_le x ρ i j hc
    rw [h] at hle
    exact (not_le_of_gt hj) hle
  · rintro ⟨hc,hl⟩
    apply le_antisymm (phase_representative_le x ρ i a hc)
    by_contra h
    exact hl _ (lt_of_not_ge h) (phase_representative_connected x ρ i)

theorem phase_rep_region_measurable [MeasurableSpace (Fin n → P)] [BorelSpace (Fin n → P)]
    (ρ : ℝ) (i a : Fin n) :
    MeasurableSet {x : Fin n → P | phaseRepresentative x ρ i = a} := by
  have he : {x : Fin n → P | phaseRepresentative x ρ i = a} =
      {x | phaseConnected x ρ i a} ∩
        ⋂ j : {j : Fin n // j < a}, {x | ¬ phaseConnected x ρ i j.val} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    exact phase_representative_characterization x ρ i a
  rw [he]
  apply (phase_connected_closed ρ i a).measurableSet.inter
  exact MeasurableSet.iInter fun j => (phase_connected_closed ρ i j.val).isOpen_compl.measurableSet

/-- Fixed birth and parent codes define genuine measurable geometric charts
without using dependent proof arguments in the set definition. -/
def phaseVertexChart (r L : ℝ) (p : Fin n → Fin n) (b : Fin n → ℕ) :
    Set (Fin n → (Fin D → ℝ)) :=
  {x | ∀ i, phaseRepresentative x (r^(b i)) i = i ∧
    if b i = 0 then p i = i ∧ ‖x i‖ ≤ L
    else phaseRepresentative x (r^(b i-1)) i = p i ∧ p i ≠ i}

def vertexCoordinates (X : Fin D → Fin n → ℝ) (i : Fin n) (d : Fin D) : ℝ := X d i

def phasePhysicalChart (r L : ℝ) (p : Fin n → Fin n) (b : Fin n → ℕ) :
    Set (Fin D → Fin n → ℝ) :=
  vertexCoordinates ⁻¹' phaseVertexChart r L p b

theorem phase_vertex_chart_measurable (r L : ℝ) (p : Fin n → Fin n) (b : Fin n → ℕ) :
    MeasurableSet (phaseVertexChart (D := D) r L p b) := by
  have he : phaseVertexChart (D := D) r L p b =
      ⋂ i : Fin n, {x | phaseRepresentative x (r^(b i)) i = i} ∩
        {x | if b i = 0 then p i = i ∧ ‖x i‖ ≤ L
          else phaseRepresentative x (r^(b i-1)) i = p i ∧ p i ≠ i} := by
    ext x
    simp [phaseVertexChart]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply (phase_rep_region_measurable (r^(b i)) i i).inter
  by_cases h : b i = 0
  · simp only [h, if_true]
    by_cases hp : p i = i
    · simpa [hp] using ((isClosed_le (continuous_apply i).norm continuous_const :
        IsClosed {x : Fin n → (Fin D → ℝ) | ‖x i‖ ≤ L})).measurableSet
    · simp [hp]
  · simp only [h, if_false]
    by_cases hp : p i = i
    · simp [hp]
    · simpa [hp] using (phase_rep_region_measurable (P := Fin D → ℝ) (r^(b i-1)) i (p i))

theorem phase_physical_chart_measurable (r L : ℝ) (p : Fin n → Fin n) (b : Fin n → ℕ) :
    MeasurableSet (phasePhysicalChart (D := D) r L p b) := by
  exact (phase_vertex_chart_measurable r L p b).preimage
    (show Continuous (vertexCoordinates (n := n) (D := D)) by unfold vertexCoordinates; fun_prop).measurable

theorem phase_vertex_chart_injective (r L : ℝ) (hr : 0 ≤ r)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (x : Fin n → (Fin D → ℝ))
    (hx : x ∈ phaseVertexChart r L p b) : Function.Injective x := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij' | hji'
  · have hc := phase_connected_of_dist_le x (r^(b j)) (i := j) (j := i)
        (by rw [hij,dist_self]; positivity)
    have hle := phase_representative_le x _ j i hc
    rw [(hx j).1] at hle
    exact (not_le_of_gt hij') hle
  · have hc := phase_connected_of_dist_le x (r^(b i)) (i := i) (j := j)
        (by rw [hij,dist_self]; positivity)
    have hle := phase_representative_le x _ i j hc
    rw [(hx i).1] at hle
    exact (not_le_of_gt hji') hle

theorem phase_vertex_chart_parent (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (x : Fin n → (Fin D → ℝ))
    (hx : x ∈ phaseVertexChart r L p b) (hi : Function.Injective x) :
    (∀ i, phaseBirth x hi r hr hr1 i = b i) ∧
    (∀ i, phaseParent x hi r hr hr1 i = p i) := by
  have hb : ∀ i, phaseBirth x hi r hr hr1 i = b i := by
    intro i
    have hle := (phase_birth_exact x hi r hr hr1 i (b i)).mp (hx i).1
    by_cases h : b i = 0
    · omega
    · have hh := (hx i).2
      rw [if_neg h] at hh
      have hn : phaseRepresentative x (r^(b i-1)) i ≠ i := hh.1 ▸ hh.2
      have hlt : b i-1 < phaseBirth x hi r hr hr1 i := by
        by_contra h'
        exact hn ((phase_birth_exact x hi r hr hr1 i (b i-1)).mpr (by omega))
      omega
  refine ⟨hb, fun i => ?_⟩
  unfold phaseParent
  rw [hb i]
  have hh := (hx i).2
  by_cases h : b i = 0
  · rw [if_pos h] at hh ⊢; exact hh.1.symm
  · rw [if_neg h] at hh ⊢; exact hh.1

/-- The measurable chart family covers every distinct bounded configuration.
Every root and non-root label has an assigned coordinate. -/
theorem phase_vertex_chart_cover (x : Fin n → (Fin D → ℝ)) (hi : Function.Injective x)
    (r L : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : ∀ i, ‖x i‖ ≤ L) :
    ∃ (p : Fin n → Fin n) (b : Fin n → ℕ), (∀ i, p i ≤ i) ∧ x ∈ phaseVertexChart r L p b := by
  refine ⟨phaseParent x hi r hr hr1, phaseBirth x hi r hr hr1,
    phase_parent_le x hi r hr hr1, fun i => ?_⟩
  refine ⟨(phase_birth_exact x hi r hr hr1 i _).mpr le_rfl, ?_⟩
  by_cases h : phaseBirth x hi r hr hr1 i = 0
  · rw [if_pos h, phaseParent, if_pos h]; exact ⟨rfl,hL i⟩
  · rw [if_neg h]
    refine ⟨by rw [phaseParent, if_neg h], ?_⟩
    exact ne_of_lt (phase_parent_connected_before_birth x hi r hr hr1 i 0 (by omega)).2

/-- Each root has a macroscopic radius L. Every other displacement radius is
derived from the last shared cluster, with its own scale exponent. -/
def phaseChartRadius (n : ℕ) (r L : ℝ) (b : Fin n → ℕ) (i : Fin n) : ℝ :=
  if b i = 0 then L else (n : ℝ)*r^(b i-1)

theorem phase_physical_chart_box_subset (r L : ℝ) (hr : 0 ≤ r)
    (p : Fin n → Fin n) (b : Fin n → ℕ) :
    phasePhysicalChart (D := D) r L p b ⊆ displacementBox p (phaseChartRadius n r L b) := by
  intro X hX
  have H : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  change phaseCoordinateDisplacement p X ∈ Icc
    (fun _ i => -phaseChartRadius n r L b i) (fun _ i => phaseChartRadius n r L b i)
  have hb : ∀ d i, |phaseCoordinateDisplacement p X d i| ≤ phaseChartRadius n r L b i := by
    intro d i
    have hh := (H i).2
    by_cases h : b i = 0
    · rw [if_pos h] at hh
      rw [phaseChartRadius, if_pos h, phaseCoordinateDisplacement, parentDisplacement, if_pos hh.1]
      exact (norm_le_pi_norm (vertexCoordinates X i) d).trans hh.2
    · rw [if_neg h] at hh
      have hcon : phaseConnected (vertexCoordinates X) (r^(b i-1)) i (p i) := by
        rw [← hh.1]
        exact phase_representative_connected _ _ _
      have hdiam := phase_cluster_diameter (vertexCoordinates X) _ (pow_nonneg hr _) hcon
      rw [Fintype.card_fin, dist_eq_norm] at hdiam
      rw [phaseChartRadius, if_neg h, phaseCoordinateDisplacement, parentDisplacement, if_neg hh.2]
      exact (norm_le_pi_norm ((vertexCoordinates X i)-(vertexCoordinates X (p i))) d).trans hdiam
  exact ⟨fun d i => (abs_le.mp (hb d i)).1, fun d i => (abs_le.mp (hb d i)).2⟩

theorem phase_physical_chart_volume_bound (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ) :
    volume (phasePhysicalChart (D := D) r L p b) ≤
      (∏ i : Fin n, ENNReal.ofReal (2*(if b i = 0 then L else (n : ℝ))))^D *
        (ENNReal.ofReal r)^(D*(∑ i : Fin n, (b i-1))) := by
  let A : Fin n → ℝ := fun i => if b i = 0 then L else n
  have hA : ∀ i, 0 ≤ A i := by intro i; dsimp [A]; split <;> positivity
  have he : phaseChartRadius n r L b = fun i => A i*r^(b i-1) := by
    funext i
    by_cases h : b i = 0 <;> simp [phaseChartRadius,A,h]
  calc
    _ ≤ volume (displacementBox p (phaseChartRadius n r L b) : Set (Fin D → Fin n → ℝ)) :=
      measure_mono (phase_physical_chart_box_subset r L hr p b)
    _ = _ := by rw [he, displacement_box_multiscale_volume p hp A hA r hr]

end MeasurableCharts


section MultiscaleGraph
variable {n D : ℕ}

/-- A chart fixes the complete parent/depth history. Its active links
can be reconstructed from the chart labels alone. -/
def codedPhaseLink (p : Fin n → Fin n) (b : Fin n → ℕ) (k : ℕ) (i j : Fin n) : Prop :=
  (j = p i ∧ k < b i) ∨ (i = p j ∧ k < b j)

theorem phase_chart_hierarchy_exact (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i j : Fin n) :
    phaseConnected (vertexCoordinates X) (r^k) i j ↔
      Relation.ReflTransGen (codedPhaseLink p b k) i j := by
  have hmem : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hmem
  obtain ⟨hB,hP⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hmem hi
  rw [← phase_forest_recovers_hierarchy _ hi r hr hr1 k i j,
    SimpleGraph.reachable_iff_reflTransGen]
  have he : (phaseForest (vertexCoordinates X) hi r hr hr1 k).Adj = codedPhaseLink p b k := by
    funext i j
    change ((j = phaseParent _ hi r hr hr1 i ∧ k < phaseBirth _ hi r hr hr1 i) ∨
      (i = phaseParent _ hi r hr hr1 j ∧ k < phaseBirth _ hi r hr hr1 j)) = _
    rw [hB i,hB j,hP i,hP j]
    rfl
  rw [he]

/-- Both parts of the shell bracket follow from chart labels, uniformly over
the entire chart. No separation constant is supplied by the caller. -/
theorem phase_chart_pair_bracket (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i j : Fin n)
    (hnear : Relation.ReflTransGen (codedPhaseLink p b k) i j)
    (hfar : ¬ Relation.ReflTransGen (codedPhaseLink p b (k+1)) i j) :
    r^(k+1) < dist (vertexCoordinates X i) (vertexCoordinates X j) ∧
      dist (vertexCoordinates X i) (vertexCoordinates X j) ≤ (n : ℝ)*r^k := by
  refine ⟨phase_cross_block_separation _ _ (fun h => hfar
    ((phase_chart_hierarchy_exact r L hr hr1 p b X hX (k+1) i j).mp h)), ?_⟩
  simpa using phase_cluster_diameter (vertexCoordinates X) _ (pow_nonneg hr.le _)
    ((phase_chart_hierarchy_exact r L hr hr1 p b X hX k i j).mpr hnear)

noncomputable def phaseEuclideanDisplacement (X : Fin D → Fin n → ℝ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (vertexCoordinates X i - vertexCoordinates X j)

theorem phase_euclidean_dominates (X : Fin D → Fin n → ℝ) (i j : Fin n) :
    dist (vertexCoordinates X i) (vertexCoordinates X j) ≤ ‖phaseEuclideanDisplacement X i j‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro d
  exact PiLp.norm_apply_le (phaseEuclideanDisplacement X i j) d

theorem phase_chart_euclidean_separation (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i j : Fin n)
    (hfar : ¬ Relation.ReflTransGen (codedPhaseLink p b k) i j) :
    r^k < ‖phaseEuclideanDisplacement X i j‖ := by
  exact (phase_cross_block_separation (vertexCoordinates X) _ (fun h => hfar
    ((phase_chart_hierarchy_exact r L hr hr1 p b X hX k i j).mp h))).trans_le
      (phase_euclidean_dominates X i j)

/-- The V4 actual mixed-derivative estimate now has a geometry-derived
individual edge scale. The product retains all edge labels and all of their
assigned mixed derivatives, including parallel edges. -/
theorem phase_chart_multiscale_edge_bound {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (depth : ι → ℕ)
    (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b)
    (hfar : ∀ e ∈ edges, ¬ Relation.ReflTransGen (codedPhaseLink p b (depth e)) (src e) (dst e)) :
    r^(∑ e ∈ edges, (depth e * ((dirs e).length+2))) *
      (∏ e ∈ edges, |mixedDerivative (spatialHeatKernel (mass e)) (dirs e)
        (phaseEuclideanDisplacement X (src e) (dst e))|) ≤
      ∏ e ∈ edges, ((spatialLedger (EuclideanSpace ℝ (Fin D)) (dirs e)).map spatialWeight).sum /
        (4*Real.pi^2) := by
  have he : ∀ e ∈ edges, r^(depth e * ((dirs e).length+2)) *
      |mixedDerivative (spatialHeatKernel (mass e)) (dirs e)
        (phaseEuclideanDisplacement X (src e) (dst e))| ≤
      ((spatialLedger (EuclideanSpace ℝ (Fin D)) (dirs e)).map spatialWeight).sum /
        (4*Real.pi^2) := by
    intro e he
    let z := phaseEuclideanDisplacement X (src e) (dst e)
    let k := (dirs e).length+2
    let W := ((spatialLedger (EuclideanSpace ℝ (Fin D)) (dirs e)).map spatialWeight).sum
    have hsep := phase_chart_euclidean_separation r L hr hr1 p b X hX (depth e) (src e) (dst e) (hfar e he)
    have hd : 0 < ‖z‖ := (pow_pos hr _).trans hsep
    have H := spatial_mixed_derivative_bound (mass e) z (norm_pos_iff.mp hd) (dirs e)
    change r^(depth e*k) * |mixedDerivative (spatialHeatKernel (mass e)) (dirs e) z| ≤ W/(4*Real.pi^2)
    have hW : 0 ≤ W := by
      have H' : ∀ ys : List (SpatialContributor (EuclideanSpace ℝ (Fin D))),
          0 ≤ (ys.map spatialWeight).sum := by
        intro ys
        induction ys with
        | nil => simp
        | cons a ys ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (spatial_weight_nonneg a) ih
      exact H' _
    have hpow : r^(depth e*k) ≤ ‖z‖^k := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hr.le _) hsep.le _
    calc
      _ ≤ r^(depth e*k) * (W/(4*Real.pi^2*‖z‖^k)) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ ‖z‖^k * (W/(4*Real.pi^2*‖z‖^k)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by field_simp [hd.ne',Real.pi_ne_zero]
  calc
    _ = ∏ e ∈ edges, r^(depth e*((dirs e).length+2)) *
        |mixedDerivative (spatialHeatKernel (mass e)) (dirs e)
          (phaseEuclideanDisplacement X (src e) (dst e))| := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun e he => mul_nonneg (by positivity) (abs_nonneg _)) he

end MultiscaleGraph


section ChartPartition
variable {n D : ℕ}

/-- Every bounded collision-free configuration belongs to a measurable chart
and no different parent/birth code can describe the same configuration. -/
theorem phase_physical_chart_cover (X : Fin D → Fin n → ℝ)
    (hi : Function.Injective (vertexCoordinates X)) (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hL : ∀ i, ‖vertexCoordinates X i‖ ≤ L) :
    ∃ (p : Fin n → Fin n) (b : Fin n → ℕ), (∀ i, p i ≤ i) ∧ X ∈ phasePhysicalChart r L p b := by
  exact phase_vertex_chart_cover (vertexCoordinates X) hi r L hr hr1 hL

theorem phase_physical_chart_code_unique (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p q : Fin n → Fin n) (b c : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (hY : X ∈ phasePhysicalChart r L q c) :
    p = q ∧ b = c := by
  have hm : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hn : vertexCoordinates X ∈ phaseVertexChart r L q c := hY
  have hi := phase_vertex_chart_injective r L hr.le p b _ hm
  obtain ⟨hb,hp⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hm hi
  obtain ⟨hc,hq⟩ := phase_vertex_chart_parent r L hr hr1 q c _ hn hi
  exact ⟨funext fun i => (hp i).symm.trans (hq i), funext fun i => (hb i).symm.trans (hc i)⟩

theorem phase_physical_charts_disjoint (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p q : Fin n → Fin n) (b c : Fin n → ℕ) (hne : (p,b) ≠ (q,c)) :
    Disjoint (phasePhysicalChart (D := D) r L p b) (phasePhysicalChart r L q c) := by
  rw [Set.disjoint_left]
  intro X hx hy
  obtain ⟨hp,hb⟩ := phase_physical_chart_code_unique r L hr hr1 p q b c X hx hy
  exact hne (Prod.ext hp hb)

/-- Depth sums can be expanded exactly into a sum of level-by-level counts,
with no cutoff tail dropped within the stated finite depth range. -/
theorem depth_indicator_sum (M d : ℕ) :
    (∑ k ∈ Finset.range M, if k < d then 1 else 0 : ℕ) = min M d := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

theorem depth_sum_by_levels {ι : Type*} (s : Finset ι) (depth : ι → ℕ) (M : ℕ)
    (h : ∀ i ∈ s, depth i ≤ M) :
    (∑ i ∈ s, depth i) = ∑ k ∈ Finset.range M, ∑ i ∈ s, if k < depth i then 1 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [depth_indicator_sum, Nat.min_eq_right (h i hi)]

end ChartPartition


section AutomaticDepth
variable {n D : ℕ}

/-- First separating scale read solely from the retained chart labels.
The default is used only for pairs that never separate. -/
noncomputable def chartEdgeDepth (p : Fin n → Fin n) (b : Fin n → ℕ) (i j : Fin n) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ¬ Relation.ReflTransGen (codedPhaseLink p b k) i j
    then Nat.find h else 0

theorem chart_edge_depth_separates (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (i j : Fin n) (hij : i ≠ j) :
    ¬ Relation.ReflTransGen (codedPhaseLink p b (chartEdgeDepth p b i j)) i j := by
  have hm : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hm
  obtain ⟨k,hk⟩ := phase_eventual_separation (vertexCoordinates X) r hr hr1
    (show vertexCoordinates X i ≠ vertexCoordinates X j from fun h => hij (hi h))
  have h : ∃ k : ℕ, ¬ Relation.ReflTransGen (codedPhaseLink p b k) i j :=
    ⟨k, fun h => hk ((phase_chart_hierarchy_exact r L hr hr1 p b X hX k i j).mpr h)⟩
  classical
  rw [chartEdgeDepth, dif_pos h]
  exact Nat.find_spec h

/-- No edge-separation hypothesis is needed for a non-loop labeled graph on
a valid chart. All depths are derived from the chart and every edge retained. -/
theorem phase_chart_derived_multiscale_edge_bound {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    r^(∑ e ∈ edges, (chartEdgeDepth p b (src e) (dst e) * ((dirs e).length+2))) *
      (∏ e ∈ edges, |mixedDerivative (spatialHeatKernel (mass e)) (dirs e)
        (phaseEuclideanDisplacement X (src e) (dst e))|) ≤
      ∏ e ∈ edges, ((spatialLedger (EuclideanSpace ℝ (Fin D)) (dirs e)).map spatialWeight).sum /
        (4*Real.pi^2) := by
  exact phase_chart_multiscale_edge_bound edges src dst mass dirs
    (fun e => chartEdgeDepth p b (src e) (dst e)) r L hr hr1 p b X hX
    (fun e he => chart_edge_depth_separates r L hr hr1 p b X hX (src e) (dst e) (hNL e he))

end AutomaticDepth



/-! V6: ordered Taylor histories, reconstructed local power counting, and all-chart convergence under stated analytic gain inputs. -/
open Set MeasureTheory

section NestedPowerCounting

variable {n D : ℕ}

/-- A fixed chart's reconstructed relation refines as the level increases. -/
theorem coded_link_mono (p : Fin n → Fin n) (b : Fin n → ℕ)
    {k l : ℕ} (hkl : k ≤ l) (i j : Fin n) :
    Relation.ReflTransGen (codedPhaseLink p b l) i j →
      Relation.ReflTransGen (codedPhaseLink p b k) i j := by
  intro h
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    apply ih.tail
    rcases he with ⟨he, hb⟩ | ⟨he, hb⟩
    · exact Or.inl ⟨he, hkl.trans_lt hb⟩
    · exact Or.inr ⟨he, hkl.trans_lt hb⟩

/-- Once every parent link expires, distinct labels cannot be connected. -/
theorem coded_links_expired (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (i j : Fin n)
    (h : Relation.ReflTransGen (codedPhaseLink p b M) i j) : i = j := by
  induction h with
  | refl => rfl
  | tail _ he ih =>
    rcases he with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact (not_lt_of_ge (hM _) hb).elim
    · exact (not_lt_of_ge (hM _) hb).elim

theorem chart_depth_le_birth_max (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (i j : Fin n) (hij : i ≠ j) :
    chartEdgeDepth p b i j ≤ M := by
  classical
  have hf : ¬ Relation.ReflTransGen (codedPhaseLink p b M) i j :=
    fun h => hij (coded_links_expired p b M hM i j h)
  have hex : ∃ k, ¬ Relation.ReflTransGen (codedPhaseLink p b k) i j := ⟨M,hf⟩
  rw [chartEdgeDepth, dif_pos hex]
  exact Nat.find_min' hex hf

/-- A non-loop edge is internal to a threshold component exactly during
the levels preceding its first separation. -/
theorem chart_depth_internal_iff (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (i j : Fin n) (hij : i ≠ j) (k : ℕ) :
    Relation.ReflTransGen (codedPhaseLink p b k) i j ↔ k < chartEdgeDepth p b i j := by
  classical
  have hf : ¬ Relation.ReflTransGen (codedPhaseLink p b M) i j :=
    fun h => hij (coded_links_expired p b M hM i j h)
  have hex : ∃ l, ¬ Relation.ReflTransGen (codedPhaseLink p b l) i j := ⟨M,hf⟩
  rw [chartEdgeDepth, dif_pos hex]
  constructor
  · intro hc
    by_contra hn
    exact (Nat.find_spec hex) (coded_link_mono p b (le_of_not_gt hn) i j hc)
  · intro hk
    by_contra hn
    exact (Nat.not_le_of_lt hk) (Nat.find_min' hex hn)

/-- Weighted layer cake: every weight is counted at each occupied level. -/
theorem weighted_depth_sum_by_levels {ι : Type*} (s : Finset ι)
    (depth weight : ι → ℕ) (M : ℕ) (h : ∀ i ∈ s, depth i ≤ M) :
    (∑ i ∈ s, depth i * weight i) =
      ∑ k ∈ Finset.range M, ∑ i ∈ s, (if k < depth i then weight i else 0) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    depth i * weight i = (∑ k ∈ Finset.range M, if k < depth i then 1 else 0) * weight i := by
      rw [depth_indicator_sum, Nat.min_eq_right (h i hi)]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      split <;> simp_all

def activeParentCount (b : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if k < b i then 1 else 0

noncomputable def internalEdgeWeight {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (k : ℕ) : ℕ := by
  classical
  exact ∑ e ∈ edges, if Relation.ReflTransGen (codedPhaseLink p b k) (src e) (dst e)
    then weight e else 0

theorem internal_edge_weight_exact {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    (∑ e ∈ edges, chartEdgeDepth p b (src e) (dst e) * weight e) =
      ∑ k ∈ Finset.range M, internalEdgeWeight edges src dst weight p b k := by
  classical
  rw [weighted_depth_sum_by_levels edges (fun e => chartEdgeDepth p b (src e) (dst e))
    weight M (fun e he => chart_depth_le_birth_max p b M hM _ _ (hNL e he))]
  apply Finset.sum_congr rfl
  intro k hk
  unfold internalEdgeWeight
  apply Finset.sum_congr rfl
  intro e he
  rw [chart_depth_internal_iff p b M hM _ _ (hNL e he) k]
  split <;> simp_all

theorem active_parent_count_exact (b : Fin n → ℕ) (M : ℕ) (hM : ∀ i, b i ≤ M) :
    (∑ i : Fin n, b i) = ∑ k ∈ Finset.range M, activeParentCount b k := by
  exact depth_sum_by_levels Finset.univ b M (fun i _ => hM i)

theorem birth_offset_bound (b : Fin n → ℕ) :
    (∑ i : Fin n, b i) ≤ (∑ i : Fin n, (b i-1)) + n := by
  calc
    _ ≤ ∑ i : Fin n, ((b i-1)+1) := Finset.sum_le_sum (fun i _ => by omega)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Taylor order is determined by the deficit. If the region already has
strictly positive clearance it receives no subtraction. -/
def requiredScaleGain (dimension singularity : ℕ) : ℕ :=
  singularity + 1 - dimension

theorem required_scale_gain_clearance (dimension singularity : ℕ) :
    singularity + 1 ≤ dimension + requiredScaleGain dimension singularity := by
  unfold requiredScaleGain
  omega

theorem required_scale_gain_minimal (dimension singularity gain : ℕ)
    (h : singularity+1 ≤ dimension+gain) :
    requiredScaleGain dimension singularity ≤ gain := by
  unfold requiredScaleGain
  omega

theorem required_scale_gain_zero_iff (dimension singularity : ℕ) :
    requiredScaleGain dimension singularity = 0 ↔ singularity < dimension := by
  unfold requiredScaleGain
  omega

/-- Local weighted subgraph power counting. The derivative orders are
included in the singularity weight, not dropped. -/
theorem weighted_subgraph_required_gain (vertices internal external derivatives : ℕ)
    (hv : 1 ≤ vertices) (h : 2*internal + external + derivatives ≤ 4*vertices) :
    requiredScaleGain (4*(vertices-1)) (2*internal+derivatives) ≤ 5-external := by
  unfold requiredScaleGain
  omega

/-- The combined exponent of the full chart is the sum of the level
clearances, up to the explicit finite one-level-per-parent volume offset. -/
theorem nested_chart_exponent_clearance {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (gain : ℕ → ℕ) (hgain : ∀ k < M,
      internalEdgeWeight edges src dst weight p b k + 1 ≤ D*activeParentCount b k + gain k) :
    (∑ e ∈ edges, chartEdgeDepth p b (src e) (dst e) * weight e) + M ≤
      D*(∑ i : Fin n, (b i-1)) + (∑ k ∈ Finset.range M, gain k) + D*n := by
  have hh := Finset.sum_le_sum (s := Finset.range M) (fun k hk => hgain k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← internal_edge_weight_exact edges src dst weight p b M hM hNL,
    ← active_parent_count_exact b M hM] at hh
  have hone : (∑ k ∈ Finset.range M, (1 : ℕ)) = M := by simp
  rw [hone] at hh
  have hb := Nat.mul_le_mul_left D (birth_offset_bound b)
  rw [Nat.mul_add] at hb
  omega

/-- At every occupied depth the minimally required gain produces one
unit of positive power counting clearance. -/
theorem nested_chart_minimal_gain_clearance {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    (∑ e ∈ edges, chartEdgeDepth p b (src e) (dst e) * weight e) + M ≤
      D*(∑ i : Fin n, (b i-1)) +
      (∑ k ∈ Finset.range M, requiredScaleGain (D*activeParentCount b k)
        (internalEdgeWeight edges src dst weight p b k)) + D*n := by
  exact nested_chart_exponent_clearance (D := D) edges src dst weight p b M hM hNL _
    (fun k _ => required_scale_gain_clearance _ _)

end NestedPowerCounting

section OrderedTaylor

/-- The actual one-coordinate Taylor polynomial in a scale variable,
all other scale variables held fixed. -/
noncomputable def phaseScaleJet {m : ℕ} (i : Fin m) (w : ℕ)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  taylorWithinEval (fun t : ℝ => f (Function.update x i t)) w (Icc 0 1) 0 (x i)

noncomputable def phaseScaleRemainder {m : ℕ} (i : Fin m) (w : ℕ)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  f x - phaseScaleJet i w f x

theorem phase_scale_jet_remainder_exact {m : ℕ} (i : Fin m) (w : ℕ)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    phaseScaleJet i w f x + phaseScaleRemainder i w f x = f x := by
  unfold phaseScaleRemainder
  ring

/-- Each Taylor branch keeps its ordered history, even if two branch
functions are equal. All stages act on the existing function, not the
original function independently. -/
noncomputable def phaseTaylorLedger {m : ℕ} :
    List (Fin m × ℕ) → ((Fin m → ℝ) → ℝ) → List (List Bool × ((Fin m → ℝ) → ℝ))
  | [], f => [([],f)]
  | (i,w)::stages, f =>
    ((phaseTaylorLedger stages (phaseScaleJet i w f)).map (fun a => (false::a.1,a.2))) ++
    ((phaseTaylorLedger stages (phaseScaleRemainder i w f)).map (fun a => (true::a.1,a.2)))

noncomputable def phaseTaylorAllRemainder {m : ℕ} :
    List (Fin m × ℕ) → ((Fin m → ℝ) → ℝ) → ((Fin m → ℝ) → ℝ)
  | [], f => f
  | (i,w)::stages, f => phaseTaylorAllRemainder stages (phaseScaleRemainder i w f)

theorem phase_taylor_ledger_count {m : ℕ} (stages : List (Fin m × ℕ)) (f : (Fin m → ℝ) → ℝ) :
    (phaseTaylorLedger stages f).length = 2^stages.length := by
  induction stages generalizing f with
  | nil => simp [phaseTaylorLedger]
  | cons a stages ih =>
    rcases a with ⟨i,w⟩
    simp [phaseTaylorLedger, ih, pow_succ]
    omega

theorem phase_taylor_ledger_reconstruction {m : ℕ} (stages : List (Fin m × ℕ))
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    ((phaseTaylorLedger stages f).map (fun a => a.2 x)).sum = f x := by
  induction stages generalizing f with
  | nil => simp [phaseTaylorLedger]
  | cons a stages ih =>
    rcases a with ⟨i,w⟩
    simp only [phaseTaylorLedger, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [ih, ih, phase_scale_jet_remainder_exact]

theorem phase_taylor_all_remainder_retained {m : ℕ} (stages : List (Fin m × ℕ))
    (f : (Fin m → ℝ) → ℝ) :
    (List.replicate stages.length true, phaseTaylorAllRemainder stages f) ∈
      phaseTaylorLedger stages f := by
  induction stages generalizing f with
  | nil => simp [phaseTaylorLedger, phaseTaylorAllRemainder]
  | cons a stages ih =>
    rcases a with ⟨i,w⟩
    simp only [phaseTaylorLedger, phaseTaylorAllRemainder, List.length_cons, List.replicate_succ,
      List.mem_append]
    right
    exact List.mem_map.mpr ⟨_, ih (phaseScaleRemainder i w f), rfl⟩

/-- The true analytic Taylor remainder on each scale slice. The derivative
bound concerns the current branch, so preceding subtractions have not
been silently replaced by independent Taylor operations on the raw input. -/
theorem phase_scale_remainder_bound {m : ℕ} (i : Fin m) (w : ℕ)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (C : ℝ)
    (hx : x i ∈ Icc (0 : ℝ) 1)
    (hf : ContDiffOn ℝ (w+1 : ℕ) (fun t : ℝ => f (Function.update x i t)) (Icc 0 1))
    (hC : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (w+1) (fun t : ℝ => f (Function.update x i t)) (Icc 0 1) y‖ ≤ C) :
    ‖phaseScaleRemainder i w f x‖ ≤ C*(x i)^(w+1)/w.factorial := by
  have hh := taylor_mean_remainder_bound (n := w) hf hx hC
  simpa [phaseScaleRemainder, phaseScaleJet] using hh

/-- A weighted prior-branch derivative seminorm propagates its previous
scale gains through a further actual Taylor subtraction. -/
theorem phase_scale_remainder_accumulates_gain {m : ℕ} (i : Fin m) (w : ℕ)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hx : x i ∈ Icc (0 : ℝ) 1)
    (hf : ContDiffOn ℝ (w+1 : ℕ) (fun t : ℝ => f (Function.update x i t)) (Icc 0 1))
    (h : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (w+1) (fun t : ℝ => f (Function.update x i t)) (Icc 0 1) y‖ ≤ C*A) :
    ‖phaseScaleRemainder i w f x‖ ≤ C*A*(x i)^(w+1) := by
  have hh := phase_scale_remainder_bound i w f x (C*A) hx hf h
  have hfac : (1 : ℝ) ≤ (w.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w
  exact hh.trans (div_le_self (mul_nonneg (mul_nonneg hC hA) (pow_nonneg hx.1 _)) hfac)

end OrderedTaylor

section DepthSummation

/-- Exact independent geometric summability on every finite depth vector.
No diagonal restriction or common depth is imposed. -/
theorem independent_depth_geometric (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    Summable (fun b : Fin n → ℕ => q^(∑ i : Fin n, b i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℕ)
    apply e.summable_iff.mp
    have hh : (fun a : ℕ × (Fin n → ℕ) => q^(∑ i : Fin (n+1), (e a) i)) =
        fun a : ℕ × (Fin n → ℕ) => q^a.1 * q^(∑ i : Fin n, a.2 i) := by
      funext a
      rw [Fin.sum_univ_succ, pow_add]
      rfl
    change Summable (fun a => q^(∑ i : Fin (n+1), (e a) i))
    rw [hh]
    have hnon : ∀ a : ℕ × (Fin n → ℕ), 0 ≤ q^a.1 * q^(∑ i : Fin n, a.2 i) := by
      intro a; positivity
    apply (summable_prod_of_nonneg hnon).2
    refine ⟨?_, ?_⟩
    · intro a; exact ih.mul_left (q^a)
    · simp_rw [ih.tsum_mul_left]
      exact (summable_geometric_of_lt_one hq hq1).mul_right _

theorem depth_vector_max_geometric (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    Summable (fun b : Fin n → ℕ => (q^n)^(Finset.univ.sup b)) := by
  apply Summable.of_nonneg_of_le (fun b => by positivity) _ (independent_depth_geometric q hq hq1 n)
  intro b
  rw [← pow_mul]
  apply pow_le_pow_of_le_one hq hq1.le
  calc
    (∑ i : Fin n, b i) ≤ ∑ _i : Fin n, Finset.univ.sup b :=
      Finset.sum_le_sum (fun i hi => Finset.le_sup hi)
    _ = _ := by simp

/-- With a positive surplus at each occupied level, all chart depth
vectors are summable, and the finite parent-choice index stays present. -/
theorem nested_depth_absolute_summability {n : ℕ} (q C : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (F : ((Fin n → Fin n) × (Fin n → ℕ)) → ℝ)
    (h : ∀ p b, |F (p,b)| ≤ C*(q^n)^(Finset.univ.sup b)) :
    Summable (fun a => |F a|) := by
  apply (summable_prod_of_nonneg (fun a => abs_nonneg _)).2
  refine ⟨?_, (hasSum_fintype _).summable⟩
  intro p
  exact Summable.of_nonneg_of_le (fun b => abs_nonneg _) (h p)
    ((depth_vector_max_geometric q hq hq1 n).mul_left C)

/-- Exact finite-offset conversion of the integer power-counting
inequality to the analytic geometric majorant. -/
theorem nested_exponent_ratio_bound (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (V G S M offset : ℕ) (h : S+M ≤ V+G+offset) :
    r^V*r^G/r^S ≤ r^M/r^offset := by
  have hh : r^(V+G+offset) ≤ r^(S+M) := pow_le_pow_of_le_one hr.le hr1 h
  rw [pow_add, pow_add, pow_add] at hh
  apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).2
  nlinarith only [hh]

end DepthSummation

section ChartIntegration

variable {n D : ℕ}

/-- Uniform finite chart volume in actual Lebesgue measure. The coefficient
does not depend on the parent or birth code. -/
theorem chart_uniform_real_volume (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ) :
    volume (phasePhysicalChart (D := D) r L p b) < ⊤ ∧
      volume.real (phasePhysicalChart (D := D) r L p b) ≤
        ((2*max L (n : ℝ))^n)^D * r^(D*∑ i : Fin n, (b i-1)) := by
  let A : Fin n → ℝ := fun i => 2*(if b i = 0 then L else (n : ℝ))
  have hA : ∀ i, 0 ≤ A i := by intro i; dsimp [A]; split <;> positivity
  have hAm : ∀ i, A i ≤ 2*max L (n : ℝ) := by
    intro i
    dsimp [A]
    split
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hvol := phase_physical_chart_volume_bound (D := D) r L hr hL p hp b
  change volume _ ≤ (∏ i : Fin n, ENNReal.ofReal (A i))^D *
    (ENNReal.ofReal r)^(D*∑ i : Fin n, (b i-1)) at hvol
  have hfin : (∏ i : Fin n, ENNReal.ofReal (A i))^D *
      (ENNReal.ofReal r)^(D*∑ i : Fin n, (b i-1)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  refine ⟨hvol.trans_lt (lt_top_iff_ne_top.mpr hfin), ?_⟩
  rw [MeasureTheory.measureReal_def]
  have hh := ENNReal.toReal_mono hfin hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal hr] at hh
  have he : (∏ i : Fin n, (ENNReal.ofReal (A i)).toReal) = ∏ i : Fin n, A i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact ENNReal.toReal_ofReal (hA i)
  rw [he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hA i) ?_ D)
    (pow_nonneg hr _))
  calc
    (∏ i : Fin n, A i) ≤ ∏ _i : Fin n, 2*max L (n : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => hA i) (fun i _ => hAm i)
    _ = _ := by simp

noncomputable def phaseGraphKernel {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (X : Fin D → Fin n → ℝ) : ℝ :=
  ∏ e ∈ edges, mixedDerivative (spatialHeatKernel (mass e)) (dirs e)
    (phaseEuclideanDisplacement X (src e) (dst e))

noncomputable def phaseGraphConstant {ι : Type*} (edges : Finset ι)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) : ℝ :=
  ∏ e ∈ edges, ((spatialLedger (EuclideanSpace ℝ (Fin D)) (dirs e)).map spatialWeight).sum /
        (4*Real.pi^2)

noncomputable def phaseGraphExponent {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (p : Fin n → Fin n) (b : Fin n → ℕ) : ℕ :=
  ∑ e ∈ edges, chartEdgeDepth p b (src e) (dst e) * ((dirs e).length+2)

theorem phase_graph_constant_nonnegative {ι : Type*} (edges : Finset ι)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) : 0 ≤ phaseGraphConstant edges dirs := by
  unfold phaseGraphConstant
  apply Finset.prod_nonneg
  intro e he
  apply div_nonneg _ (by positivity)
  have hh : ∀ ys : List (SpatialContributor (EuclideanSpace ℝ (Fin D))),
      0 ≤ (ys.map spatialWeight).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih => exact add_nonneg (spatial_weight_nonneg a) ih
  exact hh _

theorem phase_graph_actual_kernel_bound {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L : ℝ) (hr : 0 < r) (hr1 : r < 1) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (X : Fin D → Fin n → ℝ) (hX : X ∈ phasePhysicalChart r L p b)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    |phaseGraphKernel edges src dst mass dirs X| ≤
      phaseGraphConstant edges dirs / r^(phaseGraphExponent edges src dst dirs p b) := by
  apply (le_div_iff₀ (pow_pos hr _)).2
  rw [mul_comm, phaseGraphKernel, Finset.abs_prod]
  exact phase_chart_derived_multiscale_edge_bound edges src dst mass dirs r L hr hr1 p b X hX hNL

/-- The actual full labeled kernel product integrated over a reconstructed
chart has a geometric bound. The nested Taylor gain and integrand
measurability are explicit analytic hypotheses, not assumed theorems. -/
theorem phase_chart_corrected_integral_bound {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L P : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (gain : ℕ → ℕ) (M : ℕ) (hM : ∀ i, b i ≤ M)
    (hgain : ∀ k < M, internalEdgeWeight edges src dst (fun e => (dirs e).length+2) p b k + 1
      ≤ D*activeParentCount b k + gain k)
    (R : (Fin D → Fin n → ℝ) → ℝ)
    (hR : ∀ X ∈ phasePhysicalChart r L p b, |R X| ≤ P*r^(∑ k ∈ Finset.range M, gain k))
    (hmeas : AEStronglyMeasurable (fun X => phaseGraphKernel edges src dst mass dirs X * R X)
      (volume.restrict (phasePhysicalChart r L p b))) :
    IntegrableOn (fun X => phaseGraphKernel edges src dst mass dirs X * R X)
      (phasePhysicalChart r L p b) ∧
      ‖∫ X in phasePhysicalChart r L p b, phaseGraphKernel edges src dst mass dirs X * R X‖ ≤
      (((2*max L (n : ℝ))^n)^D * phaseGraphConstant edges dirs * P / r^(D*n))*r^M := by
  let S := phasePhysicalChart (D := D) r L p b
  let V := D*∑ i : Fin n, (b i-1)
  let G := ∑ k ∈ Finset.range M, gain k
  let E := phaseGraphExponent edges src dst dirs p b
  let B := ((2*max L (n : ℝ))^n)^D
  let C := phaseGraphConstant edges dirs
  have hC : 0 ≤ C := phase_graph_constant_nonnegative edges dirs
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hempty : S = ∅
  · change IntegrableOn _ S ∧ ‖∫ X in S, _‖ ≤ _
    rw [hempty]
    simp only [integrableOn_empty, setIntegral_empty, norm_zero, true_and]
    positivity
  have hnon : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨X,hX⟩ := hnon
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hI := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hI
  have hp : ∀ i, p i ≤ i := by
    intro i
    rw [← hparent i]
    exact phase_parent_le _ hI r hr hr1 i
  obtain ⟨hfin,hvol⟩ := chart_uniform_real_volume (D := D) r L hr.le hL p hp b
  have hpt : ∀ X ∈ S, ‖phaseGraphKernel edges src dst mass dirs X * R X‖ ≤
      C*P*r^G/r^E := by
    intro X hX
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (C/r^E)*(P*r^G) := mul_le_mul
        (phase_graph_actual_kernel_bound edges src dst mass dirs r L hr hr1 p b X hX hNL)
        (hR X hX) (abs_nonneg _) (div_nonneg hC (by positivity))
      _ = _ := by ring
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hfin⟩
  have hInt : IntegrableOn (fun X => phaseGraphKernel edges src dst mass dirs X * R X) S :=
    (integrable_const (C*P*r^G/r^E)).mono' hmeas (by
      filter_upwards [ae_restrict_mem (phase_physical_chart_measurable r L p b)] with X hX
      exact hpt X hX)
  refine ⟨hInt, ?_⟩
  have hex : E + M ≤ V + G + D*n :=
    nested_chart_exponent_clearance (D := D) edges src dst (fun e => (dirs e).length+2)
      p b M hM hNL gain hgain
  have hratio := nested_exponent_ratio_bound r hr hr1.le V G E M (D*n) hex
  change ‖∫ X in S, _‖ ≤ (B*C*P/r^(D*n))*r^M
  calc
    _ ≤ (C*P*r^G/r^E)*volume.real S := norm_setIntegral_le_of_norm_le_const hfin hpt
    _ ≤ (C*P*r^G/r^E)*(B*r^V) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = B*C*P*(r^V*r^G/r^E) := by ring
    _ ≤ B*C*P*(r^M/r^(D*n)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

/-- No finite depth cutoff remains: every labeled parent/birth chart is in
the absolute series, including empty charts whose true integral is zero. -/
theorem phase_all_corrected_charts_summable {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L P : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (R : (Fin n → Fin n) → (Fin n → ℕ) → (Fin D → Fin n → ℝ) → ℝ)
    (gain : (Fin n → Fin n) → (Fin n → ℕ) → ℕ → ℕ)
    (hgain : ∀ p b k, k < Finset.univ.sup b →
      internalEdgeWeight edges src dst (fun e => (dirs e).length+2) p b k + 1
        ≤ D*activeParentCount b k + gain p b k)
    (hR : ∀ p b X, X ∈ phasePhysicalChart (q^n) L p b →
      |R p b X| ≤ P*(q^n)^(∑ k ∈ Finset.range (Finset.univ.sup b), gain p b k))
    (hmeas : ∀ p b, AEStronglyMeasurable
      (fun X => phaseGraphKernel edges src dst mass dirs X * R p b X)
      (volume.restrict (phasePhysicalChart (q^n) L p b))) :
    Summable (fun a : (Fin n → Fin n) × (Fin n → ℕ) =>
      |∫ X in phasePhysicalChart (q^n) L a.1 a.2,
        phaseGraphKernel edges src dst mass dirs X * R a.1 a.2 X|) := by
  apply nested_depth_absolute_summability q
    (((2*max L (n : ℝ))^n)^D * phaseGraphConstant edges dirs * P / (q^n)^(D*n))
    hq.le hq1
  intro p b
  have hqpow : q^n < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  have H := phase_chart_corrected_integral_bound edges src dst mass dirs (q^n) L P
    (pow_pos hq _) hqpow hL hP p b hNL (gain p b) (Finset.univ.sup b)
    (fun i => Finset.le_sup (Finset.mem_univ i)) (fun k hk => hgain p b k hk)
    (R p b) (fun X hX => hR p b X hX) (hmeas p b)
  exact H.2

end ChartIntegration

section ComponentPowerCounting
variable {n D : ℕ}

/-- Vertices of one actual threshold component, indexed by its least label.
Empty components are represented by the empty finset. -/
noncomputable def phaseComponent (X : Fin D → Fin n → ℝ) (r : ℝ) (k : ℕ)
    (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => phaseRepresentative (vertexCoordinates X) (r^k) i = a)

theorem phase_component_rep_self (X : Fin D → Fin n → ℝ) (r : ℝ) (k : ℕ)
    (i : Fin n) :
    phaseRepresentative (vertexCoordinates X) (r^k)
      (phaseRepresentative (vertexCoordinates X) (r^k) i) =
      phaseRepresentative (vertexCoordinates X) (r^k) i := by
  exact ((phase_representative_eq_iff _ _ _ _).mpr (phase_representative_connected _ _ i)).symm

theorem phase_component_rank (X : Fin D → Fin n → ℝ) (r : ℝ) (k : ℕ) (a : Fin n) :
    (∑ i ∈ phaseComponent X r k a, if i = a then 0 else 1 : ℕ) =
      (phaseComponent X r k a).card - 1 := by
  classical
  let S := phaseComponent X r k a
  by_cases ha : a ∈ S
  · have hh := Finset.sum_erase_add (s := S) (f := fun i => if i = a then (0:ℕ) else 1) ha
    simp only [if_pos (rfl : a = a), ite_true, add_zero] at hh
    rw [← hh]
    have he : (∑ i ∈ S.erase a, if i = a then (0:ℕ) else 1) = (S.erase a).card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.ne_of_mem_erase hi]
    rw [he, Finset.card_erase_of_mem ha]
  · have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hI : phaseRepresentative (vertexCoordinates X) (r^k) i = a :=
        (Finset.mem_filter.mp hi).2
      apply ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hI]
      exact phase_component_rep_self X r k i
    change (∑ i ∈ S, _) = S.card - 1
    simp [he]

/-- The rank of the active parent forest equals the sum of component
dimensions in units of one vertex displacement. -/
theorem active_count_component_ranks (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) :
    activeParentCount b k =
      ∑ a : Fin n, ((phaseComponent X r k a).card-1) := by
  classical
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨hb,_⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  let rep := phaseRepresentative (vertexCoordinates X) (r^k)
  have he : ∀ i, (if k < b i then (1:ℕ) else 0) = if i = rep i then 0 else 1 := by
    intro i
    have H := phase_birth_exact _ hi r hr hr1 i k
    rw [hb i] at H
    change rep i = i ↔ b i ≤ k at H
    by_cases h : b i ≤ k
    · rw [if_neg (not_lt_of_ge h), if_pos (H.mpr h).symm]
    · have hn : i ≠ rep i := fun he => h (H.mp he.symm)
      rw [if_pos (Nat.lt_of_not_ge h), if_neg hn]
  unfold activeParentCount
  simp_rw [he]
  have hf := Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ rep
    (fun i => if i = rep i then (0:ℕ) else 1)
  simp only [Finset.mem_univ, Finset.filter_true] at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← phase_component_rank X r k a]
  apply Finset.sum_congr rfl
  intro i hi
  have hrep := (Finset.mem_filter.mp hi).2
  rw [hrep]

/-- Edges internal to a selected block retain their own labels, including
parallel occurrences. -/
def blockInternalEdges {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) : Finset ι :=
  edges.filter (fun e => src e ∈ B ∧ dst e ∈ B)

theorem block_internal_incidence_total {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (B : Finset (Fin n)) :
    (∑ v ∈ B, labeledIncidence (blockInternalEdges edges src dst B) src dst v) =
      2*(blockInternalEdges edges src dst B).card := by
  classical
  unfold labeledIncidence
  rw [Finset.sum_comm]
  have he : ∀ e ∈ blockInternalEdges edges src dst B,
      (∑ v ∈ B, ((if src e = v then (1:ℕ) else 0) + (if dst e = v then 1 else 0))) = 2 := by
    intro e he
    have hp := (Finset.mem_filter.mp he).2
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, hp.1, hp.2]
  rw [Finset.sum_congr rfl he]
  simp [mul_comm]

/-- Each internal edge's two incidences are counted; every original
incidence not internal to the block is recorded as an external leg. -/
def blockBoundaryIncidence {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (external : Fin n → ℕ) (v : Fin n) : ℕ :=
  external v + (labeledIncidence edges src dst v -
    labeledIncidence (blockInternalEdges edges src dst B) src dst v)

theorem block_incidence_preserved {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (B : Finset (Fin n)) (external : Fin n → ℕ) (v : Fin n) :
    labeledIncidence (blockInternalEdges edges src dst B) src dst v +
      blockBoundaryIncidence edges src dst B external v = labeledIncidence edges src dst v + external v := by
  classical
  have hle : labeledIncidence (blockInternalEdges edges src dst B) src dst v ≤
      labeledIncidence edges src dst v := by
    unfold labeledIncidence
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  unfold blockBoundaryIncidence
  omega

theorem block_quartic_count_exact {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (B : Finset (Fin n)) (external : Fin n → ℕ)
    (hval : ∀ v ∈ B, labeledIncidence edges src dst v + external v = 4) :
    2*(blockInternalEdges edges src dst B).card +
      (∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) = 4*B.card := by
  rw [← block_internal_incidence_total, ← Finset.sum_add_distrib]
  simp_rw [block_incidence_preserved]
  rw [Finset.sum_congr rfl hval]
  simp [mul_comm]

theorem block_quartic_degree_from_boundary {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (B : Finset (Fin n)) (external : Fin n → ℕ)
    (hval : ∀ v ∈ B, labeledIncidence edges src dst v + external v = 4) :
    (2 : ℤ)*(blockInternalEdges edges src dst B).card - 4*((B.card : ℤ)-1) =
      4 - (↑(∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) : ℤ) := by
  have h := block_quartic_count_exact edges src dst B external hval
  omega

end ComponentPowerCounting

section NestedDilation
variable {n D M : ℕ}

/-- Scale parameters act independently on each active parent displacement.
Root coordinates and every inactive parent displacement are retained. -/
def phaseScaleFactor (b : Fin n → ℕ) (t : Fin M → ℝ) (i : Fin n) : ℝ :=
  ∏ k : Fin M, if (k : ℕ) < b i then t k else 1

noncomputable def phaseNestedDilation (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (t : Fin M → ℝ) (X : Fin D → Fin n → ℝ) : Fin D → Fin n → ℝ :=
  (Equiv.ofBijective (phaseCoordinateDisplacement (D := D) p)
    (phase_coordinate_bijective p hp)).symm
    (fun d i => phaseScaleFactor b t i * phaseCoordinateDisplacement p X d i)

theorem phase_nested_dilation_displacement (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (t : Fin M → ℝ) (X : Fin D → Fin n → ℝ) (d : Fin D) (i : Fin n) :
    phaseCoordinateDisplacement p (phaseNestedDilation p hp b t X) d i =
      phaseScaleFactor b t i * phaseCoordinateDisplacement p X d i := by
  change (Equiv.ofBijective (phaseCoordinateDisplacement (D := D) p)
    (phase_coordinate_bijective p hp))
    ((Equiv.ofBijective (phaseCoordinateDisplacement (D := D) p)
    (phase_coordinate_bijective p hp)).symm _) d i = _
  rw [Equiv.apply_symm_apply]

theorem phase_nested_dilation_identity (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ) :
    phaseNestedDilation p hp b (fun _ : Fin M => 1) X = X := by
  apply (phase_coordinate_bijective p hp).1
  funext d i
  rw [phase_nested_dilation_displacement]
  simp [phaseScaleFactor]

theorem phase_scale_factor_multiplicative (b : Fin n → ℕ) (s t : Fin M → ℝ) (i : Fin n) :
    phaseScaleFactor b (fun k => s k*t k) i =
      phaseScaleFactor b s i * phaseScaleFactor b t i := by
  unfold phaseScaleFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  split <;> simp_all

/-- Scale changes commute as geometric linear maps in the parent chart.
This does not assert that the associated subtractions commute. -/
theorem phase_nested_dilation_compose (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (s t : Fin M → ℝ) (X : Fin D → Fin n → ℝ) :
    phaseNestedDilation p hp b s (phaseNestedDilation p hp b t X) =
      phaseNestedDilation p hp b (fun k => s k*t k) X := by
  apply (phase_coordinate_bijective p hp).1
  funext d i
  rw [phase_nested_dilation_displacement, phase_nested_dilation_displacement,
    phase_nested_dilation_displacement, phase_scale_factor_multiplicative]
  ring

theorem phase_scale_zero_active (b : Fin n → ℕ) (t : Fin M → ℝ) (k : Fin M)
    (ht : t k = 0) (i : Fin n) (hi : (k : ℕ) < b i) :
    phaseScaleFactor b t i = 0 := by
  unfold phaseScaleFactor
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hi,ht])

theorem phase_nested_dilation_parent_collapse (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (t : Fin M → ℝ) (k : Fin M) (ht : t k = 0)
    (X : Fin D → Fin n → ℝ) (i : Fin n) (hi : (k : ℕ) < b i) (d : Fin D) :
    phaseNestedDilation p hp b t X d i = phaseNestedDilation p hp b t X d (p i) := by
  by_cases he : p i = i
  · rw [he]
  have hz := phase_nested_dilation_displacement p hp b t X d i
  rw [phase_scale_zero_active b t k ht i hi, zero_mul] at hz
  unfold phaseCoordinateDisplacement parentDisplacement at hz
  rw [if_neg he] at hz
  exact sub_eq_zero.mp hz

/-- Setting one scale variable to zero collapses precisely the required
component links (possibly more if other scales were already zero).
Every original label remains present. -/
theorem phase_nested_dilation_component_collapse (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (t : Fin M → ℝ) (k : Fin M) (ht : t k = 0)
    (X : Fin D → Fin n → ℝ) (i j : Fin n)
    (h : Relation.ReflTransGen (codedPhaseLink p b k) i j) :
    vertexCoordinates (phaseNestedDilation p hp b t X) i =
      vertexCoordinates (phaseNestedDilation p hp b t X) j := by
  induction h with
  | refl => rfl
  | tail _ he ih =>
    refine ih.trans ?_
    funext d
    rcases he with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · exact phase_nested_dilation_parent_collapse p hp b t k ht X _ hb d
    · exact (phase_nested_dilation_parent_collapse p hp b t k ht X _ hb d).symm

/-- Apply actual Taylor splits to a physical test pulled back along the
constructed nested dilation, preserving all polynomial and remainder
branches. -/
theorem phase_physical_taylor_reconstruction (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (stages : List (Fin M × ℕ)) (t : Fin M → ℝ) :
    ((phaseTaylorLedger stages (fun s => f (phaseNestedDilation p hp b s X))).map
      (fun a => a.2 t)).sum = f (phaseNestedDilation p hp b t X) := by
  exact phase_taylor_ledger_reconstruction stages _ t

end NestedDilation

section ComponentGain
variable {n D : ℕ}

noncomputable def componentEdgeWeight {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (B : Finset (Fin n)) : ℕ :=
  ∑ e ∈ blockInternalEdges edges src dst B, weight e

/-- Exact splitting of the level's internal edge power across its actual
disjoint threshold components. Every internal edge appears once. -/
theorem internal_weight_component_sum {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) :
    internalEdgeWeight edges src dst weight p b k =
      ∑ a : Fin n, componentEdgeWeight edges src dst weight (phaseComponent X r k a) := by
  classical
  let rep := phaseRepresentative (vertexCoordinates X) (r^k)
  unfold internalEdgeWeight componentEdgeWeight blockInternalEdges
  simp only [Finset.sum_filter, phaseComponent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hconn : Relation.ReflTransGen (codedPhaseLink p b k) (src e) (dst e) ↔
      rep (src e) = rep (dst e) :=
    (phase_chart_hierarchy_exact r L hr hr1 p b X hX k _ _).symm.trans
      (phase_representative_eq_iff _ _ _ _).symm
  rw [hconn]
  dsimp only [rep]
  by_cases hh : phaseRepresentative (vertexCoordinates X) (r^k) (src e) =
    phaseRepresentative (vertexCoordinates X) (r^k) (dst e)
  · simp [hh, Finset.sum_ite_eq]
  · rw [if_neg hh]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    exact if_neg (fun h => hh (h.1.trans h.2.symm))

theorem component_weight_small_zero {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (B : Finset (Fin n))
    (hNL : ∀ e ∈ edges, src e ≠ dst e) (hB : B.card ≤ 1) :
    componentEdgeWeight edges src dst weight B = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro e he
  have he' := Finset.mem_filter.mp he
  exact (hNL e he'.1 (Finset.card_le_one.mp hB _ he'.2.1 _ he'.2.2)).elim

noncomputable def componentRequiredGain {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (D : ℕ) (B : Finset (Fin n)) : ℕ :=
  if 1 < B.card then requiredScaleGain (D*(B.card-1)) (componentEdgeWeight edges src dst weight B)
  else 0

theorem component_gain_clearance {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (D : ℕ) (B : Finset (Fin n))
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    componentEdgeWeight edges src dst weight B + (if 1 < B.card then 1 else 0) ≤
      D*(B.card-1) + componentRequiredGain edges src dst weight D B := by
  unfold componentRequiredGain
  split
  · rename_i h
    exact required_scale_gain_clearance _ _
  · rename_i h
    rw [component_weight_small_zero edges src dst weight B hNL (Nat.le_of_not_gt h)]
    omega

/-- Local subtractions are assigned per nontrivial collision component.
Their summed gains imply the strict clearance for the entire active level,
without assigning a subtraction to empty or singleton components. -/
theorem actual_component_gains_clear_level {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (hk : k < Finset.univ.sup b)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    internalEdgeWeight edges src dst weight p b k + 1 ≤ D*activeParentCount b k +
      ∑ a : Fin n, componentRequiredGain edges src dst weight D (phaseComponent X r k a) := by
  classical
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun a _ => component_gain_clearance edges src dst weight D (phaseComponent X r k a) hNL)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← internal_weight_component_sum edges src dst weight r L hr hr1 p b X hX k,
    ← active_count_component_ranks r L hr hr1 p b X hX k] at hs
  have hone : 1 ≤ activeParentCount b k := by
    obtain ⟨i,hi,hbi⟩ := Finset.lt_sup_iff.mp hk
    unfold activeParentCount
    have hh := Finset.single_le_sum (f := fun i => if k < b i then (1:ℕ) else 0)
      (fun j _ => Nat.zero_le _) hi
    simpa [hbi] using hh
  have hsome : ∃ a : Fin n, 1 < (phaseComponent X r k a).card := by
    by_contra hn
    push_neg at hn
    rw [active_count_component_ranks r L hr hr1 p b X hX k] at hone
    have hzero : (∑ a : Fin n, ((phaseComponent X r k a).card-1)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      exact Nat.sub_eq_zero_of_le (hn a)
    omega
  obtain ⟨a,ha⟩ := hsome
  have hcount : 1 ≤ ∑ a : Fin n, if 1 < (phaseComponent X r k a).card then (1:ℕ) else 0 := by
    have hh := Finset.single_le_sum (f := fun a => if 1 < (phaseComponent X r k a).card then (1:ℕ) else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ a)
    simpa [ha] using hh
  omega

end ComponentGain

section CodedGain
variable {n D : ℕ}

/-- The representative is reconstructed using only the retained parent and
birth labels, with no physical sample required. -/
noncomputable def codedRepresentative (p : Fin n → Fin n) (b : Fin n → ℕ)
    (k : ℕ) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j => Relation.ReflTransGen (codedPhaseLink p b k) i j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩

theorem coded_representative_actual (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i : Fin n) :
    codedRepresentative p b k i = phaseRepresentative (vertexCoordinates X) (r^k) i := by
  classical
  unfold codedRepresentative phaseRepresentative
  have he : (Finset.univ.filter (fun j => Relation.ReflTransGen (codedPhaseLink p b k) i j)) =
      Finset.univ.filter (fun j => phaseConnected (vertexCoordinates X) (r^k) i j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (phase_chart_hierarchy_exact r L hr hr1 p b X hX k i j).symm
  apply le_antisymm
  · apply Finset.min'_le
    rw [he]
    exact Finset.min'_mem _ _
  · apply Finset.min'_le
    rw [← he]
    exact Finset.min'_mem _ _

noncomputable def codedComponent (p : Fin n → Fin n) (b : Fin n → ℕ)
    (k : ℕ) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => codedRepresentative p b k i = a)

theorem coded_component_actual (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (a : Fin n) :
    codedComponent p b k a = phaseComponent X r k a := by
  classical
  ext i
  simp only [codedComponent,phaseComponent,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [coded_representative_actual r L hr hr1 p b X hX k i]

/-- The max ensures well-defined clearance also for codes which correspond
to empty charts. For nonempty charts the second term already dominates,
and the max equals the exact sum of component gains. -/
noncomputable def codedTaylorGain {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (D : ℕ)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (k : ℕ) : ℕ :=
  max (requiredScaleGain (D*activeParentCount b k) (internalEdgeWeight edges src dst weight p b k))
    (∑ a : Fin n, componentRequiredGain edges src dst weight D (codedComponent p b k a))

theorem coded_taylor_gain_clearance {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (D : ℕ)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (k : ℕ) :
    internalEdgeWeight edges src dst weight p b k + 1 ≤
      D*activeParentCount b k + codedTaylorGain edges src dst weight D p b k := by
  exact (required_scale_gain_clearance _ _).trans
    (Nat.add_le_add_left (le_max_left _ _) _)

theorem coded_taylor_gain_actual_components {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (hk : k < Finset.univ.sup b)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    codedTaylorGain edges src dst weight D p b k =
      ∑ a : Fin n, componentRequiredGain edges src dst weight D (phaseComponent X r k a) := by
  unfold codedTaylorGain
  simp_rw [coded_component_actual r L hr hr1 p b X hX k]
  exact max_eq_right (required_scale_gain_minimal _ _ _
    (actual_component_gains_clear_level edges src dst weight r L hr hr1 p b X hX k hk hNL))

/-- All chart integrations are summable if the corrected physical test
attains the explicitly derived component gains. There is no additional
power-counting or separation assumption. -/
theorem phase_derived_gain_chart_series {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L P : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (R : (Fin n → Fin n) → (Fin n → ℕ) → (Fin D → Fin n → ℝ) → ℝ)
    (hR : ∀ p b X, X ∈ phasePhysicalChart (q^n) L p b →
      |R p b X| ≤ P*(q^n)^(∑ k ∈ Finset.range (Finset.univ.sup b),
        codedTaylorGain edges src dst (fun e => (dirs e).length+2) D p b k))
    (hmeas : ∀ p b, AEStronglyMeasurable
      (fun X => phaseGraphKernel edges src dst mass dirs X * R p b X)
      (volume.restrict (phasePhysicalChart (q^n) L p b))) :
    Summable (fun a : (Fin n → Fin n) × (Fin n → ℕ) =>
      |∫ X in phasePhysicalChart (q^n) L a.1 a.2,
        phaseGraphKernel edges src dst mass dirs X * R a.1 a.2 X|) := by
  exact phase_all_corrected_charts_summable edges src dst mass dirs q L P hq hq1 hn hL hP hNL R
    (codedTaylorGain edges src dst (fun e => (dirs e).length+2) D)
    (fun p b k _ => coded_taylor_gain_clearance edges src dst _ D p b k) hR hmeas

end CodedGain


/-! V7: persistent distinct-component Taylor gain and actual corrected graph series. -/
open Set MeasureTheory

section PersistentForest

variable {n D : ℕ}

/-- Every actual collision block is represented once in the distinct forest.
The occurrence ledger retains its original level and representative. -/
noncomputable def forestOccurrences (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) :
    Finset (ℕ × Fin n) :=
  ((Finset.range M).product Finset.univ).filter
    (fun ka => 1 < (codedComponent p b ka.1 ka.2).card)

noncomputable def persistentForest (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) :
    Finset (Finset (Fin n)) :=
  (forestOccurrences p b M).image (fun ka => codedComponent p b ka.1 ka.2)

noncomputable def forestLifetime (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (B : Finset (Fin n)) : ℕ :=
  ((forestOccurrences p b M).filter (fun ka => codedComponent p b ka.1 ka.2 = B)).card

theorem forest_membership_iff (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (B : Finset (Fin n)) :
    B ∈ persistentForest p b M ↔ ∃ k < M, ∃ a : Fin n,
      B = codedComponent p b k a ∧ 1 < B.card := by
  classical
  unfold persistentForest forestOccurrences
  constructor
  · intro h
    obtain ⟨⟨k,a⟩,hm,he⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_filter.mp hm
    exact ⟨k,Finset.mem_range.mp (Finset.mem_product.mp hh.1).1,a,he.symm,he ▸ hh.2⟩
  · rintro ⟨k,hk,a,rfl,hcard⟩
    exact Finset.mem_image.mpr ⟨(k,a), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_univ _⟩, hcard⟩, rfl⟩

/-- This uniform bound depends on the original number of vertex labels, not
on their collision depths. It is conservative: the actual forest is laminar. -/
theorem forest_card_uniform (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) :
    (persistentForest p b M).card ≤ 2^n := by
  calc
    _ ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by simp

theorem forest_lifetime_positive_iff (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (B : Finset (Fin n)) :
    0 < forestLifetime p b M B ↔ B ∈ persistentForest p b M := by
  classical
  unfold forestLifetime persistentForest
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a,ha⟩
    exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩

/-- General lossless regrouping: labels are represented by their exact
fiber cardinality, not by one unweighted surviving occurrence. -/
theorem weighted_fiber_regroup {A B : Type*} [DecidableEq B]
    (s : Finset A) (f : A → B) (w : B → ℕ) :
    (∑ a ∈ s, w (f a)) =
      ∑ z ∈ s.image f, (s.filter (fun a => f a = z)).card * w z := by
  classical
  have hf := Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
    (fun a ha => Finset.mem_image_of_mem f ha) (fun a => w (f a))
  rw [← hf]
  apply Finset.sum_congr rfl
  intro z hz
  calc
    (∑ a ∈ s.filter (fun a => f a = z), w (f a)) =
        ∑ _a ∈ s.filter (fun a => f a = z), w z := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by simp

theorem occurrence_weight_sum (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (w : Finset (Fin n) → ℕ) (hzero : ∀ B, B.card ≤ 1 → w B = 0) :
    (∑ k ∈ Finset.range M, ∑ a : Fin n, w (codedComponent p b k a)) =
      ∑ ka ∈ forestOccurrences p b M, w (codedComponent p b ka.1 ka.2) := by
  classical
  unfold forestOccurrences
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : 1 < (codedComponent p b k a).card
  · simp [h]
  · simp [h,hzero _ (Nat.le_of_not_gt h)]

theorem persistent_forest_weight_sum (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (w : Finset (Fin n) → ℕ) (hzero : ∀ B, B.card ≤ 1 → w B = 0) :
    (∑ k ∈ Finset.range M, ∑ a : Fin n, w (codedComponent p b k a)) =
      ∑ B ∈ persistentForest p b M, forestLifetime p b M B * w B := by
  rw [occurrence_weight_sum p b M w hzero]
  exact weighted_fiber_regroup (forestOccurrences p b M)
    (fun ka => codedComponent p b ka.1 ka.2) w

theorem forest_gain_exact {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (weight : ι → ℕ) (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    (∑ k ∈ Finset.range (Finset.univ.sup b),
      codedTaylorGain edges src dst weight D p b k) =
      ∑ B ∈ persistentForest p b (Finset.univ.sup b),
        forestLifetime p b (Finset.univ.sup b) B * componentRequiredGain edges src dst weight D B := by
  rw [← persistent_forest_weight_sum p b (Finset.univ.sup b) (componentRequiredGain edges src dst weight D)
    (fun B hB => by simp [componentRequiredGain, not_lt_of_ge hB])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coded_taylor_gain_actual_components edges src dst weight r L hr hr1 p b X hX k (Finset.mem_range.mp hk) hNL]
  simp_rw [coded_component_actual r L hr hr1 p b X hX k]

theorem coded_rep_eq_iff_link (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i j : Fin n) :
    codedRepresentative p b k i = codedRepresentative p b k j ↔
      Relation.ReflTransGen (codedPhaseLink p b k) i j := by
  rw [coded_representative_actual r L hr hr1 p b X hX k i,
    coded_representative_actual r L hr hr1 p b X hX k j,
    phase_representative_eq_iff, phase_chart_hierarchy_exact r L hr hr1 p b X hX k i j]

/-- Fine blocks either lie inside a coarser block or are disjoint.
The proof uses the actual reconstructed relation, not an assumed forest. -/
theorem coded_components_nested (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) {k l : ℕ} (hkl : k ≤ l) (a c : Fin n)
    (i : Fin n) (hi : i ∈ codedComponent p b k a) (hj : i ∈ codedComponent p b l c) :
    codedComponent p b l c ⊆ codedComponent p b k a := by
  classical
  intro j hmem
  have hri := (Finset.mem_filter.mp hi).2
  have hrj := (Finset.mem_filter.mp hj).2
  have hrm := (Finset.mem_filter.mp hmem).2
  have hf : Relation.ReflTransGen (codedPhaseLink p b l) j i :=
    (coded_rep_eq_iff_link r L hr hr1 p b X hX l j i).mp (hrm.trans hrj.symm)
  have hc := (coded_rep_eq_iff_link r L hr hr1 p b X hX k j i).mpr
    (coded_link_mono p b hkl j i hf)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.trans hri⟩

theorem persistent_forest_laminar (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (M : ℕ)
    (A B : Finset (Fin n)) (hA : A ∈ persistentForest p b M)
    (hB : B ∈ persistentForest p b M) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  classical
  obtain ⟨k,hk,a,rfl,_⟩ := (forest_membership_iff p b M A).mp hA
  obtain ⟨l,hl,c,rfl,_⟩ := (forest_membership_iff p b M B).mp hB
  by_cases hd : Disjoint (codedComponent p b k a) (codedComponent p b l c)
  · exact Or.inr (Or.inr hd)
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hd
  rcases le_total k l with hkl | hlk
  · exact Or.inr (Or.inl (coded_components_nested r L hr hr1 p b X hX hkl a c i hi hj))
  · exact Or.inl (coded_components_nested r L hr hr1 p b X hX hlk c a i hj hi)

/-- All Taylor orders across the distinct forest are bounded by the graph
size and total labeled edge weight, independently of collision depth. -/
theorem forest_total_gain_uniform {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (D : ℕ)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) :
    (∑ B ∈ persistentForest p b M, componentRequiredGain edges src dst weight D B) ≤
      2^n * ((∑ e ∈ edges, weight e)+1) := by
  have hb : ∀ B : Finset (Fin n),
      componentRequiredGain edges src dst weight D B ≤ (∑ e ∈ edges, weight e)+1 := by
    intro B
    unfold componentRequiredGain
    split
    · unfold requiredScaleGain
      have hh : componentEdgeWeight edges src dst weight B ≤ ∑ e ∈ edges, weight e := by
        unfold componentEdgeWeight blockInternalEdges
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    · omega
  calc
    _ ≤ ∑ _B ∈ persistentForest p b M, ((∑ e ∈ edges, weight e)+1) :=
      Finset.sum_le_sum (fun B _ => hb B)
    _ = (persistentForest p b M).card * ((∑ e ∈ edges, weight e)+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (forest_card_uniform p b M)

end PersistentForest


section ForestDilation

variable {n D : ℕ}

/-- Only non-root parent coordinates with both endpoints in a block act
on its scale. Every other coordinate retains its own value. -/
abbrev forestActs (p : Fin n → Fin n) (B : Finset (Fin n)) (i : Fin n) : Prop :=
  p i ≠ i ∧ i ∈ B ∧ p i ∈ B

theorem forest_acts_small_false (p : Fin n → Fin n) (B : Finset (Fin n)) (i : Fin n)
    (hB : B.card ≤ 1) : ¬ forestActs p B i := by
  intro h
  exact h.1 (Finset.card_le_one.mp hB _ h.2.2 _ h.2.1)

theorem chart_parent_active_relation (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i : Fin n) :
    k < b i ↔ p i ≠ i ∧
      codedRepresentative p b k i = codedRepresentative p b k (p i) := by
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨hb,hp⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  rw [coded_representative_actual r L hr hr1 p b X hX k i,
    coded_representative_actual r L hr hr1 p b X hX k (p i),
    phase_representative_eq_iff]
  constructor
  · intro h
    have h' := phase_parent_connected_before_birth _ hi r hr hr1 i k (by simpa [hb i] using h)
    rw [hp i] at h'
    exact ⟨ne_of_lt h'.2,h'.1⟩
  · rintro ⟨hne,hconn⟩
    by_contra hn
    have hself := (phase_birth_exact _ hi r hr hr1 i k).mpr (by
      rw [hb i]; exact Nat.le_of_not_gt hn)
    have hle := phase_representative_le (vertexCoordinates X) (r^k) i (p i) hconn
    rw [hself] at hle
    have hp' := phase_parent_le _ hi r hr hr1 i
    rw [hp i] at hp'
    exact hne (le_antisymm hp' hle)

theorem active_parent_occurrences (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (k : ℕ) (i : Fin n) :
    (∑ a : Fin n, if forestActs p (codedComponent p b k a) i then (1:ℕ) else 0) =
      if k < b i then 1 else 0 := by
  classical
  have H := chart_parent_active_relation r L hr hr1 p b X hX k i
  by_cases hk : k < b i
  · obtain ⟨hne,he⟩ := H.mp hk
    simp [forestActs, codedComponent, hne, he, hk, Finset.sum_ite_eq]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro a ha
    apply if_neg
    intro h
    exact hk (H.mpr ⟨h.1, (Finset.mem_filter.mp h.2.1).2.trans (Finset.mem_filter.mp h.2.2).2.symm⟩)

theorem forest_parent_lifetime_sum (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (M : ℕ) (hM : ∀ i, b i ≤ M) (i : Fin n) :
    (∑ B ∈ persistentForest p b M, forestLifetime p b M B *
      (if forestActs p B i then (1:ℕ) else 0)) = b i := by
  classical
  rw [← persistent_forest_weight_sum p b M (fun B => if forestActs p B i then 1 else 0)
    (fun B hB => if_neg (forest_acts_small_false p B i hB))]
  simp_rw [active_parent_occurrences r L hr hr1 p b X hX]
  rw [depth_indicator_sum, Nat.min_eq_right (hM i)]

noncomputable def forestScaleFactor (p : Fin n → Fin n) (F : Finset (Finset (Fin n)))
    (t : Finset (Fin n) → ℝ) (i : Fin n) : ℝ := by
  classical
  exact ∏ B ∈ F, if forestActs p B i then t B else 1

theorem forest_scale_factor_at_lifetimes (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (M : ℕ) (hM : ∀ i, b i ≤ M) (i : Fin n) :
    forestScaleFactor p (persistentForest p b M) (fun B => r^(forestLifetime p b M B)) i =
      r^(b i) := by
  classical
  unfold forestScaleFactor
  calc
    _ = ∏ B ∈ persistentForest p b M, r^(forestLifetime p b M B * (if forestActs p B i then 1 else 0)) := by
      apply Finset.prod_congr rfl
      intro B hB
      split <;> simp_all
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, forest_parent_lifetime_sum r L hr hr1 p b X hX M hM i]

/-- Linear version of the V5 volume-preserving parent-displacement map. -/
def forestParentLinear (p : Fin n → Fin n) : (Fin D → Fin n → ℝ) →ₗ[ℝ] (Fin D → Fin n → ℝ) where
  toFun := phaseCoordinateDisplacement p
  map_add' X Y := by
    funext d i
    change parentDisplacement p (X d + Y d) i = parentDisplacement p (X d) i + parentDisplacement p (Y d) i
    unfold parentDisplacement
    split <;> simp <;> ring
  map_smul' c X := by
    funext d i
    change parentDisplacement p (c • X d) i = c * parentDisplacement p (X d) i
    unfold parentDisplacement
    split <;> simp <;> ring

noncomputable def forestParentEquiv (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    (Fin D → Fin n → ℝ) ≃ₗ[ℝ] (Fin D → Fin n → ℝ) :=
  LinearEquiv.ofBijective (forestParentLinear p) (phase_coordinate_bijective p hp)

noncomputable def forestApply (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ)
    (Y : Fin D → Fin n → ℝ) : Fin D → Fin n → ℝ :=
  (forestParentEquiv p hp).symm (fun d i => forestScaleFactor p F t i * Y d i)

theorem forest_apply_exact_parent_coordinates (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (Y : Fin D → Fin n → ℝ)
    (d : Fin D) (i : Fin n) :
    phaseCoordinateDisplacement p (forestApply p hp F t Y) d i =
      forestScaleFactor p F t i * Y d i := by
  change forestParentEquiv p hp ((forestParentEquiv p hp).symm _) d i = _
  rw [LinearEquiv.apply_symm_apply]

noncomputable def forestNormalizedCoordinates (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r : ℝ) (X : Fin D → Fin n → ℝ) : Fin D → Fin n → ℝ :=
  fun d i => phaseCoordinateDisplacement p X d i / r^(b i)

/-- The original physical configuration is reconstructed exactly at its
component lifetime scales, without deleting any parent or vertex entry. -/
theorem forest_normalized_reconstruction (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (M : ℕ) (hM : ∀ i, b i ≤ M) :
    forestApply p hp (persistentForest p b M) (fun B => r^(forestLifetime p b M B))
      (forestNormalizedCoordinates p b r X) = X := by
  apply (phase_coordinate_bijective p hp).1
  funext d i
  rw [forest_apply_exact_parent_coordinates,
    forest_scale_factor_at_lifetimes r L hr hr1 p b X hX M hM i]
  unfold forestNormalizedCoordinates
  field_simp [ne_of_gt (pow_pos hr (b i))]

/-- The normalized displacement coordinates are uniformly bounded
independently of all birth levels. The finite offset costs n/r. -/
theorem forest_normalized_uniform_bound (r L : ℝ) (hr : 0 < r)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (d : Fin D) (i : Fin n) :
    |forestNormalizedCoordinates p b r X d i| ≤ max L ((n:ℝ)/r) := by
  have hbox := phase_physical_chart_box_subset r L hr.le p b hX
  have hbound : |phaseCoordinateDisplacement p X d i| ≤ phaseChartRadius n r L b i :=
    abs_le.mpr ⟨hbox.1 d i,hbox.2 d i⟩
  unfold forestNormalizedCoordinates
  rw [abs_div, abs_of_pos (pow_pos hr _)]
  by_cases hb : b i = 0
  · rw [hb,pow_zero,div_one]
    rw [phaseChartRadius, if_pos hb] at hbound
    exact hbound.trans (le_max_left _ _)
  · rw [phaseChartRadius, if_neg hb] at hbound
    have hp : r^(b i) = r^(b i-1)*r := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      _ ≤ ((n:ℝ)*r^(b i-1))/r^(b i) := div_le_div_of_nonneg_right hbound (by positivity)
      _ = (n:ℝ)/r := by rw [hp]; field_simp [ne_of_gt (pow_pos hr (b i-1)), hr.ne']
      _ ≤ _ := le_max_right _ _

theorem forest_scale_zero_acts (p : Fin n → Fin n) (F : Finset (Finset (Fin n)))
    (t : Finset (Fin n) → ℝ) (B : Finset (Fin n)) (hB : B ∈ F) (ht : t B = 0)
    (i : Fin n) (hi : forestActs p B i) :
    forestScaleFactor p F t i = 0 := by
  classical
  unfold forestScaleFactor
  exact Finset.prod_eq_zero hB (by simp [hi,ht])

theorem forest_component_individual_collapse (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) (M : ℕ) (k : ℕ) (hk : k < M)
    (a : Fin n) (B : Finset (Fin n)) (hB : B = codedComponent p b k a) (hcard : 1 < B.card)
    (t : Finset (Fin n) → ℝ) (ht : t B = 0) (Y : Fin D → Fin n → ℝ)
    (i j : Fin n) (hi : i ∈ B) (hj : j ∈ B) :
    vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) i =
      vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) j := by
  have hmem := (forest_membership_iff p b M B).mpr ⟨k,hk,a,hB,hcard⟩
  have hi' : i ∈ codedComponent p b k a := hB ▸ hi
  have hj' : j ∈ codedComponent p b k a := hB ▸ hj
  have hrep : codedRepresentative p b k i = a := (Finset.mem_filter.mp hi').2
  have hrep' : codedRepresentative p b k j = a := (Finset.mem_filter.mp hj').2
  have hc := (coded_rep_eq_iff_link r L hr hr1 p b X hX k i j).mp (hrep.trans hrep'.symm)
  have hstep : ∀ u v, u ∈ B → codedPhaseLink p b k u v →
      v ∈ B ∧ vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) u =
        vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) v := by
    intro u v hu he
    have hsame := (coded_rep_eq_iff_link r L hr hr1 p b X hX k u v).mpr
      (Relation.ReflTransGen.single he)
    have hv : v ∈ B := by
      rw [hB] at hu ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsame.symm.trans (Finset.mem_filter.mp hu).2⟩
    refine ⟨hv, ?_⟩
    have hparent : ∀ z, z ∈ B → p z ∈ B → vertexCoordinates
        (forestApply p hp (persistentForest p b M) t Y) z =
      vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) (p z) := by
      intro z hz hzp
      by_cases heq : p z = z
      · rw [heq]
      funext d
      have hz' := forest_apply_exact_parent_coordinates p hp (persistentForest p b M) t Y d z
      rw [forest_scale_zero_acts p _ t B hmem ht z ⟨heq,hz,hzp⟩,zero_mul] at hz'
      unfold phaseCoordinateDisplacement parentDisplacement at hz'
      rw [if_neg heq] at hz'
      exact sub_eq_zero.mp hz'
    rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hparent _ hu hv
    · exact (hparent _ hv hu).symm
  clear hj hj' hrep'
  have hpath : j ∈ B ∧ vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) i =
      vertexCoordinates (forestApply p hp (persistentForest p b M) t Y) j := by
    induction hc with
    | refl => exact ⟨hi,rfl⟩
    | tail _ he ih =>
      obtain ⟨hv,hv'⟩ := hstep _ _ ih.1 he
      exact ⟨hv,ih.2.trans hv'⟩
  exact hpath.2

end ForestDilation


section RectangularTaylor

variable {I : Type*} [Fintype I] [DecidableEq I]

def scaleAxis (i : I) : I → ℝ := Pi.single i 1

noncomputable def rectPartial (i : I) (f : (I → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (scaleAxis i)

noncomputable def rectPartialN (i : I) : ℕ → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | 0, f => f
  | k+1, f => rectPartial i (rectPartialN i k f)

theorem rect_partial_smooth (i : I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (rectPartial i f) := by
  exact (hf.fderiv_right (by simp : (⊤ : WithTop ℕ∞)+1 ≤ ⊤)).clm_apply contDiff_const

theorem rect_partialN_smooth (i : I) (k : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (rectPartialN i k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact rect_partial_smooth i _ ih

theorem rect_update_hasDerivAt (x : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (scaleAxis i) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, scaleAxis, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · simpa [scaleAxis, Function.update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const t (x j)

theorem rect_slice_hasDerivAt (i : I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f)
    (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s))
      (rectPartial i f (Function.update x i t)) t := by
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (rect_update_hasDerivAt x i t))

theorem rect_slice_smooth (i : I) (x : I → ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ => Function.update x i t) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact contDiff_id
  · simp only [Function.update_of_ne h]; exact contDiff_const

theorem rect_update_zero_smooth (i : I) :
    ContDiff ℝ ⊤ (fun x : I → ℝ => Function.update x i 0) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simp only [Function.update_self]; exact contDiff_const
  · simp only [Function.update_of_ne h]; exact contDiff_apply ℝ (fun _ : I => ℝ) j

theorem rect_slice_iterated_deriv (i : I) (k : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ⊤ f) (x : I → ℝ) :
    iteratedDeriv k (fun t : ℝ => f (Function.update x i t)) =
      fun t => rectPartialN i k f (Function.update x i t) := by
  induction k with
  | zero => simp [rectPartialN]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (rect_slice_hasDerivAt i (rectPartialN i k f) (rect_partialN_smooth i k f hf) x t).deriv

theorem rect_partial_commute (i j : I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    rectPartial j (rectPartial i f) = rectPartial i (rectPartial j f) := by
  funext x
  have H : ∀ a : I, fderiv ℝ (rectPartial a f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (scaleAxis a) := by
    intro a
    have h := ((hf.fderiv_right (by simp : (⊤ : WithTop ℕ∞)+1 ≤ ⊤)).differentiable (by simp) x).hasFDerivAt
    have h' := h.clm_apply (hasFDerivAt_const (x := x) (scaleAxis a))
    change fderiv ℝ (fun y => (fderiv ℝ f y) (scaleAxis a)) x = _
    simpa using h'.fderiv
  unfold rectPartial
  change fderiv ℝ (rectPartial i f) x (scaleAxis j) =
    fderiv ℝ (rectPartial j f) x (scaleAxis i)
  rw [H i,H j]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (scaleAxis j) (scaleAxis i)

theorem rect_partial_commuteN (i j : I) (k : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    rectPartial j (rectPartialN i k f) = rectPartialN i k (rectPartial j f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold rectPartialN
    rw [rect_partial_commute i j _ (rect_partialN_smooth i k f hf), ih]

/-- Smooth global formula for the actual univariate Taylor polynomial
on the selected coordinate slice. -/
noncomputable def rectJet (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹ * (x i)^k) *
    rectPartialN i k f (Function.update x i 0)

noncomputable def rectRemainder (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  f x - rectJet i w f x

theorem rect_jet_is_actual_taylor (i : I) (w : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ⊤ f) (x : I → ℝ) :
    rectJet i w f x =
      taylorWithinEval (fun t : ℝ => f (Function.update x i t)) w (Icc 0 1) 0 (x i) := by
  rw [taylor_within_apply]
  unfold rectJet
  apply Finset.sum_congr rfl
  intro k hk
  have hs := hf.comp (rect_slice_smooth i x)
  have hh := iteratedDerivWithin_eq_iteratedDeriv (n := k) (uniqueDiffOn_Icc zero_lt_one)
    (hs.contDiffAt.of_le (by simp)) (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  change iteratedDerivWithin k (fun t => f (Function.update x i t)) (Icc 0 1) 0 =
    iteratedDeriv k (fun t => f (Function.update x i t)) 0 at hh
  rw [hh, rect_slice_iterated_deriv i k f hf]
  simp [smul_eq_mul]

theorem rect_jet_smooth (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (rectJet i w f) := by
  unfold rectJet
  apply ContDiff.sum
  intro k hk
  exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ : I => ℝ) i).pow k)).mul
    ((rect_partialN_smooth i k f hf).comp (rect_update_zero_smooth i))

theorem rect_remainder_smooth (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (rectRemainder i w f) := by
  exact hf.sub (rect_jet_smooth i w f hf)

/-- Differentiate an existing Taylor polynomial in a *different* scale.
The derivative commutes with the actual jet, as proved using the smooth
second-derivative symmetry and the explicit polynomial coefficients. -/
theorem rect_partial_jet_commute (i j : I) (hij : i ≠ j) (w : ℕ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    rectPartial j (rectJet i w f) = rectJet i w (rectPartial j f) := by
  funext x
  have hactual := rect_slice_hasDerivAt j (rectJet i w f) (rect_jet_smooth i w f hf) x (x j)
  rw [Function.update_eq_self] at hactual
  have hterm : ∀ k ∈ Finset.range (w+1),
      HasDerivAt (fun t : ℝ => ((k.factorial : ℝ)⁻¹*(x i)^k) *
        rectPartialN i k f (Function.update (Function.update x i 0) j t))
        (((k.factorial : ℝ)⁻¹*(x i)^k) *
          rectPartial j (rectPartialN i k f) (Function.update x i 0)) (x j) := by
    intro k hk
    have h := rect_slice_hasDerivAt j (rectPartialN i k f)
      (rect_partialN_smooth i k f hf) (Function.update x i 0) (x j)
    have he : Function.update (Function.update x i 0) j (x j) = Function.update x i 0 := by
      rw [Function.update_comm hij, Function.update_eq_self]
    rw [he] at h
    exact h.const_mul _
  have hsum := HasDerivAt.fun_sum hterm
  have he : (fun t : ℝ => rectJet i w f (Function.update x j t)) =
      fun t => ∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹*(x i)^k) *
        rectPartialN i k f (Function.update (Function.update x i 0) j t) := by
    funext t
    unfold rectJet
    rw [Function.update_of_ne hij, Function.update_comm hij.symm]
  rw [he] at hactual
  rw [← hactual.deriv, hsum.deriv]
  unfold rectJet
  apply Finset.sum_congr rfl
  intro k hk
  rw [rect_partial_commuteN i j k f hf]

theorem rect_partial_remainder_commute (i j : I) (hij : i ≠ j) (w : ℕ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    rectPartial j (rectRemainder i w f) = rectRemainder i w (rectPartial j f) := by
  funext x
  have h1 := rect_slice_hasDerivAt j f hf x (x j)
  have h2 := rect_slice_hasDerivAt j (rectJet i w f) (rect_jet_smooth i w f hf) x (x j)
  have h3 := rect_slice_hasDerivAt j (rectRemainder i w f) (rect_remainder_smooth i w f hf) x (x j)
  rw [Function.update_eq_self] at h1 h2 h3
  have H := h1.fun_sub h2
  have hh : (fun t => f (Function.update x j t) - rectJet i w f (Function.update x j t)) =
      fun t => rectRemainder i w f (Function.update x j t) := rfl
  rw [hh] at H
  rw [← h3.deriv, H.deriv, congrFun (rect_partial_jet_commute i j hij w f hf) x]
  rfl

theorem rect_partialN_remainder_commute (i j : I) (hij : i ≠ j) (w m : ℕ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    rectPartialN j m (rectRemainder i w f) = rectRemainder i w (rectPartialN j m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold rectPartialN
    rw [ih, rect_partial_remainder_commute i j hij w _ (rect_partialN_smooth j m f hf)]

/-- One Taylor operation per distinct selected coordinate. Outer
operations act on the inner remainder, not independently on the raw test. -/
noncomputable def rectForestRemainder : List (I × ℕ) → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | [], f => f
  | (i,w)::s, f => rectRemainder i w (rectForestRemainder s f)

noncomputable def rectMixedRequired : List (I × ℕ) → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | [], f => f
  | (i,w)::s, f => rectMixedRequired s (rectPartialN i (w+1) f)

def rectGainProduct (s : List (I × ℕ)) (x : I → ℝ) : ℝ :=
  (s.map (fun a => (x a.1)^(a.2+1))).prod

theorem rect_forest_remainder_smooth (s : List (I × ℕ)) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (rectForestRemainder s f) := by
  induction s with
  | nil => exact hf
  | cons a s ih => exact rect_remainder_smooth a.1 a.2 _ ih

theorem rect_mixed_required_smooth (s : List (I × ℕ)) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (rectMixedRequired s f) := by
  induction s generalizing f with
  | nil => exact hf
  | cons a s ih => exact ih _ (rect_partialN_smooth a.1 (a.2+1) f hf)

theorem rect_partialN_forest_commute (j : I) (m : ℕ) (s : List (I × ℕ))
    (hj : j ∉ s.map Prod.fst) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    rectPartialN j m (rectForestRemainder s f) = rectForestRemainder s (rectPartialN j m f) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hh : a.1 ≠ j ∧ j ∉ s.map Prod.fst := by simpa [eq_comm] using hj
    unfold rectForestRemainder
    rw [rect_partialN_remainder_commute a.1 j hh.1 a.2 m _ (rect_forest_remainder_smooth s f hf),
      ih hh.2]

theorem rect_gain_product_nonneg (s : List (I × ℕ)) (x : I → ℝ)
    (hx : x ∈ Icc (0 : I → ℝ) 1) : 0 ≤ rectGainProduct s x := by
  induction s with
  | nil => simp [rectGainProduct]
  | cons a s ih =>
    exact mul_nonneg (pow_nonneg (hx.1 a.1) _) ih

theorem rect_gain_update_inactive (s : List (I × ℕ)) (i : I) (hi : i ∉ s.map Prod.fst)
    (x : I → ℝ) (t : ℝ) : rectGainProduct s (Function.update x i t) = rectGainProduct s x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hh : a.1 ≠ i ∧ i ∉ s.map Prod.fst := by simpa [eq_comm] using hi
    change (Function.update x i t a.1)^(a.2+1) * rectGainProduct s (Function.update x i t) =
      (x a.1)^(a.2+1) * rectGainProduct s x
    rw [Function.update_of_ne hh.1, ih hh.2]

/-- Actual all-order rectangular remainder bound. The sole derivative
majorant is that of the original smooth function, not of separately
postulated remainder branches. -/
theorem rect_forest_remainder_product_bound (s : List (I × ℕ))
    (hs : (s.map Prod.fst).Nodup) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f)
    (C : ℝ) (hC : 0 ≤ C) (hder : ∀ y ∈ Icc (0 : I → ℝ) 1,
      ‖rectMixedRequired s f y‖ ≤ C) (x : I → ℝ) (hx : x ∈ Icc (0 : I → ℝ) 1) :
    ‖rectForestRemainder s f x‖ ≤ C*rectGainProduct s x := by
  induction s generalizing f x with
  | nil => simpa [rectForestRemainder,rectGainProduct,rectMixedRequired] using hder x hx
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    have hh := List.nodup_cons.mp (show (i::s.map Prod.fst).Nodup from hs)
    let g := rectForestRemainder s f
    have hg := rect_forest_remainder_smooth s f hf
    have hslice : ContDiff ℝ ⊤ (fun t : ℝ => g (Function.update x i t)) := hg.comp (rect_slice_smooth i x)
    have hprior : ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (w+1) (fun t : ℝ => g (Function.update x i t)) (Icc 0 1) y‖ ≤
          C*rectGainProduct s x := by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hslice.contDiffAt.of_le (by simp)) hy, rect_slice_iterated_deriv i (w+1) g hg]
      change ‖rectPartialN i (w+1) (rectForestRemainder s f) (Function.update x i y)‖ ≤ _
      rw [rect_partialN_forest_commute i (w+1) s hh.1 f hf]
      have hxu : Function.update x i y ∈ Icc (0 : I → ℝ) 1 := by
        constructor <;> intro j <;> by_cases hj : j = i
        · subst j; simpa using hy.1
        · simpa [Function.update_of_ne hj] using hx.1 j
        · subst j; simpa using hy.2
        · simpa [Function.update_of_ne hj] using hx.2 j
      have h := ih hh.2 (rectPartialN i (w+1) f) (rect_partialN_smooth i (w+1) f hf)
        (fun z hz => hder z hz) (Function.update x i y) hxu
      rw [rect_gain_update_inactive s i hh.1 x y] at h
      exact h
    have h := taylor_mean_remainder_bound (n := w) (hslice.of_le (by simp)).contDiffOn
      (show x i ∈ Icc (0 : ℝ) 1 from ⟨hx.1 i,hx.2 i⟩) hprior
    rw [sub_zero] at h
    change ‖g x - rectJet i w g x‖ ≤ _
    rw [rect_jet_is_actual_taylor i w g hg]
    have hfac : (1:ℝ) ≤ (w.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w
    have hspos := rect_gain_product_nonneg s x hx
    have hpow : 0 ≤ (x i)^(w+1) := pow_nonneg (hx.1 i) _
    have h' : ‖g x - taylorWithinEval (fun t : ℝ => g (Function.update x i t)) w
        (Icc 0 1) 0 (x i)‖ ≤ C*rectGainProduct s x*(x i)^(w+1)/w.factorial := by
      simpa using h
    calc
      _ ≤ _ := h'
      _ ≤ C*rectGainProduct s x*(x i)^(w+1) :=
        div_le_self (mul_nonneg (mul_nonneg hC hspos) hpow) hfac
      _ = _ := by simp [rectGainProduct]; ring

/-- Compactness supplies a single finite mixed-derivative majorant for
the whole unit parameter cube, for every finite selected schedule. -/
theorem rect_forest_remainder_uniform (s : List (I × ℕ))
    (hs : (s.map Prod.fst).Nodup) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : I → ℝ) 1,
      ‖rectForestRemainder s f x‖ ≤ C*rectGainProduct s x := by
  have hcompact : IsCompact (Icc (0 : I → ℝ) 1) := isCompact_Icc
  obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn
    (rect_mixed_required_smooth s f hf).continuous.continuousOn
  exact ⟨max A 0,le_max_right _ _,fun x hx =>
    rect_forest_remainder_product_bound s hs f hf (max A 0) (le_max_right _ _)
      (fun y hy => (hA y hy).trans (le_max_left _ _)) x hx⟩

end RectangularTaylor


section PhysicalForestTaylor

variable {n D : ℕ}

/-- Use a fixed finite parameter cube for the graph, including component
scales and normalized displacement coordinates. -/
abbrev ForestParameter (n D : ℕ) := Sum (Finset (Fin n)) (Fin D × Fin n)

noncomputable def physicalForestStages (F : Finset (Finset (Fin n)))
    (g : Finset (Fin n) → ℕ) : List (ForestParameter n D × ℕ) :=
  ((F.filter (fun B => 0 < g B)).toList.map (fun B => (Sum.inl B,g B-1)))

theorem physical_forest_stages_distinct (F : Finset (Finset (Fin n))) (g : Finset (Fin n) → ℕ) :
    ((physicalForestStages (D := D) F g).map Prod.fst).Nodup := by
  unfold physicalForestStages
  rw [List.map_map]
  exact (Finset.nodup_toList _).map (fun _ _ h => Sum.inl.inj h)

theorem physical_forest_stage_gain_product (F : Finset (Finset (Fin n)))
    (g : Finset (Fin n) → ℕ) (z : ForestParameter n D → ℝ) :
    rectGainProduct (physicalForestStages F g) z = ∏ B ∈ F, (z (Sum.inl B))^(g B) := by
  classical
  unfold rectGainProduct physicalForestStages
  rw [List.map_map, Finset.prod_map_toList, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro B hB
  by_cases hg : 0 < g B
  · rw [if_pos hg]
    change z (Sum.inl B)^(g B-1+1) = _
    congr 1
    omega
  · rw [if_neg hg]
    have hh : g B = 0 := by omega
    simp [hh]

noncomputable def forestPullback (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (z : ForestParameter n D → ℝ) : ℝ :=
  f (forestApply p hp F (fun B => z (Sum.inl B))
    (fun d i => A*(2*z (Sum.inr (d,i))-1)))

theorem forest_pullback_smooth (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (forestPullback p hp F A f) := by
  classical
  let e := (forestParentEquiv (D := D) p hp).toContinuousLinearEquiv
  have hg : ContDiff ℝ ⊤ (fun z : ForestParameter n D → ℝ => fun d i =>
      forestScaleFactor p F (fun B => z (Sum.inl B)) i * (A*(2*z (Sum.inr (d,i))-1))) := by
    apply contDiff_pi.mpr
    intro d
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.mul
    · unfold forestScaleFactor
      apply contDiff_prod
      intro B hB
      split
      · exact contDiff_apply ℝ (fun _ : ForestParameter n D => ℝ) _
      · exact contDiff_const
    · fun_prop
  exact hf.comp (e.symm.toContinuousLinearMap.contDiff.comp hg)

noncomputable def forestParameterPoint (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (r A : ℝ) (X : Fin D → Fin n → ℝ) : ForestParameter n D → ℝ :=
  Sum.elim (fun B => r^(forestLifetime p b M B))
    (fun di => (forestNormalizedCoordinates p b r X di.1 di.2/A+1)/2)

theorem forest_parameter_point_mem_cube (r L A : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/r) ≤ A)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) (X : Fin D → Fin n → ℝ)
    (hX : X ∈ phasePhysicalChart r L p b) :
    forestParameterPoint p b M r A X ∈ Icc (0 : ForestParameter n D → ℝ) 1 := by
  constructor
  · intro a
    rcases a with B | di
    · exact pow_nonneg hr.le _
    · have hb := (forest_normalized_uniform_bound r L hr p b X hX di.1 di.2).trans hAb
      have hh := abs_le.mp hb
      have hlow := (le_div_iff₀ hA).2 (show (-1:ℝ)*A ≤
          forestNormalizedCoordinates p b r X di.1 di.2 by linarith [hh.1])
      change 0 ≤ (forestNormalizedCoordinates p b r X di.1 di.2/A+1)/2
      linarith
  · intro a
    rcases a with B | di
    · exact pow_le_one₀ hr.le hr1
    · have hb := (forest_normalized_uniform_bound r L hr p b X hX di.1 di.2).trans hAb
      have hh := abs_le.mp hb
      have hhi := (div_le_iff₀ hA).2 (show forestNormalizedCoordinates p b r X di.1 di.2 ≤
          (1:ℝ)*A by linarith [hh.2])
      change (forestNormalizedCoordinates p b r X di.1 di.2/A+1)/2 ≤ 1
      linarith

theorem forest_parameter_point_smooth (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (r A : ℝ) :
    ContDiff ℝ ⊤ (forestParameterPoint (D := D) p b M r A) := by
  apply contDiff_pi.mpr
  intro a
  rcases a with B | ⟨d,i⟩
  · exact contDiff_const
  · have h : ContDiff ℝ ⊤ (fun X : Fin D → Fin n → ℝ => phaseCoordinateDisplacement p X d i) := by
      unfold phaseCoordinateDisplacement parentDisplacement
      split <;> fun_prop
    change ContDiff ℝ ⊤ (fun X : Fin D → Fin n → ℝ =>
      (phaseCoordinateDisplacement p X d i / r^(b i)/A+1)/2)
    fun_prop

theorem forest_pullback_reconstructs_original (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ)
    (X : Fin D → Fin n → ℝ) (hX : X ∈ phasePhysicalChart r L p b)
    (M : ℕ) (hM : ∀ i, b i ≤ M) (f : (Fin D → Fin n → ℝ) → ℝ) :
    forestPullback p hp (persistentForest p b M) A f (forestParameterPoint p b M r A X) = f X := by
  unfold forestPullback
  have he : (fun d i => A*(2*forestParameterPoint p b M r A X (Sum.inr (d,i))-1)) =
      forestNormalizedCoordinates p b r X := by
    funext d i
    simp only [forestParameterPoint, Sum.elim_inr]
    field_simp [hA.ne']
    <;> ring
  rw [he]
  exact congrArg f (forest_normalized_reconstruction r L hr hr1 p hp b X hX M hM)

/-- A single actual corrected test for a chart, with one subtraction
per distinct nontrivial component of positive gain. -/
noncomputable def forestCorrectedTest (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r A : ℝ) (g : Finset (Fin n) → ℕ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (X : Fin D → Fin n → ℝ) : ℝ := by
  classical
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  exact if hp : ∀ i, p i ≤ i then
    rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f)
      (forestParameterPoint p b M r A X)
  else 0

theorem forest_corrected_test_smooth (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r A : ℝ) (g : Finset (Fin n) → ℕ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (forestCorrectedTest p b r A g f) := by
  classical
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  by_cases hp : ∀ i, p i ≤ i
  · have he : forestCorrectedTest p b r A g f =
        fun X => rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f)
          (forestParameterPoint p b M r A X) := by
      funext X
      simp [forestCorrectedTest, M,F,hp]
    rw [he]
    exact (rect_forest_remainder_smooth _ _ (forest_pullback_smooth p hp F A f hf)).comp
      (forest_parameter_point_smooth p b M r A)
  · have he : forestCorrectedTest p b r A g f = fun _ => 0 := by
      funext X; simp [forestCorrectedTest,hp]
    rw [he]
    exact contDiff_const

/-- Uniform bound for all possible distinct forests and all parent maps,
by taking a finite common majorant of the actual mixed derivatives.
The choices do not range over birth depths. -/
theorem all_forest_parameter_remainder_uniform (n D : ℕ) (A : ℝ)
    (g : Finset (Fin n) → ℕ) (f : (Fin D → Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
      (F : Finset (Finset (Fin n))) (z : ForestParameter n D → ℝ),
      z ∈ Icc (0 : ForestParameter n D → ℝ) 1 →
      ‖rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f) z‖ ≤
        P*rectGainProduct (physicalForestStages F g) z := by
  classical
  let Parents := {p : Fin n → Fin n // ∀ i, p i ≤ i}
  let Codes := Parents × Finset (Finset (Fin n))
  have h : ∀ c : Codes, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (0 : ForestParameter n D → ℝ) 1,
      ‖rectForestRemainder (physicalForestStages c.2 g) (forestPullback c.1.1 c.1.2 c.2 A f) z‖ ≤
        C*rectGainProduct (physicalForestStages c.2 g) z := by
    intro c
    exact rect_forest_remainder_uniform _ (physical_forest_stages_distinct c.2 g) _
      (forest_pullback_smooth c.1.1 c.1.2 c.2 A f hf)
  choose C hC using h
  let P := ∑ c : Codes, C c
  have hP : 0 ≤ P := Finset.sum_nonneg fun c _ => (hC c).1
  refine ⟨P,hP,?_⟩
  intro p hp F z hz
  let c : Codes := (⟨p,hp⟩,F)
  have hle : C c ≤ P := Finset.single_le_sum (fun a _ => (hC a).1) (Finset.mem_univ c)
  exact ((hC c).2 z hz).trans
    (mul_le_mul_of_nonneg_right hle (rect_gain_product_nonneg _ z hz))

/-- The exact required per-component gains of V6 are attained uniformly
by the actual once-per-component Taylor remainder of every smooth test. -/
theorem forest_corrected_test_uniform_gain {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/r) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : (Fin D → Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ p b X, X ∈ phasePhysicalChart r L p b →
      |forestCorrectedTest p b r A (componentRequiredGain edges src dst weight D) f X| ≤
        P*r^(∑ k ∈ Finset.range (Finset.univ.sup b), codedTaylorGain edges src dst weight D p b k) := by
  classical
  let g := componentRequiredGain edges src dst weight D
  obtain ⟨P,hP,hbound⟩ := all_forest_parameter_remainder_uniform n D A g f hf
  refine ⟨P,hP,?_⟩
  intro p b X hX
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  have hp : ∀ i, p i ≤ i := by
    intro i; rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  let z := forestParameterPoint p b M r A X
  have hz := forest_parameter_point_mem_cube r L A hr hr1.le hA hAb p b M X hX
  have H := hbound p hp F z hz
  rw [physical_forest_stage_gain_product] at H
  have he : (∏ B ∈ F, (z (Sum.inl B))^(g B)) =
      r^(∑ k ∈ Finset.range M, codedTaylorGain edges src dst weight D p b k) := by
    have he' : (∏ B ∈ F, (z (Sum.inl B))^(g B)) =
        ∏ B ∈ F, r^(forestLifetime p b M B * g B) := by
      apply Finset.prod_congr rfl
      intro B hB
      change (r^(forestLifetime p b M B))^(g B) = _
      rw [pow_mul]
    rw [he', Finset.prod_pow_eq_pow_sum]
    exact congrArg (fun k : ℕ => r^k)
      (forest_gain_exact edges src dst weight r L hr hr1 p b X hX hNL).symm
  rw [he, Real.norm_eq_abs] at H
  simpa [forestCorrectedTest,hp,M,F,z,g] using H

end PhysicalForestTaylor



section RectangularLedger
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def rectLedgerStep (i : I) (w : ℕ) :
    List (List Bool × ((I → ℝ) → ℝ)) → List (List Bool × ((I → ℝ) → ℝ))
  | [] => []
  | (h,f)::xs => (false::h,rectJet i w f)::(true::h,rectRemainder i w f)::rectLedgerStep i w xs

noncomputable def rectForestLedger :
    List (I × ℕ) → ((I → ℝ) → ℝ) → List (List Bool × ((I → ℝ) → ℝ))
  | [], f => [([],f)]
  | (i,w)::s, f => rectLedgerStep i w (rectForestLedger s f)

theorem rect_ledger_step_count (i : I) (w : ℕ) (xs : List (List Bool × ((I → ℝ) → ℝ))) :
    (rectLedgerStep i w xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨h,f⟩
    simp [rectLedgerStep,ih] <;> omega

theorem rect_ledger_step_reconstruct (i : I) (w : ℕ)
    (xs : List (List Bool × ((I → ℝ) → ℝ))) (x : I → ℝ) :
    ((rectLedgerStep i w xs).map (fun a => a.2 x)).sum = (xs.map (fun a => a.2 x)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨h,f⟩
    simp only [rectLedgerStep,List.map_cons,List.sum_cons,ih,rectRemainder]
    ring

theorem rect_ledger_step_retains_remainder (i : I) (w : ℕ)
    (xs : List (List Bool × ((I → ℝ) → ℝ))) (h : List Bool) (f : (I → ℝ) → ℝ)
    (hm : (h,f) ∈ xs) : (true::h,rectRemainder i w f) ∈ rectLedgerStep i w xs := by
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    rcases a with ⟨h',f'⟩
    simp only [List.mem_cons] at hm
    rcases hm with he|ht
    · cases he
      simp [rectLedgerStep]
    · simp only [rectLedgerStep,List.mem_cons]
      exact Or.inr (Or.inr (ih ht))

theorem rect_forest_ledger_count (s : List (I × ℕ)) (f : (I → ℝ) → ℝ) :
    (rectForestLedger s f).length = 2^s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    rw [rectForestLedger,rect_ledger_step_count,ih,List.length_cons,pow_succ,mul_comm]

theorem rect_forest_ledger_reconstruct (s : List (I × ℕ)) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    ((rectForestLedger s f).map (fun a => a.2 x)).sum = f x := by
  induction s with
  | nil => simp [rectForestLedger]
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    rw [rectForestLedger,rect_ledger_step_reconstruct,ih]

theorem rect_forest_ledger_retains_corrected (s : List (I × ℕ)) (f : (I → ℝ) → ℝ) :
    (List.replicate s.length true,rectForestRemainder s f) ∈ rectForestLedger s f := by
  induction s with
  | nil => simp [rectForestLedger,rectForestRemainder]
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    simp only [rectForestLedger,rectForestRemainder,List.length_cons,List.replicate_succ]
    exact rect_ledger_step_retains_remainder i w _ _ _ ih

end RectangularLedger

section ActualForestSeries

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem linear_product_continuous (ws : List H) : Continuous (fun x => linearProduct x ws) := by
  induction ws with
  | nil => simpa [linearProduct] using (continuous_const : Continuous (fun _ : H => (1:ℝ)))
  | cons w ws ih =>
    change Continuous (fun x : H => ⟪x,w⟫ * linearProduct x ws)
    exact (continuous_id.inner continuous_const : Continuous (fun x : H => ⟪x,w⟫)).mul ih

theorem spatial_contributor_continuousAt (m : ℝ) (a : SpatialContributor H) (x : H) (hx : x ≠ 0) :
    ContinuousAt (fun y => spatialContributorEval m y a) x := by
  have hn : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  have hc : Continuous (fun y : H => ‖y‖^2) := by fun_prop
  have hm : ContinuousAt (massLaplaceMoment a.moment m) (‖x‖^2) :=
    (mass_laplace_moment_hasDerivAt a.moment m _ hn).continuousAt
  have hcomp : ContinuousAt (fun y : H => massLaplaceMoment a.moment m (‖y‖^2)) x :=
    hm.comp (f := fun y : H => ‖y‖^2) hc.continuousAt
  exact (continuousAt_const.mul (linear_product_continuous a.linear).continuousAt).mul hcomp

theorem spatial_eval_continuousAt (m : ℝ) (xs : List (SpatialContributor H)) (x : H) (hx : x ≠ 0) :
    ContinuousAt (fun y => spatialEval m y xs) x := by
  induction xs with
  | nil => exact continuousAt_const
  | cons a xs ih =>
    change ContinuousAt (fun y => spatialContributorEval m y a + spatialEval m y xs) x
    exact (spatial_contributor_continuousAt m a x hx).add ih

theorem spatial_mixed_derivative_continuousOn (m : ℝ) (vs : List H) :
    ContinuousOn (mixedDerivative (spatialHeatKernel m) vs) {x | x ≠ 0} := by
  have hc : ContinuousOn (fun x => spatialEval m x (spatialLedger H vs)/(4*Real.pi^2))
      {x | x ≠ 0} := by
    intro x hx
    exact ((spatial_eval_continuousAt m _ x hx).div_const _).continuousWithinAt
  exact hc.congr (fun x hx => spatial_mixed_derivative_ledger m vs x hx)

variable {n D : ℕ}

theorem phase_graph_kernel_continuousOn_chart {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L : ℝ) (hr : 0 < r) (hr1 : r < 1) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ContinuousOn (phaseGraphKernel edges src dst mass dirs) (phasePhysicalChart r L p b) := by
  unfold phaseGraphKernel
  apply continuousOn_finsetProd
  intro e he
  have hc : Continuous (fun X : Fin D → Fin n → ℝ => phaseEuclideanDisplacement X (src e) (dst e)) := by
    unfold phaseEuclideanDisplacement
    apply (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
    unfold vertexCoordinates
    fun_prop
  apply (spatial_mixed_derivative_continuousOn (mass e) (dirs e)).comp hc.continuousOn
  intro X hX
  have hfar := chart_edge_depth_separates r L hr hr1 p b X hX (src e) (dst e) (hNL e he)
  have hsep := phase_chart_euclidean_separation r L hr hr1 p b X hX
    (chartEdgeDepth p b (src e) (dst e)) (src e) (dst e) hfar
  exact norm_pos_iff.mp ((pow_pos hr _).trans hsep)

/-- Actual once-per-distinct-component Taylor corrected chart integrals
are absolutely summable; the V6 gain and measurability hypotheses are derived. -/
theorem forest_corrected_graph_chart_series {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : (Fin D → Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f) :
    Summable (fun a : (Fin n → Fin n) × (Fin n → ℕ) =>
      |∫ X in phasePhysicalChart (q^n) L a.1 a.2,
        phaseGraphKernel edges src dst mass dirs X *
        forestCorrectedTest a.1 a.2 (q^n) A
          (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X|) := by
  have hr : 0 < q^n := pow_pos hq _
  have hr1 : q^n < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  obtain ⟨P,hP,hR⟩ := forest_corrected_test_uniform_gain edges src dst _ (q^n) L A hr hr1 hA hAb hNL f hf
  apply phase_derived_gain_chart_series edges src dst mass dirs q L P hq hq1 hn hL hP hNL _ hR
  intro p b
  exact ((phase_graph_kernel_continuousOn_chart edges src dst mass dirs (q^n) L hr hr1 p b hNL).mul
    (forest_corrected_test_smooth p b (q^n) A g f hf).continuous.continuousOn).aestronglyMeasurable
      (phase_physical_chart_measurable (q^n) L p b)

end ActualForestSeries



/-! V8: genuine C-infinity forest estimates, off-diagonal identity, and actual bounded distribution extension. -/
open scoped ContDiff

/-! V8: the V7 analytic lemmas generalized to C-infinity, which is weaker than C-omega. All original V7 declarations remain intact. -/
open scoped ContDiff
open Set MeasureTheory

section V8V7AnalyticInfty
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem rect_partial_smooth_infty (i : I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rectPartial i f) := by
  exact (hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply contDiff_const

theorem rect_partialN_smooth_infty (i : I) (k : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rectPartialN i k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact rect_partial_smooth_infty i _ ih

theorem rect_slice_hasDerivAt_infty (i : I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s))
      (rectPartial i f (Function.update x i t)) t := by
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (rect_update_hasDerivAt x i t))

theorem rect_slice_smooth_infty (i : I) (x : I → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => Function.update x i t) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact contDiff_id
  · simp only [Function.update_of_ne h]; exact contDiff_const

theorem rect_update_zero_smooth_infty (i : I) :
    ContDiff ℝ ∞ (fun x : I → ℝ => Function.update x i 0) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simp only [Function.update_self]; exact contDiff_const
  · simp only [Function.update_of_ne h]; exact contDiff_apply ℝ (fun _ : I => ℝ) j

theorem rect_slice_iterated_deriv_infty (i : I) (k : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : I → ℝ) :
    iteratedDeriv k (fun t : ℝ => f (Function.update x i t)) =
      fun t => rectPartialN i k f (Function.update x i t) := by
  induction k with
  | zero => simp [rectPartialN]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (rect_slice_hasDerivAt_infty i (rectPartialN i k f) (rect_partialN_smooth_infty i k f hf) x t).deriv

theorem rect_partial_commute_infty (i j : I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectPartial j (rectPartial i f) = rectPartial i (rectPartial j f) := by
  funext x
  have H : ∀ a : I, fderiv ℝ (rectPartial a f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (scaleAxis a) := by
    intro a
    have h := ((hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiable (by simp) x).hasFDerivAt
    have h' := h.clm_apply (hasFDerivAt_const (x := x) (scaleAxis a))
    change fderiv ℝ (fun y => (fderiv ℝ f y) (scaleAxis a)) x = _
    simpa using h'.fderiv
  unfold rectPartial
  change fderiv ℝ (rectPartial i f) x (scaleAxis j) =
    fderiv ℝ (rectPartial j f) x (scaleAxis i)
  rw [H i,H j]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (scaleAxis j) (scaleAxis i)

theorem rect_partial_commuteN_infty (i j : I) (k : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectPartial j (rectPartialN i k f) = rectPartialN i k (rectPartial j f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold rectPartialN
    rw [rect_partial_commute_infty i j _ (rect_partialN_smooth_infty i k f hf), ih]

theorem rect_jet_is_actual_taylor_infty (i : I) (w : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : I → ℝ) :
    rectJet i w f x =
      taylorWithinEval (fun t : ℝ => f (Function.update x i t)) w (Icc 0 1) 0 (x i) := by
  rw [taylor_within_apply]
  unfold rectJet
  apply Finset.sum_congr rfl
  intro k hk
  have hs := hf.comp (rect_slice_smooth_infty i x)
  have hh := iteratedDerivWithin_eq_iteratedDeriv (n := k) (uniqueDiffOn_Icc zero_lt_one)
    (hs.contDiffAt.of_le (by simp)) (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  change iteratedDerivWithin k (fun t => f (Function.update x i t)) (Icc 0 1) 0 =
    iteratedDeriv k (fun t => f (Function.update x i t)) 0 at hh
  rw [hh, rect_slice_iterated_deriv_infty i k f hf]
  simp [smul_eq_mul]

theorem rect_jet_smooth_infty (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rectJet i w f) := by
  unfold rectJet
  apply ContDiff.sum
  intro k hk
  exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ : I => ℝ) i).pow k)).mul
    ((rect_partialN_smooth_infty i k f hf).comp (rect_update_zero_smooth_infty i))

theorem rect_remainder_smooth_infty (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rectRemainder i w f) := by
  exact hf.sub (rect_jet_smooth_infty i w f hf)

theorem rect_partial_jet_commute_infty (i j : I) (hij : i ≠ j) (w : ℕ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectPartial j (rectJet i w f) = rectJet i w (rectPartial j f) := by
  funext x
  have hactual := rect_slice_hasDerivAt_infty j (rectJet i w f) (rect_jet_smooth_infty i w f hf) x (x j)
  rw [Function.update_eq_self] at hactual
  have hterm : ∀ k ∈ Finset.range (w+1),
      HasDerivAt (fun t : ℝ => ((k.factorial : ℝ)⁻¹*(x i)^k) *
        rectPartialN i k f (Function.update (Function.update x i 0) j t))
        (((k.factorial : ℝ)⁻¹*(x i)^k) *
          rectPartial j (rectPartialN i k f) (Function.update x i 0)) (x j) := by
    intro k hk
    have h := rect_slice_hasDerivAt_infty j (rectPartialN i k f)
      (rect_partialN_smooth_infty i k f hf) (Function.update x i 0) (x j)
    have he : Function.update (Function.update x i 0) j (x j) = Function.update x i 0 := by
      rw [Function.update_comm hij, Function.update_eq_self]
    rw [he] at h
    exact h.const_mul _
  have hsum := HasDerivAt.fun_sum hterm
  have he : (fun t : ℝ => rectJet i w f (Function.update x j t)) =
      fun t => ∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹*(x i)^k) *
        rectPartialN i k f (Function.update (Function.update x i 0) j t) := by
    funext t
    unfold rectJet
    rw [Function.update_of_ne hij, Function.update_comm hij.symm]
  rw [he] at hactual
  rw [← hactual.deriv, hsum.deriv]
  unfold rectJet
  apply Finset.sum_congr rfl
  intro k hk
  rw [rect_partial_commuteN_infty i j k f hf]

theorem rect_partial_remainder_commute_infty (i j : I) (hij : i ≠ j) (w : ℕ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectPartial j (rectRemainder i w f) = rectRemainder i w (rectPartial j f) := by
  funext x
  have h1 := rect_slice_hasDerivAt_infty j f hf x (x j)
  have h2 := rect_slice_hasDerivAt_infty j (rectJet i w f) (rect_jet_smooth_infty i w f hf) x (x j)
  have h3 := rect_slice_hasDerivAt_infty j (rectRemainder i w f) (rect_remainder_smooth_infty i w f hf) x (x j)
  rw [Function.update_eq_self] at h1 h2 h3
  have H := h1.fun_sub h2
  have hh : (fun t => f (Function.update x j t) - rectJet i w f (Function.update x j t)) =
      fun t => rectRemainder i w f (Function.update x j t) := rfl
  rw [hh] at H
  rw [← h3.deriv, H.deriv, congrFun (rect_partial_jet_commute_infty i j hij w f hf) x]
  rfl

theorem rect_partialN_remainder_commute_infty (i j : I) (hij : i ≠ j) (w m : ℕ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectPartialN j m (rectRemainder i w f) = rectRemainder i w (rectPartialN j m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold rectPartialN
    rw [ih, rect_partial_remainder_commute_infty i j hij w _ (rect_partialN_smooth_infty j m f hf)]

theorem rect_forest_remainder_smooth_infty (s : List (I × ℕ)) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rectForestRemainder s f) := by
  induction s with
  | nil => exact hf
  | cons a s ih => exact rect_remainder_smooth_infty a.1 a.2 _ ih

theorem rect_mixed_required_smooth_infty (s : List (I × ℕ)) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rectMixedRequired s f) := by
  induction s generalizing f with
  | nil => exact hf
  | cons a s ih => exact ih _ (rect_partialN_smooth_infty a.1 (a.2+1) f hf)

theorem rect_partialN_forest_commute_infty (j : I) (m : ℕ) (s : List (I × ℕ))
    (hj : j ∉ s.map Prod.fst) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectPartialN j m (rectForestRemainder s f) = rectForestRemainder s (rectPartialN j m f) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hh : a.1 ≠ j ∧ j ∉ s.map Prod.fst := by simpa [eq_comm] using hj
    unfold rectForestRemainder
    rw [rect_partialN_remainder_commute_infty a.1 j hh.1 a.2 m _ (rect_forest_remainder_smooth_infty s f hf),
      ih hh.2]

theorem rect_forest_remainder_product_bound_infty (s : List (I × ℕ))
    (hs : (s.map Prod.fst).Nodup) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hC : 0 ≤ C) (hder : ∀ y ∈ Icc (0 : I → ℝ) 1,
      ‖rectMixedRequired s f y‖ ≤ C) (x : I → ℝ) (hx : x ∈ Icc (0 : I → ℝ) 1) :
    ‖rectForestRemainder s f x‖ ≤ C*rectGainProduct s x := by
  induction s generalizing f x with
  | nil => simpa [rectForestRemainder,rectGainProduct,rectMixedRequired] using hder x hx
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    have hh := List.nodup_cons.mp (show (i::s.map Prod.fst).Nodup from hs)
    let g := rectForestRemainder s f
    have hg := rect_forest_remainder_smooth_infty s f hf
    have hslice : ContDiff ℝ ∞ (fun t : ℝ => g (Function.update x i t)) := hg.comp (rect_slice_smooth_infty i x)
    have hprior : ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (w+1) (fun t : ℝ => g (Function.update x i t)) (Icc 0 1) y‖ ≤
          C*rectGainProduct s x := by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hslice.contDiffAt.of_le (by simp)) hy, rect_slice_iterated_deriv_infty i (w+1) g hg]
      change ‖rectPartialN i (w+1) (rectForestRemainder s f) (Function.update x i y)‖ ≤ _
      rw [rect_partialN_forest_commute_infty i (w+1) s hh.1 f hf]
      have hxu : Function.update x i y ∈ Icc (0 : I → ℝ) 1 := by
        constructor <;> intro j <;> by_cases hj : j = i
        · subst j; simpa using hy.1
        · simpa [Function.update_of_ne hj] using hx.1 j
        · subst j; simpa using hy.2
        · simpa [Function.update_of_ne hj] using hx.2 j
      have h := ih hh.2 (rectPartialN i (w+1) f) (rect_partialN_smooth_infty i (w+1) f hf)
        (fun z hz => hder z hz) (Function.update x i y) hxu
      rw [rect_gain_update_inactive s i hh.1 x y] at h
      exact h
    have h := taylor_mean_remainder_bound (n := w) (hslice.of_le (by simp)).contDiffOn
      (show x i ∈ Icc (0 : ℝ) 1 from ⟨hx.1 i,hx.2 i⟩) hprior
    rw [sub_zero] at h
    change ‖g x - rectJet i w g x‖ ≤ _
    rw [rect_jet_is_actual_taylor_infty i w g hg]
    have hfac : (1:ℝ) ≤ (w.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w
    have hspos := rect_gain_product_nonneg s x hx
    have hpow : 0 ≤ (x i)^(w+1) := pow_nonneg (hx.1 i) _
    have h' : ‖g x - taylorWithinEval (fun t : ℝ => g (Function.update x i t)) w
        (Icc 0 1) 0 (x i)‖ ≤ C*rectGainProduct s x*(x i)^(w+1)/w.factorial := by
      simpa using h
    calc
      _ ≤ _ := h'
      _ ≤ C*rectGainProduct s x*(x i)^(w+1) :=
        div_le_self (mul_nonneg (mul_nonneg hC hspos) hpow) hfac
      _ = _ := by simp [rectGainProduct]; ring

theorem rect_forest_remainder_uniform_infty (s : List (I × ℕ))
    (hs : (s.map Prod.fst).Nodup) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : I → ℝ) 1,
      ‖rectForestRemainder s f x‖ ≤ C*rectGainProduct s x := by
  have hcompact : IsCompact (Icc (0 : I → ℝ) 1) := isCompact_Icc
  obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn
    (rect_mixed_required_smooth_infty s f hf).continuous.continuousOn
  exact ⟨max A 0,le_max_right _ _,fun x hx =>
    rect_forest_remainder_product_bound_infty s hs f hf (max A 0) (le_max_right _ _)
      (fun y hy => (hA y hy).trans (le_max_left _ _)) x hx⟩
end V8V7AnalyticInfty

section V8V7PhysicalInfty
variable {n D : ℕ}
theorem forest_pullback_smooth_infty (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (forestPullback p hp F A f) := by
  classical
  let e := (forestParentEquiv (D := D) p hp).toContinuousLinearEquiv
  have hg : ContDiff ℝ ∞ (fun z : ForestParameter n D → ℝ => fun d i =>
      forestScaleFactor p F (fun B => z (Sum.inl B)) i * (A*(2*z (Sum.inr (d,i))-1))) := by
    apply contDiff_pi.mpr
    intro d
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.mul
    · unfold forestScaleFactor
      apply contDiff_prod
      intro B hB
      split
      · exact contDiff_apply ℝ (fun _ : ForestParameter n D => ℝ) _
      · exact contDiff_const
    · fun_prop
  exact hf.comp (e.symm.toContinuousLinearMap.contDiff.comp hg)

theorem forest_parameter_point_smooth_infty (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (r A : ℝ) :
    ContDiff ℝ ∞ (forestParameterPoint (D := D) p b M r A) := by
  apply contDiff_pi.mpr
  intro a
  rcases a with B | ⟨d,i⟩
  · exact contDiff_const
  · have h : ContDiff ℝ ∞ (fun X : Fin D → Fin n → ℝ => phaseCoordinateDisplacement p X d i) := by
      unfold phaseCoordinateDisplacement parentDisplacement
      split <;> fun_prop
    change ContDiff ℝ ∞ (fun X : Fin D → Fin n → ℝ =>
      (phaseCoordinateDisplacement p X d i / r^(b i)/A+1)/2)
    fun_prop

theorem forest_corrected_test_smooth_infty (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r A : ℝ) (g : Finset (Fin n) → ℕ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (forestCorrectedTest p b r A g f) := by
  classical
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  by_cases hp : ∀ i, p i ≤ i
  · have he : forestCorrectedTest p b r A g f =
        fun X => rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f)
          (forestParameterPoint p b M r A X) := by
      funext X
      simp [forestCorrectedTest, M,F,hp]
    rw [he]
    exact (rect_forest_remainder_smooth_infty _ _ (forest_pullback_smooth_infty p hp F A f hf)).comp
      (forest_parameter_point_smooth_infty p b M r A)
  · have he : forestCorrectedTest p b r A g f = fun _ => 0 := by
      funext X; simp [forestCorrectedTest,hp]
    rw [he]
    exact contDiff_const

theorem all_forest_parameter_remainder_uniform_infty (n D : ℕ) (A : ℝ)
    (g : Finset (Fin n) → ℕ) (f : (Fin D → Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
      (F : Finset (Finset (Fin n))) (z : ForestParameter n D → ℝ),
      z ∈ Icc (0 : ForestParameter n D → ℝ) 1 →
      ‖rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f) z‖ ≤
        P*rectGainProduct (physicalForestStages F g) z := by
  classical
  let Parents := {p : Fin n → Fin n // ∀ i, p i ≤ i}
  let Codes := Parents × Finset (Finset (Fin n))
  have h : ∀ c : Codes, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (0 : ForestParameter n D → ℝ) 1,
      ‖rectForestRemainder (physicalForestStages c.2 g) (forestPullback c.1.1 c.1.2 c.2 A f) z‖ ≤
        C*rectGainProduct (physicalForestStages c.2 g) z := by
    intro c
    exact rect_forest_remainder_uniform_infty _ (physical_forest_stages_distinct c.2 g) _
      (forest_pullback_smooth_infty c.1.1 c.1.2 c.2 A f hf)
  choose C hC using h
  let P := ∑ c : Codes, C c
  have hP : 0 ≤ P := Finset.sum_nonneg fun c _ => (hC c).1
  refine ⟨P,hP,?_⟩
  intro p hp F z hz
  let c : Codes := (⟨p,hp⟩,F)
  have hle : C c ≤ P := Finset.single_le_sum (fun a _ => (hC a).1) (Finset.mem_univ c)
  exact ((hC c).2 z hz).trans
    (mul_le_mul_of_nonneg_right hle (rect_gain_product_nonneg _ z hz))

theorem forest_corrected_test_uniform_gain_infty {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/r) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : (Fin D → Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ p b X, X ∈ phasePhysicalChart r L p b →
      |forestCorrectedTest p b r A (componentRequiredGain edges src dst weight D) f X| ≤
        P*r^(∑ k ∈ Finset.range (Finset.univ.sup b), codedTaylorGain edges src dst weight D p b k) := by
  classical
  let g := componentRequiredGain edges src dst weight D
  obtain ⟨P,hP,hbound⟩ := all_forest_parameter_remainder_uniform_infty n D A g f hf
  refine ⟨P,hP,?_⟩
  intro p b X hX
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  have hp : ∀ i, p i ≤ i := by
    intro i; rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  let z := forestParameterPoint p b M r A X
  have hz := forest_parameter_point_mem_cube r L A hr hr1.le hA hAb p b M X hX
  have H := hbound p hp F z hz
  rw [physical_forest_stage_gain_product] at H
  have he : (∏ B ∈ F, (z (Sum.inl B))^(g B)) =
      r^(∑ k ∈ Finset.range M, codedTaylorGain edges src dst weight D p b k) := by
    have he' : (∏ B ∈ F, (z (Sum.inl B))^(g B)) =
        ∏ B ∈ F, r^(forestLifetime p b M B * g B) := by
      apply Finset.prod_congr rfl
      intro B hB
      change (r^(forestLifetime p b M B))^(g B) = _
      rw [pow_mul]
    rw [he', Finset.prod_pow_eq_pow_sum]
    exact congrArg (fun k : ℕ => r^k)
      (forest_gain_exact edges src dst weight r L hr hr1 p b X hX hNL).symm
  rw [he, Real.norm_eq_abs] at H
  simpa [forestCorrectedTest,hp,M,F,z,g] using H
end V8V7PhysicalInfty

section V8V7CloseInfty
variable {n D : ℕ}
theorem forest_corrected_graph_chart_series_infty {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : (Fin D → Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    Summable (fun a : (Fin n → Fin n) × (Fin n → ℕ) =>
      |∫ X in phasePhysicalChart (q^n) L a.1 a.2,
        phaseGraphKernel edges src dst mass dirs X *
        forestCorrectedTest a.1 a.2 (q^n) A
          (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X|) := by
  have hr : 0 < q^n := pow_pos hq _
  have hr1 : q^n < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  obtain ⟨P,hP,hR⟩ := forest_corrected_test_uniform_gain_infty edges src dst _ (q^n) L A hr hr1 hA hAb hNL f hf
  apply phase_derived_gain_chart_series edges src dst mass dirs q L P hq hq1 hn hL hP hNL _ hR
  intro p b
  exact ((phase_graph_kernel_continuousOn_chart edges src dst mass dirs (q^n) L hr hr1 p b hNL).mul
    (forest_corrected_test_smooth_infty p b (q^n) A g f hf).continuous.continuousOn).aestronglyMeasurable
      (phase_physical_chart_measurable (q^n) L p b)
end V8V7CloseInfty


section V8OffDiagonal
open Set Filter TopologicalSpace
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Vanishing on a neighborhood of every point of a coordinate face
forces its entire finite Taylor jet to vanish. -/
theorem rect_jet_zero_of_face_vanishing (i : I) (w : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : I → ℝ, x i = 0 → f =ᶠ[𝓝 x] 0) :
    rectJet i w f = 0 := by
  funext x
  have h0 := hz (Function.update x i 0) (by simp)
  have hc : Continuous (fun t : ℝ => Function.update x i t) := (rect_slice_smooth_infty i x).continuous
  have he : (fun t : ℝ => f (Function.update x i t)) =ᶠ[𝓝 (0:ℝ)] 0 :=
    h0.comp_tendsto hc.continuousAt
  unfold rectJet
  change (∑ k ∈ Finset.range (w+1), _) = 0
  apply Finset.sum_eq_zero
  intro k hk
  have hk0 := Filter.EventuallyEq.iteratedDeriv_eq k he
  rw [rect_slice_iterated_deriv_infty i k f hf x, iteratedDeriv_const_zero] at hk0
  change rectPartialN i k f (Function.update x i 0) = 0 at hk0
  rw [hk0,mul_zero]

theorem rect_forest_unchanged_of_face_vanishing (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ a ∈ s, ∀ x : I → ℝ, x a.1 = 0 → f =ᶠ[𝓝 x] 0) :
    rectForestRemainder s f = f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    rw [rectForestRemainder,ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))]
    have hJ := rect_jet_zero_of_face_vanishing i w f hf (hz (i,w) (by simp))
    funext x
    simp [rectRemainder,hJ]

variable {n D : ℕ}

/-- The regular locus is the set of configurations with no coinciding vertices. -/
def phaseRegularLocus (n D : ℕ) : Set (Fin D → Fin n → ℝ) :=
  {X | Function.Injective (vertexCoordinates X)}

theorem phase_regular_locus_open (n D : ℕ) : IsOpen (phaseRegularLocus n D) := by
  have he : phaseRegularLocus n D =
      ⋂ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2},
        {X | vertexCoordinates X ij.val.1 ≠ vertexCoordinates X ij.val.2} := by
    ext X
    simp only [phaseRegularLocus,Set.mem_setOf_eq,Set.mem_iInter,Subtype.forall]
    constructor
    · intro h ij hne hEq
      exact hne (h hEq)
    · intro h i j he
      by_contra hn
      exact h (i,j) hn he
  rw [he]
  apply isOpen_iInter_of_finite
  intro ij
  apply isOpen_ne_fun <;> unfold vertexCoordinates <;> fun_prop

noncomputable def forestParameterMap (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ)
    (z : ForestParameter n D → ℝ) : Fin D → Fin n → ℝ :=
  forestApply p hp F (fun B => z (Sum.inl B)) (fun d i => A*(2*z (Sum.inr (d,i))-1))

theorem forest_parameter_map_smooth (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) :
    ContDiff ℝ ∞ (forestParameterMap (D := D) p hp F A) := by
  classical
  let e := (forestParentEquiv (D := D) p hp).toContinuousLinearEquiv
  have hg : ContDiff ℝ ∞ (fun z : ForestParameter n D → ℝ => fun d i =>
      forestScaleFactor p F (fun B => z (Sum.inl B)) i * (A*(2*z (Sum.inr (d,i))-1))) := by
    apply contDiff_pi.mpr
    intro d
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.mul
    · unfold forestScaleFactor
      apply contDiff_prod
      intro B hB
      split
      · exact contDiff_apply ℝ (fun _ : ForestParameter n D => ℝ) _
      · exact contDiff_const
    · fun_prop
  exact e.symm.toContinuousLinearMap.contDiff.comp hg

theorem forest_parameter_map_face_collision (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ)
    (X : Fin D → Fin n → ℝ) (hX : X ∈ phasePhysicalChart r L p b)
    (M : ℕ) (B : Finset (Fin n)) (hB : B ∈ persistentForest p b M)
    (A : ℝ) (z : ForestParameter n D → ℝ) (hz : z (Sum.inl B) = 0) :
    forestParameterMap p hp (persistentForest p b M) A z ∉ phaseRegularLocus n D := by
  obtain ⟨k,hk,a,he,hcard⟩ := (forest_membership_iff p b M B).mp hB
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hcard
  intro hinj
  apply hne
  apply hinj
  exact forest_component_individual_collapse r L hr hr1 p hp b X hX M k hk a B he hcard
    (fun C => z (Sum.inl C)) hz (fun d i => A*(2*z (Sum.inr (d,i))-1)) i j hi hj

theorem forest_pullback_face_vanishing (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ)
    (X : Fin D → Fin n → ℝ) (hX : X ∈ phasePhysicalChart r L p b)
    (M : ℕ) (B : Finset (Fin n)) (hB : B ∈ persistentForest p b M)
    (A : ℝ) (f : (Fin D → Fin n → ℝ) → ℝ) (hs : tsupport f ⊆ phaseRegularLocus n D)
    (z : ForestParameter n D → ℝ) (hz : z (Sum.inl B) = 0) :
    forestPullback p hp (persistentForest p b M) A f =ᶠ[𝓝 z] 0 := by
  let G := forestParameterMap (D := D) p hp (persistentForest p b M) A
  have hne : G z ∉ tsupport f := fun h => forest_parameter_map_face_collision r L hr hr1 p hp b X hX M B hB A z hz (hs h)
  have hc : Continuous G := (forest_parameter_map_smooth p hp _ A).continuous
  have hm : (tsupport f)ᶜ ∈ 𝓝 (G z) := (isClosed_closure : IsClosed (tsupport f)).isOpen_compl.mem_nhds hne
  have hv : G ⁻¹' (tsupport f)ᶜ ∈ 𝓝 z := hc.continuousAt.preimage_mem_nhds hm
  filter_upwards [hv] with y hy
  exact Function.notMem_support.mp (fun h => hy (subset_closure h))

/-- The actual V7 chart correction is identity on smooth tests whose
topological support avoids the collision locus. -/
theorem forest_corrected_test_off_diagonal (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (X : Fin D → Fin n → ℝ) (hX : X ∈ phasePhysicalChart r L p b)
    (g : Finset (Fin n) → ℕ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ phaseRegularLocus n D) :
    forestCorrectedTest p b r A g f X = f X := by
  classical
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  have hp : ∀ i, p i ≤ i := fun i => by rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  have hJ : rectForestRemainder (physicalForestStages (D := D) F g) (forestPullback p hp F A f) =
      forestPullback p hp F A f := by
    apply rect_forest_unchanged_of_face_vanishing _ _ (forest_pullback_smooth_infty p hp F A f hf)
    intro a ha z hz
    unfold physicalForestStages at ha
    obtain ⟨B,hB,he⟩ := List.mem_map.mp ha
    have hBF : B ∈ F := (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).1
    subst a
    exact forest_pullback_face_vanishing r L hr hr1 p hp b X hX M B hBF A f hs z hz
  unfold forestCorrectedTest
  simp only [dif_pos hp]
  change rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f)
    (forestParameterPoint p b M r A X) = _
  rw [hJ]
  exact forest_pullback_reconstructs_original r L A hr hr1 hA p hp b X hX M
    (fun i => Finset.le_sup (Finset.mem_univ i)) f

end V8OffDiagonal


section V8Seminorm
open Set TopologicalSpace
open scoped Distributions
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rect_axis_norm_le_one (i : I) : ‖scaleAxis i‖ ≤ 1 := by
  simpa [scaleAxis,Pi.norm_single] using (le_refl (1:ℝ))

theorem rect_partial_iterated_norm (i : I) (k : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : I → ℝ) :
    ‖iteratedFDeriv ℝ k (rectPartial i f) x‖ ≤ ‖iteratedFDeriv ℝ (k+1) f x‖ := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  calc
    _ ≤ ‖scaleAxis i‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
      norm_iteratedFDeriv_clm_apply_const (c := scaleAxis i) (n := k) (x := x) hc.contDiffAt (by simp)
    _ ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ := by
      exact mul_le_of_le_one_left (norm_nonneg _) (rect_axis_norm_le_one i)
    _ = _ := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := k) (f := f) (x := x)

theorem rect_partialN_iterated_norm (i : I) (m k : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : I → ℝ) :
    ‖iteratedFDeriv ℝ k (rectPartialN i m f) x‖ ≤ ‖iteratedFDeriv ℝ (k+m) f x‖ := by
  induction m generalizing k with
  | zero => simp [rectPartialN]
  | succ m ih =>
    rw [rectPartialN]
    exact (rect_partial_iterated_norm i k _ (rect_partialN_smooth_infty i m f hf) x).trans
      (by rw [show k + (m+1) = (k+1)+m by omega]; exact ih (k+1))

def rectMixedOrder (s : List (I × ℕ)) : ℕ :=
  (s.map (fun a => a.2+1)).sum

theorem rect_mixed_norm_le_full_derivative (s : List (I × ℕ)) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : I → ℝ) :
    ‖rectMixedRequired s f x‖ ≤ ‖iteratedFDeriv ℝ (rectMixedOrder s) f x‖ := by
  induction s generalizing f with
  | nil =>
    change ‖f x‖ ≤ ‖iteratedFDeriv ℝ 0 f x‖
    rw [norm_iteratedFDeriv_zero]
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    rw [rectMixedRequired]
    refine (ih _ (rect_partialN_smooth_infty i (w+1) f hf)).trans ?_
    change ‖iteratedFDeriv ℝ (rectMixedOrder s) (rectPartialN i (w+1) f) x‖ ≤
      ‖iteratedFDeriv ℝ ((w+1)+rectMixedOrder s) f x‖
    rw [Nat.add_comm (w+1)]
    exact rect_partialN_iterated_norm i (w+1) (rectMixedOrder s) f hf x

/-- A smooth map has a bound on all its finitely many derivatives on
a compact cube, with the order-dependent powers required by composition. -/
theorem smooth_cube_derivative_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : (I → ℝ) → E) (hG : ContDiff ℝ ∞ G) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ N, 1 ≤ k → ∀ z ∈ Icc (0 : I → ℝ) 1,
      ‖iteratedFDeriv ℝ k G z‖ ≤ C^k := by
  classical
  have hcompact : IsCompact (Icc (0 : I → ℝ) 1) := isCompact_Icc
  have he : ∀ k : Fin (N+1), ∃ c : ℝ, ∀ z ∈ Icc (0 : I → ℝ) 1,
      ‖iteratedFDeriv ℝ (k:ℕ) G z‖ ≤ c := by
    intro k
    exact hcompact.exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (by simp : (k:ℕ) ≤ (∞ : WithTop ℕ∞))).continuousOn
  choose c hc using he
  let C := 1 + ∑ k : Fin (N+1), max (c k) 0
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro k hk hk1 z hz
  let j : Fin (N+1) := ⟨k,by omega⟩
  have hle : max (c j) 0 ≤ ∑ l : Fin (N+1), max (c l) 0 :=
    Finset.single_le_sum (fun l _ => le_max_right _ _) (Finset.mem_univ j)
  have hC' : c j ≤ C := by dsimp [C]; linarith [le_max_left (c j) 0]
  calc
    _ ≤ c j := hc j z hz
    _ ≤ C := hC'
    _ = C^1 := (pow_one C).symm
    _ ≤ C^k := pow_le_pow_right₀ hC hk1

variable {n D : ℕ}
abbrev PhaseConfig (n D : ℕ) := Fin D → Fin n → ℝ

/-- The same exact mixed derivative in V7 is controlled by a finite
ordinary test-function derivative seminorm, rather than by a
test-dependent existence bound. -/
theorem forest_pullback_mixed_seminorm (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (g : Finset (Fin n) → ℕ)
    (N : ℕ) (hN : rectMixedOrder (physicalForestStages (D := D) F g) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Compacts (PhaseConfig n D)) (f : 𝓓_{K}(PhaseConfig n D, ℝ))
      (z : ForestParameter n D → ℝ), z ∈ Icc (0 : ForestParameter n D → ℝ) 1 →
      ‖rectMixedRequired (physicalForestStages F g) (forestPullback p hp F A f) z‖ ≤
        C * ((Finset.range (N+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f := by
  let G := forestParameterMap (D := D) p hp F A
  let m := rectMixedOrder (physicalForestStages (D := D) F g)
  have hG : ContDiff ℝ ∞ G := forest_parameter_map_smooth p hp F A
  obtain ⟨c,hc,hmajor⟩ := smooth_cube_derivative_majorant G hG N
  refine ⟨(m.factorial : ℝ) * c^m, by positivity, ?_⟩
  intro K f z hz
  let S := (Finset.range (N+1)).sup (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
  have hf := f.contDiff
  have hC : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f (G z)‖ ≤ S f := by
    intro k hk
    have hkn : k < N+1 := Nat.lt_succ_of_le (hk.trans hN)
    exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ (f := f) (x := G z)).trans
      (Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
        (Finset.mem_range.mpr hkn)) f)
  have hb := norm_iteratedFDeriv_comp_le (g := (f : PhaseConfig n D → ℝ)) (f := G) hf hG (by simp : m ≤ (∞ : WithTop ℕ∞))
    z hC (fun k hk1 hk => hmajor k (hk.trans hN) hk1 z hz)
  have hpull : forestPullback p hp F A f = (f : PhaseConfig n D → ℝ) ∘ G := rfl
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (forestPullback p hp F A f) z‖ :=
      rect_mixed_norm_le_full_derivative _ _ (forest_pullback_smooth_infty p hp F A f hf) z
    _ ≤ (m.factorial : ℝ) * S f * c^m := by rwa [hpull]
    _ = _ := by ring

/-- A single finite derivative order and constant suffices for every
parent map and distinct forest; neither depends on the birth depths. -/
theorem all_forest_parameter_seminorm_gain (n D : ℕ) (A : ℝ)
    (g : Finset (Fin n) → ℕ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : Compacts (PhaseConfig n D)) (f : 𝓓_{K}(PhaseConfig n D, ℝ))
        (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (F : Finset (Finset (Fin n)))
        (z : ForestParameter n D → ℝ), z ∈ Icc (0 : ForestParameter n D → ℝ) 1 →
      ‖rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f) z‖ ≤
        (C * ((Finset.range (N+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f) *
        rectGainProduct (physicalForestStages F g) z := by
  classical
  let Parents := {p : Fin n → Fin n // ∀ i, p i ≤ i}
  let Codes := Parents × Finset (Finset (Fin n))
  let N := (Finset.univ : Finset Codes).sup (fun a => rectMixedOrder (physicalForestStages (D := D) a.2 g))
  have he : ∀ a : Codes, ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Compacts (PhaseConfig n D))
      (f : 𝓓_{K}(PhaseConfig n D, ℝ)) (z : ForestParameter n D → ℝ),
      z ∈ Icc (0 : ForestParameter n D → ℝ) 1 →
      ‖rectMixedRequired (physicalForestStages a.2 g) (forestPullback a.1.1 a.1.2 a.2 A f) z‖ ≤
        C * ((Finset.range (N+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f := by
    intro a
    exact forest_pullback_mixed_seminorm a.1.1 a.1.2 a.2 A g N
      (Finset.le_sup (f := fun j : Codes => rectMixedOrder (physicalForestStages (D := D) j.2 g)) (Finset.mem_univ a))
  choose c h using he
  let C := ∑ a : Codes, c a
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => (h a).1
  refine ⟨N,C,hC,?_⟩
  intro K f p hp F z hz
  let a : Codes := (⟨p,hp⟩,F)
  let S := (Finset.range (N+1)).sup (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
  have hc : c a ≤ C := Finset.single_le_sum (fun j _ => (h j).1) (Finset.mem_univ a)
  have hS : 0 ≤ S f := apply_nonneg _ _
  apply rect_forest_remainder_product_bound_infty _ (physical_forest_stages_distinct F g) _
    (forest_pullback_smooth_infty p hp F A f f.contDiff) _ (mul_nonneg hC hS) _ z hz
  intro y hy
  exact ((h a).2 K f y hy).trans (mul_le_mul_of_nonneg_right hc hS)

end V8Seminorm


section V8Chart
open Set MeasureTheory TopologicalSpace
open scoped Distributions
variable {n D : ℕ}

theorem forest_corrected_test_seminorm_gain {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/r) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Compacts (PhaseConfig n D))
      (f : 𝓓_{K}(PhaseConfig n D, ℝ)) p b X, X ∈ phasePhysicalChart r L p b →
      |forestCorrectedTest p b r A (componentRequiredGain edges src dst weight D) f X| ≤
        (C * ((Finset.range (N+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f) *
        r^(∑ k ∈ Finset.range (Finset.univ.sup b), codedTaylorGain edges src dst weight D p b k) := by
  classical
  let g := componentRequiredGain edges src dst weight D
  obtain ⟨N,C,hC,hbound⟩ := all_forest_parameter_seminorm_gain n D A g
  refine ⟨N,C,hC,?_⟩
  intro K f p b X hX
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  have hp : ∀ i, p i ≤ i := by
    intro i; rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  let z := forestParameterPoint p b M r A X
  have hz := forest_parameter_point_mem_cube r L A hr hr1.le hA hAb p b M X hX
  have H := hbound K f p hp F z hz
  rw [physical_forest_stage_gain_product] at H
  have he : (∏ B ∈ F, (z (Sum.inl B))^(g B)) =
      r^(∑ k ∈ Finset.range M, codedTaylorGain edges src dst weight D p b k) := by
    have he' : (∏ B ∈ F, (z (Sum.inl B))^(g B)) =
        ∏ B ∈ F, r^(forestLifetime p b M B * g B) := by
      apply Finset.prod_congr rfl
      intro B hB
      change (r^(forestLifetime p b M B))^(g B) = _
      rw [pow_mul]
    rw [he', Finset.prod_pow_eq_pow_sum]
    exact congrArg (fun k : ℕ => r^k)
      (forest_gain_exact edges src dst weight r L hr hr1 p b X hX hNL).symm
  rw [he, Real.norm_eq_abs] at H
  simpa [forestCorrectedTest,hp,M,F,z,g] using H

variable {ι : Type*}
abbrev PhaseCode (n : ℕ) := (Fin n → Fin n) × (Fin n → ℕ)

noncomputable def correctedChartIntegral (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (f : PhaseConfig n D → ℝ) (a : PhaseCode n) : ℝ :=
  ∫ X in phasePhysicalChart r L a.1 a.2,
    phaseGraphKernel edges src dst mass dirs X *
    forestCorrectedTest a.1 a.2 r A (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X

theorem corrected_chart_integrable (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hA : 0 < A)
    (hAb : max L ((n:ℝ)/r) ≤ A) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) (a : PhaseCode n) :
    IntegrableOn (fun X => phaseGraphKernel edges src dst mass dirs X *
      forestCorrectedTest a.1 a.2 r A (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X)
      (phasePhysicalChart r L a.1 a.2) := by
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  obtain ⟨P,hP,hR⟩ := forest_corrected_test_uniform_gain_infty edges src dst (fun e => (dirs e).length+2) r L A hr hr1 hA hAb hNL f hf
  have hm := ((phase_graph_kernel_continuousOn_chart edges src dst mass dirs r L hr hr1 a.1 a.2 hNL).mul
    (forest_corrected_test_smooth_infty a.1 a.2 r A g f hf).continuous.continuousOn).aestronglyMeasurable (μ := volume)
      (phase_physical_chart_measurable r L a.1 a.2)
  exact (phase_chart_corrected_integral_bound edges src dst mass dirs r L P hr hr1 hL hP a.1 a.2 hNL
    (codedTaylorGain edges src dst (fun e => (dirs e).length+2) D a.1 a.2) (Finset.univ.sup a.2)
    (fun i => Finset.le_sup (Finset.mem_univ i)) (fun k _ => coded_taylor_gain_clearance edges src dst _ D a.1 a.2 k)
    _ (fun X hX => hR a.1 a.2 X hX) hm).1

theorem corrected_chart_integral_seminorm_bound (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hA : 0 < A)
    (hAb : max L ((n:ℝ)/r) ≤ A) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Compacts (PhaseConfig n D))
      (f : 𝓓_{K}(PhaseConfig n D, ℝ)) (a : PhaseCode n),
      ‖correctedChartIntegral edges src dst mass dirs r L A f a‖ ≤
        (C * ((Finset.range (N+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f) *
        r^(Finset.univ.sup a.2) := by
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  obtain ⟨N,C,hC,hR⟩ := forest_corrected_test_seminorm_gain (D := D) edges src dst (fun e => (dirs e).length+2) r L A hr hr1 hA hAb hNL
  let B := ((2*max L (n:ℝ))^n)^D * phaseGraphConstant edges dirs / r^(D*n)
  have hB : 0 ≤ B := by dsimp [B]; have := phase_graph_constant_nonnegative edges dirs; positivity
  refine ⟨N,B*C,mul_nonneg hB hC,?_⟩
  intro K f a
  let S := (Finset.range (N+1)).sup (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
  let P := C*S f
  have hP : 0 ≤ P := mul_nonneg hC (apply_nonneg _ _)
  have hm := ((phase_graph_kernel_continuousOn_chart edges src dst mass dirs r L hr hr1 a.1 a.2 hNL).mul
    (forest_corrected_test_smooth_infty a.1 a.2 r A g f f.contDiff).continuous.continuousOn).aestronglyMeasurable (μ := volume)
      (phase_physical_chart_measurable r L a.1 a.2)
  have H := (phase_chart_corrected_integral_bound edges src dst mass dirs r L P hr hr1 hL hP a.1 a.2 hNL
    (codedTaylorGain edges src dst (fun e => (dirs e).length+2) D a.1 a.2) (Finset.univ.sup a.2)
    (fun i => Finset.le_sup (Finset.mem_univ i)) (fun k _ => coded_taylor_gain_clearance edges src dst _ D a.1 a.2 k)
    _ (fun X hX => hR K f a.1 a.2 X hX) hm).2
  unfold correctedChartIntegral
  convert H using 1
  dsimp [B,P,S]
  ring

end V8Chart


section V8Linear
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rect_partialN_add (i : I) (m : ℕ) (f g : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    rectPartialN i m (f+g) = rectPartialN i m f + rectPartialN i m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rectPartialN,ih,rectPartialN,rectPartialN]
    funext x
    unfold rectPartial
    rw [fderiv_add ((rect_partialN_smooth_infty i m f hf).differentiable (by simp) x)
      ((rect_partialN_smooth_infty i m g hg).differentiable (by simp) x)]
    rfl

theorem rect_partialN_smul (i : I) (m : ℕ) (c : ℝ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    rectPartialN i m (c • f) = c • rectPartialN i m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rectPartialN,ih,rectPartialN]
    funext x
    unfold rectPartial
    rw [fderiv_const_smul ((rect_partialN_smooth_infty i m f hf).differentiable (by simp) x) c]
    rfl

theorem rect_jet_add (i : I) (w : ℕ) (f g : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    rectJet i w (f+g) = rectJet i w f + rectJet i w g := by
  funext x
  simp only [rectJet,rect_partialN_add i _ f g hf hg,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem rect_jet_smul (i : I) (w : ℕ) (c : ℝ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    rectJet i w (c • f) = c • rectJet i w f := by
  funext x
  simp only [rectJet,rect_partialN_smul i _ c f hf,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem rect_forest_add (s : List (I × ℕ)) (f g : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    rectForestRemainder s (f+g) = rectForestRemainder s f + rectForestRemainder s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    simp only [rectForestRemainder,ih]
    funext x
    simp only [rectRemainder,rect_jet_add i w _ _
      (rect_forest_remainder_smooth_infty s f hf) (rect_forest_remainder_smooth_infty s g hg),Pi.add_apply]
    ring

theorem rect_forest_smul (s : List (I × ℕ)) (c : ℝ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    rectForestRemainder s (c • f) = c • rectForestRemainder s f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    simp only [rectForestRemainder,ih]
    funext x
    simp only [rectRemainder,rect_jet_smul i w c _ (rect_forest_remainder_smooth_infty s f hf),
      Pi.smul_apply,smul_eq_mul]
    ring

variable {n D : ℕ}

theorem forest_corrected_test_add (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r A : ℝ) (g : Finset (Fin n) → ℕ) (f h : PhaseConfig n D → ℝ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    forestCorrectedTest p b r A g (f+h) = forestCorrectedTest p b r A g f + forestCorrectedTest p b r A g h := by
  classical
  by_cases hp : ∀ i, p i ≤ i
  · unfold forestCorrectedTest
    simp only [dif_pos hp]
    funext x
    rw [show forestPullback p hp (persistentForest p b (Finset.univ.sup b)) A (f+h) =
      forestPullback p hp (persistentForest p b (Finset.univ.sup b)) A f +
      forestPullback p hp (persistentForest p b (Finset.univ.sup b)) A h by rfl,
      rect_forest_add _ _ _ (forest_pullback_smooth_infty p hp _ A f hf) (forest_pullback_smooth_infty p hp _ A h hh)]
    rfl
  · funext x
    simp [forestCorrectedTest,hp]

theorem forest_corrected_test_smul (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r A c : ℝ) (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    forestCorrectedTest p b r A g (c • f) = c • forestCorrectedTest p b r A g f := by
  classical
  by_cases hp : ∀ i, p i ≤ i
  · unfold forestCorrectedTest
    simp only [dif_pos hp]
    funext x
    rw [show forestPullback p hp (persistentForest p b (Finset.univ.sup b)) A (c • f) =
      c • forestPullback p hp (persistentForest p b (Finset.univ.sup b)) A f by rfl,
      rect_forest_smul _ c _ (forest_pullback_smooth_infty p hp _ A f hf)]
    rfl
  · funext x
    simp [forestCorrectedTest,hp]

end V8Linear


section V8Distribution
open Set MeasureTheory TopologicalSpace Filter
open scoped Distributions Topology
open Function
variable {n D : ℕ} {ι : Type*}

theorem phase_graph_kernel_continuousOn_regular (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ContinuousOn (phaseGraphKernel edges src dst mass dirs) (phaseRegularLocus n D) := by
  unfold phaseGraphKernel
  apply continuousOn_finsetProd
  intro e he
  have hc : Continuous (fun X : PhaseConfig n D => phaseEuclideanDisplacement X (src e) (dst e)) := by
    unfold phaseEuclideanDisplacement
    apply (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
    unfold vertexCoordinates
    fun_prop
  apply (spatial_mixed_derivative_continuousOn (mass e) (dirs e)).comp hc.continuousOn
  intro X hX
  change phaseEuclideanDisplacement X (src e) (dst e) ≠ 0
  intro hz
  have hdist := phase_euclidean_dominates X (src e) (dst e)
  rw [hz,norm_zero] at hdist
  exact hNL e he (hX (dist_eq_zero.mp (le_antisymm hdist dist_nonneg)))

theorem phase_graph_off_diagonal_integrable (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : Continuous f) (hcomp : HasCompactSupport f)
    (hs : tsupport f ⊆ phaseRegularLocus n D) :
    Integrable (fun X => phaseGraphKernel edges src dst mass dirs X * f X) := by
  have hc : Continuous (fun X => phaseGraphKernel edges src dst mass dirs X * f X) := by
    apply continuous_iff_continuousAt.mpr
    intro X
    by_cases hx : X ∈ phaseRegularLocus n D
    · exact ((phase_graph_kernel_continuousOn_regular edges src dst mass dirs hNL).continuousAt
        ((phase_regular_locus_open n D).mem_nhds hx)).mul hf.continuousAt
    · have hnot : X ∉ tsupport f := fun h => hx (hs h)
      have hm : (tsupport f)ᶜ ∈ 𝓝 X := (isClosed_closure : IsClosed (tsupport f)).isOpen_compl.mem_nhds hnot
      have he : (fun Y => phaseGraphKernel edges src dst mass dirs Y * f Y) =ᶠ[𝓝 X] 0 := by
        filter_upwards [hm] with Y hY
        have h0 : f Y = 0 := Function.notMem_support.mp (fun h => hY (subset_closure h))
        simp [h0]
      exact continuousAt_const.congr he.symm
  exact hc.integrable_of_hasCompactSupport hcomp.mul_left

theorem corrected_chart_integral_add (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hA : 0 < A)
    (hAb : max L ((n:ℝ)/r) ≤ A) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f h : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (a : PhaseCode n) :
    correctedChartIntegral edges src dst mass dirs r L A (f+h) a =
      correctedChartIntegral edges src dst mass dirs r L A f a + correctedChartIntegral edges src dst mass dirs r L A h a := by
  unfold correctedChartIntegral
  rw [forest_corrected_test_add _ _ _ _ _ f h hf hh]
  simp only [Pi.add_apply, mul_add]
  exact integral_add (corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f hf a)
    (corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL h hh a)

theorem corrected_chart_integral_smul (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A c : ℝ) (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) (a : PhaseCode n) :
    correctedChartIntegral edges src dst mass dirs r L A (c • f) a =
      c * correctedChartIntegral edges src dst mass dirs r L A f a := by
  unfold correctedChartIntegral
  rw [forest_corrected_test_smul _ _ _ _ c _ f hf]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (phaseGraphKernel edges src dst mass dirs _)]
  exact integral_const_mul c _

/-- No chart overlap ambiguity: distinct codes are disjoint and every
bounded regular configuration is covered. On an off-diagonal supported test
the uncorrected globally integrable function is reconstructed by the series. -/
theorem corrected_chart_series_off_diagonal (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hA : 0 < A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f)
    (hs : tsupport f ⊆ phaseRegularLocus n D)
    (hbound : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) :
    (∑' a, correctedChartIntegral edges src dst mass dirs r L A f a) =
      ∫ X, phaseGraphKernel edges src dst mass dirs X * f X := by
  let S : PhaseCode n → Set (PhaseConfig n D) := fun a => phasePhysicalChart r L a.1 a.2
  let U := ⋃ a, S a
  let H : PhaseConfig n D → ℝ := fun X => phaseGraphKernel edges src dst mass dirs X * f X
  have hi : Integrable H := phase_graph_off_diagonal_integrable edges src dst mass dirs hNL f hf.continuous hcomp hs
  have hm : ∀ a, MeasurableSet (S a) := fun a => phase_physical_chart_measurable r L a.1 a.2
  have hd : Pairwise (Disjoint on S) := by
    intro a b hab
    exact phase_physical_charts_disjoint r L hr hr1 a.1 b.1 a.2 b.2 hab
  have hc : ∀ X ∈ tsupport f, X ∈ U := by
    intro X hX
    obtain ⟨p,b,_,hm⟩ := phase_physical_chart_cover X (hs hX) r L hr hr1 (hbound X hX)
    exact Set.mem_iUnion.mpr ⟨(p,b),hm⟩
  have he : ∀ a, correctedChartIntegral edges src dst mass dirs r L A f a = ∫ X in S a, H X := by
    intro a
    unfold correctedChartIntegral
    apply setIntegral_congr_fun (hm a)
    intro X hX
    change phaseGraphKernel edges src dst mass dirs X *
      forestCorrectedTest a.1 a.2 r A (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X = H X
    rw [forest_corrected_test_off_diagonal r L A hr hr1 hA a.1 a.2 X hX _ f hf hs] <;> rfl
  simp_rw [he]
  rw [← integral_iUnion hm hd hi.integrableOn]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  have hz : f X = 0 := Function.notMem_support.mp (fun h => hX (hc X (subset_closure h)))
  simp [H,hz]

/-- Actual continuous distribution, not a conditional construction:
the compact-support seminorm bound, linearity, convergence and
regular-region agreement are consequences of the concrete forest operators. -/
theorem forest_renormalized_distribution {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T : 𝓓'(Ω, ℝ), (∀ f : 𝓓(Ω, ℝ),
      Summable (fun a => ‖correctedChartIntegral edges src dst mass dirs (q^n) L A f a‖) ∧
      T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) ∧
      (∀ f : 𝓓(Ω, ℝ), tsupport f ⊆ phaseRegularLocus n D →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X) := by
  classical
  let r := q^n
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let V (f : PhaseConfig n D → ℝ) := correctedChartIntegral edges src dst mass dirs r L A f
  let total (f : 𝓓(Ω, ℝ)) : ℝ := ∑' a, V f a
  have hsum : ∀ f : 𝓓(Ω, ℝ), Summable (fun a => ‖V f a‖) := by
    intro f
    simpa [V,r,correctedChartIntegral,Real.norm_eq_abs] using
      forest_corrected_graph_chart_series_infty edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f f.contDiff
  have hadd : ∀ f g : 𝓓(Ω, ℝ), total (f+g) = total f + total g := by
    intro f g
    have he : ∀ a, V (f+g : 𝓓(Ω, ℝ)) a = V f a + V g a := fun a =>
      corrected_chart_integral_add edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f g f.contDiff g.contDiff a
    simp only [total,he]
    exact (hsum f).of_norm.tsum_add (hsum g).of_norm
  have hsmul : ∀ c : ℝ, ∀ f : 𝓓(Ω, ℝ), total (c • f) = c • total f := by
    intro c f
    have he : ∀ a, V (c • f : 𝓓(Ω, ℝ)) a = c * V f a := fun a =>
      corrected_chart_integral_smul edges src dst mass dirs r L A c f f.contDiff a
    simp only [total,he,smul_eq_mul,tsum_mul_left]
  obtain ⟨N,C,hC,hseminorm⟩ := corrected_chart_integral_seminorm_bound edges src dst mass dirs r L A hr hr1 hL hA hAb hNL
  let G : PhaseCode n → ℝ := fun a => r^(Finset.univ.sup a.2)
  have hG : Summable G := by
    apply (summable_prod_of_nonneg (fun _ => pow_nonneg hr.le _)).2
    exact ⟨fun _ => depth_vector_max_geometric q hq.le hq1 n,(hasSum_fintype _).summable⟩
  have hGpos : 0 ≤ ∑' a, G a := tsum_nonneg (fun _ => pow_nonneg hr.le _)
  have hcont : ∀ (K : Compacts (PhaseConfig n D)) (hK : (K : Set (PhaseConfig n D)) ⊆ Ω),
      Continuous (total ∘ TestFunction.ofSupportedIn hK) := by
    intro K hK
    let S := (Finset.range (N+1)).sup (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
    let B : 𝓓_{K}(PhaseConfig n D, ℝ) →L[ℝ] ℝ :=
      ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ (total ∘ TestFunction.ofSupportedIn hK)
        (by
          intro f g
          change total (TestFunction.ofSupportedInCLM ℝ hK (f+g)) =
            total (TestFunction.ofSupportedInCLM ℝ hK f) + total (TestFunction.ofSupportedInCLM ℝ hK g)
          rw [map_add,hadd])
        (by
          intro c f
          change total (TestFunction.ofSupportedInCLM ℝ hK (c • f)) =
            c • total (TestFunction.ofSupportedInCLM ℝ hK f)
          rw [map_smul,hsmul])
        (by
          refine ⟨Finset.range (N+1),C*(∑' a, G a),mul_nonneg hC hGpos,?_⟩
          intro f
          have hs := hsum (TestFunction.ofSupportedIn hK f)
          change ‖∑' a, V f a‖ ≤ (C*(∑' a, G a))*S f
          have hb : ∀ a, ‖V f a‖ ≤ (C*S f)*G a := fun a => hseminorm K f a
          have ht := Summable.tsum_le_tsum hb hs (hG.mul_left (C*S f))
          calc
            _ ≤ ∑' a, ‖V f a‖ := norm_tsum_le_tsum_norm hs
            _ ≤ ∑' a, (C*S f)*G a := ht
            _ = _ := by rw [tsum_mul_left]; ring)
    exact B.continuous
  let T : 𝓓'(Ω, ℝ) := TestFunction.mkCLM ℝ total hadd hsmul hcont
  refine ⟨T,fun f => ⟨hsum f,rfl⟩,?_⟩
  intro f hs hb
  exact corrected_chart_series_off_diagonal edges src dst mass dirs r L A hr hr1 hA hNL f f.contDiff f.hasCompactSupport hs hb

end V8Distribution


section V8Local
open Set MeasureTheory TopologicalSpace
open scoped Distributions
variable {n D : ℕ} {ι : Type*}

theorem vertex_coordinate_norm_le (X : PhaseConfig n D) (i : Fin n) :
    ‖vertexCoordinates X i‖ ≤ ‖X‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr
  intro d
  exact (norm_le_pi_norm (X d) i).trans (norm_le_pi_norm X d)

/-- A collision-regular distribution extension on the open bounded
configuration ball: every compactly supported regular test in the ball
has the original integral, with no test-specific coverage hypothesis. -/
theorem forest_renormalized_bounded_ball {ι : Type*}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 < L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T : 𝓓'(⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩, ℝ),
      (∀ f : 𝓓(⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩, ℝ), T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) ∧
      (∀ f : 𝓓(⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩, ℝ), tsupport f ⊆ phaseRegularLocus n D →
        T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X) := by
  let Ω : Opens (PhaseConfig n D) := ⟨Metric.ball 0 L,Metric.isOpen_ball⟩
  obtain ⟨T,hT,hreg⟩ := forest_renormalized_distribution (Ω := Ω) edges src dst mass dirs q L A hq hq1 hn hL.le hA hAb hNL
  refine ⟨T,fun f => (hT f).2,?_⟩
  intro f hs
  apply hreg f hs
  intro X hX i
  have hmem : X ∈ Metric.ball (0 : PhaseConfig n D) L := f.tsupport_subset hX
  have hnorm : ‖X‖ < L := by simpa [Metric.mem_ball,dist_zero_right] using hmem
  exact (vertex_coordinate_norm_le X i).trans hnorm.le

end V8Local



section V9Fiber
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Match every active scale coordinate while holding each passive
coordinate at its own specified reference value. -/
def rectMatch (J : Set I) (z z' x y : I → ℝ) : Prop :=
  (∀ i ∈ J, x i = y i) ∧ (∀ i ∉ J, x i = z i ∧ y i = z' i)

theorem rect_match_update (J : Set I) (z z' x y : I → ℝ)
    (hm : rectMatch J z z' x y) (i : I) (hi : i ∈ J) (t : ℝ) :
    rectMatch J z z' (Function.update x i t) (Function.update y i t) := by
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j
      simp
    · simpa [Function.update_of_ne h] using hm.1 j hj
  · intro j hj
    have h : j ≠ i := fun h => hj (h ▸ hi)
    simpa [Function.update_of_ne h] using hm.2 j hj

theorem rect_jet_match (J : Set I) (z z' : I → ℝ) (i : I) (hi : i ∈ J)
    (w : ℕ) (f g : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x y, rectMatch J z z' x y → f x = g y)
    (x y : I → ℝ) (hm : rectMatch J z z' x y) :
    rectJet i w f x = rectJet i w g y := by
  have hs : (fun t : ℝ => f (Function.update x i t)) =
      (fun t : ℝ => g (Function.update y i t)) := by
    funext t
    exact he _ _ (rect_match_update J z z' x y hm i hi t)
  unfold rectJet
  apply Finset.sum_congr rfl
  intro k hk
  have hd := congrFun (congrArg (iteratedDeriv k) hs) 0
  rw [rect_slice_iterated_deriv_infty i k f hf x,
    rect_slice_iterated_deriv_infty i k g hg y] at hd
  change rectPartialN i k f (Function.update x i 0) = rectPartialN i k g (Function.update y i 0) at hd
  rw [hm.1 i hi, hd]

/-- All original Taylor subtractions act only on their selected fiber;
neither the passive coordinates nor any other contributors are removed. -/
theorem rect_forest_match (J : Set I) (z z' : I → ℝ) (s : List (I × ℕ))
    (hs : ∀ a ∈ s, a.1 ∈ J) (f g : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x y, rectMatch J z z' x y → f x = g y)
    (x y : I → ℝ) (hm : rectMatch J z z' x y) :
    rectForestRemainder s f x = rectForestRemainder s g y := by
  induction s generalizing x y with
  | nil => exact he x y hm
  | cons a s ih =>
    have hi := hs a (List.mem_cons_self)
    have htail : ∀ x y, rectMatch J z z' x y →
        rectForestRemainder s f x = rectForestRemainder s g y :=
      fun x y hm => ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) x y hm
    rcases a with ⟨i,w⟩
    simp only [rectForestRemainder, rectRemainder]
    rw [htail x y hm, rect_jet_match J z z' i hi w _ _
      (rect_forest_remainder_smooth_infty s f hf)
      (rect_forest_remainder_smooth_infty s g hg) htail x y hm]

theorem rect_forest_zero (s : List (I × ℕ)) :
    rectForestRemainder s (0 : (I → ℝ) → ℝ) = 0 := by
  simpa using rect_forest_smul s 0 (0 : (I → ℝ) → ℝ) contDiff_const

end V9Fiber

section V9Physical
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ}

def forestActiveScales (n D : ℕ) : Set (ForestParameter n D) := Set.range Sum.inl

theorem physical_forest_stages_active (F : Finset (Finset (Fin n))) (g : Finset (Fin n) → ℕ)
    (a : ForestParameter n D × ℕ) (ha : a ∈ physicalForestStages F g) :
    a.1 ∈ forestActiveScales n D := by
  unfold physicalForestStages at ha
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
  exact ⟨B,rfl⟩

theorem forest_parameter_normalization_decode (p : Fin n → Fin n) (b : Fin n → ℕ)
    (M : ℕ) (r A : ℝ) (hA : A ≠ 0) (X : PhaseConfig n D) (d : Fin D) (i : Fin n) :
    A*(2*forestParameterPoint p b M r A X (Sum.inr (d,i))-1) =
      forestNormalizedCoordinates p b r X d i := by
  change A*(2*((forestNormalizedCoordinates p b r X d i/A+1)/2)-1) = _
  field_simp
  <;> ring

theorem forest_corrected_test_normalization_independent
    (p : Fin n → Fin n) (b : Fin n → ℕ) (r A A' : ℝ) (hA : A ≠ 0) (hA' : A' ≠ 0)
    (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (X : PhaseConfig n D) :
    forestCorrectedTest p b r A g f X = forestCorrectedTest p b r A' g f X := by
  classical
  unfold forestCorrectedTest
  split
  next hp =>
    let M := Finset.univ.sup b
    let F := persistentForest p b M
    let z := forestParameterPoint p b M r A X
    let z' := forestParameterPoint p b M r A' X
    change rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f) z =
      rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A' f) z'
    apply rect_forest_match (forestActiveScales n D) z z' _ (physical_forest_stages_active F g)
      _ _ (forest_pullback_smooth_infty p hp F A f hf) (forest_pullback_smooth_infty p hp F A' f hf)
    · intro x y hm
      have hl : (fun B : Finset (Fin n) => x (Sum.inl B)) = fun B => y (Sum.inl B) := by
        funext B
        exact hm.1 _ ⟨B,rfl⟩
      have hr : (fun d i => A*(2*x (Sum.inr (d,i))-1)) =
          (fun (d : Fin D) (i : Fin n) => A'*(2*y (Sum.inr (d,i))-1)) := by
        funext d i
        have hh := hm.2 (Sum.inr (d,i)) (by simp [forestActiveScales])
        rw [hh.1,hh.2]
        exact (forest_parameter_normalization_decode p b M r A hA X d i).trans
          (forest_parameter_normalization_decode p b M r A' hA' X d i).symm
      unfold forestPullback
      rw [hl,hr]
    · constructor
      · rintro _ ⟨B,rfl⟩
        rfl
      · intro i hi
        exact ⟨rfl,rfl⟩
  next hp => simp [hp]

end V9Physical

section V9Cutoff
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}

theorem forest_scale_factor_root (p : Fin n → Fin n) (F : Finset (Finset (Fin n)))
    (t : Finset (Fin n) → ℝ) (i : Fin n) (hi : p i = i) :
    forestScaleFactor p F t i = 1 := by
  classical
  simp [forestScaleFactor,forestActs,hi]

theorem forest_parameter_map_preserves_root (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (b : Fin n → ℕ) (F : Finset (Finset (Fin n))) (M : ℕ) (r A : ℝ) (hA : A ≠ 0)
    (X : PhaseConfig n D) (x : ForestParameter n D → ℝ) (i : Fin n)
    (hi : p i = i) (hb : b i = 0)
    (hx : ∀ di : Fin D × Fin n, x (Sum.inr di) = forestParameterPoint p b M r A X (Sum.inr di)) :
    vertexCoordinates (forestParameterMap p hp F A x) i = vertexCoordinates X i := by
  funext d
  change forestParameterMap p hp F A x d i = X d i
  have h := forest_apply_exact_parent_coordinates p hp F (fun B => x (Sum.inl B))
    (fun d i => A*(2*x (Sum.inr (d,i))-1)) d i
  rw [forest_scale_factor_root p F _ i hi,one_mul,hx (d,i),
    forest_parameter_normalization_decode p b M r A hA X d i] at h
  simpa [forestParameterMap,phaseCoordinateDisplacement,parentDisplacement,
    forestNormalizedCoordinates,hi,hb] using h

theorem forest_corrected_test_root_outside_support
    (p : Fin n → Fin n) (b : Fin n → ℕ) (r A L : ℝ) (hA : A ≠ 0)
    (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L)
    (X : PhaseConfig n D) (i : Fin n) (hi : p i = i) (hb : b i = 0)
    (hout : L < ‖vertexCoordinates X i‖) :
    forestCorrectedTest p b r A g f X = 0 := by
  classical
  unfold forestCorrectedTest
  split
  next hp =>
    let M := Finset.univ.sup b
    let F := persistentForest p b M
    let z := forestParameterPoint p b M r A X
    change rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f) z = 0
    have h := rect_forest_match (forestActiveScales n D) z z (physicalForestStages F g)
      (physical_forest_stages_active F g) (forestPullback p hp F A f)
      (0 : (ForestParameter n D → ℝ) → ℝ) (forest_pullback_smooth_infty p hp F A f hf)
      contDiff_const (by
        intro x y hm
        change f (forestParameterMap p hp F A x) = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hroot := forest_parameter_map_preserves_root p hp b F M r A hA X x i hi hb
          (fun di => (hm.2 (Sum.inr di) (by simp [forestActiveScales])).1)
        have hbound := hs _ hmem i
        rw [hroot] at hbound
        exact (not_lt_of_ge hbound) hout)
      z z (⟨fun _ _ => rfl, fun _ _ => ⟨rfl,rfl⟩⟩)
    simpa [rect_forest_zero] using h
  next hp => rfl

theorem phase_physical_chart_cutoff_mono (r L L' : ℝ) (hLL : L ≤ L')
    (p : Fin n → Fin n) (b : Fin n → ℕ) :
    phasePhysicalChart (D := D) r L p b ⊆ phasePhysicalChart r L' p b := by
  intro X hX
  change ∀ i, phaseRepresentative (vertexCoordinates X) (r^(b i)) i = i ∧
    if b i = 0 then p i = i ∧ ‖vertexCoordinates X i‖ ≤ L'
    else phaseRepresentative (vertexCoordinates X) (r^(b i-1)) i = p i ∧ p i ≠ i
  intro i
  have hh := hX i
  refine ⟨hh.1,?_⟩
  by_cases h : b i = 0
  · rw [if_pos h] at hh ⊢
    exact ⟨hh.2.1,hh.2.2.trans hLL⟩
  · simpa only [if_neg h] using hh.2

theorem phase_physical_chart_cutoff_difference (r L L' : ℝ)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : PhaseConfig n D)
    (hX : X ∈ phasePhysicalChart r L' p b \ phasePhysicalChart r L p b) :
    ∃ i, p i = i ∧ b i = 0 ∧ L < ‖vertexCoordinates X i‖ := by
  by_contra h
  apply hX.2
  intro i
  have hh := hX.1 i
  refine ⟨hh.1,?_⟩
  by_cases hb : b i = 0
  · rw [if_pos hb] at hh ⊢
    exact ⟨hh.2.1,le_of_not_gt (fun hn => h ⟨i,hh.2.1,hb,hn⟩)⟩
  · simpa only [if_neg hb] using hh.2

/-- The same fixed-scale chart gives exactly the same distributional
contribution for any larger spatial cutoff enclosing the test support. -/
theorem corrected_chart_integral_cutoff_compatible
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L L' A A' : ℝ) (hLL : L ≤ L') (hA : A ≠ 0) (hA' : A' ≠ 0)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L)
    (a : PhaseCode n) :
    correctedChartIntegral edges src dst mass dirs r L A f a =
      correctedChartIntegral edges src dst mass dirs r L' A' f a := by
  unfold correctedChartIntegral
  have he : (fun X => phaseGraphKernel edges src dst mass dirs X *
      forestCorrectedTest a.1 a.2 r A
        (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X) =
      (fun X => phaseGraphKernel edges src dst mass dirs X *
      forestCorrectedTest a.1 a.2 r A'
        (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X) := by
    funext X
    rw [forest_corrected_test_normalization_independent a.1 a.2 r A A' hA hA' _ f hf X]
  rw [he]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (phase_physical_chart_measurable r L' a.1 a.2)
    (phase_physical_chart_cutoff_mono r L L' hLL a.1 a.2)
  intro X hX
  obtain ⟨i,hi,hb,ho⟩ := phase_physical_chart_cutoff_difference r L L' a.1 a.2 X hX
  rw [forest_corrected_test_root_outside_support a.1 a.2 r A' L hA' _ f hf hs X i hi hb ho,mul_zero]

end V9Cutoff

section V9Global
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}

theorem phase_compact_vertex_bound (K : Set (PhaseConfig n D)) (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ X ∈ K, ∀ i, ‖vertexCoordinates X i‖ ≤ L := by
  obtain ⟨L,hL⟩ := (hK.image continuous_norm).bddAbove
  refine ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro X hX i
  exact (vertex_coordinate_norm_le X i).trans ((hL ⟨X,hX,rfl⟩).trans (le_max_right _ _))

/-- Even non-nested choices of enclosing radii and normalization
constants give exactly the same value in every indexed chart. -/
theorem corrected_chart_integral_enclosing_cutoffs
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L L' A A' : ℝ) (hA : A ≠ 0) (hA' : A' ≠ 0)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L)
    (hs' : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L')
    (a : PhaseCode n) :
    correctedChartIntegral edges src dst mass dirs r L A f a =
      correctedChartIntegral edges src dst mass dirs r L' A' f a := by
  rcases le_total L L' with h | h
  · exact corrected_chart_integral_cutoff_compatible edges src dst mass dirs r L L' A A' h hA hA' f hf hs a
  · exact (corrected_chart_integral_cutoff_compatible edges src dst mass dirs r L' L A' A h hA' hA f hf hs' a).symm

/-- Genuine global distribution at fixed phase ratio. Every compactly
supported smooth test can use any enclosing chart cutoff, and all
chart contributions agree individually under changes of that cutoff.
The regular-locus restriction agrees with the original graph kernel. -/
theorem forest_global_renormalized_distribution {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T : 𝓓'(Ω, ℝ),
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        Summable (fun a => ‖correctedChartIntegral edges src dst mass dirs (q^n) L A f a‖) ∧
        T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) ∧
      (∀ f : 𝓓(Ω, ℝ), tsupport f ⊆ phaseRegularLocus n D →
        T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X) := by
  classical
  let r := q^n
  let amp (L : ℝ) := max 1 (max L ((n:ℝ)/r))
  have hamp (L : ℝ) : 0 < amp L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hamb (L : ℝ) : max L ((n:ℝ)/r) ≤ amp L := le_max_right _ _
  have hex : ∀ f : 𝓓(Ω, ℝ), ∃ L : ℝ, 0 < L ∧ ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L :=
    fun f => phase_compact_vertex_bound _ f.hasCompactSupport
  let R (f : 𝓓(Ω, ℝ)) := Classical.choose (hex f)
  have hR (f : 𝓓(Ω, ℝ)) := Classical.choose_spec (hex f)
  let V (L A : ℝ) (f : 𝓓(Ω, ℝ)) :=
    correctedChartIntegral edges src dst mass dirs r L A f
  let total (f : 𝓓(Ω, ℝ)) : ℝ := ∑' a, V (R f) (amp (R f)) f a
  have heq (f : 𝓓(Ω, ℝ)) (L A : ℝ) (hA : 0 < A)
      (hs : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) :
      total f = ∑' a, V L A f a := by
    apply tsum_congr
    intro a
    exact corrected_chart_integral_enclosing_cutoffs edges src dst mass dirs r (R f) L
      (amp (R f)) A (hamp _).ne' hA.ne' f f.contDiff (hR f).2 hs a
  have hpatch (L : ℝ) (hL : 0 ≤ L) :
      ∃ T : 𝓓'(Ω, ℝ),
        (∀ f : 𝓓(Ω, ℝ), (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) → total f = T f) ∧
        (∀ f : 𝓓(Ω, ℝ), tsupport f ⊆ phaseRegularLocus n D →
          (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
          T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X) := by
    obtain ⟨T,hT,hreg⟩ := forest_renormalized_distribution (Ω := Ω) edges src dst mass dirs
      q L (amp L) hq hq1 hn hL (hamp L) (hamb L) hNL
    exact ⟨T,fun f hf => (heq f L (amp L) (hamp L) hf).trans (hT f).2.symm,hreg⟩
  have hadd (f g : 𝓓(Ω, ℝ)) : total (f+g) = total f + total g := by
    let L := max (R f) (R g)
    have hL : 0 ≤ L := (hR f).1.le.trans (le_max_left _ _)
    obtain ⟨T,hT,_⟩ := hpatch L hL
    have hf : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L :=
      fun X hX i => ((hR f).2 X hX i).trans (le_max_left _ _)
    have hg : ∀ X ∈ tsupport g, ∀ i, ‖vertexCoordinates X i‖ ≤ L :=
      fun X hX i => ((hR g).2 X hX i).trans (le_max_right _ _)
    have hfg : ∀ X ∈ tsupport (f+g : 𝓓(Ω, ℝ)), ∀ i, ‖vertexCoordinates X i‖ ≤ L := by
      intro X hX i
      rcases tsupport_add (f : PhaseConfig n D → ℝ) (g : PhaseConfig n D → ℝ) hX with h | h
      · exact hf X h i
      · exact hg X h i
    rw [hT (f+g) hfg,hT f hf,hT g hg,map_add]
  have hsmul (c : ℝ) (f : 𝓓(Ω, ℝ)) : total (c • f) = c • total f := by
    obtain ⟨T,hT,_⟩ := hpatch (R f) (hR f).1.le
    have hcf : ∀ X ∈ tsupport (c • f : 𝓓(Ω, ℝ)), ∀ i, ‖vertexCoordinates X i‖ ≤ R f :=
      fun X hX i => (hR f).2 X (tsupport_smul_subset_right (fun _ : PhaseConfig n D => c) (f : PhaseConfig n D → ℝ) hX) i
    rw [hT (c • f) hcf,hT f (hR f).2,map_smul]
  have hcont : ∀ (K : Compacts (PhaseConfig n D)) (hK : (K : Set (PhaseConfig n D)) ⊆ Ω),
      Continuous (total ∘ TestFunction.ofSupportedIn hK) := by
    intro K hK
    obtain ⟨L,hL,hb⟩ := phase_compact_vertex_bound (K : Set (PhaseConfig n D)) K.isCompact
    obtain ⟨T,hT,_⟩ := hpatch L hL.le
    have he : total ∘ TestFunction.ofSupportedIn hK = T ∘ TestFunction.ofSupportedIn hK := by
      funext f
      exact hT _ (fun X hX i => hb X (f.tsupport_subset hX) i)
    rw [he]
    exact T.continuous.comp (TestFunction.continuous_ofSupportedIn hK)
  let T : 𝓓'(Ω, ℝ) := TestFunction.mkCLM ℝ total hadd hsmul hcont
  refine ⟨T,?_,?_⟩
  · intro f L A hL hA hAb hs
    obtain ⟨U,hU,_⟩ := forest_renormalized_distribution (Ω := Ω) edges src dst mass dirs
      q L A hq hq1 hn hL hA hAb hNL
    exact ⟨(hU f).1,heq f L A hA hs⟩
  · intro f hs
    obtain ⟨U,hU,hreg⟩ := hpatch (R f) (hR f).1.le
    exact (hU f (hR f).2).trans (hreg f hs (hR f).2)

end V9Global

section V9Scheme
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}

/-- The fixed-scale global distribution is uniquely specified by its
contribution-series values on all enclosing bounded charts. -/
theorem forest_global_unique_from_chart_values {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q : ℝ)
    (T U : 𝓓'(Ω, ℝ))
    (hT : ∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
      max L ((n:ℝ)/(q^n)) ≤ A →
      (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
      T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a)
    (hU : ∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
      max L ((n:ℝ)/(q^n)) ≤ A →
      (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
      U f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) :
    T = U := by
  ext f
  obtain ⟨L,hL,hb⟩ := phase_compact_vertex_bound _ f.hasCompactSupport
  let A := max 1 (max L ((n:ℝ)/(q^n)))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAb : max L ((n:ℝ)/(q^n)) ≤ A := le_max_right _ _
  exact (hT f L A hL.le hA hAb hb).trans (hU f L A hL.le hA hAb hb).symm

/-- Different phase ratios can have different local counterterms,
but the difference of their global distributions vanishes on every
test supported off the vertex collision locus. -/
theorem forest_global_phase_ratio_difference {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ),
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) ∧
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q'^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        U f = ∑' a, correctedChartIntegral edges src dst mass dirs (q'^n) L A f a) ∧
      (∀ f : 𝓓(Ω, ℝ), tsupport f ⊆ phaseRegularLocus n D → (T-U) f = 0) := by
  obtain ⟨T,hT,hreg⟩ := forest_global_renormalized_distribution (Ω := Ω)
    edges src dst mass dirs q hq hq1 hn hNL
  obtain ⟨U,hU,hreg'⟩ := forest_global_renormalized_distribution (Ω := Ω)
    edges src dst mass dirs q' hq' hq'1 hn hNL
  refine ⟨T,U,fun f L A hL hA hAb hs => (hT f L A hL hA hAb hs).2,
    fun f L A hL hA hAb hs => (hU f L A hL hA hAb hs).2,?_⟩
  intro f hf
  change T f - U f = 0
  rw [hreg f hf,hreg' f hf,sub_self]

end V9Scheme


section V10Jet
open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A finite jet vanishes as soon as the indicated finite derivatives,
rather than a whole neighborhood of the face, vanish. -/
theorem rect_jet_zero_of_finite_face_derivatives (i : I) (w : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : I → ℝ, x i = 0 → ∀ k ≤ w, iteratedFDeriv ℝ k f x = 0) :
    rectJet i w f = 0 := by
  funext x
  unfold rectJet
  apply Finset.sum_eq_zero
  intro k hk
  have h := rect_partialN_iterated_norm i k 0 f hf (Function.update x i 0)
  rw [norm_iteratedFDeriv_zero,zero_add,hz _ (by simp) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))] at h
  have h0 : rectPartialN i k f (Function.update x i 0) = 0 := norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))
  rw [h0,mul_zero]

theorem rect_forest_unchanged_of_finite_face_derivatives (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ a ∈ s, ∀ x : I → ℝ, x a.1 = 0 → ∀ k ≤ a.2,
      iteratedFDeriv ℝ k f x = 0) :
    rectForestRemainder s f = f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨i,w⟩
    rw [rectForestRemainder,ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))]
    have hJ := rect_jet_zero_of_finite_face_derivatives i w f hf (hz (i,w) (by simp))
    funext x
    simp [rectRemainder,hJ]

/-- Finite zero jets pull back under arbitrary smooth parameterizations.
There is no requirement that the test vanish in a neighborhood. -/
theorem finite_zero_jet_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ) (G : E → H) (hf : ContDiff ℝ ∞ f) (hG : ContDiff ℝ ∞ G)
    (x : E) (m : ℕ) (hz : ∀ k ≤ m, iteratedFDeriv ℝ k f (G x) = 0) :
    iteratedFDeriv ℝ m (f ∘ G) x = 0 := by
  let C : ℝ := 1 + ∑ k ∈ Finset.range (m+1), ‖iteratedFDeriv ℝ k G x‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hd : ∀ k, 1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k G x‖ ≤ C^k := by
    intro k hk hkm
    have hb : ‖iteratedFDeriv ℝ k G x‖ ≤ ∑ j ∈ Finset.range (m+1), ‖iteratedFDeriv ℝ j G x‖ :=
      Finset.single_le_sum (f := fun j : ℕ => ‖iteratedFDeriv ℝ j G x‖) (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
    calc
      _ ≤ C := by dsimp [C]; linarith
      _ = C^1 := (pow_one C).symm
      _ ≤ C^k := pow_le_pow_right₀ hC hk
  have h := norm_iteratedFDeriv_comp_le hf hG (by simp : m ≤ (∞ : WithTop ℕ∞))
    x (C := 0) (D := C) (fun k hk => by rw [hz k hk,norm_zero]) hd
  exact norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))

end V10Jet

section V10PhysicalJet
open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- The order of every individual subtraction is at most the sum of all
labeled edge weights, independently of depth, scale, or dimension. -/
theorem component_required_gain_le_total_succ (edges : Finset ι) (src dst : ι → Fin n)
    (weight : ι → ℕ) (D : ℕ) (B : Finset (Fin n)) :
    componentRequiredGain edges src dst weight D B ≤ (∑ e ∈ edges, weight e)+1 := by
  unfold componentRequiredGain
  split
  · unfold requiredScaleGain
    have hh : componentEdgeWeight edges src dst weight B ≤ ∑ e ∈ edges, weight e := by
      unfold componentEdgeWeight blockInternalEdges
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  · omega

/-- A directly computable graph-wide finite bound on the order of all
subtraction jets. Every mixed derivative list contributes its full weight. -/
def graphJetOrder (edges : Finset ι) (dirs : ι → List (EuclideanSpace ℝ (Fin D))) : ℕ :=
  ∑ e ∈ edges, ((dirs e).length+2)

/-- Finite physical jets on the union of all collision diagonals.
Order zero is included, and the entire multilinear derivative is retained. -/
def collisionJetZero (m : ℕ) (f : PhaseConfig n D → ℝ) : Prop :=
  ∀ X ∉ phaseRegularLocus n D, ∀ k ≤ m, iteratedFDeriv ℝ k f X = 0

theorem collision_jet_zero_value (m : ℕ) (f : PhaseConfig n D → ℝ)
    (hz : collisionJetZero m f) (X : PhaseConfig n D) (hX : X ∉ phaseRegularLocus n D) :
    f X = 0 := by
  have h := congrArg norm (hz X hX 0 (Nat.zero_le _))
  rw [norm_iteratedFDeriv_zero,norm_zero] at h
  exact norm_eq_zero.mp h

theorem forest_pullback_finite_face_jet_zero (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ)
    (X : PhaseConfig n D) (hX : X ∈ phasePhysicalChart r L p b)
    (M : ℕ) (B : Finset (Fin n)) (hB : B ∈ persistentForest p b M)
    (A : ℝ) (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (hzero : collisionJetZero m f)
    (z : ForestParameter n D → ℝ) (hz : z (Sum.inl B) = 0)
    (k : ℕ) (hk : k ≤ m) :
    iteratedFDeriv ℝ k (forestPullback p hp (persistentForest p b M) A f) z = 0 := by
  let G := forestParameterMap (D := D) p hp (persistentForest p b M) A
  have hG : G z ∉ phaseRegularLocus n D :=
    forest_parameter_map_face_collision r L hr hr1 p hp b X hX M B hB A z hz
  change iteratedFDeriv ℝ k (f ∘ G) z = 0
  exact finite_zero_jet_comp f G hf (forest_parameter_map_smooth p hp _ A) z k
    (fun j hj => hzero _ hG j (hj.trans hk))

/-- An actual chart correction is the identity on tests whose finite
physical collision jets are zero, even if their support meets the diagonal. -/
theorem forest_corrected_test_finite_collision_jet (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (X : PhaseConfig n D) (hX : X ∈ phasePhysicalChart r L p b)
    (g : Finset (Fin n) → ℕ) (m : ℕ) (hg : ∀ B, g B ≤ m+1)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) (hzero : collisionJetZero m f) :
    forestCorrectedTest p b r A g f X = f X := by
  classical
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  have hp : ∀ i, p i ≤ i := fun i => by rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  have hJ : rectForestRemainder (physicalForestStages (D := D) F g) (forestPullback p hp F A f) =
      forestPullback p hp F A f := by
    apply rect_forest_unchanged_of_finite_face_derivatives _ _ (forest_pullback_smooth_infty p hp F A f hf)
    intro a ha z hz k hk
    unfold physicalForestStages at ha
    obtain ⟨B,hB,he⟩ := List.mem_map.mp ha
    have hBF : B ∈ F := (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).1
    have hpos : 0 < g B := (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).2
    subst a
    have hkm : k ≤ m := by have h := hg B; dsimp at hk; omega
    exact forest_pullback_finite_face_jet_zero r L hr hr1 p hp b X hX M B hBF A f hf m hzero z hz k hkm
  unfold forestCorrectedTest
  simp only [dif_pos hp]
  change rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f)
    (forestParameterPoint p b M r A X) = _
  rw [hJ]
  exact forest_pullback_reconstructs_original r L A hr hr1 hA p hp b X hX M
    (fun i => Finset.le_sup (Finset.mem_univ i)) f

end V10PhysicalJet

section V10Norm
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions Topology
open Function
variable {n D : ℕ} {ι : Type*}

/-- The geometric estimate controls the integral of the absolute value
itself, not merely the absolute value of the signed integral. -/
theorem phase_chart_corrected_integral_norm_bound {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L P : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (gain : ℕ → ℕ) (M : ℕ) (hM : ∀ i, b i ≤ M)
    (hgain : ∀ k < M, internalEdgeWeight edges src dst (fun e => (dirs e).length+2) p b k + 1
      ≤ D*activeParentCount b k + gain k)
    (R : (Fin D → Fin n → ℝ) → ℝ)
    (hR : ∀ X ∈ phasePhysicalChart r L p b, |R X| ≤ P*r^(∑ k ∈ Finset.range M, gain k))
    (hmeas : AEStronglyMeasurable (fun X => phaseGraphKernel edges src dst mass dirs X * R X)
      (volume.restrict (phasePhysicalChart r L p b))) :
    IntegrableOn (fun X => phaseGraphKernel edges src dst mass dirs X * R X)
      (phasePhysicalChart r L p b) ∧
      (∫ X in phasePhysicalChart r L p b, ‖phaseGraphKernel edges src dst mass dirs X * R X‖) ≤
      (((2*max L (n : ℝ))^n)^D * phaseGraphConstant edges dirs * P / r^(D*n))*r^M := by
  let S := phasePhysicalChart (D := D) r L p b
  let V := D*∑ i : Fin n, (b i-1)
  let G := ∑ k ∈ Finset.range M, gain k
  let E := phaseGraphExponent edges src dst dirs p b
  let B := ((2*max L (n : ℝ))^n)^D
  let C := phaseGraphConstant edges dirs
  have hC : 0 ≤ C := phase_graph_constant_nonnegative edges dirs
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hempty : S = ∅
  · change IntegrableOn _ S ∧ (∫ X in S, ‖phaseGraphKernel edges src dst mass dirs X * R X‖) ≤ _
    rw [hempty]
    simp only [integrableOn_empty, setIntegral_empty, norm_zero, true_and]
    positivity
  have hnon : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨X,hX⟩ := hnon
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hI := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hI
  have hp : ∀ i, p i ≤ i := by
    intro i
    rw [← hparent i]
    exact phase_parent_le _ hI r hr hr1 i
  obtain ⟨hfin,hvol⟩ := chart_uniform_real_volume (D := D) r L hr.le hL p hp b
  have hpt : ∀ X ∈ S, ‖phaseGraphKernel edges src dst mass dirs X * R X‖ ≤
      C*P*r^G/r^E := by
    intro X hX
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (C/r^E)*(P*r^G) := mul_le_mul
        (phase_graph_actual_kernel_bound edges src dst mass dirs r L hr hr1 p b X hX hNL)
        (hR X hX) (abs_nonneg _) (div_nonneg hC (by positivity))
      _ = _ := by ring
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hfin⟩
  have hInt : IntegrableOn (fun X => phaseGraphKernel edges src dst mass dirs X * R X) S :=
    (integrable_const (C*P*r^G/r^E)).mono' hmeas (by
      filter_upwards [ae_restrict_mem (phase_physical_chart_measurable r L p b)] with X hX
      exact hpt X hX)
  refine ⟨hInt, ?_⟩
  have hex : E + M ≤ V + G + D*n :=
    nested_chart_exponent_clearance (D := D) edges src dst (fun e => (dirs e).length+2)
      p b M hM hNL gain hgain
  have hratio := nested_exponent_ratio_bound r hr hr1.le V G E M (D*n) hex
  change (∫ X in S, ‖phaseGraphKernel edges src dst mass dirs X * R X‖) ≤ (B*C*P/r^(D*n))*r^M
  calc
    _ = ‖∫ X in S, ‖phaseGraphKernel edges src dst mass dirs X * R X‖‖ := by
      exact (Real.norm_of_nonneg (integral_nonneg fun X => norm_nonneg _)).symm
    _ ≤ (C*P*r^G/r^E)*volume.real S := norm_setIntegral_le_of_norm_le_const hfin
      (fun X hX => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt X hX)
    _ ≤ (C*P*r^G/r^E)*(B*r^V) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = B*C*P*(r^V*r^G/r^E) := by ring
    _ ≤ B*C*P*(r^M/r^(D*n)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring


/-- All original depth vectors and parent codes contribute to the
summable L1 series. This stronger estimate prohibits cancellation from
being mistaken for absolute integrability. -/
theorem forest_corrected_graph_chart_L1_series (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) :
    Summable (fun a : PhaseCode n =>
      ∫ X in phasePhysicalChart (q^n) L a.1 a.2,
        ‖phaseGraphKernel edges src dst mass dirs X *
          forestCorrectedTest a.1 a.2 (q^n) A
            (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X‖) := by
  let r := q^n
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  obtain ⟨P,hP,hR⟩ := forest_corrected_test_uniform_gain_infty edges src dst _ r L A hr hr1 hA hAb hNL f hf
  let V (a : PhaseCode n) : ℝ := ∫ X in phasePhysicalChart r L a.1 a.2,
    ‖phaseGraphKernel edges src dst mass dirs X * forestCorrectedTest a.1 a.2 r A g f X‖
  have hnV : ∀ a, 0 ≤ V a := fun a => integral_nonneg fun _ => norm_nonneg _
  change Summable V
  have H := nested_depth_absolute_summability q
    (((2*max L (n : ℝ))^n)^D * phaseGraphConstant edges dirs * P / r^(D*n)) hq.le hq1 V (by
    intro p b
    rw [abs_of_nonneg (hnV (p,b))]
    exact (phase_chart_corrected_integral_norm_bound edges src dst mass dirs r L P hr hr1 hL hP p b hNL
      (codedTaylorGain edges src dst (fun e => (dirs e).length+2) D p b) (Finset.univ.sup b)
      (fun i => Finset.le_sup (Finset.mem_univ i)) (fun k _ => coded_taylor_gain_clearance edges src dst _ D p b k)
      _ (fun X hX => hR p b X hX)
      (((phase_graph_kernel_continuousOn_chart edges src dst mass dirs r L hr hr1 p b hNL).mul
        (forest_corrected_test_smooth_infty p b r A g f hf).continuous.continuousOn).aestronglyMeasurable
        (phase_physical_chart_measurable r L p b))).2)
  simpa only [abs_of_nonneg (hnV _)] using H

/-- A finite-zero-jet test has an integrable original kernel product.
There is no requirement that its support avoid collision points. -/
theorem corrected_chart_series_finite_collision_jet (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (hzero : collisionJetZero (graphJetOrder edges dirs) f)
    (hbound : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) :
    Integrable (fun X => phaseGraphKernel edges src dst mass dirs X * f X) ∧
      (∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) =
        ∫ X, phaseGraphKernel edges src dst mass dirs X * f X := by
  let r := q^n
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  let S : PhaseCode n → Set (PhaseConfig n D) := fun a => phasePhysicalChart r L a.1 a.2
  let U := ⋃ a, S a
  let H : PhaseConfig n D → ℝ := fun X => phaseGraphKernel edges src dst mass dirs X * f X
  let R (a : PhaseCode n) (X : PhaseConfig n D) := phaseGraphKernel edges src dst mass dirs X *
    forestCorrectedTest a.1 a.2 r A g f X
  have hm : ∀ a, MeasurableSet (S a) := fun a => phase_physical_chart_measurable r L a.1 a.2
  have hd : Pairwise (Disjoint on S) := fun a b hab => phase_physical_charts_disjoint r L hr hr1 a.1 b.1 a.2 b.2 hab
  have hpt : ∀ a X, X ∈ S a → R a X = H X := by
    intro a X hX
    change phaseGraphKernel edges src dst mass dirs X * forestCorrectedTest a.1 a.2 r A g f X = H X
    rw [forest_corrected_test_finite_collision_jet r L A hr hr1 hA a.1 a.2 X hX g (graphJetOrder edges dirs)
      (fun B => component_required_gain_le_total_succ edges src dst _ D B) f hf hzero]
  have hi : ∀ a, IntegrableOn H (S a) := by
    intro a
    apply (corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f hf a).congr
    filter_upwards [ae_restrict_mem (hm a)] with X hX
    exact hpt a X hX
  have hnormeq : ∀ a, (∫ X in S a, ‖R a X‖) = ∫ X in S a, ‖H X‖ := by
    intro a
    apply setIntegral_congr_fun (hm a)
    intro X hX
    change ‖R a X‖ = ‖H X‖
    rw [hpt a X hX]
  have hsum := forest_corrected_graph_chart_L1_series edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f hf
  change Summable (fun a => ∫ X in S a, ‖R a X‖) at hsum
  simp_rw [hnormeq] at hsum
  have hU : IntegrableOn H U := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have hcompl : ∀ X ∉ U, H X = 0 := by
    intro X hX
    by_cases hreg : X ∈ phaseRegularLocus n D
    · have hnot : X ∉ tsupport f := by
        intro hmem
        obtain ⟨p,b,_,hC⟩ := phase_physical_chart_cover X hreg r L hr hr1 (hbound X hmem)
        exact hX (Set.mem_iUnion.mpr ⟨(p,b),hC⟩)
      simp [H,image_eq_zero_of_notMem_tsupport hnot]
    · simp [H,collision_jet_zero_value _ f hzero X hreg]
  have hInd : U.indicator H = H := by
    funext X
    by_cases hX : X ∈ U
    · exact indicator_of_mem hX _
    · rw [indicator_of_notMem hX,hcompl X hX]
  have hglobal : Integrable H := by
    rw [← hInd]
    exact (integrable_indicator_iff (MeasurableSet.iUnion hm)).2 hU
  refine ⟨hglobal,?_⟩
  have he : ∀ a, correctedChartIntegral edges src dst mass dirs r L A f a = ∫ X in S a, H X :=
    fun a => setIntegral_congr_fun (hm a) (hpt a)
  change (∑' a, correctedChartIntegral edges src dst mass dirs r L A f a) = ∫ X, H X
  simp_rw [he]
  rw [← integral_iUnion hm hd hU]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hcompl

end V10Norm

section V10Global
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}

/-- The difference of the two actual, globally chart-prescribed phase
extensions kills the kernel of the concrete finite collision jet map. -/
theorem forest_global_scheme_finite_jet_zero {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ),
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) ∧
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q'^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        U f = ∑' a, correctedChartIntegral edges src dst mass dirs (q'^n) L A f a) ∧
      (∀ f : 𝓓(Ω, ℝ), collisionJetZero (graphJetOrder edges dirs) f →
        Integrable (fun X => phaseGraphKernel edges src dst mass dirs X * f X) ∧
        T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X ∧
        U f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X ∧
        (T-U) f = 0) := by
  obtain ⟨T,hT,hreg⟩ := forest_global_renormalized_distribution (Ω := Ω)
    edges src dst mass dirs q hq hq1 hn hNL
  obtain ⟨U,hU,hreg'⟩ := forest_global_renormalized_distribution (Ω := Ω)
    edges src dst mass dirs q' hq' hq'1 hn hNL
  refine ⟨T,U,fun f L A hL hA hAb hs => (hT f L A hL hA hAb hs).2,
    fun f L A hL hA hAb hs => (hU f L A hL hA hAb hs).2,?_⟩
  intro f hf
  obtain ⟨L,hL,hb⟩ := phase_compact_vertex_bound _ f.hasCompactSupport
  let A := max 1 (max L ((n:ℝ)/(q^n)))
  let A' := max 1 (max L ((n:ℝ)/(q'^n)))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA' : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAb : max L ((n:ℝ)/(q^n)) ≤ A := le_max_right _ _
  have hAb' : max L ((n:ℝ)/(q'^n)) ≤ A' := le_max_right _ _
  have H := corrected_chart_series_finite_collision_jet edges src dst mass dirs q L A hq hq1 hn hL.le hA hAb hNL f f.contDiff hf hb
  have H' := corrected_chart_series_finite_collision_jet edges src dst mass dirs q' L A' hq' hq'1 hn hL.le hA' hAb' hNL f f.contDiff hf hb
  have ht := (hT f L A hL.le hA hAb hb).2.trans H.2
  have hu := (hU f L A' hL.le hA' hAb' hb).2.trans H'.2
  refine ⟨H.1,ht,hu,?_⟩
  change T f - U f = 0
  rw [ht,hu,sub_self]

/-- Retain every ordered pair of distinct vertices, including duplicate
geometric loci: no pair labels are collapsed in this jet ledger. -/
abbrev CollisionPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

abbrev PairDiagonal (n D : ℕ) (ij : CollisionPair n) :=
  {X : PhaseConfig n D // vertexCoordinates X ij.val.1 = vertexCoordinates X ij.val.2}

abbrev CollisionJetSpace (n D m : ℕ) :=
  ∀ (ij : CollisionPair n) (_ : PairDiagonal n D ij) (k : Fin (m+1)),
    ContinuousMultilinearMap ℝ (fun _ : Fin (k:ℕ) => PhaseConfig n D) ℝ

/-- The actual finite-order physical jet ledger on all pair diagonals.
The image retains compatibility of intersecting diagonal restrictions. -/
noncomputable def collisionJetMap (Ω : Opens (PhaseConfig n D)) (m : ℕ) :
    𝓓(Ω, ℝ) →ₗ[ℝ] CollisionJetSpace n D m where
  toFun f ij X k := iteratedFDeriv ℝ (k:ℕ) f X.val
  map_add' f g := by
    funext ij X k
    change iteratedFDeriv ℝ (k:ℕ) ((f : PhaseConfig n D → ℝ)+(g : PhaseConfig n D → ℝ)) X.val =
      iteratedFDeriv ℝ (k:ℕ) f X.val + iteratedFDeriv ℝ (k:ℕ) g X.val
    exact iteratedFDeriv_add_apply (f.contDiff.of_le (by simp)).contDiffAt (g.contDiff.of_le (by simp)).contDiffAt
  map_smul' c f := by
    funext ij X k
    change iteratedFDeriv ℝ (k:ℕ) (c • (f : PhaseConfig n D → ℝ)) X.val =
      c • iteratedFDeriv ℝ (k:ℕ) f X.val
    exact iteratedFDeriv_const_smul_apply (f.contDiff.of_le (by simp)).contDiffAt

theorem collision_jet_map_zero_iff {Ω : Opens (PhaseConfig n D)} (m : ℕ)
    (f : 𝓓(Ω, ℝ)) :
    collisionJetMap Ω m f = 0 ↔ collisionJetZero m f := by
  constructor
  · intro h X hX k hk
    change ¬ Function.Injective (vertexCoordinates X) at hX
    rw [Function.Injective] at hX
    push_neg at hX
    obtain ⟨i,j,hij,hne⟩ := hX
    let ij : CollisionPair n := ⟨(i,j),hne⟩
    let Y : PairDiagonal n D ij := ⟨X,hij⟩
    have hh := congrFun (congrFun (congrFun h ij) Y) (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (m+1))
    exact hh
  · intro h
    funext ij X k
    have hX : X.val ∉ phaseRegularLocus n D := fun hreg => ij.property (hreg X.property)
    exact h X.val hX k (Nat.le_of_lt_succ k.isLt)

/-- Actual local-counterterm functional on the *realizable* jet range,
not an assumed extension to arbitrary, incompatible diagonal data. -/
theorem collision_jet_range_factorization {Ω : Opens (PhaseConfig n D)} (m : ℕ)
    (V : 𝓓'(Ω, ℝ)) (hzero : ∀ f : 𝓓(Ω, ℝ), collisionJetZero m f → V f = 0) :
    ∃ P : (LinearMap.range (collisionJetMap Ω m)) →ₗ[ℝ] ℝ,
      ∀ f : 𝓓(Ω, ℝ), P ((collisionJetMap Ω m).rangeRestrict f) = V f := by
  let J := collisionJetMap Ω m
  have hk : LinearMap.ker J ≤ LinearMap.ker V.toLinearMap := by
    intro f hf
    exact hzero f ((collision_jet_map_zero_iff m f).mp hf)
  let P := ((LinearMap.ker J).liftQ V.toLinearMap hk).comp J.quotKerEquivRange.symm.toLinearMap
  refine ⟨P,?_⟩
  intro f
  change ((LinearMap.ker J).liftQ V.toLinearMap hk)
      (J.quotKerEquivRange.symm (J.rangeRestrict f)) = V f
  have he : J.quotKerEquivRange.symm (J.rangeRestrict f) = (LinearMap.ker J).mkQ f :=
    J.quotKerEquivRange_symm_apply_image f (J.mem_range_self f)
  calc
    _ = ((LinearMap.ker J).liftQ V.toLinearMap hk) ((LinearMap.ker J).mkQ f) := congrArg _ he
    _ = V f := rfl

theorem collision_jet_range_factorization_unique {Ω : Opens (PhaseConfig n D)} (m : ℕ)
    (V : 𝓓'(Ω, ℝ)) (P Q : (LinearMap.range (collisionJetMap Ω m)) →ₗ[ℝ] ℝ)
    (hP : ∀ f : 𝓓(Ω, ℝ), P ((collisionJetMap Ω m).rangeRestrict f) = V f)
    (hQ : ∀ f : 𝓓(Ω, ℝ), Q ((collisionJetMap Ω m).rangeRestrict f) = V f) :
    P = Q := by
  ext a
  obtain ⟨f,hf⟩ := a.property
  have he : (collisionJetMap Ω m).rangeRestrict f = a := Subtype.ext hf
  rw [← he,hP,hQ]

end V10Global

section V10Counterterms
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}

/-- Same actual chart prescription as V9, abstracted solely to shorten
the statement of the finite-jet counterterm theorem. -/
def forestChartPrescription {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q : ℝ) (T : 𝓓'(Ω, ℝ)) : Prop :=
  ∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
    max L ((n:ℝ)/(q^n)) ≤ A →
    (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
    T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a

/-- For any two admissible phase ratios, the actual continuous global
extensions have a unique algebraic counterterm functional of their
realizable finite physical collision jets. -/
theorem forest_global_finite_jet_counterterm {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ), forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∃! P : (LinearMap.range (collisionJetMap Ω (graphJetOrder edges dirs))) →ₗ[ℝ] ℝ,
        ∀ f : 𝓓(Ω, ℝ),
          P ((collisionJetMap Ω (graphJetOrder edges dirs)).rangeRestrict f) = (T-U) f := by
  obtain ⟨T,U,hT,hU,hz⟩ := forest_global_scheme_finite_jet_zero (Ω := Ω)
    edges src dst mass dirs q q' hq hq1 hq' hq'1 hn hNL
  obtain ⟨P,hP⟩ := collision_jet_range_factorization (graphJetOrder edges dirs) (T-U)
    (fun f hf => (hz f hf).2.2.2)
  refine ⟨T,U,hT,hU,P,hP,?_⟩
  intro Q hQ
  exact collision_jet_range_factorization_unique _ (T-U) Q P hQ hP

/-- Every realizable jet's actual counterterm value is the difference
of two retained, independently absolutely convergent chart sums of
any representative. No separate branch integrability is assumed. -/
theorem forest_counterterm_value_from_chart_lift {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q q' : ℝ)
    (T U : 𝓓'(Ω, ℝ))
    (hT : forestChartPrescription edges src dst mass dirs q T)
    (hU : forestChartPrescription edges src dst mass dirs q' U)
    (P : (LinearMap.range (collisionJetMap Ω (graphJetOrder edges dirs))) →ₗ[ℝ] ℝ)
    (hP : ∀ f : 𝓓(Ω, ℝ),
      P ((collisionJetMap Ω (graphJetOrder edges dirs)).rangeRestrict f) = (T-U) f)
    (j : LinearMap.range (collisionJetMap Ω (graphJetOrder edges dirs)))
    (f : 𝓓(Ω, ℝ)) (hf : (collisionJetMap Ω (graphJetOrder edges dirs)).rangeRestrict f = j)
    (L A A' : ℝ) (hL : 0 ≤ L) (hA : 0 < A) (hA' : 0 < A')
    (hAb : max L ((n:ℝ)/(q^n)) ≤ A) (hAb' : max L ((n:ℝ)/(q'^n)) ≤ A')
    (hb : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) :
    P j = (∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) -
      (∑' a, correctedChartIntegral edges src dst mass dirs (q'^n) L A' f a) := by
  rw [← hf,hP]
  change T f - U f = _
  rw [hT f L A hL hA hAb hb,hU f L A' hL hA' hAb' hb]

end V10Counterterms

section V10AffineJet
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions
open Function
variable {n D : ℕ}

/-- A single block scale appears at most to the first power in each
parent-displacement factor, regardless of the other active scales. -/
theorem forest_scale_factor_update_affine (p : Fin n → Fin n) (F : Finset (Finset (Fin n)))
    (t : Finset (Fin n) → ℝ) (B : Finset (Fin n)) (hB : B ∈ F) (i : Fin n) (u : ℝ) :
    forestScaleFactor p F (Function.update t B u) i =
      forestScaleFactor p F (Function.update t B 0) i +
        u * (forestScaleFactor p F (Function.update t B 1) i -
          forestScaleFactor p F (Function.update t B 0) i) := by
  classical
  let P := ∏ C ∈ F.erase B, if forestActs p C i then t C else 1
  have he (v : ℝ) : forestScaleFactor p F (Function.update t B v) i =
      P * (if forestActs p B i then v else 1) := by
    unfold forestScaleFactor
    rw [← Finset.prod_erase_mul _ _ hB]
    have hprod : (∏ C ∈ F.erase B, if forestActs p C i then Function.update t B v C else 1) = P := by
      apply Finset.prod_congr rfl
      intro C hC
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hC)]
    rw [hprod,Function.update_self]
  rw [he u,he 0,he 1]
  split <;> ring

theorem forest_parameter_scale_slice_affine (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (z : ForestParameter n D → ℝ)
    (B : Finset (Fin n)) (hB : B ∈ F) (u : ℝ) :
    forestParameterMap p hp F A (Function.update z (Sum.inl B) u) =
      forestParameterMap p hp F A (Function.update z (Sum.inl B) 0) +
        u • (forestParameterMap p hp F A (Function.update z (Sum.inl B) 1) -
          forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)) := by
  classical
  let E := (forestParentEquiv (D := D) p hp)
  apply E.injective
  rw [map_add,map_smul,map_sub]
  funext d i
  change phaseCoordinateDisplacement p (forestParameterMap p hp F A (Function.update z (Sum.inl B) u)) d i =
    phaseCoordinateDisplacement p (forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)) d i +
    u * (phaseCoordinateDisplacement p (forestParameterMap p hp F A (Function.update z (Sum.inl B) 1)) d i -
      phaseCoordinateDisplacement p (forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)) d i)
  have he (v : ℝ) :
      phaseCoordinateDisplacement p (forestParameterMap p hp F A (Function.update z (Sum.inl B) v)) d i =
      forestScaleFactor p F (Function.update (fun C => z (Sum.inl C)) B v) i *
        (A*(2*z (Sum.inr (d,i))-1)) := by
    unfold forestParameterMap
    rw [forest_apply_exact_parent_coordinates]
    have hl : (fun C : Finset (Fin n) => Function.update z (Sum.inl B) v (Sum.inl C)) =
        Function.update (fun C => z (Sum.inl C)) B v := by
      funext C
      by_cases h : C = B
      · subst C
        simp
      · rw [Function.update_of_ne (fun e => h (Sum.inl.inj e)),Function.update_of_ne h]
    rw [hl,Function.update_of_ne (by simp : (Sum.inr (d,i) : ForestParameter n D) ≠ Sum.inl B)]
  rw [he u,he 0,he 1,forest_scale_factor_update_affine p F _ B hB i u]
  ring

/-- Evaluate the ordinary derivatives of an affine physical slice by
the original multilinear derivatives at its base, with every direction
retained. -/
theorem iteratedDeriv_affine_slice_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (P V : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f (P+t • V)) 0 =
      iteratedFDeriv ℝ k f P (fun _ : Fin k => V) := by
  let W : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight V
  let g : E → ℝ := fun v => f (P+v)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun t : ℝ => f (P+t • V)) = g ∘ W := rfl
  rw [he,iteratedDeriv_eq_iteratedFDeriv,
    W.iteratedFDeriv_comp_right hg 0 (by simp : k ≤ (∞ : WithTop ℕ∞))]
  change iteratedFDeriv ℝ k g (W 0) (fun _ : Fin k => W 1) = _
  rw [map_zero,show W 1 = V by simp [W]]
  change iteratedFDeriv ℝ k (fun v => f (P+v)) 0 (fun _ : Fin k => V) = _
  rw [iteratedFDeriv_comp_add_left,add_zero]

/-- The actual block face, not a formal dummy coordinate, is on the
partial diagonal of every pair of vertices in that collision block. -/
theorem forest_parameter_face_all_vertices_collide (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ)
    (X : PhaseConfig n D) (hX : X ∈ phasePhysicalChart r L p b)
    (M : ℕ) (B : Finset (Fin n)) (hB : B ∈ persistentForest p b M)
    (A : ℝ) (z : ForestParameter n D → ℝ) (i j : Fin n) (hi : i ∈ B) (hj : j ∈ B) :
    vertexCoordinates (forestParameterMap p hp (persistentForest p b M) A
      (Function.update z (Sum.inl B) 0)) i =
    vertexCoordinates (forestParameterMap p hp (persistentForest p b M) A
      (Function.update z (Sum.inl B) 0)) j := by
  obtain ⟨k,hk,a,he,hcard⟩ := (forest_membership_iff p b M B).mp hB
  exact forest_component_individual_collapse r L hr hr1 p hp b X hX M k hk a B he hcard
    (fun C => Function.update z (Sum.inl B) 0 (Sum.inl C)) (by simp)
    (fun d i => A*(2*Function.update z (Sum.inl B) 0 (Sum.inr (d,i))-1)) i j hi hj

/-- The exact coefficient of every individual Taylor term is a
physical directional derivative on the actual block face.
The term is evaluated before integration; no divergent counterterm
branch is silently assumed integrable by itself. -/
theorem forest_physical_face_jet_formula (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (z : ForestParameter n D → ℝ)
    (B : Finset (Fin n)) (hB : B ∈ F) (w : ℕ)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) :
    let P := forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)
    let V := forestParameterMap p hp F A (Function.update z (Sum.inl B) 1) - P
    rectJet (Sum.inl B) w (forestPullback p hp F A f) z =
      ∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹ * (z (Sum.inl B))^k) *
        iteratedFDeriv ℝ k f P (fun _ : Fin k => V) := by
  dsimp only
  let P := forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)
  let V := forestParameterMap p hp F A (Function.update z (Sum.inl B) 1) - P
  change rectJet (Sum.inl B) w (forestPullback p hp F A f) z =
    ∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹ * (z (Sum.inl B))^k) *
      iteratedFDeriv ℝ k f P (fun _ : Fin k => V)
  have hs : (fun t : ℝ => forestPullback p hp F A f (Function.update z (Sum.inl B) t)) =
      fun t => f (P+t • V) := by
    funext t
    exact congrArg f (forest_parameter_scale_slice_affine p hp F A z B hB t)
  unfold rectJet
  apply Finset.sum_congr rfl
  intro k hk
  have hd := congrFun (rect_slice_iterated_deriv_infty (Sum.inl B) k (forestPullback p hp F A f)
    (forest_pullback_smooth_infty p hp F A f hf) z) 0
  rw [hs,iteratedDeriv_affine_slice_zero f hf P V k] at hd
  change iteratedFDeriv ℝ k f P (fun _ : Fin k => V) =
    rectPartialN (Sum.inl B) k (forestPullback p hp F A f) (Function.update z (Sum.inl B) 0) at hd
  rw [← hd]

end V10AffineJet

section V10Bridge
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions
variable {n D : ℕ}

/-- Individual physical face Taylor coefficients are exactly evaluations
in the retained pair-diagonal jet ledger, for any pair on that face. -/
theorem forest_physical_face_jet_from_pair_ledger {Ω : Opens (PhaseConfig n D)}
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (z : ForestParameter n D → ℝ)
    (B : Finset (Fin n)) (hB : B ∈ F) (w m : ℕ) (hm : w ≤ m)
    (f : 𝓓(Ω, ℝ)) (ij : CollisionPair n) (Y : PairDiagonal n D ij)
    (hY : Y.val = forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)) :
    let P := forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)
    let V := forestParameterMap p hp F A (Function.update z (Sum.inl B) 1) - P
    rectJet (Sum.inl B) w (forestPullback p hp F A f) z =
      ∑ k : Fin (w+1), (((k:ℕ).factorial : ℝ)⁻¹ * (z (Sum.inl B))^(k:ℕ)) *
        collisionJetMap Ω m f ij Y (Fin.castLE (Nat.succ_le_succ hm) k)
          (fun _ => V) := by
  let P := forestParameterMap p hp F A (Function.update z (Sum.inl B) 0)
  let V := forestParameterMap p hp F A (Function.update z (Sum.inl B) 1) - P
  change rectJet (Sum.inl B) w (forestPullback p hp F A f) z =
    ∑ k : Fin (w+1), (((k:ℕ).factorial : ℝ)⁻¹ * (z (Sum.inl B))^(k:ℕ)) *
      collisionJetMap Ω m f ij Y (Fin.castLE (Nat.succ_le_succ hm) k) (fun _ => V)
  rw [forest_physical_face_jet_formula p hp F A z B hB w f f.contDiff]
  change (∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹ * (z (Sum.inl B))^k) *
      iteratedFDeriv ℝ k f P (fun _ : Fin k => V)) = _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  change _ * iteratedFDeriv ℝ (k:ℕ) f P (fun _ : Fin (k:ℕ) => V) =
    _ * iteratedFDeriv ℝ (k:ℕ) f Y.val (fun _ : Fin (k:ℕ) => V)
  rw [hY]

/-- Every chart's entire subtraction response, including all of its
nested stages, is determined by the same actual finite jet ledger.
This is stronger than equality of the summed scheme difference. -/
theorem forest_chart_subtraction_determined_by_collision_jet {Ω : Opens (PhaseConfig n D)}
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hA : 0 < A)
    (p : Fin n → Fin n) (b : Fin n → ℕ) (X : PhaseConfig n D)
    (hX : X ∈ phasePhysicalChart r L p b)
    (g : Finset (Fin n) → ℕ) (m : ℕ) (hg : ∀ B, g B ≤ m+1)
    (f h : 𝓓(Ω, ℝ)) (he : collisionJetMap Ω m f = collisionJetMap Ω m h) :
    forestCorrectedTest p b r A g f X - f X =
      forestCorrectedTest p b r A g h X - h X := by
  have hz : collisionJetMap Ω m (f-h) = 0 := by rw [map_sub,he,sub_self]
  have hz' := (collision_jet_map_zero_iff m (f-h)).mp hz
  have H := forest_corrected_test_finite_collision_jet r L A hr hr1 hA p b X hX g m hg
    (f-h : 𝓓(Ω, ℝ)) (f-h).contDiff hz'
  change forestCorrectedTest p b r A g ((f : PhaseConfig n D → ℝ)-(h : PhaseConfig n D → ℝ)) X =
    f X - h X at H
  have hneg : ContDiff ℝ ∞ ((-1:ℝ) • (h : PhaseConfig n D → ℝ)) := h.contDiff.const_smul (-1:ℝ)
  rw [sub_eq_add_neg,show -(h : PhaseConfig n D → ℝ) = (-1:ℝ) • (h : PhaseConfig n D → ℝ) by
    funext x; simp] at H
  have ha := congrFun (forest_corrected_test_add p b r A g (f : PhaseConfig n D → ℝ)
    ((-1:ℝ) • (h : PhaseConfig n D → ℝ)) f.contDiff hneg) X
  change forestCorrectedTest p b r A g ((f : PhaseConfig n D → ℝ)+(-1:ℝ) • (h : PhaseConfig n D → ℝ)) X =
    forestCorrectedTest p b r A g f X + forestCorrectedTest p b r A g ((-1:ℝ) • (h : PhaseConfig n D → ℝ)) X at ha
  have hs := congrFun (forest_corrected_test_smul p b r A (-1:ℝ) g (h : PhaseConfig n D → ℝ) h.contDiff) X
  change forestCorrectedTest p b r A g ((-1:ℝ) • (h : PhaseConfig n D → ℝ)) X =
    (-1) * forestCorrectedTest p b r A g h X at hs
  rw [ha,hs] at H
  linarith

end V10Bridge


section V11Flat
open Set Filter TopologicalSpace
open scoped ContDiff Topology Distributions
open Function
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A finite coordinate face, keeping all original labels. -/
def coordinateFace (J : Finset I) : Set (I → ℝ) :=
  {x | ∀ j ∈ J, x j = 0}

/-- Ordered mixed normal partial derivatives. Repeated directions are
retained, and zero order is the original function. -/
noncomputable def rectWordPartial : List I → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | [], f => f
  | i::s, f => rectPartial i (rectWordPartial s f)

theorem rect_word_smooth (s : List I) (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rectWordPartial s f) := by
  induction s with
  | nil => exact hf
  | cons i s ih => exact rect_partial_smooth_infty i _ ih

theorem rect_word_commute (s : List I) (i : I) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    rectWordPartial s (rectPartial i f) = rectPartial i (rectWordPartial s f) := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    simp only [rectWordPartial,ih]
    exact rect_partial_commute_infty i j _ (rect_word_smooth s f hf)

theorem rect_word_single (i : I) (s : List I) (f : (I → ℝ) → ℝ)
    (hs : ∀ j ∈ s, j = i) :
    rectWordPartial s f = rectPartialN i s.length f := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hj := hs j List.mem_cons_self
    subst j
    simp only [rectWordPartial,List.length_cons,rectPartialN]
    rw [ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))]

def coordinateNormalFlat (J : Finset I) (m : ℕ) (f : (I → ℝ) → ℝ) : Prop :=
  ∀ s : List I, s.length ≤ m → (∀ j ∈ s, j ∈ J) →
    ∀ x ∈ coordinateFace J, rectWordPartial s f x = 0

theorem coordinate_face_update_tangent (J : Finset I) (i : I) (hi : i ∉ J)
    (x : I → ℝ) (hx : x ∈ coordinateFace J) (t : ℝ) :
    Function.update x i t ∈ coordinateFace J := by
  intro j hj
  rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
  exact hx j hj

theorem coordinate_normal_flat_partial (J : Finset I) (m : ℕ) (i : I)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (h : coordinateNormalFlat J (m+1) f) :
    coordinateNormalFlat J m (rectPartial i f) := by
  intro s hs hj x hx
  rw [rect_word_commute s i f hf]
  by_cases hi : i ∈ J
  · exact h (i::s) (by simp; omega) (by
      intro j hj'
      rcases List.mem_cons.mp hj' with he | ht
      · exact he.symm ▸ hi
      · exact hj j ht) x hx
  · have he : (fun t : ℝ => rectWordPartial s f (Function.update x i t)) = fun _ => 0 := by
      funext t
      exact h s (by omega) hj _ (coordinate_face_update_tangent J i hi x hx t)
    have hd := rect_slice_hasDerivAt_infty i (rectWordPartial s f) (rect_word_smooth s f hf) x (x i)
    rw [Function.update_eq_self,he] at hd
    exact hd.unique (hasDerivAt_const (x i) (0:ℝ))

/-- The final directional entry of a physical derivative can be
evaluated by a genuine derivative of the coordinate partial. -/
theorem rect_iterated_partial_apply (i : I) (k : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : I → ℝ) (v : Fin k → I → ℝ) :
    iteratedFDeriv ℝ k (rectPartial i f) x v =
      iteratedFDeriv ℝ k (fderiv ℝ f) x v (scaleAxis i) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (scaleAxis i)
  have hc : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have he := L.iteratedFDeriv_comp_left (hc.contDiffAt (x := x)) (by simp : k ≤ (∞ : WithTop ℕ∞))
  change iteratedFDeriv ℝ k (rectPartial i f) x = _ at he
  exact congrArg (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin k => I → ℝ) ℝ => z v) he

theorem rect_axis_span (x : I → ℝ) : (∑ i : I, x i • scaleAxis i) = x := by
  funext j
  simp [scaleAxis,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]

/-- Vanishing only the normal derivative words on a coordinate face
already implies vanishing of the full physical finite jet, including
all tangential and mixed derivatives. -/
theorem coordinate_normal_flat_full_jet (J : Finset I) (m : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (h : coordinateNormalFlat J m f) :
    ∀ x ∈ coordinateFace J, ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0 := by
  have H : ∀ k : ℕ, ∀ f : (I → ℝ) → ℝ, ContDiff ℝ ∞ f →
      coordinateNormalFlat J k f → ∀ x ∈ coordinateFace J, iteratedFDeriv ℝ k f x = 0 := by
    intro k
    induction k with
    | zero =>
      intro f hf hz x hx
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_zero]
      exact norm_eq_zero.mpr (hz [] (by simp) (by simp) x hx)
    | succ k ih =>
      intro f hf hz x hx
      ext v
      rw [iteratedFDeriv_succ_apply_right]
      let L := iteratedFDeriv ℝ k (fderiv ℝ f) x (Fin.init v)
      change L (v (Fin.last k)) = 0
      rw [← rect_axis_span (v (Fin.last k)),map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_smul]
      have hpartial := ih (rectPartial i f) (rect_partial_smooth_infty i f hf)
        (coordinate_normal_flat_partial J k i f hf hz) x hx
      have he := rect_iterated_partial_apply i k f hf x (Fin.init v)
      have hL : L (scaleAxis i) = 0 := by
        rw [← he,hpartial]
        rfl
      rw [hL,smul_zero]
  intro x hx k hk
  exact H k f hf (fun s hs hj y hy => h s (hs.trans hk) hj y hy) x hx

theorem coordinate_single_normal_flat (i : I) (m : ℕ) (f : (I → ℝ) → ℝ)
    (h : ∀ x : I → ℝ, x i = 0 → ∀ k ≤ m, rectPartialN i k f x = 0) :
    coordinateNormalFlat ({i} : Finset I) m f := by
  intro s hs hj x hx
  rw [rect_word_single i s f (fun j hmem => Finset.mem_singleton.mp (hj j hmem))]
  exact h x (hx i (Finset.mem_singleton_self i)) s.length hs

end V11Flat

section V11Lifts
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology
open Function
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev CoordinateBase (i : I) := {j : I // j ≠ i} → ℝ

def coordinateDrop (i : I) : (I → ℝ) →L[ℝ] CoordinateBase i :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val

def coordinateFill (i : I) (y : CoordinateBase i) (t : ℝ) : I → ℝ :=
  fun j => if h : j = i then t else y ⟨j,h⟩

theorem coordinate_fill_smooth (i : I) :
    ContDiff ℝ ∞ (fun a : CoordinateBase i × ℝ => coordinateFill i a.1 a.2) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · simp [coordinateFill,h]
    exact contDiff_snd
  · simp only [coordinateFill,dif_neg h]
    exact (contDiff_apply ℝ (fun _ : {j : I // j ≠ i} => ℝ) ⟨j,h⟩).comp contDiff_fst

theorem coordinate_drop_fill (i : I) (y : CoordinateBase i) (t : ℝ) :
    coordinateDrop i (coordinateFill i y t) = y := by
  funext j
  change (if h : j.val = i then t else y ⟨j.val,h⟩) = y j
  simp [j.property]

theorem coordinate_fill_drop (i : I) (x : I → ℝ) (t : ℝ) :
    coordinateFill i (coordinateDrop i x) t = Function.update x i t := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coordinateFill]
  · change (if h : j = i then t else x j) = Function.update x i t j
    simp [h,Function.update_of_ne]

theorem coordinate_drop_update (i : I) (x : I → ℝ) (t : ℝ) :
    coordinateDrop i (Function.update x i t) = coordinateDrop i x := by
  rw [← coordinate_fill_drop,coordinate_drop_fill]

theorem rect_partialN_tsupport_subset (i : I) (k : ℕ) (f : (I → ℝ) → ℝ) :
    tsupport (rectPartialN i k f) ⊆ tsupport f := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (tsupport_fderiv_apply_subset ℝ (scaleAxis i)).trans ih

/-- Extract the actual normal derivative coefficient as a smooth,
compactly supported function on the lower-dimensional face. -/
noncomputable def coordinateJetTest (i : I) (k : ℕ) (f : TestFunction (⊤ : Opens (I → ℝ)) ℝ ⊤) :
    TestFunction (⊤ : Opens (CoordinateBase i)) ℝ ⊤ where
  toFun y := rectPartialN i k f (coordinateFill i y 0)
  contDiff' := (rect_partialN_smooth_infty i k f f.contDiff).comp
    ((coordinate_fill_smooth i).comp (contDiff_id.prodMk contDiff_const))
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image (coordinateDrop i).continuous)
    intro y hy
    have h := rect_partialN_tsupport_subset i k f (subset_closure hy)
    exact ⟨coordinateFill i y 0,h,coordinate_drop_fill i y 0⟩
  tsupport_subset' := subset_univ _

/-- A fixed smooth compactly supported one-dimensional cutoff,
equal to one in a neighborhood of the collision. -/
noncomputable def coordinateBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0:ℝ) where
  rIn := ρ/2
  rOut := ρ
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

noncomputable def coordinateBasis (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) : ℝ → ℝ :=
  fun t => coordinateBump ρ hρ t * ((k.factorial : ℝ)⁻¹ * t^k)

theorem coordinate_basis_smooth (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    ContDiff ℝ ∞ (coordinateBasis ρ hρ k) := by
  unfold coordinateBasis
  exact (coordinateBump ρ hρ).contDiff.mul (contDiff_const.mul (contDiff_id.pow k))

theorem coordinate_basis_compact (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    HasCompactSupport (coordinateBasis ρ hρ k) := by
  exact (coordinateBump ρ hρ).hasCompactSupport.mul_right

theorem coordinate_basis_jet (ρ : ℝ) (hρ : 0 < ρ) (j k : ℕ) :
    iteratedDeriv j (coordinateBasis ρ hρ k) 0 = if j = k then 1 else 0 := by
  have he : coordinateBasis ρ hρ k =ᶠ[𝓝 (0:ℝ)] fun t => (k.factorial : ℝ)⁻¹*t^k := by
    filter_upwards [(coordinateBump ρ hρ).eventuallyEq_one] with t ht
    simp [coordinateBasis,ht]
  rw [he.iteratedDeriv_eq j,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  by_cases h : j = k
  · simp [h, Nat.factorial_ne_zero]
  · simp [h]

/-- Compact tensor lift from the face. This is an actual test function,
not a formal longitudinal coefficient times a noncompact polynomial. -/
noncomputable def coordinateLiftTest (i : I) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcomp : HasCompactSupport ψ) (g : TestFunction (⊤ : Opens (CoordinateBase i)) ℝ ⊤) :
    TestFunction (⊤ : Opens (I → ℝ)) ℝ ⊤ where
  toFun x := g (coordinateDrop i x) * ψ (x i)
  contDiff' := (g.contDiff.comp (coordinateDrop i).contDiff).mul
    (hψ.comp (contDiff_apply ℝ (fun _ : I => ℝ) i))
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((g.hasCompactSupport.prod hcomp).image (coordinate_fill_smooth i).continuous)
    intro x hx
    have hmul : g (coordinateDrop i x) * ψ (x i) ≠ 0 := hx
    have h1 : g (coordinateDrop i x) ≠ 0 := fun h => hmul (by rw [h,zero_mul])
    have h2 : ψ (x i) ≠ 0 := fun h => hmul (by rw [h,mul_zero])
    exact ⟨(coordinateDrop i x,x i),⟨subset_closure h1,subset_closure h2⟩,
      (coordinate_fill_drop i x (x i)).trans (Function.update_eq_self i x)⟩
  tsupport_subset' := subset_univ _

theorem coordinate_lift_jet_value (i : I) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcomp : HasCompactSupport ψ) (g : TestFunction (⊤ : Opens (CoordinateBase i)) ℝ ⊤) (j : ℕ)
    (x : I → ℝ) :
    rectPartialN i j (coordinateLiftTest i ψ hψ hcomp g) (Function.update x i 0) =
      g (coordinateDrop i x) * iteratedDeriv j ψ 0 := by
  let G := coordinateLiftTest i ψ hψ hcomp g
  have he : (fun t : ℝ => G (Function.update x i t)) =
      fun t => g (coordinateDrop i x) * ψ t := by
    funext t
    change g (coordinateDrop i (Function.update x i t)) * ψ (Function.update x i t i) = _
    rw [coordinate_drop_update,Function.update_self]
  have hh := congrFun (rect_slice_iterated_deriv_infty i j G G.contDiff x) 0
  rw [he,iteratedDeriv_const_mul_field] at hh
  exact hh.symm

theorem coordinate_basis_lift_jet (i : I) (ρ : ℝ) (hρ : 0 < ρ) (j k : ℕ)
    (g : TestFunction (⊤ : Opens (CoordinateBase i)) ℝ ⊤) :
    coordinateJetTest i j (coordinateLiftTest i (coordinateBasis ρ hρ k)
      (coordinate_basis_smooth ρ hρ k) (coordinate_basis_compact ρ hρ k) g) =
      if j = k then g else 0 := by
  ext y
  have hx : coordinateFill i y 0 i = 0 := by simp [coordinateFill]
  have h := coordinate_lift_jet_value i (coordinateBasis ρ hρ k) (coordinate_basis_smooth ρ hρ k)
    (coordinate_basis_compact ρ hρ k) g j (coordinateFill i y 0)
  have hu := Function.update_eq_self i (coordinateFill i y 0)
  rw [hx] at hu
  rw [hu,coordinate_drop_fill,coordinate_basis_jet] at h
  change rectPartialN i j (coordinateLiftTest i (coordinateBasis ρ hρ k)
      (coordinate_basis_smooth ρ hρ k) (coordinate_basis_compact ρ hρ k) g) (coordinateFill i y 0) = _
  rw [h]
  by_cases he : j = k <;> simp [he]

end V11Lifts

section V11Continuity
open Set Filter TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A compact tensor lift is continuous in the actual test-function topology.
Every seminorm is bounded by finitely many source seminorms. -/
noncomputable def coordinateLiftCLM (i : I) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcomp : HasCompactSupport ψ) :
    TestFunction (⊤ : Opens (CoordinateBase i)) ℝ ⊤ →L[ℝ]
      TestFunction (⊤ : Opens (I → ℝ)) ℝ ⊤ := by
  classical
  refine TestFunction.mkCLM ℝ (coordinateLiftTest i ψ hψ hcomp) ?_ ?_ ?_
  · intro f g
    ext x
    change (f (coordinateDrop i x) + g (coordinateDrop i x)) * ψ (x i) =
      f (coordinateDrop i x) * ψ (x i) + g (coordinateDrop i x) * ψ (x i)
    ring
  · intro c f
    ext x
    change (c * f (coordinateDrop i x)) * ψ (x i) = c * (f (coordinateDrop i x) * ψ (x i))
    ring
  · intro K hK
    let L : Compacts (I → ℝ) := ⟨(fun a : CoordinateBase i × ℝ => coordinateFill i a.1 a.2) ''
        ((K : Set (CoordinateBase i)) ×ˢ tsupport ψ),
      (K.isCompact.prod hcomp).image (coordinate_fill_smooth i).continuous⟩
    let A : 𝓓_{K}(CoordinateBase i,ℝ) → (I → ℝ) → ℝ :=
      fun f x => f (coordinateDrop i x) * ψ (x i)
    have hψi : ContDiff ℝ ∞ (fun x : I → ℝ => ψ (x i)) :=
      hψ.comp (contDiff_apply ℝ (fun _ : I => ℝ) i)
    have hA : ∀ f, ContDiff ℝ ∞ (A f) :=
      fun f => (f.contDiff.comp (coordinateDrop i).contDiff).mul hψi
    have hsup : ∀ f, EqOn (A f) 0 (L : Set (I → ℝ))ᶜ := by
      intro f x hx
      change f (coordinateDrop i x) * ψ (x i) = 0
      by_contra hn
      have h1 : coordinateDrop i x ∈ (K : Set (CoordinateBase i)) := by
        by_contra hh
        exact hn (by rw [f.zero_on_compl hh]; simp)
      have h2 : x i ∈ tsupport ψ := subset_closure (fun h => hn (by rw [h,mul_zero]))
      exact hx ⟨(coordinateDrop i x,x i),⟨h1,h2⟩,
        (coordinate_fill_drop i x (x i)).trans (Function.update_eq_self i x)⟩
    have hbound : ∀ k : ℕ, k ≤ (⊤ : ℕ∞) →
        ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, ∀ x ∈ L,
          ‖iteratedFDeriv ℝ k (A f) x‖ ≤ C * (s.sup
            (ContDiffMapSupportedIn.seminorm ℝ (CoordinateBase i) ℝ ⊤ K)) f := by
      intro k _
      have hb : ∀ j : ℕ, ∃ c : ℝ, ∀ x ∈ L,
          ‖iteratedFDeriv ℝ j (fun x : I → ℝ => ψ (x i)) x‖ ≤ c := by
        intro j
        exact L.isCompact.exists_bound_of_continuousOn
          (hψi.continuous_iteratedFDeriv (by simp : j ≤ (∞ : WithTop ℕ∞))).continuousOn
      choose c hc using hb
      let S := (Finset.range (k+1)).sup
        (ContDiffMapSupportedIn.seminorm ℝ (CoordinateBase i) ℝ ⊤ K)
      let C := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ‖coordinateDrop i‖^j * max (c (k-j)) 0
      refine ⟨Finset.range (k+1), C, Finset.sum_nonneg (fun j hj => by positivity), ?_⟩
      intro f x hx
      have hD : ∀ j ∈ Finset.range (k+1),
          ‖iteratedFDeriv ℝ j ((f : CoordinateBase i → ℝ) ∘ coordinateDrop i) x‖ ≤
            S f * ‖coordinateDrop i‖^j := by
        intro j hj
        rw [(coordinateDrop i).iteratedFDeriv_comp_right f.contDiff x
          (by simp : j ≤ (∞ : WithTop ℕ∞))]
        have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j f (coordinateDrop i x)) (fun _ : Fin j => coordinateDrop i)
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
        refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
          (f := f) (x := coordinateDrop i x)).trans (Seminorm.le_def.mp
          (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ (CoordinateBase i) ℝ ⊤ K) hj) f)
      change ‖iteratedFDeriv ℝ k (A f) x‖ ≤ C * S f
      calc
        _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j ((f : CoordinateBase i → ℝ) ∘ coordinateDrop i) x‖ *
              ‖iteratedFDeriv ℝ (k-j) (fun x : I → ℝ => ψ (x i)) x‖ :=
          norm_iteratedFDeriv_mul_le (f.contDiff.comp (coordinateDrop i).contDiff) hψi x (by simp)
        _ ≤ C * S f := by
          unfold C
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j hj
          calc
            _ ≤ (k.choose j : ℝ) * (S f * ‖coordinateDrop i‖^j) * max (c (k-j)) 0 := by
              gcongr
              · exact hD j hj
              · exact (hc (k-j) x hx).trans (le_max_left _ _)
            _ = _ := by ring
    let M₀ : 𝓓_{K}(CoordinateBase i,ℝ) →ₗ[ℝ] 𝓓_{L}((I → ℝ),ℝ) :=
      { toFun := fun f => ⟨A f,hA f,hsup f⟩
        map_add' := by
          intro f g
          ext x
          change (f (coordinateDrop i x) + g (coordinateDrop i x)) * ψ (x i) =
            f (coordinateDrop i x) * ψ (x i) + g (coordinateDrop i x) * ψ (x i)
          ring
        map_smul' := by
          intro c f
          ext x
          change (c * f (coordinateDrop i x)) * ψ (x i) = c * (f (coordinateDrop i x) * ψ (x i))
          ring }
    have hM : Continuous M₀ := by
      refine continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) M₀ (.of_real fun k => ?_)
      obtain ⟨s,C,hC,h⟩ := hbound k (by simp)
      refine ⟨s,C,fun f => ((M₀ f).seminorm_top_le_iff ℝ (mul_nonneg hC (apply_nonneg _ _)) k).2 ?_⟩
      exact h f
    let M : 𝓓_{K}(CoordinateBase i,ℝ) →L[ℝ] 𝓓_{L}((I → ℝ),ℝ) := ⟨M₀,hM⟩
    have he : coordinateLiftTest i ψ hψ hcomp ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedIn (K := L) (subset_univ _) ∘ M := by
      funext f
      ext x
      rfl
    rw [he]
    exact (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp M.continuous

theorem coordinate_lift_clm_apply (i : I) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcomp : HasCompactSupport ψ) (g : TestFunction (⊤ : Opens (CoordinateBase i)) ℝ ⊤) :
    coordinateLiftCLM i ψ hψ hcomp g = coordinateLiftTest i ψ hψ hcomp g := by
  ext x
  rfl

end V11Continuity

section V11Decompose
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev CoordinateTests (I : Type*) [Fintype I] := TestFunction (⊤ : Opens (I → ℝ)) ℝ ⊤

noncomputable def coordinateJetLM (i : I) (k : ℕ) :
    CoordinateTests I →ₗ[ℝ] CoordinateTests {j : I // j ≠ i} where
  toFun := coordinateJetTest i k
  map_add' f g := by
    ext y
    change rectPartialN i k ((f : (I → ℝ) → ℝ) + g) (coordinateFill i y 0) = _
    rw [rect_partialN_add i k f g f.contDiff g.contDiff]
    rfl
  map_smul' c f := by
    ext y
    change rectPartialN i k (c • (f : (I → ℝ) → ℝ)) (coordinateFill i y 0) = _
    rw [rect_partialN_smul i k c f f.contDiff]
    rfl

noncomputable def coordinateBasisLift (i : I) (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    CoordinateTests {j : I // j ≠ i} →L[ℝ] CoordinateTests I :=
  coordinateLiftCLM i (coordinateBasis ρ hρ k) (coordinate_basis_smooth ρ hρ k)
    (coordinate_basis_compact ρ hρ k)

theorem coordinate_jet_basis_lift (i : I) (ρ : ℝ) (hρ : 0 < ρ) (j k : ℕ)
    (g : CoordinateTests {j : I // j ≠ i}) :
    coordinateJetLM i j (coordinateBasisLift i ρ hρ k g) = if j = k then g else 0 := by
  exact coordinate_basis_lift_jet i ρ hρ j k g

noncomputable def coordinateJetProject (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (f : CoordinateTests I) : CoordinateTests I :=
  ∑ k : Fin (m+1), coordinateBasisLift i ρ hρ k (coordinateJetLM i k f)

theorem coordinate_project_residual_jet (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (f : CoordinateTests I) (j : Fin (m+1)) :
    coordinateJetLM i j (f - coordinateJetProject i ρ hρ m f) = 0 := by
  classical
  rw [map_sub,coordinateJetProject,map_sum]
  simp only [coordinate_jet_basis_lift]
  have he : (∑ k : Fin (m+1), if (j : ℕ) = (k : ℕ) then coordinateJetLM i k f else 0) =
      coordinateJetLM i j f := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      exact if_neg (fun h => hkj (Fin.ext h.symm))
    · simp
  rw [he,sub_self]

theorem coordinate_project_residual_full_jet (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (f : CoordinateTests I) :
    ∀ x ∈ coordinateFace ({i} : Finset I), ∀ k ≤ m,
      iteratedFDeriv ℝ k (f - coordinateJetProject i ρ hρ m f : CoordinateTests I) x = 0 := by
  let r := f - coordinateJetProject i ρ hρ m f
  apply coordinate_normal_flat_full_jet _ _ r r.contDiff
  apply coordinate_single_normal_flat
  intro x hx k hk
  let j : Fin (m+1) := ⟨k,by omega⟩
  have h := DFunLike.congr_fun (coordinate_project_residual_jet i ρ hρ m f j) (coordinateDrop i x)
  change rectPartialN i k r (coordinateFill i (coordinateDrop i x) 0) = 0 at h
  have hu := Function.update_eq_self i x
  rw [hx] at hu
  rw [coordinate_fill_drop,hu] at h
  exact h

/-- A linear functional annihilates the order-m full jet on a coordinate face. -/
def coordinateFaceAnnihilates (J : Finset I) (m : ℕ) (T : CoordinateTests I →L[ℝ] ℝ) : Prop :=
  ∀ (f : CoordinateTests I), (∀ x ∈ coordinateFace J, ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) → T f = 0

/-- The unique continuous coefficient distributions of the finite normal expansion. -/
noncomputable def coordinateFaceCoefficients (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (T : CoordinateTests I →L[ℝ] ℝ) :
    Fin (m+1) → (CoordinateTests {j : I // j ≠ i} →L[ℝ] ℝ) :=
  fun k => T.comp (coordinateBasisLift i ρ hρ k)

/-- Lossless decomposition on any one coordinate contained in the face:
the only discarded residual is exactly in the stipulated annihilator. -/
theorem coordinate_face_distribution_decompose (J : Finset I) (i : I) (hi : i ∈ J)
    (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (T : CoordinateTests I →L[ℝ] ℝ)
    (hz : coordinateFaceAnnihilates J m T) (f : CoordinateTests I) :
    T f = ∑ k : Fin (m+1), coordinateFaceCoefficients i ρ hρ m T k (coordinateJetLM i k f) := by
  have hr := hz (f - coordinateJetProject i ρ hρ m f)
    (fun x hx k hk => coordinate_project_residual_full_jet i ρ hρ m f x
      (fun j hj => hx j (by simpa only [Finset.mem_singleton.mp hj] using hi)) k hk)
  rw [map_sub,sub_eq_zero,coordinateJetProject,map_sum] at hr
  exact hr

/-- The coefficient distributions are uniquely determined by their action
on the compact cardinal lifts, independent of the cutoff used. -/
theorem coordinate_face_coefficients_unique (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (T : CoordinateTests I →L[ℝ] ℝ)
    (C : Fin (m+1) → (CoordinateTests {j : I // j ≠ i} →L[ℝ] ℝ))
    (hC : ∀ f, T f = ∑ k : Fin (m+1), C k (coordinateJetLM i k f)) :
    C = coordinateFaceCoefficients i ρ hρ m T := by
  classical
  funext j
  ext g
  have he := hC (coordinateBasisLift i ρ hρ j g)
  simp only [coordinate_jet_basis_lift] at he
  rw [Finset.sum_eq_single j] at he
  · simpa [coordinateFaceCoefficients] using he.symm
  · intro k hk hkj
    rw [if_neg (fun h => hkj (Fin.ext h)),map_zero]
  · simp

theorem coordinate_face_coefficients_cutoff_independent (J : Finset I) (i : I) (hi : i ∈ J)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (m : ℕ) (T : CoordinateTests I →L[ℝ] ℝ)
    (hz : coordinateFaceAnnihilates J m T) :
    coordinateFaceCoefficients i ρ hρ m T = coordinateFaceCoefficients i σ hσ m T := by
  exact coordinate_face_coefficients_unique i σ hσ m T _
    (coordinate_face_distribution_decompose J i hi ρ hρ m T hz)

end V11Decompose

section V11Intersection
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All surviving normal labels after removing exactly one extracted coordinate. -/
def coordinateRemainingFace (J : Finset I) (i : I) : Finset {j : I // j ≠ i} :=
  Finset.univ.filter (fun j => j.val ∈ J)

theorem coordinate_drop_mem_remaining_face (J : Finset I) (i : I)
    (x : I → ℝ) (hx : x ∈ coordinateFace J) :
    coordinateDrop i x ∈ coordinateFace (coordinateRemainingFace J i) := by
  intro j hj
  exact hx j.val (Finset.mem_filter.mp hj).2

/-- The tensor lift preserves the full zero-jet ideal on the intersection of
the retained coordinate faces. -/
theorem coordinate_lift_remaining_zero_jet (J : Finset I) (i : I) (m : ℕ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcomp : HasCompactSupport ψ)
    (g : CoordinateTests {j : I // j ≠ i})
    (hg : ∀ y ∈ coordinateFace (coordinateRemainingFace J i), ∀ k ≤ m,
      iteratedFDeriv ℝ k g y = 0) :
    ∀ x ∈ coordinateFace J, ∀ k ≤ m,
      iteratedFDeriv ℝ k (coordinateLiftCLM i ψ hψ hcomp g) x = 0 := by
  intro x hx k hk
  have hG : ContDiff ℝ ∞ ((g : CoordinateBase i → ℝ) ∘ coordinateDrop i) :=
    g.contDiff.comp (coordinateDrop i).contDiff
  have hψi : ContDiff ℝ ∞ (fun x : I → ℝ => ψ (x i)) :=
    hψ.comp (contDiff_apply ℝ (fun _ : I => ℝ) i)
  have hzero : ∀ j ≤ k, iteratedFDeriv ℝ j ((g : CoordinateBase i → ℝ) ∘ coordinateDrop i) x = 0 :=
    fun j hj => finite_zero_jet_comp g (coordinateDrop i) g.contDiff (coordinateDrop i).contDiff x j
      (fun l hl => hg _ (coordinate_drop_mem_remaining_face J i x hx) l (hl.trans (hj.trans hk)))
  have h := norm_iteratedFDeriv_mul_le hG hψi x (by simp : k ≤ (∞ : WithTop ℕ∞))
  have hs : (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j ((g : CoordinateBase i → ℝ) ∘ coordinateDrop i) x‖ *
      ‖iteratedFDeriv ℝ (k-j) (fun x : I → ℝ => ψ (x i)) x‖) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),norm_zero,mul_zero,zero_mul]
  rw [hs] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- Every extracted coefficient retains the annihilator on the remaining
intersection, permitting another exact extraction with no omitted labels. -/
theorem coordinate_face_coefficients_remaining_annihilate (J : Finset I) (i : I)
    (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (T : CoordinateTests I →L[ℝ] ℝ)
    (hz : coordinateFaceAnnihilates J m T) (k : Fin (m+1)) :
    coordinateFaceAnnihilates (coordinateRemainingFace J i) m
      (coordinateFaceCoefficients i ρ hρ m T k) := by
  intro g hg
  exact hz _ (coordinate_lift_remaining_zero_jet J i m _ _ _ g hg)

end V11Intersection

section V11Transport
open Set Filter TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable def linearChartTest (e : E ≃L[ℝ] H) (f : TestFunction (⊤ : Opens H) ℝ ⊤) :
    TestFunction (⊤ : Opens E) ℝ ⊤ where
  toFun x := f (e x)
  contDiff' := f.contDiff.comp e.toContinuousLinearMap.contDiff
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image e.symm.continuous)
    intro x hx
    exact ⟨e x,subset_closure hx,e.symm_apply_apply x⟩
  tsupport_subset' := subset_univ _

/-- Proper linear coordinate changes act continuously on the test-function
space, so transporting a distribution does not lose its topology. -/
noncomputable def linearChartCLM (e : E ≃L[ℝ] H) :
    TestFunction (⊤ : Opens H) ℝ ⊤ →L[ℝ] TestFunction (⊤ : Opens E) ℝ ⊤ := by
  classical
  refine TestFunction.mkCLM ℝ (linearChartTest e) ?_ ?_ ?_
  · intro f g
    ext x
    rfl
  · intro c f
    ext x
    rfl
  · intro K hK
    let L : Compacts E := ⟨e.symm '' (K : Set H),K.isCompact.image e.symm.continuous⟩
    let M₀ : 𝓓_{K}(H,ℝ) →ₗ[ℝ] 𝓓_{L}(E,ℝ) :=
      { toFun := fun f => ⟨f ∘ e,f.contDiff.comp e.toContinuousLinearMap.contDiff,by
          intro x hx
          exact f.zero_on_compl (fun h => hx ⟨e x,h,e.symm_apply_apply x⟩)⟩
        map_add' := by intro f g; ext x; rfl
        map_smul' := by intro c f; ext x; rfl }
    have hM : Continuous M₀ := by
      refine continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) M₀ (.of_real fun k => ?_)
      refine ⟨{k},‖e.toContinuousLinearMap‖^k,fun f => ?_⟩
      rw [Finset.sup_singleton]
      apply ((M₀ f).seminorm_top_le_iff ℝ (mul_nonneg (by positivity) (apply_nonneg _ _)) k).2
      intro x hx
      change ‖iteratedFDeriv ℝ k ((f : H → ℝ) ∘ e.toContinuousLinearMap) x‖ ≤ _
      rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right f.contDiff x (by simp)]
      have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k f (e x)) (fun _ : Fin k => e.toContinuousLinearMap)
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
      refine h.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ (f := f) (x := e x))
        (by positivity)
    let M : 𝓓_{K}(H,ℝ) →L[ℝ] 𝓓_{L}(E,ℝ) := ⟨M₀,hM⟩
    have he : linearChartTest e ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedIn (K := L) (subset_univ _) ∘ M := by
      funext f
      ext x
      rfl
    rw [he]
    exact (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp M.continuous

theorem linear_chart_clm_apply (e : E ≃L[ℝ] H) (f : TestFunction (⊤ : Opens H) ℝ ⊤)
    (x : E) : linearChartCLM e f x = f (e x) := by rfl

theorem linear_chart_clm_inverse (e : E ≃L[ℝ] H) (f : TestFunction (⊤ : Opens H) ℝ ⊤) :
    linearChartCLM e.symm (linearChartCLM e f) = f := by
  ext x
  rw [linear_chart_clm_apply,linear_chart_clm_apply,e.apply_symm_apply]

end V11Transport

section V11PhysicalPair
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {ι : Type*}

/-- Physical two-vertex one-dimensional configuration chart.
Coordinate 0 is the anchor; coordinate 1 is the signed displacement. -/
noncomputable def pairDisplacementChart : PhaseConfig 2 1 ≃L[ℝ] (Fin 2 → ℝ) :=
  (show PhaseConfig 2 1 ≃ₗ[ℝ] (Fin 2 → ℝ) from
    { toFun := fun X j => if j = 0 then X 0 0 else X 0 1 - X 0 0
      invFun := fun y _ j => if j = 0 then y 0 else y 0 + y 1
      left_inv := by
        intro X
        funext d j
        have hd : d = 0 := Subsingleton.elim _ _
        subst d
        fin_cases j <;> simp
      right_inv := by
        intro y
        funext j
        fin_cases j <;> simp
      map_add' := by
        intro X Y
        funext j
        fin_cases j <;> simp <;> ring
      map_smul' := by
        intro c X
        funext j
        fin_cases j <;> simp <;> ring }).toContinuousLinearEquiv

theorem pair_chart_collision_iff (X : PhaseConfig 2 1) :
    X ∉ phaseRegularLocus 2 1 ↔ pairDisplacementChart X ∈ coordinateFace ({1} : Finset (Fin 2)) := by
  have hcoord : pairDisplacementChart X 1 = X 0 1 - X 0 0 := by rfl
  have hface : pairDisplacementChart X ∈ coordinateFace ({1} : Finset (Fin 2)) ↔
      X 0 1 = X 0 0 := by
    constructor
    · intro h
      exact sub_eq_zero.mp (hcoord ▸ h 1 (by simp))
    · intro h j hj
      have hj' : j = 1 := Finset.mem_singleton.mp hj
      subst j
      rw [hcoord,h,sub_self]
  rw [hface]
  constructor
  · intro hn
    by_contra hne
    apply hn
    intro a b hab
    have h := congrFun hab (0 : Fin 1)
    fin_cases a <;> fin_cases b <;> simp_all [vertexCoordinates,eq_comm]
  · intro he hreg
    have hh : vertexCoordinates X 1 = vertexCoordinates X 0 := by
      funext d
      have hd : d = 0 := Subsingleton.elim _ _
      simpa only [hd,vertexCoordinates] using he
    have hc : (1 : Fin 2) = 0 := hreg hh
    exact (by decide : (1 : Fin 2) ≠ 0) hc

/-- The actual phase-ratio difference is transported to the displacement
chart and annihilates the normal face's complete finite jet. -/
theorem pair_chart_phase_counterterm_annihilates (m : ℕ)
    (T : TestFunction (⊤ : Opens (PhaseConfig 2 1)) ℝ ⊤ →L[ℝ] ℝ)
    (hT : ∀ f : TestFunction (⊤ : Opens (PhaseConfig 2 1)) ℝ ⊤, collisionJetZero m f → T f = 0) :
    coordinateFaceAnnihilates ({1} : Finset (Fin 2)) m (T.comp (linearChartCLM pairDisplacementChart)) := by
  intro f hf
  apply hT
  intro X hX k hk
  have he : (linearChartCLM pairDisplacementChart f : PhaseConfig 2 1 → ℝ) =
      (f : (Fin 2 → ℝ) → ℝ) ∘ pairDisplacementChart := by
    funext x
    rfl
  change iteratedFDeriv ℝ k (linearChartCLM pairDisplacementChart f : PhaseConfig 2 1 → ℝ) X = 0
  rw [he]
  exact finite_zero_jet_comp f pairDisplacementChart f.contDiff
    pairDisplacementChart.toContinuousLinearMap.contDiff X k
    (fun j hj => hf _ ((pair_chart_collision_iff X).mp hX) j (hj.trans hk))

/-- Actual two-vertex graph phase extensions possess a unique continuous
normal coefficient expansion of their difference. Arbitrarily many
labeled edges and derivative orders are admitted. -/
theorem pair_graph_phase_counterterm_coefficients (edges : Finset ι)
    (src dst : ι → Fin 2) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin 1)))
    (q q' ρ : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1) (hρ : 0 < ρ)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : TestFunction (⊤ : Opens (PhaseConfig 2 1)) ℝ ⊤ →L[ℝ] ℝ,
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∃! C : Fin (graphJetOrder edges dirs+1) →
          (CoordinateTests {j : Fin 2 // j ≠ 1} →L[ℝ] ℝ),
        ∀ f : CoordinateTests (Fin 2),
          (T-U) (linearChartCLM pairDisplacementChart f) =
            ∑ k : Fin (graphJetOrder edges dirs+1), C k (coordinateJetLM (1 : Fin 2) k f) := by
  obtain ⟨T,U,hT,hU,hz⟩ := forest_global_scheme_finite_jet_zero
    (Ω := (⊤ : Opens (PhaseConfig 2 1))) edges src dst mass dirs q q' hq hq1 hq' hq'1 (by decide) hNL
  let V := (T-U).comp (linearChartCLM pairDisplacementChart)
  have hV := pair_chart_phase_counterterm_annihilates (graphJetOrder edges dirs) (T-U)
    (fun f hf => (hz f hf).2.2.2)
  refine ⟨T,U,hT,hU,coordinateFaceCoefficients (1 : Fin 2) ρ hρ _ V, ?_, ?_⟩
  · exact coordinate_face_distribution_decompose {1} 1 (by simp) ρ hρ _ V hV
  · intro C hC
    exact coordinate_face_coefficients_unique (1 : Fin 2) ρ hρ _ V C hC

end V11PhysicalPair


section V12Physical
open Set TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {n D : ℕ}

/-- The exact intersection of the pair diagonals labeled by a family of
pairs. The family is not reduced to a spanning tree or stripped of labels. -/
def physicalPairIntersection (P : Finset (Fin n × Fin n)) : Set (PhaseConfig n D) :=
  {X | ∀ e ∈ P, ∀ d, X d e.1 = X d e.2}

/-- The equivalence relation generated by the equalities forced by a
family of collision pairs, expressed by their common solutions. -/
def physicalPairSetoid (P : Finset (Fin n × Fin n)) (D : ℕ) : Setoid (Fin n) where
  r i j := ∀ X : PhaseConfig n D, X ∈ physicalPairIntersection P → ∀ d, X d i = X d j
  iseqv := ⟨fun i X hX d => rfl, fun h X hX d => (h X hX d).symm,
    fun h k X hX d => (h X hX d).trans (k X hX d)⟩

/-- A fixed representative for every forced-equality class. This is a
coordinate choice only: the invertible chart retains all vertices. -/
noncomputable def physicalPairRepresentative (P : Finset (Fin n × Fin n)) (D : ℕ) (i : Fin n) : Fin n :=
  (Quotient.mk (physicalPairSetoid P D) i).out

theorem physical_pair_representative_class (P : Finset (Fin n × Fin n)) (D : ℕ) (i : Fin n) :
    (physicalPairSetoid P D).r (physicalPairRepresentative P D i) i := by
  apply Quotient.exact
  exact Quotient.out_eq _

theorem physical_pair_representative_equal (P : Finset (Fin n × Fin n)) (D : ℕ)
    {i j : Fin n} (h : (physicalPairSetoid P D).r i j) :
    physicalPairRepresentative P D i = physicalPairRepresentative P D j := by
  unfold physicalPairRepresentative
  rw [Quotient.sound h]

theorem physical_pair_representative_idempotent (P : Finset (Fin n × Fin n)) (D : ℕ)
    (i : Fin n) :
    physicalPairRepresentative P D (physicalPairRepresentative P D i) =
      physicalPairRepresentative P D i := by
  exact physical_pair_representative_equal P D (physical_pair_representative_class P D i)

/-- The simultaneous collision stratum defined by a representative map. -/
def physicalRepresentativeFace (p : Fin n → Fin n) : Set (PhaseConfig n D) :=
  {X | ∀ d i, X d i = X d (p i)}

theorem physical_pair_intersection_eq_face (P : Finset (Fin n × Fin n)) :
    physicalPairIntersection (D := D) P =
      physicalRepresentativeFace (D := D) (physicalPairRepresentative P D) := by
  ext X
  constructor
  · intro hX d i
    exact (physical_pair_representative_class P D i X hX d).symm
  · intro hX e he d
    have h : (physicalPairSetoid P D).r e.1 e.2 := fun Y hY d => hY e he d
    exact (hX d e.1).trans ((congrArg (X d) (physical_pair_representative_equal P D h)).trans
      (hX d e.2).symm)

/-- Invertible physical chart: fixed-class anchors and signed differences
for every other physical coordinate. No contributor is quotiented out. -/
noncomputable def physicalRepresentativeChart (p : Fin n → Fin n) (hp : ∀ i, p (p i) = p i) :
    PhaseConfig n D ≃L[ℝ] (Fin D × Fin n → ℝ) :=
  (show PhaseConfig n D ≃ₗ[ℝ] (Fin D × Fin n → ℝ) from
    { toFun := fun X a => if p a.2 = a.2 then X a.1 a.2 else X a.1 a.2 - X a.1 (p a.2)
      invFun := fun y d i => if p i = i then y (d,i) else y (d,i) + y (d,p i)
      left_inv := by
        intro X
        funext d i
        by_cases hi : p i = i
        · simp [hi]
        · simp [hi,hp]
      right_inv := by
        intro y
        funext a
        rcases a with ⟨d,i⟩
        by_cases hi : p i = i
        · simp [hi]
        · simp [hi,hp]
      map_add' := by
        intro X Y
        funext a
        by_cases h : p a.2 = a.2 <;> simp [h] <;> ring
      map_smul' := by
        intro c X
        funext a
        by_cases h : p a.2 = a.2 <;> simp [h] <;> ring }).toContinuousLinearEquiv

def physicalNormalLabels (p : Fin n → Fin n) : Finset (Fin D × Fin n) :=
  Finset.univ.filter (fun a => p a.2 ≠ a.2)

theorem physical_representative_chart_face_iff (p : Fin n → Fin n)
    (hp : ∀ i, p (p i) = p i) (X : PhaseConfig n D) :
    X ∈ physicalRepresentativeFace p ↔
      physicalRepresentativeChart p hp X ∈ coordinateFace (physicalNormalLabels (D := D) p) := by
  constructor
  · intro hX a ha
    have hn := (Finset.mem_filter.mp ha).2
    change (if p a.2 = a.2 then X a.1 a.2 else X a.1 a.2 - X a.1 (p a.2)) = 0
    rw [if_neg hn,hX a.1 a.2,sub_self]
  · intro hX d i
    by_cases hi : p i = i
    · rw [hi]
    · have h := hX (d,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      change (if p i = i then X d i else X d i - X d (p i)) = 0 at h
      rw [if_neg hi] at h
      exact sub_eq_zero.mp h

theorem physical_pair_intersection_chart_iff (P : Finset (Fin n × Fin n)) (X : PhaseConfig n D) :
    X ∈ physicalPairIntersection P ↔
      physicalRepresentativeChart (physicalPairRepresentative P D)
        (physical_pair_representative_idempotent P D) X ∈
        coordinateFace (physicalNormalLabels (D := D) (physicalPairRepresentative P D)) := by
  rw [physical_pair_intersection_eq_face]
  exact physical_representative_chart_face_iff _ _ X

/-- A distribution annihilating finite full jets on ANY physical
intersection can be transported to the corresponding coordinate face. -/
theorem physical_intersection_counterterm_transport (P : Finset (Fin n × Fin n)) (m : ℕ)
    (T : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤ →L[ℝ] ℝ)
    (hT : ∀ f : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤,
      (∀ X ∈ physicalPairIntersection P, ∀ k ≤ m, iteratedFDeriv ℝ k f X = 0) → T f = 0) :
    coordinateFaceAnnihilates (physicalNormalLabels (D := D) (physicalPairRepresentative P D)) m
      (T.comp (linearChartCLM (physicalRepresentativeChart (physicalPairRepresentative P D)
        (physical_pair_representative_idempotent P D)))) := by
  let e := physicalRepresentativeChart (D := D) (physicalPairRepresentative P D)
    (physical_pair_representative_idempotent P D)
  intro f hf
  apply hT
  intro X hX k hk
  change iteratedFDeriv ℝ k (linearChartCLM e f : PhaseConfig n D → ℝ) X = 0
  have he : (linearChartCLM e f : PhaseConfig n D → ℝ) =
      (f : (Fin D × Fin n → ℝ) → ℝ) ∘ e := by
    funext x
    rfl
  rw [he]
  exact finite_zero_jet_comp f e f.contDiff e.toContinuousLinearMap.contDiff X k
    (fun j hj => hf _ ((physical_pair_intersection_chart_iff P X).mp hX) j (hj.trans hk))

/-- All pair labels are retained: the singular set is exactly the finite
union of individual physical pair diagonals. -/
theorem physical_collision_union (X : PhaseConfig n D) :
    X ∉ phaseRegularLocus n D ↔
      ∃ e : Fin n × Fin n, e.1 ≠ e.2 ∧ X ∈ physicalPairIntersection ({e} : Finset (Fin n × Fin n)) := by
  constructor
  · intro h
    classical
    have hh : ¬ Function.Injective (vertexCoordinates X) := h
    rw [Function.Injective] at hh
    push_neg at hh
    obtain ⟨i,j,he,hne⟩ := hh
    exact ⟨(i,j),hne,fun e he' d => by
      have hpair := Finset.mem_singleton.mp he'
      subst e
      exact congrFun he d⟩
  · rintro ⟨⟨i,j⟩,hne,h⟩ hr
    apply hne
    apply hr
    funext d
    exact h (i,j) (Finset.mem_singleton_self _) d

end V12Physical

section V12Separation
open Set TopologicalSpace Function
open scoped ContDiff
variable {n D : ℕ}

/-- The transpose-to-vertex map does not enlarge distances. -/
theorem physical_vertex_distance_le (X Y : PhaseConfig n D) (i : Fin n) :
    dist (vertexCoordinates X i) (vertexCoordinates Y i) ≤ ‖X-Y‖ := by
  rw [dist_eq_norm]
  exact vertex_coordinate_norm_le (X-Y) i

/-- The Phase Machine provides a uniform regular-separation witness for
ANY two labeled physical diagonal intersections: collapse the threshold
components at twice the original displacement, retaining all coordinates.
This is the geometric estimate needed for a Whitney gluing argument. -/
theorem physical_intersections_regular_separation (P Q : Finset (Fin n × Fin n))
    (X Y : PhaseConfig n D) (hX : X ∈ physicalPairIntersection P)
    (hY : Y ∈ physicalPairIntersection Q) :
    ∃ Z ∈ physicalPairIntersection P ∩ physicalPairIntersection Q,
      ‖X-Z‖ ≤ (2*(n:ℝ))*‖X-Y‖ ∧ ‖Y-Z‖ ≤ (2*(n:ℝ)+1)*‖X-Y‖ := by
  let ρ := 2*‖X-Y‖
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  let p := phaseRepresentative (vertexCoordinates X) ρ
  let Z : PhaseConfig n D := fun d i => X d (p i)
  have hP : ∀ e ∈ P, p e.1 = p e.2 := by
    intro e he
    apply (phase_representative_eq_iff (vertexCoordinates X) ρ _ _).mpr
    apply phase_connected_of_dist_le
    have heq : vertexCoordinates X e.1 = vertexCoordinates X e.2 := by
      funext d
      exact hX e he d
    rw [heq,dist_self]
    exact hρ
  have hQ : ∀ e ∈ Q, p e.1 = p e.2 := by
    intro e he
    apply (phase_representative_eq_iff (vertexCoordinates X) ρ _ _).mpr
    apply phase_connected_of_dist_le
    have heq : vertexCoordinates Y e.1 = vertexCoordinates Y e.2 := by
      funext d
      exact hY e he d
    calc
      _ ≤ dist (vertexCoordinates X e.1) (vertexCoordinates Y e.1) +
            dist (vertexCoordinates Y e.1) (vertexCoordinates X e.2) := dist_triangle _ _ _
      _ ≤ ‖X-Y‖ + ‖X-Y‖ := by
        apply add_le_add (physical_vertex_distance_le X Y e.1)
        rw [heq,dist_comm]
        exact physical_vertex_distance_le X Y e.2
      _ = ρ := by dsimp [ρ]; ring
  have hZ : ‖X-Z‖ ≤ (n:ℝ)*ρ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (n:ℝ)*ρ)).mpr
    intro d
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (n:ℝ)*ρ)).mpr
    intro i
    have h := phase_cluster_diameter (vertexCoordinates X) ρ hρ (phase_representative_connected _ _ i)
    rw [Fintype.card_fin,dist_eq_norm] at h
    exact (norm_le_pi_norm (vertexCoordinates X i - vertexCoordinates X (p i)) d).trans h
  refine ⟨Z,⟨fun e he d => by change X d (p e.1) = X d (p e.2); rw [hP e he],
    fun e he d => by change X d (p e.1) = X d (p e.2); rw [hQ e he]⟩,?_,?_⟩
  · dsimp [ρ] at hZ
    convert hZ using 1 <;> ring
  · calc
      ‖Y-Z‖ ≤ ‖Y-X‖ + ‖X-Z‖ := by
        simpa only [dist_eq_norm] using dist_triangle Y X Z
      _ ≤ ‖X-Y‖ + (n:ℝ)*ρ := by rw [norm_sub_rev Y X]; exact add_le_add (le_refl _) hZ
      _ = (2*(n:ℝ)+1)*‖X-Y‖ := by dsimp [ρ]; ring

end V12Separation

end Wells.ContributionField.Internal
