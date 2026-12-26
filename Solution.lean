module

public import FieldCore

@[expose] public section

namespace Wells.ContributionField

open scoped BigOperators
open Set TopologicalSpace
open scoped Distributions
open LineDeriv
open MeasureTheory
open MeasureTheory Set Filter
open scoped BigOperators Topology
open Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology RealInnerProductSpace ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Set Filter TopologicalSpace MeasureTheory
open scoped BigOperators Topology ENNReal
open Set MeasureTheory
open Set MeasureTheory
open scoped ContDiff
open scoped ContDiff
open Set MeasureTheory


/-! Shared distribution/test constructors must precede unrelated coordinate
lemmas so Lean assigns the same auxiliary proof names in the independent
Challenge and Solution exports. No declaration body is changed. -/
section PalomarStatementConstructors
open Set Filter MeasureTheory TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ}

abbrev FullTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  TestFunction (⊤ : Opens E) ℝ ⊤

abbrev FullDists (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  FullTests E →L[ℝ] ℝ

noncomputable def phaseLeft (n m D : ℕ) : PhaseConfig (n+m) D →L[ℝ] PhaseConfig n D :=
  (show PhaseConfig (n+m) D →ₗ[ℝ] PhaseConfig n D from
    {toFun := fun X d i => X d (Fin.castAdd m i)
     map_add' := by intros; rfl
     map_smul' := by intros; rfl}).toContinuousLinearMap

noncomputable def phaseRight (n m D : ℕ) : PhaseConfig (n+m) D →L[ℝ] PhaseConfig m D :=
  (show PhaseConfig (n+m) D →ₗ[ℝ] PhaseConfig m D from
    {toFun := fun X d i => X d (Fin.natAdd n i)
     map_add' := by intros; rfl
     map_smul' := by intros; rfl}).toContinuousLinearMap

/-- Actual compactly supported smooth tensor test on the combined
configuration, with no restriction on cross-component collisions. -/
noncomputable def phaseProductTest (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D)) :
    FullTests (PhaseConfig (n+m) D) where
  toFun := fun X => f (phaseLeft n m D X)*g (phaseRight n m D X)
  contDiff' := (f.contDiff.comp (phaseLeft n m D).contDiff).mul
    (g.contDiff.comp (phaseRight n m D).contDiff)
  hasCompactSupport' := by
    obtain ⟨L,hL,hf⟩ := phase_compact_vertex_bound _ f.hasCompactSupport
    obtain ⟨M,hM,hg⟩ := phase_compact_vertex_bound _ g.hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max L M))
    intro X hX
    change f (phaseLeft n m D X)*g (phaseRight n m D X) ≠ 0 at hX
    have hf0 := left_ne_zero_of_mul hX
    have hg0 := right_ne_zero_of_mul hX
    have hfv := hf _ (subset_tsupport _ hf0)
    have hgv := hg _ (subset_tsupport _ hg0)
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro d
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact (norm_le_pi_norm (vertexCoordinates (phaseLeft n m D X) i) d).trans
        ((hfv i).trans (le_max_left _ _))
    · exact (norm_le_pi_norm (vertexCoordinates (phaseRight n m D X) j) d).trans
        ((hgv j).trans (le_max_right _ _))
  tsupport_subset' := subset_univ _

noncomputable def phaseProductBilinear (n m D : ℕ) :
    FullTests (PhaseConfig n D) →ₗ[ℝ] FullTests (PhaseConfig m D) →ₗ[ℝ] FullTests (PhaseConfig (n+m) D) where
  toFun f :=
    { toFun := fun g => phaseProductTest f g
      map_add' := by
        intro g h
        ext x
        change f (phaseLeft n m D x)*(g (phaseRight n m D x)+h (phaseRight n m D x)) = _
        rw [mul_add]
        rfl
      map_smul' := by
        intro c g
        ext x
        change f (phaseLeft n m D x)*(c*g (phaseRight n m D x)) = c*(f (phaseLeft n m D x)*g (phaseRight n m D x))
        ring }
  map_add' f h := by
    ext g x
    change (f (phaseLeft n m D x)+h (phaseLeft n m D x))*g (phaseRight n m D x) = _
    rw [add_mul]
    rfl
  map_smul' c f := by
    ext g x
    change (c*f (phaseLeft n m D x))*g (phaseRight n m D x) = c*(f (phaseLeft n m D x)*g (phaseRight n m D x))
    ring

noncomputable def combinedFactorizationDefect (T : FullDists (PhaseConfig n D)) (U : FullDists (PhaseConfig m D))
    (V : FullDists (PhaseConfig (n+m) D)) :
    FullTests (PhaseConfig n D) →ₗ[ℝ] FullTests (PhaseConfig m D) →ₗ[ℝ] ℝ where
  toFun f := V.toLinearMap.comp (phaseProductBilinear n m D f) - T f • U.toLinearMap
  map_add' f g := by
    ext h
    change V ((phaseProductBilinear n m D (f+g)) h)-T (f+g)*U h =
      (V ((phaseProductBilinear n m D f) h)-T f*U h)+(V ((phaseProductBilinear n m D g) h)-T g*U h)
    simp only [map_add,LinearMap.add_apply]
    ring
  map_smul' c f := by
    ext h
    change V ((phaseProductBilinear n m D (c • f)) h)-T (c • f)*U h =
      c*(V ((phaseProductBilinear n m D f) h)-T f*U h)
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring

end PalomarStatementConstructors


section V12Sharp
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A cardinal cutoff of degree k vanishes to every strictly lower
full differential order, not merely in one-dimensional notation. -/
theorem cardinal_basis_lower_full_jet (ρ : ℝ) (hρ : 0 < ρ) (j k : ℕ) (hj : j < k) :
    iteratedFDeriv ℝ j (coordinateBasis ρ hρ k) 0 = 0 := by
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,coordinate_basis_jet,if_neg (Nat.ne_of_lt hj),norm_zero]

/-- Full jet product estimate with a degree budget: extracting order k
uses exactly k units of the available total transverse order. -/
theorem coordinate_basis_lift_budget_zero (J : Finset I) (i : I) (hi : i ∈ J)
    (ρ : ℝ) (hρ : 0 < ρ) (m k : ℕ)
    (g : CoordinateTests {j : I // j ≠ i})
    (hg : ∀ y ∈ coordinateFace (coordinateRemainingFace J i), ∀ l ≤ m-k,
      iteratedFDeriv ℝ l g y = 0) :
    ∀ x ∈ coordinateFace J, ∀ l ≤ m,
      iteratedFDeriv ℝ l (coordinateBasisLift i ρ hρ k g) x = 0 := by
  intro x hx l hl
  let ψ := coordinateBasis ρ hρ k
  have hG : ContDiff ℝ ∞ ((g : CoordinateBase i → ℝ) ∘ coordinateDrop i) :=
    g.contDiff.comp (coordinateDrop i).contDiff
  have hψ : ContDiff ℝ ∞ ψ := coordinate_basis_smooth ρ hρ k
  have hP : ContDiff ℝ ∞ (fun x : I → ℝ => x i) := contDiff_apply ℝ (fun _ : I => ℝ) i
  have hψi : ContDiff ℝ ∞ (fun x : I → ℝ => ψ (x i)) := hψ.comp hP
  have h := norm_iteratedFDeriv_mul_le hG hψi x (by simp : l ≤ (∞ : WithTop ℕ∞))
  have hs : (∑ j ∈ Finset.range (l+1), (l.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j ((g : CoordinateBase i → ℝ) ∘ coordinateDrop i) x‖ *
      ‖iteratedFDeriv ℝ (l-j) (fun x : I → ℝ => ψ (x i)) x‖) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hsmall : j ≤ m-k
    · have hz := finite_zero_jet_comp g (coordinateDrop i) g.contDiff (coordinateDrop i).contDiff x j
        (fun a ha => hg _ (coordinate_drop_mem_remaining_face J i x hx) a (ha.trans hsmall))
      rw [hz,norm_zero,mul_zero,zero_mul]
    · have hlt : l-j < k := by omega
      have hz := finite_zero_jet_comp ψ (fun x : I → ℝ => x i) hψ hP x (l-j) (by
        intro a ha
        rw [hx i hi]
        exact cardinal_basis_lower_full_jet ρ hρ a k (lt_of_le_of_lt ha hlt))
      change iteratedFDeriv ℝ (l-j) (fun x : I → ℝ => ψ (x i)) x = 0 at hz
      rw [hz,norm_zero,mul_zero]
  rw [hs] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- The remaining intersection budget is m-k, rather than the older
conservative bound m. Thus repeated normal extraction cannot spend
the original finite total degree multiple times. -/
theorem coordinate_face_coefficients_sharp_budget (J : Finset I) (i : I) (hi : i ∈ J)
    (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (T : CoordinateTests I →L[ℝ] ℝ)
    (hz : coordinateFaceAnnihilates J m T) (k : Fin (m+1)) :
    coordinateFaceAnnihilates (coordinateRemainingFace J i) (m-(k:ℕ))
      (coordinateFaceCoefficients i ρ hρ m T k) := by
  intro g hg
  exact hz _ (coordinate_basis_lift_budget_zero J i hi ρ hρ m k g hg)

/-- If the chosen order l is smaller than k, all jets of the k-th
cardinal lift vanish on the single normal face. -/
theorem coordinate_basis_lift_lower_zero (i : I) (ρ : ℝ) (hρ : 0 < ρ)
    (l k : ℕ) (hlk : l < k) (g : CoordinateTests {j : I // j ≠ i}) :
    ∀ x ∈ coordinateFace ({i} : Finset I), ∀ j ≤ l,
      iteratedFDeriv ℝ j (coordinateBasisLift i ρ hρ k g) x = 0 := by
  apply coordinate_normal_flat_full_jet _ _ _ (coordinateBasisLift i ρ hρ k g).contDiff
  apply coordinate_single_normal_flat
  intro x hx j hj
  have h := coordinate_lift_jet_value i (coordinateBasis ρ hρ k) (coordinate_basis_smooth ρ hρ k)
    (coordinate_basis_compact ρ hρ k) g j x
  have hu := Function.update_eq_self i x
  rw [hx] at hu
  rw [hu,coordinate_basis_jet,if_neg (Nat.ne_of_lt (lt_of_le_of_lt hj hlk)),mul_zero] at h
  exact h

theorem coordinate_jet_zero_of_full_jet (i : I) (l k : ℕ) (hk : k ≤ l)
    (f : CoordinateTests I)
    (h : ∀ x ∈ coordinateFace ({i} : Finset I), ∀ j ≤ l, iteratedFDeriv ℝ j f x = 0) :
    coordinateJetLM i k f = 0 := by
  ext y
  let x := coordinateFill i y 0
  have hx : x ∈ coordinateFace ({i} : Finset I) := by
    intro j hj
    have he := Finset.mem_singleton.mp hj
    subst j
    simp [x,coordinateFill]
  have hn := rect_partialN_iterated_norm i k 0 f f.contDiff x
  rw [norm_iteratedFDeriv_zero,zero_add,h x hx k hk,norm_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- Exact (necessary and sufficient) order test on a single face.
The order is determined by nonzero coefficients, not by an a priori
power-count bound, so cancellations are respected rather than discarded. -/
theorem coordinate_face_order_iff_coefficients (i : I) (ρ : ℝ) (hρ : 0 < ρ)
    (m l : ℕ) (T : CoordinateTests I →L[ℝ] ℝ)
    (hm : coordinateFaceAnnihilates ({i} : Finset I) m T) :
    coordinateFaceAnnihilates ({i} : Finset I) l T ↔
      ∀ k : Fin (m+1), l < (k:ℕ) → coordinateFaceCoefficients i ρ hρ m T k = 0 := by
  constructor
  · intro h k hk
    ext g
    exact h _ (coordinate_basis_lift_lower_zero i ρ hρ l k hk g)
  · intro h f hf
    rw [coordinate_face_distribution_decompose {i} i (by simp) ρ hρ m T hm f]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hle : (k:ℕ) ≤ l
    · rw [coordinate_jet_zero_of_full_jet i l k hle f hf,map_zero]
    · rw [h k (Nat.lt_of_not_ge hle)]
      rfl

/-- The exact least nonnegative annihilation order (zero for the zero
distribution) is the maximum degree of any nonzero coefficient. -/
noncomputable def coordinateExactOrder (i : I) (ρ : ℝ) (hρ : 0 < ρ)
    (m : ℕ) (T : CoordinateTests I →L[ℝ] ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : Fin (m+1) => coordinateFaceCoefficients i ρ hρ m T k ≠ 0)).sup Fin.val

theorem coordinate_exact_order_iff (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m l : ℕ)
    (T : CoordinateTests I →L[ℝ] ℝ) (hm : coordinateFaceAnnihilates ({i} : Finset I) m T) :
    coordinateFaceAnnihilates ({i} : Finset I) l T ↔ coordinateExactOrder i ρ hρ m T ≤ l := by
  classical
  rw [coordinate_face_order_iff_coefficients i ρ hρ m l T hm]
  unfold coordinateExactOrder
  rw [Finset.sup_le_iff]
  constructor
  · intro h k hk
    by_contra hn
    exact (Finset.mem_filter.mp hk).2 (h k (Nat.lt_of_not_ge hn))
  · intro h k hk
    by_contra hn
    exact (Nat.not_le_of_lt hk) (h k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))

theorem coordinate_exact_order_minimal (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (T : CoordinateTests I →L[ℝ] ℝ) (hm : coordinateFaceAnnihilates ({i} : Finset I) m T) :
    coordinateFaceAnnihilates ({i} : Finset I) (coordinateExactOrder i ρ hρ m T) T ∧
    ∀ l < coordinateExactOrder i ρ hρ m T, ¬ coordinateFaceAnnihilates ({i} : Finset I) l T := by
  refine ⟨(coordinate_exact_order_iff i ρ hρ m _ T hm).mpr le_rfl,?_⟩
  intro l hl h
  exact (Nat.not_le_of_lt hl) ((coordinate_exact_order_iff i ρ hρ m l T hm).mp h)

end V12Sharp

section V12Union
open Set TopologicalSpace
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- Every ordered pair has a full labeled face-jet space. A shared
intersection can occur in several such spaces without deleting labels. -/
abbrev PhysicalPairJets (n D m : ℕ) (e : CollisionPair n) :=
  ∀ (_ : PairDiagonal n D e) (k : Fin (m+1)),
    ContinuousMultilinearMap ℝ (fun _ : Fin (k:ℕ) => PhaseConfig n D) ℝ

/-- An exact algebraic decomposition on the full union of physical
diagonals. Starting with the realizable compatible jet range, extend
linearly to the product and then split across every retained pair.
This theorem does not claim continuity of arbitrary linear extensions. -/
theorem physical_union_jet_algebraic_decomposition {Ω : Opens (PhaseConfig n D)}
    (m : ℕ) (T : 𝓓'(Ω, ℝ))
    (hz : ∀ f : 𝓓(Ω, ℝ), collisionJetZero m f → T f = 0) :
    ∃ C : ∀ e : CollisionPair n, PhysicalPairJets n D m e →ₗ[ℝ] ℝ,
      ∀ f : 𝓓(Ω, ℝ), T f = ∑ e : CollisionPair n, C e (collisionJetMap Ω m f e) := by
  classical
  obtain ⟨P,hP⟩ := collision_jet_range_factorization m T hz
  obtain ⟨L,hL⟩ := P.exists_extend
  let C : ∀ e : CollisionPair n, PhysicalPairJets n D m e →ₗ[ℝ] ℝ :=
    fun e => L.comp (LinearMap.single ℝ (PhysicalPairJets n D m) e)
  refine ⟨C,?_⟩
  intro f
  have he := DFunLike.congr_fun hL ((collisionJetMap Ω m).rangeRestrict f)
  change L (collisionJetMap Ω m f) = P ((collisionJetMap Ω m).rangeRestrict f) at he
  calc
    T f = L (collisionJetMap Ω m f) := (hP f).symm.trans he.symm
    _ = L (∑ e : CollisionPair n, Pi.single e (collisionJetMap Ω m f e)) :=
      congrArg L (LinearMap.sum_single_apply (PhysicalPairJets n D m) _).symm
    _ = ∑ e : CollisionPair n, C e (collisionJetMap Ω m f e) := by rw [map_sum]; rfl

/-- For the actual graph-prescribed phase extensions, the entire union,
including every overlapping physical diagonal and arbitrary dimension,
has an algebraic pairwise decomposition of its phase-ratio difference. -/
theorem actual_physical_union_jet_decomposition {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q q' : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∃ C : ∀ e : CollisionPair n, PhysicalPairJets n D (graphJetOrder edges dirs) e →ₗ[ℝ] ℝ,
        ∀ f : 𝓓(Ω, ℝ), (T-U) f =
          ∑ e : CollisionPair n, C e (collisionJetMap Ω (graphJetOrder edges dirs) f e) := by
  obtain ⟨T,U,hT,hU,hz⟩ := forest_global_scheme_finite_jet_zero
    (Ω := Ω) edges src dst mass dirs q q' hq hq1 hq' hq'1 hn hNL
  exact ⟨T,U,hT,hU,physical_union_jet_algebraic_decomposition _ (T-U)
    (fun f hf => (hz f hf).2.2.2)⟩

/-- If an intersection-supported distribution is reassigned between
two components, the retained total is unchanged. Global stratum
coefficients cannot in general be individually canonical. -/
theorem overlap_reallocation_preserves_total {Ω : Opens (PhaseConfig n D)}
    (A B H : 𝓓'(Ω, ℝ)) : (A+H)+(B-H) = A+B := by
  abel

end V12Union

section V12Continuous
open scoped BigOperators
variable {A : Type*} [AddCommGroup A] [Module ℝ A]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]

/-- Continuous splitting across a finite family of retained jet labels.
The premise is a bound by a continuous seminorm on the product of
the independently specified face-jet spaces. Hahn-Banach is used only
after the compatible range is factored exactly. -/
theorem bounded_family_continuous_decomposition
    (F : A →ₗ[ℝ] (∀ j, V j)) (T : A →ₗ[ℝ] ℝ)
    (p : Seminorm ℝ (∀ j, V j)) (hp : Continuous p)
    (h : ∀ a, |T a| ≤ p (F a)) :
    ∃ C : ∀ j, V j →L[ℝ] ℝ,
      (∀ a, T a = ∑ j : J, C j (F a j)) ∧
      ∀ j v, |C j v| ≤ p (Pi.single j v) := by
  classical
  have hk : LinearMap.ker F ≤ LinearMap.ker T := by
    intro a ha
    change F a = 0 at ha
    change T a = 0
    have hb := h a
    rw [ha,map_zero] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  let P := ((LinearMap.ker F).liftQ T hk).comp F.quotKerEquivRange.symm.toLinearMap
  have hP : ∀ a, P (F.rangeRestrict a) = T a := by
    intro a
    change ((LinearMap.ker F).liftQ T hk) (F.quotKerEquivRange.symm (F.rangeRestrict a)) = T a
    have he : F.quotKerEquivRange.symm (F.rangeRestrict a) = (LinearMap.ker F).mkQ a :=
      F.quotKerEquivRange_symm_apply_image a (F.mem_range_self a)
    rw [he]
    rfl
  have hbound : ∀ z : LinearMap.range F, P z ≤ p z.val := by
    intro z
    obtain ⟨a,ha⟩ := z.property
    have he : F.rangeRestrict a = z := Subtype.ext ha
    rw [← he,hP]
    exact (le_abs_self _).trans (h a)
  obtain ⟨L,hL,hLp⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real
    (LinearMap.range F) P hp hbound
  let C : ∀ j, V j →L[ℝ] ℝ := fun j => L.comp (ContinuousLinearMap.single ℝ V j)
  refine ⟨C,?_ ,?_⟩
  · intro a
    have he := (hL (F.rangeRestrict a)).trans (hP a)
    change L (F a) = T a at he
    rw [← he]
    exact (ContinuousLinearMap.sum_comp_single ℝ V L (F a)).symm
  · intro j v
    exact hLp (Pi.single j v)

end V12Continuous

section V12Extraction
open Set TopologicalSpace
open scoped ContDiff Distributions Topology
variable {n D : ℕ}

/-- For every physical intersection and every chosen normal coordinate,
actual continuous coefficient distributions exist and are unique, with
each extracted coefficient preserving the reduced total-order budget. -/
theorem physical_intersection_distribution_extract
    (P : Finset (Fin n × Fin n)) (m : ℕ)
    (i : Fin D × Fin n) (hi : i ∈ physicalNormalLabels (D := D) (physicalPairRepresentative P D))
    (ρ : ℝ) (hρ : 0 < ρ)
    (T : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤ →L[ℝ] ℝ)
    (hT : ∀ f : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤,
      (∀ X ∈ physicalPairIntersection P, ∀ k ≤ m, iteratedFDeriv ℝ k f X = 0) → T f = 0) :
    ∃! C : Fin (m+1) → (CoordinateTests {j : Fin D × Fin n // j ≠ i} →L[ℝ] ℝ),
      (∀ f : CoordinateTests (Fin D × Fin n),
        T (linearChartCLM (physicalRepresentativeChart (physicalPairRepresentative P D)
          (physical_pair_representative_idempotent P D)) f) =
          ∑ k : Fin (m+1), C k (coordinateJetLM i k f)) ∧
      ∀ k : Fin (m+1), coordinateFaceAnnihilates
        (coordinateRemainingFace (physicalNormalLabels (D := D) (physicalPairRepresentative P D)) i)
        (m-(k:ℕ)) (C k) := by
  let W := T.comp (linearChartCLM (physicalRepresentativeChart (D := D)
    (physicalPairRepresentative P D) (physical_pair_representative_idempotent P D)))
  let S := physicalNormalLabels (D := D) (physicalPairRepresentative P D)
  have hz : coordinateFaceAnnihilates S m W := physical_intersection_counterterm_transport P m T hT
  refine ⟨coordinateFaceCoefficients i ρ hρ m W,⟨?_,?_⟩,?_⟩
  · exact coordinate_face_distribution_decompose S i hi ρ hρ m W hz
  · intro k
    exact coordinate_face_coefficients_sharp_budget S i hi ρ hρ m W hz k
  · intro C hC
    exact coordinate_face_coefficients_unique i ρ hρ m W C hC.1

end V12Extraction


section V12Uniform
open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- Explicit derivative order from the finite retained forest ledger.
This depends on the graph and configuration dimensions, not the
compact support, phase ratio, or chart cutoffs. -/
noncomputable def forestUniformDerivativeOrder (n D : ℕ) (g : Finset (Fin n) → ℕ) : ℕ :=
  (Finset.univ : Finset ({p : Fin n → Fin n // ∀ i, p i ≤ i} × Finset (Finset (Fin n)))).sup
    (fun a => rectMixedOrder (physicalForestStages (D := D) a.2 g))

theorem all_forest_parameter_explicit_order (n D : ℕ) (A : ℝ)
    (g : Finset (Fin n) → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : Compacts (PhaseConfig n D)) (f : 𝓓_{K}(PhaseConfig n D, ℝ))
        (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (F : Finset (Finset (Fin n)))
        (z : ForestParameter n D → ℝ), z ∈ Icc (0 : ForestParameter n D → ℝ) 1 →
      ‖rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f) z‖ ≤
        (C * ((Finset.range (forestUniformDerivativeOrder n D g+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f) *
        rectGainProduct (physicalForestStages F g) z := by
  classical
  let Parents := {p : Fin n → Fin n // ∀ i, p i ≤ i}
  let Codes := Parents × Finset (Finset (Fin n))
  let N := forestUniformDerivativeOrder n D g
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
  refine ⟨C,hC,?_⟩
  intro K f p hp F z hz
  let a : Codes := (⟨p,hp⟩,F)
  let S := (Finset.range (N+1)).sup (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
  have hc : c a ≤ C := Finset.single_le_sum (fun j _ => (h j).1) (Finset.mem_univ a)
  have hS : 0 ≤ S f := apply_nonneg _ _
  apply rect_forest_remainder_product_bound_infty _ (physical_forest_stages_distinct F g) _
    (forest_pullback_smooth_infty p hp F A f f.contDiff) _ (mul_nonneg hC hS) _ z hz
  intro y hy
  exact ((h a).2 K f y hy).trans (mul_le_mul_of_nonneg_right hc hS)

theorem forest_corrected_test_explicit_order {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/r) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Compacts (PhaseConfig n D))
      (f : 𝓓_{K}(PhaseConfig n D, ℝ)) p b X, X ∈ phasePhysicalChart r L p b →
      |forestCorrectedTest p b r A (componentRequiredGain edges src dst weight D) f X| ≤
        (C * ((Finset.range (forestUniformDerivativeOrder n D (componentRequiredGain edges src dst weight D)+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f) *
        r^(∑ k ∈ Finset.range (Finset.univ.sup b), codedTaylorGain edges src dst weight D p b k) := by
  classical
  let g := componentRequiredGain edges src dst weight D
  obtain ⟨C,hC,hbound⟩ := all_forest_parameter_explicit_order n D A g
  refine ⟨C,hC,?_⟩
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

theorem corrected_chart_integral_explicit_order (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hA : 0 < A)
    (hAb : max L ((n:ℝ)/r) ≤ A) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Compacts (PhaseConfig n D))
      (f : 𝓓_{K}(PhaseConfig n D, ℝ)) (a : PhaseCode n),
      ‖correctedChartIntegral edges src dst mass dirs r L A f a‖ ≤
        (C * ((Finset.range (forestUniformDerivativeOrder n D (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D)+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f) *
        r^(Finset.univ.sup a.2) := by
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  let N := forestUniformDerivativeOrder n D g
  obtain ⟨C,hC,hR⟩ := forest_corrected_test_explicit_order (D := D) edges src dst (fun e => (dirs e).length+2) r L A hr hr1 hA hAb hNL
  let B := ((2*max L (n:ℝ))^n)^D * phaseGraphConstant edges dirs / r^(D*n)
  have hB : 0 ≤ B := by dsimp [B]; have := phase_graph_constant_nonnegative edges dirs; positivity
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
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

/-- The actual graph-prescribed extensions have a finite order uniform
over all compact supports. Constants may depend on the compact, but
the order is fixed by the graph's full labeled forest ledger. -/
theorem forest_chart_prescription_uniform_order {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (T : 𝓓'(Ω,ℝ)) (hT : forestChartPrescription edges src dst mass dirs q T)
    (K : Compacts (PhaseConfig n D)) (hK : (K : Set (PhaseConfig n D)) ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓓_{K}(PhaseConfig n D,ℝ),
      ‖T (TestFunction.ofSupportedIn hK f)‖ ≤ C *
        ((Finset.range (forestUniformDerivativeOrder n D
          (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D)+1)).sup
          (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)) f := by
  classical
  let r := q^n
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  obtain ⟨L,hL,hb⟩ := phase_compact_vertex_bound (K : Set (PhaseConfig n D)) K.isCompact
  let A := max 1 (max L ((n:ℝ)/r))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAb : max L ((n:ℝ)/r) ≤ A := le_max_right _ _
  obtain ⟨C,hC,hbound⟩ := corrected_chart_integral_explicit_order edges src dst mass dirs r L A hr hr1 hL.le hA hAb hNL
  let G : PhaseCode n → ℝ := fun a => r^(Finset.univ.sup a.2)
  have hG : Summable G := by
    apply (summable_prod_of_nonneg (fun _ => pow_nonneg hr.le _)).2
    exact ⟨fun _ => depth_vector_max_geometric q hq.le hq1 n,(hasSum_fintype _).summable⟩
  have hGpos : 0 ≤ ∑' a, G a := tsum_nonneg (fun _ => pow_nonneg hr.le _)
  refine ⟨C*(∑' a,G a),mul_nonneg hC hGpos,?_⟩
  intro f
  let S := (Finset.range (forestUniformDerivativeOrder n D
    (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D)+1)).sup
    (ContDiffMapSupportedIn.seminorm ℝ (PhaseConfig n D) ℝ ⊤ K)
  let V : PhaseCode n → ℝ := correctedChartIntegral edges src dst mass dirs r L A f
  have hsum : Summable (fun a => ‖V a‖) := by
    simpa [V,r,correctedChartIntegral,Real.norm_eq_abs] using
      forest_corrected_graph_chart_series_infty edges src dst mass dirs q L A hq hq1 hn hL.le hA hAb hNL f f.contDiff
  have hTs : T (TestFunction.ofSupportedIn hK f) = ∑' a,V a := by
    apply hT _ L A hL.le hA hAb
    intro X hX i
    exact hb X (f.tsupport_subset hX) i
  rw [hTs]
  have hmajor : ∀ a, ‖V a‖ ≤ (C*S f)*G a := fun a => hbound K f a
  have ht := Summable.tsum_le_tsum hmajor hsum (hG.mul_left (C*S f))
  calc
    _ ≤ ∑' a, ‖V a‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' a, (C*S f)*G a := ht
    _ = _ := by rw [tsum_mul_left]; ring

end V12Uniform

section V12Shell
open Set Filter
open scoped BigOperators Topology
variable {ι : Type*}

/-- For undifferentiated massless retained edges the inverse-square
scaling holds with equality, rather than only an upper estimate. -/
theorem massless_labeled_scaling_exact (edges : Finset ι)
    (dist : ι → ℝ) (q : ℝ) (hq : 0 < q) (hd : ∀ e ∈ edges, 0 < dist e) :
    q^(2*edges.card) * (∏ e ∈ edges, heatRadialKernel 0 (q*dist e)) =
      ∏ e ∈ edges, heatRadialKernel 0 (dist e) := by
  calc
    _ = ∏ e ∈ edges, q^2 * heatRadialKernel 0 (q*dist e) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,← pow_mul]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e he
      rw [heat_radial_massless,heat_radial_massless]
      have hp := Real.pi_ne_zero
      have hde := (hd e he).ne'
      field_simp [hq.ne',hp,hde]

/-- With nonzero shell coefficient and exact power-law scaling, the
strict gain threshold is necessary AND sufficient for summability.
No cancellation assumption is made in this positive shell model. -/
theorem exact_positive_shell_gain_iff (d s g : ℕ) (q C : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) :
    Summable (fun k : ℕ => C * (q^(d+g)/q^s)^k) ↔ requiredScaleGain d s ≤ g := by
  have hratio : 0 ≤ q^(d+g)/q^s := by positivity
  have hs : Summable (fun k : ℕ => C * (q^(d+g)/q^s)^k) ↔
      Summable (fun k : ℕ => (q^(d+g)/q^s)^k) := by
    constructor
    · intro h
      have he := h.mul_left C⁻¹
      simpa [← mul_assoc,inv_mul_cancel₀ hC.ne'] using he
    · intro h
      exact h.mul_left C
  rw [hs,summable_geometric_iff_norm_lt_one,Real.norm_eq_abs,abs_of_nonneg hratio,
    div_lt_iff₀ (pow_pos hq _),one_mul,pow_lt_pow_iff_right_of_lt_one₀ hq hq1]
  unfold requiredScaleGain
  omega

end V12Shell

section V12Interaction
open Set TopologicalSpace
open scoped ContDiff Distributions Topology
variable {n : ℕ} {ι : Type*}

/-- The total weighted incidence of a four-dimensional local vertex is
at most four: each attached field and each derivative carries one unit.
Derivative budgets are kept separately from the edge/leg labels. -/
def dimensionFourVertexBudget (edges : Finset ι) (src dst : ι → Fin n)
    (external derivativeBudget : Fin n → ℕ) : Prop :=
  ∀ v, labeledIncidence edges src dst v + external v + derivativeBudget v ≤ 4

theorem dimension_four_block_budget (edges : Finset ι) (src dst : ι → Fin n)
    (external derivativeBudget : Fin n → ℕ) (B : Finset (Fin n))
    (h : dimensionFourVertexBudget edges src dst external derivativeBudget) :
    2*(blockInternalEdges edges src dst B).card +
      (∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) +
      (∑ v ∈ B, derivativeBudget v) ≤ 4*B.card := by
  have hs := Finset.sum_le_sum (s := B) (fun v _ => h v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
  have he : 2*(blockInternalEdges edges src dst B).card +
      (∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) =
      ∑ v ∈ B, (labeledIncidence edges src dst v + external v) := by
    rw [← block_internal_incidence_total,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact block_incidence_preserved edges src dst B external v
  rw [he,Finset.sum_add_distrib]
  simpa [mul_comm] using hs

/-- Every internal derivative is counted with the original edge label. -/
theorem component_weight_derivative_ledger (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (B : Finset (Fin n)) :
    componentEdgeWeight edges src dst (fun e => (dirs e).length+2) B =
      2*(blockInternalEdges edges src dst B).card +
        ∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length := by
  change (∑ e ∈ blockInternalEdges edges src dst B, ((dirs e).length+2)) = _
  rw [Finset.sum_add_distrib]
  simp [add_comm,mul_comm]

/-- A nontrivial divergent block can be replaced by a local vertex
without exceeding dimension four. The internal derivatives and any
surviving derivatives must be allocated within the original vertex
budgets; this is an explicit conservation condition, not an omission. -/
theorem dimension_four_contraction_closure (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivativeBudget : Fin n → ℕ) (B : Finset (Fin n))
    (h : dimensionFourVertexBudget edges src dst external derivativeBudget)
    (surviving order : ℕ)
    (halloc : (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) + surviving ≤
      ∑ v ∈ B, derivativeBudget v)
    (horder : order < componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B) :
    (∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) + surviving + order ≤ 4 := by
  have hc := dimension_four_block_budget edges src dst external derivativeBudget B h
  unfold componentRequiredGain at horder
  split at horder
  · rename_i hB
    rw [component_weight_derivative_ledger] at horder
    unfold requiredScaleGain at horder
    omega
  · omega

/-- The strict gain is a sharp arithmetic threshold for the chosen
power-count majorant. The next smaller nonnegative gain fails clearance. -/
theorem component_gain_strict_threshold (edges : Finset ι) (src dst : ι → Fin n)
    (weight : ι → ℕ) (D : ℕ) (B : Finset (Fin n)) (hB : 1 < B.card) (g : ℕ) :
    componentEdgeWeight edges src dst weight B < D*(B.card-1)+g ↔
      componentRequiredGain edges src dst weight D B ≤ g := by
  unfold componentRequiredGain
  rw [if_pos hB]
  unfold requiredScaleGain
  omega

/-- For a pure quartic graph the external field count is even on
every block, by retention of both incidences of each internal edge. -/
theorem quartic_boundary_even (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (external : Fin n → ℕ)
    (hval : ∀ v ∈ B, labeledIncidence edges src dst v + external v = 4) :
    (∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) % 2 = 0 := by
  have h := block_quartic_count_exact edges src dst B external hval
  omega

/-- For the undifferentiated quartic theory the retained boundary and
Taylor order are one of the vacuum, two-field, or four-field budgets.
There is no subtraction of a six-or-more-leg block. -/
theorem quartic_local_operator_budget (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (external : Fin n → ℕ)
    (hval : ∀ v ∈ B, labeledIncidence edges src dst v + external v = 4) (order : ℕ)
    (horder : order < componentRequiredGain edges src dst (fun _ => 2) 4 B) :
    let E := ∑ v ∈ B, blockBoundaryIncidence edges src dst B external v
    (E = 0 ∧ order ≤ 4) ∨ (E = 2 ∧ order ≤ 2) ∨ (E = 4 ∧ order = 0) := by
  dsimp only
  have hc := block_quartic_count_exact edges src dst B external hval
  have he := quartic_boundary_even edges src dst B external hval
  have hw : componentEdgeWeight edges src dst (fun _ => 2) B =
      2*(blockInternalEdges edges src dst B).card := by
    change (∑ e ∈ blockInternalEdges edges src dst B, (2 : ℕ)) = _
    simp [mul_comm]
  unfold componentRequiredGain at horder
  split at horder
  · rename_i hB
    rw [hw] at horder
    unfold requiredScaleGain at horder
    omega
  · omega

/-- Explicitly combine existence of the all-order graph distributions
with the dimension-four local contraction budget. This is graphwise
perturbative UV renormalization, not a nonperturbative interacting
Wightman or Osterwalder-Schrader field construction. -/
theorem dimension_four_graphwise_extension_and_closure {Ω : Opens (PhaseConfig n 4)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivativeBudget : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivativeBudget)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T : 𝓓'(Ω, ℝ), forestChartPrescription edges src dst mass dirs q T ∧
      (∀ f : 𝓓(Ω, ℝ), tsupport f ⊆ phaseRegularLocus n 4 →
        T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X) ∧
      ∀ B : Finset (Fin n), ∀ surviving order : ℕ,
        (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) + surviving ≤
          ∑ v ∈ B, derivativeBudget v →
        order < componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B →
        (∑ v ∈ B, blockBoundaryIncidence edges src dst B external v) + surviving + order ≤ 4 := by
  obtain ⟨T,hT,hreg⟩ := forest_global_renormalized_distribution (Ω := Ω)
    edges src dst mass dirs q hq hq1 hn hNL
  refine ⟨T,?_,hreg,?_⟩
  · intro f L A hL hA hAb hbound
    exact (hT f L A hL hA hAb hbound).2
  · intro B surviving order halloc horder
    exact dimension_four_contraction_closure edges src dst dirs external derivativeBudget B h surviving order halloc horder

end V12Interaction



section V13ZeroGain
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- Distinct collision labels describe proper linear subspaces whenever
there is at least one spatial coordinate. -/
theorem physical_pair_diagonal_null (hD : 0 < D) (i j : Fin n) (hij : i ≠ j) :
    volume {X : PhaseConfig n D | vertexCoordinates X i = vertexCoordinates X j} = 0 := by
  let d : Fin D := ⟨0,hD⟩
  let L : PhaseConfig n D →ₗ[ℝ] ℝ :=
    { toFun := fun X => X d i - X d j
      map_add' := by intro X Y; change (X d i + Y d i) - (X d j + Y d j) = _; change _ = (X d i - X d j) + (Y d i - Y d j); ring
      map_smul' := by intro c X; change c * X d i - c * X d j = _; change _ = c * (X d i - X d j); ring }
  have hproper : LinearMap.ker L ≠ ⊤ := by
    intro h
    let X : PhaseConfig n D := fun _ k => if k = i then 1 else 0
    have hx : X ∈ LinearMap.ker L := by rw [h]; trivial
    have hz : L X = 0 := LinearMap.mem_ker.mp hx
    change (if i = i then (1:ℝ) else 0) - (if j = i then 1 else 0) = 0 at hz
    simp [hij.symm] at hz
  apply measure_mono_null _ (Measure.addHaar_submodule volume (LinearMap.ker L) hproper)
  intro X hx
  apply LinearMap.mem_ker.mpr
  change X d i - X d j = 0
  exact sub_eq_zero.mpr (congrFun hx d)

/-- The retained collision union, not merely the total diagonal, is
Lebesgue-null. No labels have to be identified to prove this. -/
theorem physical_collision_union_null (hD : 0 < D) :
    volume (phaseRegularLocus n D)ᶜ = 0 := by
  classical
  have he : (phaseRegularLocus n D)ᶜ =
      ⋃ e : CollisionPair n, {X : PhaseConfig n D | vertexCoordinates X e.val.1 = vertexCoordinates X e.val.2} := by
    ext X
    constructor
    · intro h
      change ¬ Function.Injective (vertexCoordinates X) at h
      rw [Function.Injective] at h
      push_neg at h
      obtain ⟨i,j,hij,hne⟩ := h
      exact mem_iUnion.mpr ⟨⟨(i,j),hne⟩,hij⟩
    · intro h hreg
      obtain ⟨e,he⟩ := mem_iUnion.mp h
      exact e.property (hreg he)
  rw [he]
  exact measure_iUnion_null fun e => physical_pair_diagonal_null hD e.val.1 e.val.2 e.property

/-- If every component clears power counting without Taylor gain,
the actual chart prescription leaves each original test unchanged. -/
theorem forest_corrected_test_zero_gain (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (X : PhaseConfig n D) (hX : X ∈ phasePhysicalChart r L p b)
    (g : Finset (Fin n) → ℕ) (hg : ∀ B, g B = 0) (f : PhaseConfig n D → ℝ) :
    forestCorrectedTest p b r A g f X = f X := by
  have hI := phase_vertex_chart_injective r L hr.le p b _ hX
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hX hI
  have hp : ∀ i, p i ≤ i := by
    intro i
    rw [← hparent i]
    exact phase_parent_le _ hI r hr hr1 i
  have he : ∀ F, physicalForestStages (D := D) F g = [] := by
    intro F
    simp [physicalForestStages,hg]
  unfold forestCorrectedTest
  rw [dif_pos hp,he]
  exact forest_pullback_reconstructs_original r L A hr hr1 hA p hp b X hX _
    (fun i => Finset.le_sup (Finset.mem_univ i)) f

/-- In the no-divergent-block sector, the actual corrected chart
series is the absolutely integrable unmodified graph integral. The
collision union can be ignored only as a measure-zero set. -/
theorem zero_gain_chart_series_is_original (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hD : 0 < D)
    (hL : 0 ≤ L) (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (hg : ∀ B, componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B = 0)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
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
    rw [forest_corrected_test_zero_gain r L A hr hr1 hA a.1 a.2 X hX g hg f]
  have hi : ∀ a, IntegrableOn H (S a) := by
    intro a
    apply (corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f hf a).congr
    filter_upwards [ae_restrict_mem (hm a)] with X hX
    exact hpt a X hX
  have hnormeq : ∀ a, (∫ X in S a, ‖R a X‖) = ∫ X in S a, ‖H X‖ := by
    intro a
    exact setIntegral_congr_fun (hm a) (fun X hX => congrArg norm (hpt a X hX))
  have hsum := forest_corrected_graph_chart_L1_series edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f hf
  change Summable (fun a => ∫ X in S a, ‖R a X‖) at hsum
  simp_rw [hnormeq] at hsum
  have hU : IntegrableOn H U := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have hreg : ∀ᵐ X : PhaseConfig n D ∂volume, X ∈ phaseRegularLocus n D := by
    rw [ae_iff]
    exact physical_collision_union_null hD
  have hInd : U.indicator H =ᵐ[volume] H := by
    filter_upwards [hreg] with X hX
    by_cases hu : X ∈ U
    · exact indicator_of_mem hu _
    · have hnotsup : X ∉ tsupport f := by
        intro hmem
        obtain ⟨p,b,_,hC⟩ := phase_physical_chart_cover X hX r L hr hr1 (hbound X hmem)
        exact hu (Set.mem_iUnion.mpr ⟨(p,b),hC⟩)
      rw [indicator_of_notMem hu]
      simp [H,image_eq_zero_of_notMem_tsupport hnotsup]
  have hglobal : Integrable H := ((integrable_indicator_iff (MeasurableSet.iUnion hm)).2 hU).congr hInd
  refine ⟨hglobal,?_⟩
  have he : ∀ a, correctedChartIntegral edges src dst mass dirs r L A f a = ∫ X in S a, H X :=
    fun a => setIntegral_congr_fun (hm a) (hpt a)
  change (∑' a, correctedChartIntegral edges src dst mass dirs r L A f a) = ∫ X, H X
  simp_rw [he]
  rw [← integral_iUnion hm hd hU,← integral_indicator (MeasurableSet.iUnion hm)]
  exact integral_congr_ae hInd

/-- Exact scheme independence for every absolutely power-count
convergent graph in this labeled family, with its original kernel. -/
theorem zero_gain_phase_scheme_independent {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q q' : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hD : 0 < D) (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (hg : ∀ B, componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B = 0)
    (T U : 𝓓'(Ω, ℝ)) (hT : forestChartPrescription edges src dst mass dirs q T)
    (hU : forestChartPrescription edges src dst mass dirs q' U) :
    T = U ∧ ∀ f : 𝓓(Ω, ℝ),
      Integrable (fun X => phaseGraphKernel edges src dst mass dirs X * f X) ∧
      T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X := by
  have hsingle : ∀ (a : ℝ), 0 < a → a < 1 → ∀ (V : 𝓓'(Ω, ℝ)),
      forestChartPrescription edges src dst mass dirs a V → ∀ f : 𝓓(Ω, ℝ),
      Integrable (fun X => phaseGraphKernel edges src dst mass dirs X * f X) ∧
      V f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X := by
    intro a ha ha1 V hV f
    obtain ⟨L,hL,hb⟩ := phase_compact_vertex_bound _ f.hasCompactSupport
    let A := max 1 (max L ((n:ℝ)/(a^n)))
    have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hAb : max L ((n:ℝ)/(a^n)) ≤ A := le_max_right _ _
    have H := zero_gain_chart_series_is_original edges src dst mass dirs a L A ha ha1 hn hD hL.le hA hAb hNL hg f f.contDiff hb
    exact ⟨H.1,(hV f L A hL.le hA hAb hb).trans H.2⟩
  refine ⟨?_,hsingle q hq hq1 T hT⟩
  ext f
  exact (hsingle q hq hq1 T hT f).2.trans (hsingle q' hq' hq'1 U hU f).2.symm

end V13ZeroGain


section V13ImprovedOrder
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- Actual original integrability on tests flat only through the
maximum relevant block Taylor degree, not the sum of all edge weights. -/
theorem corrected_chart_series_bounded_collision_jet (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (m : ℕ)
    (hg : ∀ B, componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1)
    (hzero : collisionJetZero m f)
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
    rw [forest_corrected_test_finite_collision_jet r L A hr hr1 hA a.1 a.2 X hX g m hg f hf hzero]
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
    · simp [H,collision_jet_zero_value m f hzero X hreg]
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


/-- Scheme differences annihilate every jet through any uniform bound
on the individual block subtraction degree. This is an actual chart
series theorem, not just a formal forest expansion. -/
theorem forest_global_scheme_bounded_jet_zero {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) (m : ℕ)
    (hg : ∀ B, componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1) :
    ∃ T U : 𝓓'(Ω, ℝ),
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) ∧
      (∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
        max L ((n:ℝ)/(q'^n)) ≤ A →
        (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
        U f = ∑' a, correctedChartIntegral edges src dst mass dirs (q'^n) L A f a) ∧
      (∀ f : 𝓓(Ω, ℝ), collisionJetZero m f →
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
  have H := corrected_chart_series_bounded_collision_jet edges src dst mass dirs q L A hq hq1 hn hL.le hA hAb hNL f f.contDiff m hg hf hb
  have H' := corrected_chart_series_bounded_collision_jet edges src dst mass dirs q' L A' hq' hq'1 hn hL.le hA' hAb' hNL f f.contDiff m hg hf hb
  have ht := (hT f L A hL.le hA hAb hb).2.trans H.2
  have hu := (hU f L A' hL.le hA' hAb' hb).2.trans H'.2
  refine ⟨H.1,ht,hu,?_⟩
  change T f - U f = 0
  rw [ht,hu,sub_self]

end V13ImprovedOrder

section V13UniformActionOrder
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- An all-block exact finite maximum, computable from the retained
edge and derivative ledger before choosing a phase ratio. -/
noncomputable def graphBlockJetOrder (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) : ℕ :=
  Finset.univ.sup (fun B : Finset (Fin n) =>
    componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B - 1)

theorem graph_block_jet_order_bounds_gain (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (B : Finset (Fin n)) :
    componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ graphBlockJetOrder edges src dst dirs+1 := by
  have h : componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B - 1 ≤
      graphBlockJetOrder edges src dst dirs :=
    Finset.le_sup (f := fun C : Finset (Fin n) =>
      componentRequiredGain edges src dst (fun e => (dirs e).length+2) D C - 1) (Finset.mem_univ B)
  omega

theorem graph_block_jet_order_le_previous (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) :
    graphBlockJetOrder edges src dst dirs ≤ graphJetOrder edges dirs := by
  unfold graphBlockJetOrder
  apply Finset.sup_le
  intro B hB
  have h := component_required_gain_le_total_succ edges src dst (fun e => (dirs e).length+2) D B
  have he : (∑ e ∈ edges, ((dirs e).length+2)) = graphJetOrder edges dirs := rfl
  omega

theorem actual_graph_block_jet_counterterm {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q q' : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∀ f : 𝓓(Ω,ℝ), collisionJetZero (graphBlockJetOrder edges src dst dirs) f → (T-U) f = 0 := by
  obtain ⟨T,U,hT,hU,hz⟩ := forest_global_scheme_bounded_jet_zero
    (Ω := Ω) edges src dst mass dirs q q' hq hq1 hq' hq'1 hn hNL
    (graphBlockJetOrder edges src dst dirs) (graph_block_jet_order_bounds_gain edges src dst dirs)
  exact ⟨T,U,hT,hU,fun f hf => (hz f hf).2.2.2⟩

/-- Uniform dimension-four bound on every individual subtraction,
irrespective of the number of vertices or edges. Allocation of internal
derivatives is required for each block, with no negative counts. -/
theorem dimension_four_all_block_jet_order (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (halloc : ∀ B : Finset (Fin n),
      (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) ≤ ∑ v ∈ B, derivative v) :
    graphBlockJetOrder edges src dst dirs ≤ 4 := by
  unfold graphBlockJetOrder
  apply Finset.sup_le
  intro B hB
  by_cases hp : 0 < componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B
  · have horder : componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B-1 <
        componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B := by omega
    have hc := dimension_four_contraction_closure edges src dst dirs external derivative B h 0 _
      (by simpa using halloc B) horder
    omega
  · omega

/-- For every graph in this weighted dimension-four non-loop family,
the actual phase-ratio counterterm factors through order FOUR physical
collision jets uniformly in perturbative graph size. -/
theorem dimension_four_actual_uniform_jet_counterterm {Ω : Opens (PhaseConfig n 4)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (halloc : ∀ B : Finset (Fin n),
      (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) ≤ ∑ v ∈ B, derivative v)
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∀ f : 𝓓(Ω,ℝ), collisionJetZero 4 f → (T-U) f = 0 := by
  obtain ⟨T,U,hT,hU,hz⟩ := actual_graph_block_jet_counterterm (Ω := Ω)
    edges src dst mass dirs q q' hq hq1 hq' hq'1 hn hNL
  have horder := dimension_four_all_block_jet_order edges src dst dirs external derivative h halloc
  exact ⟨T,U,hT,hU,fun f hf => hz f (fun X hX k hk => hf X hX k (hk.trans horder))⟩

end V13UniformActionOrder

section V13OrderCriterion
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}

/-- This is the least nonnegative uniform bound on individual block
degrees, not a claim that actual counterterm coefficients cannot cancel. -/
theorem graph_block_jet_order_iff (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (m : ℕ) :
    graphBlockJetOrder edges src dst dirs ≤ m ↔
      ∀ B, componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1 := by
  constructor
  · intro h B
    exact (graph_block_jet_order_bounds_gain edges src dst dirs B).trans (Nat.add_le_add_right h 1)
  · intro h
    unfold graphBlockJetOrder
    apply Finset.sup_le
    intro B hB
    have h' := h B
    omega

/-- The improved universal degree applies to the retained pair-jet
factorization itself. No independent-coordinate assumption is made.
The splitting here is algebraic; its continuity for arbitrary cyclic
physical arrangements still requires the separate gluing argument. -/
theorem dimension_four_actual_order_four_pair_factorization {Ω : Opens (PhaseConfig n 4)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (halloc : ∀ B : Finset (Fin n),
      (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) ≤ ∑ v ∈ B, derivative v)
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : 𝓓'(Ω, ℝ),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∃ C : ∀ e : CollisionPair n, PhysicalPairJets n 4 4 e →ₗ[ℝ] ℝ,
        ∀ f : 𝓓(Ω,ℝ), (T-U) f = ∑ e : CollisionPair n, C e (collisionJetMap Ω 4 f e) := by
  obtain ⟨T,U,hT,hU,hz⟩ := dimension_four_actual_uniform_jet_counterterm (Ω := Ω)
    edges src dst mass dirs external derivative h halloc q q' hq hq1 hq' hq'1 hn hNL
  exact ⟨T,U,hT,hU,physical_union_jet_algebraic_decomposition 4 (T-U) hz⟩

end V13OrderCriterion


section V13Projection
open Set Filter TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateInsertZero (i : I) : CoordinateBase i →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun j => if h : j = i then 0 else ContinuousLinearMap.proj ⟨j,h⟩

theorem coordinate_insert_zero_apply (i : I) (y : CoordinateBase i) :
    coordinateInsertZero i y = coordinateFill i y 0 := by
  funext j
  by_cases h : j = i <;> simp [coordinateInsertZero,coordinateFill,h]

/-- Actual coefficient extraction, continuous for the LF topology of
compactly supported smooth test functions. -/
noncomputable def coordinateJetCLM (i : I) (k : ℕ) :
    CoordinateTests I →L[ℝ] CoordinateTests {j : I // j ≠ i} := by
  classical
  refine TestFunction.mkCLM ℝ (coordinateJetTest i k) (coordinateJetLM i k).map_add (coordinateJetLM i k).map_smul ?_
  intro K hK
  let L : Compacts (CoordinateBase i) := ⟨coordinateDrop i '' (K : Set (I → ℝ)),K.isCompact.image (coordinateDrop i).continuous⟩
  let M₀ : 𝓓_{K}((I → ℝ),ℝ) →ₗ[ℝ] 𝓓_{L}(CoordinateBase i,ℝ) :=
    { toFun := fun f => ⟨rectPartialN i k f ∘ coordinateInsertZero i,
        (rect_partialN_smooth_infty i k f f.contDiff).comp (coordinateInsertZero i).contDiff,by
          intro y hy
          have hx : coordinateInsertZero i y ∉ K := by
            intro hx
            apply hy
            refine ⟨coordinateInsertZero i y,hx,?_⟩
            rw [coordinate_insert_zero_apply,coordinate_drop_fill]
          change rectPartialN i k f (coordinateInsertZero i y) = 0
          exact image_eq_zero_of_notMem_tsupport (fun h => hx
            (f.tsupport_subset (rect_partialN_tsupport_subset i k f h)))⟩
      map_add' := by
        intro f g
        ext y
        exact congrFun (rect_partialN_add i k f g f.contDiff g.contDiff) (coordinateInsertZero i y)
      map_smul' := by
        intro c f
        ext y
        exact congrFun (rect_partialN_smul i k c f f.contDiff) (coordinateInsertZero i y) }
  have hM : Continuous M₀ := by
    refine continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
      (ContDiffMapSupportedIn.withSeminorms ..) M₀ (.of_real fun l => ?_)
    refine ⟨{l+k},‖coordinateInsertZero i‖^l,fun f => ?_⟩
    rw [Finset.sup_singleton]
    apply ((M₀ f).seminorm_top_le_iff ℝ (mul_nonneg (by positivity) (apply_nonneg _ _)) l).2
    intro y hy
    change ‖iteratedFDeriv ℝ l (rectPartialN i k f ∘ coordinateInsertZero i) y‖ ≤ _
    rw [(coordinateInsertZero i).iteratedFDeriv_comp_right
      (rect_partialN_smooth_infty i k f f.contDiff) y (by simp)]
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ l (rectPartialN i k f) (coordinateInsertZero i y))
      (fun _ : Fin l => coordinateInsertZero i)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    refine h.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (rect_partialN_iterated_norm i k l f f.contDiff (coordinateInsertZero i y)).trans
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ (f := f) (x := coordinateInsertZero i y))
  let M : 𝓓_{K}((I → ℝ),ℝ) →L[ℝ] 𝓓_{L}(CoordinateBase i,ℝ) := ⟨M₀,hM⟩
  have he : coordinateJetTest i k ∘ TestFunction.ofSupportedIn hK =
      TestFunction.ofSupportedIn (K := L) (subset_univ _) ∘ M := by
    funext f
    ext y
    change rectPartialN i k f (coordinateFill i y 0) =
      rectPartialN i k f (coordinateInsertZero i y)
    rw [coordinate_insert_zero_apply]
  rw [he]
  exact (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp M.continuous

theorem coordinate_jet_clm_eq (i : I) (k : ℕ) (f : CoordinateTests I) :
    coordinateJetCLM i k f = coordinateJetLM i k f := by
  rfl

noncomputable def coordinateProjectCLM (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) :
    CoordinateTests I →L[ℝ] CoordinateTests I :=
  ∑ k : Fin (m+1), (coordinateBasisLift i ρ hρ k).comp (coordinateJetCLM i k)

theorem coordinate_project_clm_eq (i : I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (f : CoordinateTests I) :
    coordinateProjectCLM i ρ hρ m f = coordinateJetProject i ρ hρ m f := by
  simp [coordinateProjectCLM,coordinateJetProject,coordinate_jet_clm_eq]

/-- Flatness on a coordinate face as a predicate on tests. -/
def CoordinateFlat (J : Finset I) (m : ℕ) (f : CoordinateTests I) : Prop :=
  ∀ x ∈ coordinateFace J, ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0

theorem coordinate_flat_add (J : Finset I) (m : ℕ) (f g : CoordinateTests I)
    (hf : CoordinateFlat J m f) (hg : CoordinateFlat J m g) :
    CoordinateFlat J m (f+g) := by
  intro x hx k hk
  change iteratedFDeriv ℝ k ((f : (I → ℝ) → ℝ)+(g : (I → ℝ) → ℝ)) x = 0
  rw [iteratedFDeriv_add_apply (f.contDiff.of_le (by simp)).contDiffAt
    (g.contDiff.of_le (by simp)).contDiffAt,hf x hx k hk,hg x hx k hk,add_zero]

theorem coordinate_flat_sub (J : Finset I) (m : ℕ) (f g : CoordinateTests I)
    (hf : CoordinateFlat J m f) (hg : CoordinateFlat J m g) :
    CoordinateFlat J m (f-g) := by
  intro x hx k hk
  change iteratedFDeriv ℝ k ((f : (I → ℝ) → ℝ)-(g : (I → ℝ) → ℝ)) x = 0
  rw [iteratedFDeriv_sub_apply (f.contDiff.of_le (by simp)).contDiffAt
    (g.contDiff.of_le (by simp)).contDiffAt,hf x hx k hk,hg x hx k hk,sub_zero]

theorem coordinate_flat_sum {A : Type*} (J : Finset I) (m : ℕ) (s : Finset A)
    (f : A → CoordinateTests I) (h : ∀ a ∈ s, CoordinateFlat J m (f a)) :
    CoordinateFlat J m (∑ a ∈ s,f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx k hk
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coordinate_flat_add J m _ _ (h a (Finset.mem_insert_self _ _))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem coordinate_project_residual_flat (J : Finset I) (i : I) (hi : i ∈ J)
    (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (f : CoordinateTests I) :
    CoordinateFlat J m (f - coordinateProjectCLM i ρ hρ m f) := by
  rw [coordinate_project_clm_eq]
  intro x hx k hk
  exact coordinate_project_residual_full_jet i ρ hρ m f x
    (fun j hj => hx j (by simpa only [Finset.mem_singleton.mp hj] using hi)) k hk

/-- Differentiation tangent to a coordinate face keeps its entire
normal-flat order, rather than costing a transverse derivative. -/
theorem coordinate_normal_flat_tangent_partial (J : Finset I) (m : ℕ) (i : I) (hi : i ∉ J)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (h : coordinateNormalFlat J m f) :
    coordinateNormalFlat J m (rectPartial i f) := by
  intro s hs hj x hx
  rw [rect_word_commute s i f hf]
  have he : (fun t : ℝ => rectWordPartial s f (Function.update x i t)) = fun _ => 0 := by
    funext t
    exact h s hs hj _ (coordinate_face_update_tangent J i hi x hx t)
  have hd := rect_slice_hasDerivAt_infty i (rectWordPartial s f) (rect_word_smooth s f hf) x (x i)
  rw [Function.update_eq_self,he] at hd
  exact hd.unique (hasDerivAt_const (x i) (0:ℝ))

theorem coordinate_full_jet_implies_normal_flat (J : Finset I) (m : ℕ) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ coordinateFace J, ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) :
    coordinateNormalFlat J m f := by
  intro s hs hj x hx
  have hn : ∀ s : List I, ∀ k : ℕ, ‖iteratedFDeriv ℝ k (rectWordPartial s f) x‖ ≤
      ‖iteratedFDeriv ℝ (k+s.length) f x‖ := by
    intro s
    induction s with
    | nil => intro k; simp [rectWordPartial]
    | cons i s ih =>
      intro k
      change ‖iteratedFDeriv ℝ k (rectPartial i (rectWordPartial s f)) x‖ ≤ _
      exact (rect_partial_iterated_norm i k _ (rect_word_smooth s f hf) x).trans
        (by rw [List.length_cons,show k+(s.length+1)=k+1+s.length by omega]; exact ih (k+1))
  have he := hn s 0
  rw [norm_iteratedFDeriv_zero,zero_add,h x hx s.length hs,norm_zero] at he
  exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))

theorem coordinate_tangent_partialN_flat (J : Finset I) (m : ℕ) (i : I) (hi : i ∉ J)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ coordinateFace J, ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) (a : ℕ) :
    ∀ x ∈ coordinateFace J, ∀ k ≤ m, iteratedFDeriv ℝ k (rectPartialN i a f) x = 0 := by
  apply coordinate_normal_flat_full_jet J m _ (rect_partialN_smooth_infty i a f hf)
  induction a with
  | zero => exact coordinate_full_jet_implies_normal_flat J m f hf h
  | succ a ih =>
    exact coordinate_normal_flat_tangent_partial J m i hi _ (rect_partialN_smooth_infty i a f hf) ih

theorem coordinate_fill_remaining_face (J : Finset I) (i : I) (y : CoordinateBase i)
    (hy : y ∈ coordinateFace (coordinateRemainingFace J i)) :
    coordinateFill i y 0 ∈ coordinateFace J := by
  intro j hj
  by_cases he : j = i
  · simp [coordinateFill,he]
  · simpa [coordinateFill,he] using hy ⟨j,he⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

/-- Every compact normal projector preserves flatness on EVERY
coordinate face, including overlapping faces, at the same order. -/
theorem coordinate_project_preserves_flat (J : Finset I) (m : ℕ) (i : I)
    (ρ : ℝ) (hρ : 0 < ρ) (f : CoordinateTests I) (hf : CoordinateFlat J m f) :
    CoordinateFlat J m (coordinateProjectCLM i ρ hρ m f) := by
  by_cases hi : i ∈ J
  · have h := coordinate_flat_sub J m f _ hf (coordinate_project_residual_flat J i hi ρ hρ m f)
    simpa using h
  · rw [coordinate_project_clm_eq,coordinateJetProject]
    apply coordinate_flat_sum
    intro k hk
    apply coordinate_lift_remaining_zero_jet J i m _ _ _
    intro y hy l hl
    change iteratedFDeriv ℝ l (fun z => rectPartialN i k f (coordinateFill i z 0)) y = 0
    have he : (fun z => rectPartialN i k f (coordinateFill i z 0)) =
        rectPartialN i k f ∘ coordinateInsertZero i := by
      funext z
      rw [Function.comp_apply,coordinate_insert_zero_apply]
    rw [he]
    apply finite_zero_jet_comp _ _ (rect_partialN_smooth_infty i k f f.contDiff) (coordinateInsertZero i).contDiff
    intro a ha
    rw [coordinate_insert_zero_apply]
    exact coordinate_tangent_partialN_flat J m i hi f f.contDiff hf k _
      (coordinate_fill_remaining_face J i y hy) a (ha.trans hl)

end V13Projection


section V13Overlap
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- After projecting an axis, remove that normal constraint and debit
at most the maximum degree of the projector from the flatness budget. -/
theorem coordinate_project_reduce_face (J : Finset I) (i : I) (ρ : ℝ) (hρ : 0 < ρ)
    (m a : ℕ) (f : CoordinateTests I) (hf : CoordinateFlat (insert i J) (a+m) f) :
    CoordinateFlat J a (coordinateProjectCLM i ρ hρ m f) := by
  rw [coordinate_project_clm_eq,coordinateJetProject]
  apply coordinate_flat_sum
  intro k hk
  apply coordinate_lift_remaining_zero_jet J i a _ _ _
  intro y hy l hl
  change iteratedFDeriv ℝ l (fun z => rectPartialN i k f (coordinateFill i z 0)) y = 0
  have he : (fun z => rectPartialN i k f (coordinateFill i z 0)) =
      rectPartialN i k f ∘ coordinateInsertZero i := by
    funext z
    rw [Function.comp_apply,coordinate_insert_zero_apply]
  rw [he]
  apply finite_zero_jet_comp _ _ (rect_partialN_smooth_infty i k f f.contDiff) (coordinateInsertZero i).contDiff
  intro b hb
  have hx : coordinateInsertZero i y ∈ coordinateFace (insert i J) := by
    rw [coordinate_insert_zero_apply]
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      simp [coordinateFill]
    · exact coordinate_fill_remaining_face J i y hy j h
  have hn := rect_partialN_iterated_norm i k b f f.contDiff (coordinateInsertZero i y)
  rw [hf _ hx (b+k) (by have hkm := k.isLt; omega),norm_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- Rectangular compact Taylor projector for an entire list of normal
axes; no compatibility or independence of the face labels is assumed
beyond having a shared coordinate chart. -/
noncomputable def coordinateBlockProject (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) :
    List I → (CoordinateTests I →L[ℝ] CoordinateTests I)
  | [] => ContinuousLinearMap.id ℝ _
  | i::s => (coordinateBlockProject ρ hρ m s).comp (coordinateProjectCLM i ρ hρ m)

theorem coordinate_block_project_preserves_flat (J : Finset I) (ρ : ℝ) (hρ : 0 < ρ)
    (m : ℕ) (s : List I) (f : CoordinateTests I) (hf : CoordinateFlat J m f) :
    CoordinateFlat J m (coordinateBlockProject ρ hρ m s f) := by
  induction s generalizing f with
  | nil => exact hf
  | cons i s ih =>
    exact ih _ (coordinate_project_preserves_flat J m i ρ hρ f hf)

/-- On the specified common intersection a block projector preserves
the entire order-m jet of the original test. -/
theorem coordinate_block_residual_flat (J : Finset I) (ρ : ℝ) (hρ : 0 < ρ)
    (m : ℕ) (s : List I) (hs : ∀ i ∈ s, i ∈ J) (f : CoordinateTests I) :
    CoordinateFlat J m (f-coordinateBlockProject ρ hρ m s f) := by
  induction s generalizing f with
  | nil =>
    intro x hx k hk
    simp [coordinateBlockProject]
  | cons i s ih =>
    let g := coordinateProjectCLM i ρ hρ m f
    have h₁ := coordinate_project_residual_flat J i (hs i (by simp)) ρ hρ m f
    have h₂ := ih (fun j hj => hs j (List.mem_cons_of_mem i hj)) g
    have he : f-coordinateBlockProject ρ hρ m (i::s) f =
        (f-g)+(g-coordinateBlockProject ρ hρ m s g) := by
      simp only [coordinateBlockProject,ContinuousLinearMap.comp_apply,g]
      abel
    rw [he]
    exact coordinate_flat_add J m _ _ h₁ h₂

/-- Dependence only on the full rectangular finite jet at the
intersection, with a safe total degree bound m times normal count. -/
theorem coordinate_block_project_kills_flat (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (s : List I) (f : CoordinateTests I) (hf : CoordinateFlat s.toFinset (m*s.length) f) :
    coordinateBlockProject ρ hρ m s f = 0 := by
  induction s generalizing f with
  | nil =>
    ext x
    have h := hf x (by simp [coordinateFace]) 0 (by simp)
    have hnorm := congrArg norm h
    rw [norm_iteratedFDeriv_zero,norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm
  | cons i s ih =>
    apply ih
    have he : CoordinateFlat (insert i s.toFinset) (m*s.length+m) f := by
      simpa [List.toFinset_cons,List.length_cons,Nat.mul_succ] using hf
    exact coordinate_project_reduce_face s.toFinset i ρ hρ m _ f he

noncomputable def coordinateFaceProject (J : Finset I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) :
    CoordinateTests I →L[ℝ] CoordinateTests I :=
  coordinateBlockProject ρ hρ m J.toList

theorem coordinate_face_project_residual_flat (J : Finset I) (ρ : ℝ) (hρ : 0 < ρ)
    (m : ℕ) (f : CoordinateTests I) :
    CoordinateFlat J m (f-coordinateFaceProject J ρ hρ m f) := by
  exact coordinate_block_residual_flat J ρ hρ m J.toList (by simp) f

theorem coordinate_face_project_preserves_flat (J K : Finset I) (ρ : ℝ) (hρ : 0 < ρ)
    (m : ℕ) (f : CoordinateTests I) (hf : CoordinateFlat K m f) :
    CoordinateFlat K m (coordinateFaceProject J ρ hρ m f) := by
  exact coordinate_block_project_preserves_flat K ρ hρ m J.toList f hf

theorem coordinate_face_project_kills_flat (J : Finset I) (ρ : ℝ) (hρ : 0 < ρ)
    (m : ℕ) (f : CoordinateTests I) (hf : CoordinateFlat J (m*J.card) f) :
    coordinateFaceProject J ρ hρ m f = 0 := by
  apply coordinate_block_project_kills_flat
  simpa using hf

/-- Unconditional continuous union splitting for any finite labeled
family of faces in a common coordinate chart, including arbitrary
overlaps, containment, and repeated labels. It uses compact explicit
Taylor projectors, not a postulated Whitney or Hahn-Banach estimate. -/
theorem coordinate_union_continuous_decomposition {A : Type*} [DecidableEq A]
    (s : Finset A) (J : A → Finset I) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (T : CoordinateTests I →L[ℝ] ℝ)
    (hT : ∀ f : CoordinateTests I, (∀ a ∈ s, CoordinateFlat (J a) m f) → T f = 0) :
    ∃ C : A → (CoordinateTests I →L[ℝ] ℝ),
      (∀ a ∈ s, coordinateFaceAnnihilates (J a) (m*(J a).card) (C a)) ∧
      ∀ f, T f = ∑ a ∈ s, C a f := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    intro f
    simpa using hT f (by simp)
  | insert a s ha ih =>
    let P := coordinateFaceProject (J a) ρ hρ m
    let R := ContinuousLinearMap.id ℝ (CoordinateTests I)-P
    have hR : ∀ f : CoordinateTests I, (∀ b ∈ s, CoordinateFlat (J b) m f) →
        (T.comp R) f = 0 := by
      intro f hf
      apply hT
      intro b hb
      rcases Finset.mem_insert.mp hb with h | h
      · subst b
        exact coordinate_face_project_residual_flat (J a) ρ hρ m f
      · exact coordinate_flat_sub (J b) m f (P f) (hf b h)
          (coordinate_face_project_preserves_flat (J a) (J b) ρ hρ m f (hf b h))
    obtain ⟨C,hC,hs⟩ := ih (T.comp R) hR
    refine ⟨Function.update C a (T.comp P),?_,?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with h | h
      · subst b
        rw [Function.update_self]
        intro f hf
        change T (P f) = 0
        rw [coordinate_face_project_kills_flat (J a) ρ hρ m f hf,map_zero]
      · rw [Function.update_of_ne (show b ≠ a from fun he => ha (he ▸ h))]
        exact hC b h
    · intro f
      rw [Finset.sum_insert ha,Function.update_self]
      have he : (∑ b ∈ s, Function.update C a (T.comp P) b f) = ∑ b ∈ s, C b f := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Function.update_of_ne (show b ≠ a from fun he => ha (he ▸ hb))]
      rw [he,← hs f]
      change T f = T (P f) + T (f-P f)
      rw [map_sub]
      ring

end V13Overlap


section V13PhysicalOverlap
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {n D : ℕ} {A : Type*} [DecidableEq A]

/-- Curl-free parent displacement coordinates for a common, ordered
forest. Flattening the spatial/vertex coordinates is a linear equivalence. -/
noncomputable def physicalParentChart (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    PhaseConfig n D ≃L[ℝ] (Fin D × Fin n → ℝ) :=
  ((forestParentEquiv (D := D) p hp).trans
    (show (Fin D → Fin n → ℝ) ≃ₗ[ℝ] (Fin D × Fin n → ℝ) from
      { toFun := fun X a => X a.1 a.2
        invFun := fun y d i => y (d,i)
        left_inv := by intro X; rfl
        right_inv := by intro y; funext a; rcases a with ⟨d,i⟩; rfl
        map_add' := by intro X Y; rfl
        map_smul' := by intro c X; rfl })).toContinuousLinearEquiv

def parentCollisionPairs (p : Fin n → Fin n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S.image (fun i => (i,p i))

def parentCollisionNormals (p : Fin n → Fin n) (S : Finset (Fin n)) : Finset (Fin D × Fin n) :=
  Finset.univ.filter fun a => a.2 ∈ S ∧ p a.2 ≠ a.2

/-- Any collection of edges from a common parent forest, including
partially overlapping block constraints, is exactly a coordinate face
in that shared chart. This does not identify or discard original vertices. -/
theorem physical_parent_subfamily_chart_iff (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (S : Finset (Fin n)) (X : PhaseConfig n D) :
    X ∈ physicalPairIntersection (parentCollisionPairs p S) ↔
      physicalParentChart p hp X ∈ coordinateFace (parentCollisionNormals (D := D) p S) := by
  constructor
  · intro h a ha
    have hmem := (Finset.mem_filter.mp ha).2
    have he := h (a.2,p a.2) (Finset.mem_image.mpr ⟨a.2,hmem.1,rfl⟩) a.1
    change (if p a.2 = a.2 then X a.1 a.2 else X a.1 a.2-X a.1 (p a.2)) = 0
    rw [if_neg hmem.2,he,sub_self]
  · intro h e he d
    obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp he
    rw [← heq]
    by_cases hp' : p i = i
    · simp [hp']
    · have hh := h (d,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hp'⟩)
      change (if p i = i then X d i else X d i-X d (p i)) = 0 at hh
      rw [if_neg hp'] at hh
      exact sub_eq_zero.mp hh

/-- Transfer the union theorem through any verified common linear chart.
Every resulting component is an actual continuous distribution on physical
test functions; its annihilator is that physical stratum's full jet. -/
theorem physical_common_chart_union_decomposition
    (s : Finset A) (P : A → Finset (Fin n × Fin n)) (J : A → Finset (Fin D × Fin n))
    (e : PhaseConfig n D ≃L[ℝ] (Fin D × Fin n → ℝ))
    (hchart : ∀ a ∈ s, ∀ X : PhaseConfig n D, X ∈ physicalPairIntersection (P a) ↔ e X ∈ coordinateFace (J a))
    (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (T : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤ →L[ℝ] ℝ)
    (hT : ∀ f : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤,
      (∀ a ∈ s, ∀ X ∈ physicalPairIntersection (P a), ∀ k ≤ m, iteratedFDeriv ℝ k f X = 0) → T f = 0) :
    ∃ C : A → (TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤ →L[ℝ] ℝ),
      (∀ a ∈ s, ∀ f : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤,
        (∀ X ∈ physicalPairIntersection (P a), ∀ k ≤ m*(J a).card, iteratedFDeriv ℝ k f X = 0) →
        C a f = 0) ∧
      ∀ f, T f = ∑ a ∈ s, C a f := by
  let V := T.comp (linearChartCLM e)
  have hz : ∀ f : CoordinateTests (Fin D × Fin n), (∀ a ∈ s, CoordinateFlat (J a) m f) → V f = 0 := by
    intro f hf
    apply hT
    intro a ha X hX k hk
    change iteratedFDeriv ℝ k ((f : (Fin D × Fin n → ℝ) → ℝ) ∘ e) X = 0
    exact finite_zero_jet_comp f e f.contDiff e.toContinuousLinearMap.contDiff X k
      (fun j hj => hf a ha _ ((hchart a ha X).mp hX) j (hj.trans hk))
  obtain ⟨C,hC,hrec⟩ := coordinate_union_continuous_decomposition s J ρ hρ m V hz
  refine ⟨fun a => (C a).comp (linearChartCLM e.symm),?_,?_⟩
  · intro a ha f hf
    apply hC a ha
    intro y hy k hk
    change iteratedFDeriv ℝ k ((f : PhaseConfig n D → ℝ) ∘ e.symm) y = 0
    have hx : e.symm y ∈ physicalPairIntersection (P a) := (hchart a ha (e.symm y)).mpr (by simpa using hy)
    exact finite_zero_jet_comp f e.symm f.contDiff e.symm.toContinuousLinearMap.contDiff y k
      (fun j hj => hf _ hx j (hj.trans hk))
  · intro f
    have h := hrec (linearChartCLM e.symm f)
    change T (linearChartCLM e (linearChartCLM e.symm f)) = _ at h
    have he := linear_chart_clm_inverse e.symm f
    rw [ContinuousLinearEquiv.symm_symm] at he
    rw [he] at h
    exact h

/-- Actual physical continuous overlap decomposition on every finite
family of sub-forests of one parent forest, with duplicate labels retained. -/
theorem physical_parent_union_continuous_decomposition
    (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (s : Finset A) (S : A → Finset (Fin n))
    (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ)
    (T : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤ →L[ℝ] ℝ)
    (hT : ∀ f : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤,
      (∀ a ∈ s, ∀ X ∈ physicalPairIntersection (parentCollisionPairs p (S a)),
        ∀ k ≤ m, iteratedFDeriv ℝ k f X = 0) → T f = 0) :
    ∃ C : A → (TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤ →L[ℝ] ℝ),
      (∀ a ∈ s, ∀ f : TestFunction (⊤ : Opens (PhaseConfig n D)) ℝ ⊤,
        (∀ X ∈ physicalPairIntersection (parentCollisionPairs p (S a)),
          ∀ k ≤ m*(parentCollisionNormals (D := D) p (S a)).card, iteratedFDeriv ℝ k f X = 0) →
        C a f = 0) ∧ ∀ f, T f = ∑ a ∈ s,C a f := by
  exact physical_common_chart_union_decomposition s (fun a => parentCollisionPairs p (S a))
    (fun a => parentCollisionNormals p (S a)) (physicalParentChart p hp)
    (fun a _ X => physical_parent_subfamily_chart_iff p hp (S a) X) ρ hρ m T hT

end V13PhysicalOverlap


section V13Contraction
open scoped BigOperators
variable {n : ℕ} {ι : Type*}

/-- Explicit contracted vertex set, with a distinguished new local vertex.
Every uncontracted vertex keeps its original identity. -/
abbrev ContractedVertex (B : Finset (Fin n)) := Option {v : Fin n // v ∉ B}

def contractionVertex (B : Finset (Fin n)) (v : Fin n) : ContractedVertex B :=
  if h : v ∈ B then none else some ⟨v,h⟩

def contractionRemainder (edges : Finset ι) (src dst : ι → Fin n) (B : Finset (Fin n)) : Finset ι :=
  edges.filter (fun e => ¬ (src e ∈ B ∧ dst e ∈ B))

theorem contraction_edge_partition (edges : Finset ι) (src dst : ι → Fin n) (B : Finset (Fin n)) :
    Disjoint (blockInternalEdges edges src dst B) (contractionRemainder edges src dst B) ∧
    (∀ e, e ∈ edges ↔ e ∈ blockInternalEdges edges src dst B ∨ e ∈ contractionRemainder edges src dst B) := by
  classical
  constructor
  · rw [Finset.disjoint_left]
    intro e he hr
    exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp he).2
  · intro e
    simp only [blockInternalEdges,contractionRemainder,Finset.mem_filter]
    by_cases h : src e ∈ B ∧ dst e ∈ B <;> simp [h]

/-- Exact sum ledger, for arbitrary additive edge-valued records.
Internal edges are archived; remaining edges are not re-created or merged. -/
theorem contraction_edge_ledger {A : Type*} [AddCommMonoid A]
    (edges : Finset ι) (src dst : ι → Fin n) (B : Finset (Fin n)) (a : ι → A) :
    (∑ e ∈ blockInternalEdges edges src dst B, a e) +
      (∑ e ∈ contractionRemainder edges src dst B, a e) = ∑ e ∈ edges, a e := by
  classical
  exact Finset.sum_filter_add_sum_filter_not edges (fun e => src e ∈ B ∧ dst e ∈ B) a

theorem contraction_vertex_none_iff (B : Finset (Fin n)) (v : Fin n) :
    contractionVertex B v = none ↔ v ∈ B := by
  unfold contractionVertex
  split <;> simp_all

theorem contraction_vertex_some_iff (B : Finset (Fin n)) (v : Fin n) (w : {v : Fin n // v ∉ B}) :
    contractionVertex B v = some w ↔ v = w.val := by
  unfold contractionVertex
  split
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    intro he
    exact w.property (he ▸ h)
  · simpa only [Option.some.injEq] using (Subtype.ext_iff (a1 := (⟨v, ‹v ∉ B›⟩ : {v // v ∉ B})) (a2 := w))

theorem contraction_vertex_eq_iff (B : Finset (Fin n)) (v w : Fin n) :
    contractionVertex B v = contractionVertex B w ↔ v = w ∨ (v ∈ B ∧ w ∈ B) := by
  by_cases hv : v ∈ B <;> by_cases hw : w ∈ B <;> simp [contractionVertex,hv,hw]
  · intro he
    exact hw (he ▸ hv)
  · intro he
    exact hv (he.symm ▸ hw)

/-- No new self-loop appears in a retained edge of a non-loop graph.
Edges collapsed into the new local vertex are exactly the archived
internal ledger, not silently removed from the accounting. -/
theorem contraction_remainder_nonloop (edges : Finset ι) (src dst : ι → Fin n) (B : Finset (Fin n))
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∀ e ∈ contractionRemainder edges src dst B, contractionVertex B (src e) ≠ contractionVertex B (dst e) := by
  intro e he hh
  have hp := Finset.mem_filter.mp he
  exact ((contraction_vertex_eq_iff B _ _).mp hh).elim (hNL e hp.1) hp.2

/-- Original edge incidence partitions into internal and retained
incidence at every original vertex, including both ends of an edge. -/
theorem contraction_original_incidence (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (v : Fin n) :
    labeledIncidence (blockInternalEdges edges src dst B) src dst v +
      labeledIncidence (contractionRemainder edges src dst B) src dst v =
      labeledIncidence edges src dst v := by
  exact contraction_edge_ledger edges src dst B
    (fun e => (if src e = v then 1 else 0) + (if dst e = v then 1 else 0))

theorem contraction_internal_incidence_outside (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (v : Fin n) (hv : v ∉ B) :
    labeledIncidence (blockInternalEdges edges src dst B) src dst v = 0 := by
  unfold labeledIncidence
  apply Finset.sum_eq_zero
  intro e he
  have hp := (Finset.mem_filter.mp he).2
  simp [show src e ≠ v from fun h => hv (h ▸ hp.1),
    show dst e ≠ v from fun h => hv (h ▸ hp.2)]

/-- Each uncontracted vertex has exactly its original incidence. -/
theorem contraction_outside_incidence (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (v : {v : Fin n // v ∉ B}) :
    labeledIncidence (contractionRemainder edges src dst B)
        (contractionVertex B ∘ src) (contractionVertex B ∘ dst) (some v) =
      labeledIncidence edges src dst v.val := by
  have he := contraction_original_incidence edges src dst B v.val
  rw [contraction_internal_incidence_outside edges src dst B v.val v.property,zero_add] at he
  rw [← he]
  unfold labeledIncidence
  simp only [Function.comp_apply,contraction_vertex_some_iff]

/-- Incidence at the contracted vertex is exactly the sum of retained
incidences at all members of its original block. -/
theorem contraction_new_incidence (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) :
    labeledIncidence (contractionRemainder edges src dst B)
        (contractionVertex B ∘ src) (contractionVertex B ∘ dst) none =
      ∑ v ∈ B, labeledIncidence (contractionRemainder edges src dst B) src dst v := by
  classical
  unfold labeledIncidence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Function.comp_apply,contraction_vertex_none_iff,Finset.sum_add_distrib,Finset.sum_ite_eq]

def contractedExternal (B : Finset (Fin n)) (external : Fin n → ℕ) : ContractedVertex B → ℕ
  | none => ∑ v ∈ B, external v
  | some v => external v.val

def contractedDerivative (B : Finset (Fin n)) (derivative : Fin n → ℕ)
    (surviving order : ℕ) : ContractedVertex B → ℕ
  | none => surviving + order
  | some v => derivative v.val

/-- No external field or surviving incidence is hidden by contraction.
The contracted vertex reproduces precisely the previous boundary sum. -/
theorem contraction_new_boundary (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) (external : Fin n → ℕ) :
    labeledIncidence (contractionRemainder edges src dst B)
        (contractionVertex B ∘ src) (contractionVertex B ∘ dst) none +
      contractedExternal B external none =
      ∑ v ∈ B, blockBoundaryIncidence edges src dst B external v := by
  rw [contraction_new_incidence]
  change _ + (∑ v ∈ B, external v) = _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have he := contraction_original_incidence edges src dst B v
  unfold blockBoundaryIncidence
  omega

/-- V12's power-count bound is now realized on an actual contracted
graph, with endpoints, surviving original edge labels and external
field counts. All vertices, not only the new vertex, satisfy the bound. -/
theorem dimension_four_actual_contracted_graph (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ) (B : Finset (Fin n))
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (surviving order : ℕ)
    (halloc : (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) + surviving ≤ ∑ v ∈ B, derivative v)
    (horder : order < componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B) :
    ∀ v : ContractedVertex B,
      labeledIncidence (contractionRemainder edges src dst B)
        (contractionVertex B ∘ src) (contractionVertex B ∘ dst) v +
      contractedExternal B external v + contractedDerivative B derivative surviving order v ≤ 4 := by
  intro v
  cases v with
  | none =>
    rw [contraction_new_boundary]
    have hc := dimension_four_contraction_closure edges src dst dirs external derivative B h surviving order halloc horder
    change _ + (surviving+order) ≤ 4
    omega
  | some v =>
    rw [contraction_outside_incidence]
    exact h v.val

/-- An arbitrary bijective numbering of the remaining physical
vertices changes no incidence or edge label. -/
theorem labeled_incidence_reindex {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (edges : Finset ι) (src dst : ι → V) (v : V) :
    labeledIncidence edges (e ∘ src) (e ∘ dst) (e v) = labeledIncidence edges src dst v := by
  simp [labeledIncidence,Function.comp_apply,e.injective.eq_iff]

/-- The contracted graph can be fed back into the same Fin-indexed
phase machinery, preserving its dimension-four vertex budget. -/
theorem dimension_four_contracted_reindex (edges : Finset ι) (src dst : ι → Fin n)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ) (B : Finset (Fin n))
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (surviving order : ℕ)
    (halloc : (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) + surviving ≤ ∑ v ∈ B, derivative v)
    (horder : order < componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4 B)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    let m := Fintype.card (ContractedVertex B)
    ∃ s t : ι → Fin m, ∃ ext der : Fin m → ℕ,
      dimensionFourVertexBudget (contractionRemainder edges src dst B) s t ext der ∧
      (∀ e ∈ contractionRemainder edges src dst B, s e ≠ t e) ∧ 0 < m := by
  classical
  let e := Fintype.equivFin (ContractedVertex B)
  refine ⟨e ∘ contractionVertex B ∘ src,e ∘ contractionVertex B ∘ dst,
    contractedExternal B external ∘ e.symm,contractedDerivative B derivative surviving order ∘ e.symm,?_,?_,?_⟩
  · intro v
    have hc := dimension_four_actual_contracted_graph edges src dst dirs external derivative B h surviving order halloc horder (e.symm v)
    rw [← labeled_incidence_reindex e _ _ _ (e.symm v),e.apply_symm_apply] at hc
    exact hc
  · intro a ha hh
    exact contraction_remainder_nonloop edges src dst B hNL a ha (e.injective hh)
  · exact Fintype.card_pos_iff.mpr ⟨none⟩

end V13Contraction


section V13ContractionChain
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology
variable {ι : Type*}

/-- A graph state in a repeated local contraction, with all edge labels
from the fixed original type and vertex weights kept explicitly. -/
structure LocalFourGraph (ι : Type*) where
  n : ℕ
  edges : Finset ι
  src : ι → Fin n
  dst : ι → Fin n
  external : Fin n → ℕ
  derivative : Fin n → ℕ

def LocalFourGraph.Valid (G : LocalFourGraph ι) : Prop :=
  0 < G.n ∧ (∀ e ∈ G.edges, G.src e ≠ G.dst e) ∧
    dimensionFourVertexBudget G.edges G.src G.dst G.external G.derivative

noncomputable def LocalFourGraph.contract (G : LocalFourGraph ι) (B : Finset (Fin G.n))
    (surviving order : ℕ) : LocalFourGraph ι :=
  let e := Fintype.equivFin (ContractedVertex B)
  { n := Fintype.card (ContractedVertex B)
    edges := contractionRemainder G.edges G.src G.dst B
    src := e ∘ contractionVertex B ∘ G.src
    dst := e ∘ contractionVertex B ∘ G.dst
    external := contractedExternal B G.external ∘ e.symm
    derivative := contractedDerivative B G.derivative surviving order ∘ e.symm }

theorem local_four_graph_contract_valid (G : LocalFourGraph ι) (hG : G.Valid)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (B : Finset (Fin G.n)) (surviving order : ℕ)
    (halloc : (∑ e ∈ blockInternalEdges G.edges G.src G.dst B, (dirs e).length) + surviving ≤
      ∑ v ∈ B, G.derivative v)
    (horder : order < componentRequiredGain G.edges G.src G.dst (fun e => (dirs e).length+2) 4 B) :
    (G.contract B surviving order).Valid := by
  classical
  let e := Fintype.equivFin (ContractedVertex B)
  unfold LocalFourGraph.Valid LocalFourGraph.contract
  dsimp only
  refine ⟨Fintype.card_pos_iff.mpr ⟨(none : ContractedVertex B)⟩,?_,?_⟩
  · intro a ha hh
    exact contraction_remainder_nonloop G.edges G.src G.dst B hG.2.1 a ha (e.injective hh)
  · intro v
    have hc := dimension_four_actual_contracted_graph G.edges G.src G.dst dirs G.external G.derivative
      B hG.2.2 surviving order halloc horder (e.symm v)
    rw [← labeled_incidence_reindex e _ _ _ (e.symm v),e.apply_symm_apply] at hc
    exact hc

/-- A step is legal only if the requested local Taylor degree is
allowed by the current block and its derivative allocation is funded.
The new graph is the actual endpoint contraction, not an abstract
unspecified graph satisfying an assumed invariant. -/
def localFourContractionStep (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (G H : LocalFourGraph ι) : Prop :=
  ∃ (B : Finset (Fin G.n)) (surviving order : ℕ),
    (∑ e ∈ blockInternalEdges G.edges G.src G.dst B, (dirs e).length) + surviving ≤
      ∑ v ∈ B, G.derivative v ∧
    order < componentRequiredGain G.edges G.src G.dst (fun e => (dirs e).length+2) 4 B ∧
    H = G.contract B surviving order

theorem local_four_contraction_step_preserves (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (G H : LocalFourGraph ι) (hG : G.Valid) (h : localFourContractionStep dirs G H) :
    H.Valid ∧ H.edges ⊆ G.edges := by
  obtain ⟨B,s,o,ha,ho,rfl⟩ := h
  exact ⟨local_four_graph_contract_valid G hG dirs B s o ha ho,Finset.filter_subset _ _⟩

/-- Closure under an arbitrary finite number of legal contractions.
Every intermediate graph is again a non-loop dimension-four graph,
and every surviving edge label is one of the original labels. -/
theorem local_four_contraction_chain_preserves (dirs : ι → List (EuclideanSpace ℝ (Fin 4)))
    (G H : LocalFourGraph ι) (hG : G.Valid)
    (h : Relation.ReflTransGen (localFourContractionStep dirs) G H) :
    H.Valid ∧ H.edges ⊆ G.edges := by
  induction h with
  | refl => exact ⟨hG,Finset.Subset.rfl⟩
  | tail hreach hs ih =>
    obtain ⟨hv,he⟩ := local_four_contraction_step_preserves dirs _ _ ih.1 hs
    exact ⟨hv,he.trans ih.2⟩

/-- A final retained-edge ledger plus its original-label complement
recovers ANY additive record of the original edges, after arbitrarily
many legal contractions; this is not an equality of numerical amplitudes. -/
theorem local_four_contraction_chain_ledger {A : Type*} [AddCommMonoid A] [DecidableEq ι]
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (G H : LocalFourGraph ι)
    (hG : G.Valid) (h : Relation.ReflTransGen (localFourContractionStep dirs) G H)
    (a : ι → A) :
    (∑ e ∈ H.edges,a e) + (∑ e ∈ G.edges.filter (fun e => e ∉ H.edges),a e) =
      ∑ e ∈ G.edges,a e := by
  classical
  have hs := (local_four_contraction_chain_preserves dirs G H hG h).2
  have he : G.edges.filter (fun e => e ∈ H.edges) = H.edges := by
    ext e
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hs h,h⟩⟩
  have hsum := Finset.sum_filter_add_sum_filter_not G.edges (fun e => e ∈ H.edges) a
  rw [he] at hsum
  exact hsum

/-- At every stage reachable by legal contractions the actual
graphwise UV extension exists and is unique at a fixed phase ratio,
on any open configuration domain. This is recursive GRAPH FAMILY
closure, not a factorization identity of interacting amplitudes. -/
theorem local_four_contraction_chain_extension
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (mass : ι → ℝ)
    (G H : LocalFourGraph ι) (hG : G.Valid)
    (h : Relation.ReflTransGen (localFourContractionStep dirs) G H)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (Ω : Opens (PhaseConfig H.n 4)) :
    ∃! T : 𝓓'(Ω,ℝ), forestChartPrescription H.edges H.src H.dst mass dirs q T := by
  obtain ⟨hv,_⟩ := local_four_contraction_chain_preserves dirs G H hG h
  obtain ⟨T,hT,_⟩ := forest_global_renormalized_distribution (Ω := Ω)
    H.edges H.src H.dst mass dirs q hq hq1 hv.1 hv.2.1
  have ht : forestChartPrescription H.edges H.src H.dst mass dirs q T :=
    fun f L A hL hA hAb hb => (hT f L A hL hA hAb hb).2
  refine ⟨T,ht,?_⟩
  intro U hU
  exact forest_global_unique_from_chart_values H.edges H.src H.dst mass dirs q U T hU ht

end V13ContractionChain


section V14Algebra
open scoped BigOperators
variable {R M A : Type*} [CommMonoid R] [AddCommGroup M] [DistribMulAction R M]
variable [DecidableEq R] [DecidableEq A]

/-- Uniform powers annihilate all constraints in a finite family. -/
def jointPowerZero (B : Finset R) (x : M) : Prop :=
  ∃ p : ℕ, ∀ a ∈ B, a^p • x = 0

/-- Every selection of one retained equation per label annihilates
the total after a common power. Empty constraint sets are allowed. -/
def unionPowerZero (s : Finset A) (K : A → Finset R) (x : M) : Prop :=
  ∃ p : ℕ, ∀ f : A → R, (∀ i ∈ s, f i ∈ K i) → (∏ i ∈ s, f i)^p • x = 0

theorem power_zero_raise (a : R) (x : M) (p q : ℕ) (hp : p ≤ q)
    (h : a^p • x = 0) : a^q • x = 0 := by
  rw [← Nat.sub_add_cancel hp,pow_add,mul_smul,h,smul_zero]

theorem joint_power_zero_mono (B C : Finset R) (h : B ⊆ C) (x : M)
    (hx : jointPowerZero C x) : jointPowerZero B x := by
  obtain ⟨p,hp⟩ := hx
  exact ⟨p,fun a ha => hp a (h ha)⟩

theorem joint_power_zero_zero (B : Finset R) : jointPowerZero B (0 : M) := by
  exact ⟨0,by simp⟩

theorem joint_power_zero_add (B : Finset R) (x y : M)
    (hx : jointPowerZero B x) (hy : jointPowerZero B y) : jointPowerZero B (x+y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  refine ⟨max p q,?_⟩
  intro a ha
  rw [smul_add,power_zero_raise a x p _ (le_max_left _ _) (hp a ha),
    power_zero_raise a y q _ (le_max_right _ _) (hq a ha),add_zero]

theorem joint_power_zero_sub (B : Finset R) (x y : M)
    (hx : jointPowerZero B x) (hy : jointPowerZero B y) : jointPowerZero B (x-y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  refine ⟨max p q,?_⟩
  intro a ha
  rw [smul_sub,power_zero_raise a x p _ (le_max_left _ _) (hp a ha),
    power_zero_raise a y q _ (le_max_right _ _) (hq a ha),sub_zero]

theorem joint_power_zero_smul (B : Finset R) (r : R) (x : M)
    (h : jointPowerZero B x) : jointPowerZero B (r • x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  intro a ha
  rw [← mul_smul,mul_comm,mul_smul,hp a ha,smul_zero]

theorem joint_power_zero_insert (B : Finset R) (a : R) (x : M)
    (hB : jointPowerZero B x) (p : ℕ) (ha : a^p • x = 0) : jointPowerZero (insert a B) x := by
  obtain ⟨q,hq⟩ := hB
  refine ⟨max p q,?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with he | he
  · subst b
    exact power_zero_raise a x p _ (le_max_left _ _) ha
  · exact power_zero_raise b x q _ (le_max_right _ _) (hq b he)

theorem joint_power_zero_sum (B : Finset R) (s : Finset A) (C : A → M)
    (h : ∀ i ∈ s, jointPowerZero B (C i)) : jointPowerZero B (∑ i ∈ s,C i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (joint_power_zero_zero (M := M) B)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact joint_power_zero_add B _ _ (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem union_power_zero_sub (s : Finset A) (K : A → Finset R) (x y : M)
    (hx : unionPowerZero s K x) (hy : unionPowerZero s K y) : unionPowerZero s K (x-y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  refine ⟨max p q,?_⟩
  intro f hf
  rw [smul_sub,power_zero_raise _ x p _ (le_max_left _ _) (hp f hf),
    power_zero_raise _ y q _ (le_max_right _ _) (hq f hf),sub_zero]

/-- A sum of joint-kernel components is killed by the full union
product; no commutation beyond the scalar commutative monoid is used. -/
theorem joint_components_union_power_zero (s : Finset A) (K : A → Finset R)
    (C : A → M) (h : ∀ i ∈ s, jointPowerZero (K i) (C i)) :
    unionPowerZero s K (∑ i ∈ s,C i) := by
  classical
  have h' : ∀ i : A, ∃ p : ℕ, i ∈ s → ∀ a ∈ K i, a^p • C i = 0 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨p,hp⟩ := h i hi
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun hh => (hi hh).elim⟩
  choose p hp using h'
  refine ⟨s.sup p,?_⟩
  intro f hf
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.prod_erase_mul s f hi,mul_pow,mul_smul,
    power_zero_raise (f i) (C i) (p i) _ (Finset.le_sup hi) (hp i hi _ (hf i hi)),smul_zero]

theorem joint_power_zero_divide_pow (Valid : R → Prop)
    (hdiv : ∀ (B : Finset R) (a : R) (x : M), (∀ b ∈ B, Valid b) → Valid a → jointPowerZero B x →
      ∃ y, jointPowerZero B y ∧ a • y = x)
    (B : Finset R) (hBvalid : ∀ b ∈ B, Valid b) (a : R) (ha : Valid a) (x : M) (hx : jointPowerZero B x) (p : ℕ) :
    ∃ y, jointPowerZero B y ∧ a^p • y = x := by
  induction p with
  | zero => exact ⟨x,hx,by simp⟩
  | succ p ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,haz⟩ := hdiv B a y hBvalid ha hy
    exact ⟨z,hz,by rw [pow_succ,mul_smul,haz,he]⟩

/-- Abstract labeled decomposition by constraint-preserving division.
The recursion eliminates a label in one branch and an equation in
the other, whose annihilation is added to the common constraints.
Both branches are recombined exactly. -/
theorem joint_union_power_decomposition (Valid : R → Prop)
    (hdiv : ∀ (B : Finset R) (a : R) (x : M), (∀ b ∈ B, Valid b) → Valid a → jointPowerZero B x →
      ∃ y, jointPowerZero B y ∧ a • y = x)
    (s : Finset A) (K : A → Finset R) (B : Finset R) (x : M)
    (hvalid : ∀ i ∈ s, ∀ a ∈ K i, Valid a)
    (hbase : ∀ b ∈ B, Valid b)
    (hB : jointPowerZero B x) (hx : unionPowerZero s K x) :
    ∃ C : A → M, (∀ i ∈ s, jointPowerZero (B ∪ K i) (C i)) ∧
      x = ∑ i ∈ s,C i := by
  classical
  let weight (s : Finset A) (K : A → Finset R) := s.card + ∑ i ∈ s,(K i).card
  have hrec : ∀ w : ℕ, ∀ (s : Finset A) (K : A → Finset R) (B : Finset R) (x : M),
      weight s K = w → (∀ i ∈ s, ∀ a ∈ K i, Valid a) →
      (∀ b ∈ B, Valid b) → jointPowerZero B x → unionPowerZero s K x →
      ∃ C : A → M, (∀ i ∈ s, jointPowerZero (B ∪ K i) (C i)) ∧ x = ∑ i ∈ s,C i := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro s K B x hw hv hbase hb hx
      by_cases hse : s = ∅
      · subst s
        obtain ⟨p,hp⟩ := hx
        have hz := hp (fun _ => 1) (by simp)
        refine ⟨fun _ => 0,by simp,?_⟩
        simpa using hz
      · by_cases hke : ∃ i ∈ s, K i = ∅
        · obtain ⟨i,hi,hki⟩ := hke
          refine ⟨Function.update (fun _ => 0) i x,?_,?_⟩
          · intro j hj
            by_cases he : j = i
            · subst j
              simpa [hki] using hb
            · simpa [Function.update_of_ne he] using joint_power_zero_zero (M := M) (B ∪ K j)
          · rw [← Finset.sum_erase_add _ _ hi,Function.update_self]
            have hz : (∑ j ∈ s.erase i, Function.update (fun _ => 0) i x j) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hz,zero_add]
        · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hse
          have hki : (K i).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hke ⟨i,hi,h⟩)
          obtain ⟨a,ha⟩ := hki
          obtain ⟨p,hp⟩ := hx
          let s' := s.erase i
          let u := a^p • x
          have hs' : weight s' K < w := by
            have hc := Finset.card_erase_add_one hi
            have hs := Finset.sum_erase_add s (fun j => (K j).card) hi
            dsimp [weight,s'] at *
            omega
          have hu : unionPowerZero s' K u := by
            refine ⟨p,?_⟩
            intro f hf
            let f' := Function.update f i a
            have hf' : ∀ j ∈ s, f' j ∈ K j := by
              intro j hj
              by_cases he : j = i
              · subst j
                simpa [f'] using ha
              · simpa [f',Function.update_of_ne he] using hf j (Finset.mem_erase.mpr ⟨he,hj⟩)
            have he : (∏ j ∈ s, f' j) = (∏ j ∈ s', f j)*a := by
              rw [← Finset.prod_erase_mul _ _ hi]
              have he' : (∏ j ∈ s.erase i, f' j) = ∏ j ∈ s', f j := by
                apply Finset.prod_congr rfl
                intro j hj
                simp [f',Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [he']
              simp [f']
            have hh := hp f' hf'
            rw [he,mul_pow,mul_smul] at hh
            exact hh
          obtain ⟨U,hU,hue⟩ := ih (weight s' K) hs' s' K B u rfl
            (fun j hj => hv j (Finset.mem_of_mem_erase hj)) hbase (joint_power_zero_smul B _ x hb) hu
          have he : ∀ j : A, ∃ y : M, (j ∈ s' → jointPowerZero (B ∪ K j) y ∧ a^p • y = U j) ∧
              (j ∉ s' → y = 0) := by
            intro j
            by_cases hj : j ∈ s'
            · obtain ⟨y,hy,hy'⟩ := joint_power_zero_divide_pow Valid hdiv (B ∪ K j)
                (fun b hb => (Finset.mem_union.mp hb).elim (hbase b) (hv j (Finset.mem_of_mem_erase hj) b)) a (hv i hi a ha)
                (U j) (hU j hj) p
              exact ⟨y,fun _ => ⟨hy,hy'⟩,fun h => (h hj).elim⟩
            · exact ⟨0,fun h => (hj h).elim,fun _ => rfl⟩
          choose D hD using he
          have hDi : D i = 0 := (hD i).2 (Finset.notMem_erase _ _)
          have hDall : ∀ j ∈ s, jointPowerZero (B ∪ K j) (D j) := by
            intro j hj
            by_cases he : j = i
            · subst j
              rw [hDi]
              exact joint_power_zero_zero _
            · exact ((hD j).1 (Finset.mem_erase.mpr ⟨he,hj⟩)).1
          let v := ∑ j ∈ s,D j
          have hva : a^p • v = u := by
            change a^p • (∑ j ∈ s,D j) = u
            rw [← Finset.sum_erase_add _ _ hi,hDi,add_zero,Finset.smul_sum,hue]
            apply Finset.sum_congr rfl
            intro j hj
            exact ((hD j).1 hj).2
          have hvB : jointPowerZero B v := joint_power_zero_sum B s D
            (fun j hj => joint_power_zero_mono B (B ∪ K j) Finset.subset_union_left _ (hDall j hj))
          let r := x-v
          have hra : a^p • r = 0 := by
            change a^p • (x-v) = 0
            rw [smul_sub,hva]; exact sub_self _
          have hrB : jointPowerZero (insert a B) r :=
            joint_power_zero_insert B a r (joint_power_zero_sub B x v hb hvB) p hra
          have hvu : unionPowerZero s K v := joint_components_union_power_zero s K D
            (fun j hj => joint_power_zero_mono (K j) (B ∪ K j) Finset.subset_union_right _ (hDall j hj))
          have hru : unionPowerZero s K r := union_power_zero_sub s K x v ⟨p,hp⟩ hvu
          let K' := Function.update K i ((K i).erase a)
          have hKs : ∀ j, K' j ⊆ K j := by
            intro j
            by_cases he : j = i
            · subst j; simpa [K'] using Finset.erase_subset a (K i)
            · simp [K',Function.update_of_ne he]
          have hws : weight s K' < w := by
            have hsum : (∑ j ∈ s.erase i, (K' j).card) = ∑ j ∈ s.erase i, (K j).card := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [K',Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have h1 := Finset.sum_erase_add s (fun j => (K j).card) hi
            have h2 := Finset.sum_erase_add s (fun j => (K' j).card) hi
            have hc : (K' i).card+1 = (K i).card := by simpa [K'] using Finset.card_erase_add_one ha
            dsimp [weight] at *
            omega
          have hru' : unionPowerZero s K' r := by
            obtain ⟨q,hq⟩ := hru
            exact ⟨q,fun f hf => hq f (fun j hj => hKs j (hf j hj))⟩
          obtain ⟨E,hE,he⟩ := ih (weight s K') hws s K' (insert a B) r rfl
            (fun j hj b hb' => hv j hj b (hKs j hb'))
            (fun b hb => (Finset.mem_insert.mp hb).elim (fun he => he.symm ▸ hv i hi a ha) (hbase b)) hrB hru'
          refine ⟨fun j => D j+E j,?_,?_⟩
          · intro j hj
            apply joint_power_zero_add _ _ _ (hDall j hj)
            apply joint_power_zero_mono _ _ _ _ (hE j hj)
            intro b hb'
            rcases Finset.mem_union.mp hb' with hb' | hb'
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hb')
            · by_cases hej : j = i
              · subst j
                by_cases hea : b = a
                · subst b; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_right _ (by simpa [K'] using Finset.mem_erase.mpr ⟨hea,hb'⟩)
              · exact Finset.mem_union_right _ (by simpa [K',Function.update_of_ne hej] using hb')
          · simp only [Finset.sum_add_distrib]
            change x = v + ∑ j ∈ s,E j
            rw [← he]
            dsimp [r]
            abel
  exact hrec (weight s K) s K B x rfl hvalid hbase hB hx

end V14Algebra

section V14DivisionIntegral
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Derivatives of a compact-interval parametric integral: the
integrated derivative is restricted to the physical input coordinates,
not to the auxiliary interval parameter. -/
theorem compact_interval_integral_jet (F : E × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun y => ∫ t in Icc (0:ℝ) 1,F (y,t)) x =
      ∫ t in Icc (0:ℝ) 1, (iteratedFDeriv ℝ k F (x,t)).compContinuousLinearMap
        (fun _ : Fin k => ContinuousLinearMap.inl ℝ E ℝ) := by
  let s := Metric.ball x 1
  let W := Metric.closedBall x 1 ×ˢ Icc (0:ℝ) 1
  have hW : IsCompact W := (isCompact_closedBall _ _).prod isCompact_Icc
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ W, ‖iteratedFDeriv ℝ i F z‖ ≤ C := by
    intro i
    exact hW.exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by simp : i ≤ (∞ : WithTop ℕ∞))).continuousOn
  choose C hC using hb
  have ht : HasFTaylorSeriesUpToOn (k : ℕ∞ω) F (ftaylorSeries ℝ F) (s ×ˢ Icc (0:ℝ) 1) :=
    ((hF.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : WithTop ℕ∞))).ftaylorSeries).hasFTaylorSeriesUpToOn _
  have ht' := hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (𝕜 := ℝ) (μ := volume) (s := s) (t := Icc (0:ℝ) 1)
    (F := fun y t => F (y,t)) (C := C) Metric.isOpen_ball
    isCompact_Icc.isSeparable measurableSet_Icc (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤)
    ht (fun y hy t ht i _ => hC i (y,t) ⟨Metric.ball_subset_closedBall hy,ht⟩)
  have he := ht'.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) le_rfl
    Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self (by norm_num : (0:ℝ)<1))
  have hsmooth : ContDiff ℝ ∞ (fun y => ∫ t in Icc (0:ℝ) 1,F (y,t)) :=
    ContDiff.parametric_integral isCompact_Icc Subset.rfl (by simp) hF
  rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
    (hsmooth.of_le (by simp)).contDiffAt (Metric.mem_ball_self (by norm_num : (0:ℝ)<1))] at he
  exact he.symm

def divisionSlice (l : E →L[ℝ] ℝ) (v : E) (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (t-1) • l.smulRight v

theorem division_slice_apply (l : E →L[ℝ] ℝ) (v : E) (t : ℝ) (x : E) :
    divisionSlice l v t x = x + ((t-1)*l x) • v := by
  simp [divisionSlice,smul_smul]

theorem division_slice_smooth (l : E →L[ℝ] ℝ) (v : E) :
    ContDiff ℝ ∞ (fun z : E × ℝ => divisionSlice l v z.2 z.1) := by
  simp_rw [division_slice_apply]
  fun_prop

theorem division_slice_norm_bound (l : E →L[ℝ] ℝ) (v : E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖divisionSlice l v t‖ ≤ 1+‖l.smulRight v‖ := by
  unfold divisionSlice
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have ha : |t-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  exact add_le_add ContinuousLinearMap.norm_id_le (by
    simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg (l.smulRight v)))

/-- A globally smooth divided-difference integral. -/
noncomputable def divisionAverage (l : E →L[ℝ] ℝ) (v : E) (g : E → ℝ) (x : E) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, g (divisionSlice l v t x)

theorem division_average_smooth (l : E →L[ℝ] ℝ) (v : E) (g : E → ℝ)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (divisionAverage l v g) := by
  apply ContDiff.parametric_integral isCompact_Icc Subset.rfl (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤)
  exact hg.comp (division_slice_smooth l v)

theorem division_average_jet (l : E →L[ℝ] ℝ) (v : E) (g : E → ℝ)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (divisionAverage l v g) x =
      ∫ t in Icc (0:ℝ) 1, (iteratedFDeriv ℝ k g (divisionSlice l v t x)).compContinuousLinearMap
        (fun _ : Fin k => divisionSlice l v t) := by
  let F : E × ℝ → ℝ := fun z => g (divisionSlice l v z.2 z.1)
  have hF : ContDiff ℝ ∞ F := hg.comp (division_slice_smooth l v)
  rw [show divisionAverage l v g = fun y => ∫ t in Icc (0:ℝ) 1, F (y,t) by rfl,
    compact_interval_integral_jet F hF]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have he := (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDeriv_comp_right
    (hF.comp (contDiff_id.add (contDiff_const (c := ((0:E),t))))) x (by simp : k ≤ (∞ : WithTop ℕ∞))
  have he' : (fun z : E × ℝ => F (z+(0,t))) ∘ ContinuousLinearMap.inl ℝ E ℝ =
      g ∘ divisionSlice l v t := by
    funext y
    simp [F]
  change iteratedFDeriv ℝ k ((fun z : E × ℝ => F (z+(0,t))) ∘ ContinuousLinearMap.inl ℝ E ℝ) x = _ at he
  rw [he', (divisionSlice l v t).iteratedFDeriv_comp_right hg x (by simp : k ≤ (∞ : WithTop ℕ∞)),
    show (F ∘ fun z => id z + ((0:E),t)) = (fun z => F (z+((0:E),t))) by rfl,
    iteratedFDeriv_comp_add_right] at he
  simpa using he.symm

theorem division_average_jet_bound (l : E →L[ℝ] ℝ) (v : E) (g : E → ℝ)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, ‖iteratedFDeriv ℝ k g y‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ k (divisionAverage l v g) x‖ ≤ B*(1+‖l.smulRight v‖)^k := by
  rw [division_average_jet l v g hg k x]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0:ℝ) 1)
    (C := B*(1+‖l.smulRight v‖)^k) (by simp)
    (f := fun t => (iteratedFDeriv ℝ k g (divisionSlice l v t x)).compContinuousLinearMap
        (fun _ : Fin k => divisionSlice l v t)) (by
      intro t ht
      have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k g (divisionSlice l v t x)) (fun _ : Fin k => divisionSlice l v t)
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
      exact h.trans (mul_le_mul (hb _) (pow_le_pow_left₀ (norm_nonneg _) (division_slice_norm_bound l v t ht) k) (by positivity) hB))
  simpa [MeasureTheory.measureReal_def] using h

end V14DivisionIntegral

section V14TestDivision
open Set Filter MeasureTheory TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def divisionCutoff : ℝ → ℝ := coordinateBump 1 (by norm_num)

theorem division_cutoff_smooth : ContDiff ℝ ∞ divisionCutoff := by
  exact (coordinateBump 1 (by norm_num)).contDiff

theorem division_cutoff_compact : HasCompactSupport divisionCutoff := by
  exact (coordinateBump 1 (by norm_num)).hasCompactSupport

theorem division_cutoff_zero : divisionCutoff 0 = 1 := by
  exact (coordinateBump 1 (by norm_num)).one_of_mem_closedBall (by simp [(coordinateBump 1 (by norm_num)).rIn_pos.le])

noncomputable def divisionProjectionFun (l : E →L[ℝ] ℝ) (v : E) (f : E → ℝ) : E → ℝ :=
  fun x => divisionCutoff (l x)*f (divisionSlice l v 0 x)

noncomputable def divisionResidualFun (l : E →L[ℝ] ℝ) (v : E) (f : E → ℝ) : E → ℝ :=
  fun x => f x - divisionProjectionFun l v f x

theorem division_residual_smooth (l : E →L[ℝ] ℝ) (v : E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divisionResidualFun l v f) := by
  exact hf.sub ((division_cutoff_smooth.comp l.contDiff).mul
    (hf.comp (divisionSlice l v 0).contDiff))

theorem division_slice_linear_value (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (t : ℝ) (x : E) :
    l (divisionSlice l v t x) = t*l x := by
  rw [division_slice_apply,map_add,map_smul,hv]
  simp
  ring

theorem division_slice_zero_idempotent (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    divisionSlice l v 0 (divisionSlice l v 0 x) = divisionSlice l v 0 x := by
  conv_lhs => rw [division_slice_apply,division_slice_linear_value l v hv]
  simp

theorem division_residual_zero_projection (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : E → ℝ) (x : E) :
    divisionResidualFun l v f (divisionSlice l v 0 x) = 0 := by
  unfold divisionResidualFun divisionProjectionFun
  rw [division_slice_linear_value l v hv,zero_mul,division_cutoff_zero,one_mul,
    division_slice_zero_idempotent l v hv,sub_self]

noncomputable def divisionQuotientFun (l : E →L[ℝ] ℝ) (v : E) (f : E → ℝ) : E → ℝ :=
  divisionAverage l v (fun x => fderiv ℝ (divisionResidualFun l v f) x v)

theorem division_quotient_smooth (l : E →L[ℝ] ℝ) (v : E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divisionQuotientFun l v f) := by
  exact division_average_smooth l v _ (((division_residual_smooth l v f hf).fderiv_right
    (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply contDiff_const)

/-- Actual smooth division with a compact cutoff subtraction. It is
a left inverse on tests already multiplied by the linear equation. -/
theorem division_quotient_equation (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    l x * divisionQuotientFun l v f x = divisionResidualFun l v f x := by
  let g := divisionResidualFun l v f
  have hg := division_residual_smooth l v f hf
  let W : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (l x • v)
  have hd : ∀ t : ℝ, HasDerivAt (fun t => g (divisionSlice l v t x))
      (l x * fderiv ℝ g (divisionSlice l v t x) v) t := by
    intro t
    have he : (fun t : ℝ => divisionSlice l v t x) = fun t => divisionSlice l v 0 x + W t := by
      funext t
      simp only [division_slice_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply,W,zero_sub,zero_mul,neg_mul,one_mul,smul_smul]
      rw [add_assoc,← add_smul]
      congr 1
      ring
    have h1 : HasDerivAt (fun t => divisionSlice l v t x) (l x • v) t := by
      rw [he]
      simpa [W] using (W.hasDerivAt (x := t)).const_add (divisionSlice l v 0 x)
    have h2 := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1
    simpa [g,Function.comp_def,map_smul] using h2
  have hc : Continuous (fun t : ℝ => l x * fderiv ℝ g (divisionSlice l v t x) v) := by
    apply continuous_const.mul
    exact ((hg.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous.comp
      (by simp_rw [division_slice_apply]; fun_prop)).clm_apply continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,integral_const_mul] at he
  have hone : divisionSlice l v 1 x = x := by simp [division_slice_apply]
  dsimp [g] at he
  rw [hone,division_residual_zero_projection l v hv f x,sub_zero] at he
  exact he

/-- The compact support enlargement is uniform over all input tests
with one fixed compact support. -/
noncomputable def divisionSupport (l : E →L[ℝ] ℝ) (v : E) (K : Compacts E) : Compacts E :=
  ⟨(K : Set E) ∪ (fun z : E × ℝ => z.1 + z.2 • v) '' ((K : Set E) ×ˢ tsupport divisionCutoff),
    K.isCompact.union ((K.isCompact.prod division_cutoff_compact).image (by fun_prop))⟩

theorem division_residual_support (l : E →L[ℝ] ℝ) (v : E) (K : Compacts E) (f : E → ℝ)
    (hf : EqOn f 0 (K : Set E)ᶜ) :
    EqOn (divisionResidualFun l v f) 0 (divisionSupport l v K : Set E)ᶜ := by
  intro x hx
  have hK : x ∉ K := fun h => hx (Or.inl h)
  have hp : divisionProjectionFun l v f x = 0 := by
    by_contra hn
    have h1 : divisionSlice l v 0 x ∈ K := by
      by_contra h
      exact hn (by unfold divisionProjectionFun; rw [hf h,Pi.zero_apply,mul_zero])
    have h2 : l x ∈ tsupport divisionCutoff := subset_closure (fun h =>
      hn (by unfold divisionProjectionFun; rw [h,zero_mul]))
    apply hx
    right
    refine ⟨(divisionSlice l v 0 x,l x),⟨h1,h2⟩,?_⟩
    simp [division_slice_apply,neg_smul]
  unfold divisionResidualFun
  rw [hf hK,hp,Pi.zero_apply,sub_zero]

theorem division_quotient_support (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (K : Compacts E) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hK : EqOn f 0 (K : Set E)ᶜ) :
    EqOn (divisionQuotientFun l v f) 0 (divisionSupport l v K : Set E)ᶜ := by
  intro x hx
  have hr := division_residual_support l v K f hK
  by_cases h : l x = 0
  · have hn : ∀ t : ℝ, divisionSlice l v t x = x := by
      intro t
      simp [division_slice_apply,h]
    have hs : tsupport (divisionResidualFun l v f) ⊆ divisionSupport l v K := by
      apply closure_minimal _ (divisionSupport l v K).isCompact.isClosed
      intro z hz
      by_contra hh
      exact hz (hr hh)
    have hd : fderiv ℝ (divisionResidualFun l v f) x v = 0 :=
      show (fun y => fderiv ℝ (divisionResidualFun l v f) y v) x = 0 from
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (divisionResidualFun l v f) y v) (x := x)
          (fun hh => hx (hs (tsupport_fderiv_apply_subset ℝ v hh)))
    unfold divisionQuotientFun divisionAverage
    simp [hn,hd]
  · have he := division_quotient_equation l v hv f hf x
    rw [hr hx,Pi.zero_apply,mul_eq_zero] at he
    exact he.resolve_left h

theorem division_quotient_add (l : E →L[ℝ] ℝ) (v : E) (f g : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    divisionQuotientFun l v (f+g) = divisionQuotientFun l v f + divisionQuotientFun l v g := by
  have hr : divisionResidualFun l v (f+g) = divisionResidualFun l v f + divisionResidualFun l v g := by
    funext x
    simp [divisionResidualFun,divisionProjectionFun,Pi.add_apply]
    ring
  funext x
  unfold divisionQuotientFun divisionAverage
  rw [hr]
  simp only [fderiv_add ((division_residual_smooth l v f hf).differentiable (by simp) _)
    ((division_residual_smooth l v g hg).differentiable (by simp) _),Pi.add_apply]
  change (∫ t in Icc (0:ℝ) 1, (fderiv ℝ (divisionResidualFun l v f) (divisionSlice l v t x) v +
    fderiv ℝ (divisionResidualFun l v g) (divisionSlice l v t x) v)) = _
  apply integral_add
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    apply Continuous.clm_apply
    · exact ((division_residual_smooth l v f hf).fderiv_right (by simp :
        ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous.comp
        (by simp_rw [division_slice_apply]; fun_prop)
    · exact continuous_const
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    apply Continuous.clm_apply
    · exact ((division_residual_smooth l v g hg).fderiv_right (by simp :
        ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous.comp
        (by simp_rw [division_slice_apply]; fun_prop)
    · exact continuous_const

theorem division_quotient_smul (l : E →L[ℝ] ℝ) (v : E) (c : ℝ) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    divisionQuotientFun l v (c • f) = c • divisionQuotientFun l v f := by
  have hr : divisionResidualFun l v (c • f) = c • divisionResidualFun l v f := by
    funext x
    simp [divisionResidualFun,divisionProjectionFun,Pi.smul_apply,smul_eq_mul]
    ring
  funext x
  unfold divisionQuotientFun divisionAverage
  rw [hr]
  simp only [fderiv_const_smul ((division_residual_smooth l v f hf).differentiable (by simp) _),
    Pi.smul_apply,smul_eq_mul]
  change (∫ t in Icc (0:ℝ) 1, c * fderiv ℝ (divisionResidualFun l v f) (divisionSlice l v t x) v) = _
  rw [integral_const_mul]

end V14TestDivision

section V14DivisionBound
open Set Filter MeasureTheory TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem division_cutoff_global_bound (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ t : ℝ, ‖iteratedFDeriv ℝ j divisionCutoff t‖ ≤ c := by
  obtain ⟨c,hc⟩ := division_cutoff_compact.exists_bound_of_continuousOn
    (division_cutoff_smooth.continuous_iteratedFDeriv (by simp : j ≤ (∞ : WithTop ℕ∞))).continuousOn
  refine ⟨max c 0,le_max_right _ _,fun t => ?_⟩
  by_cases ht : t ∈ tsupport divisionCutoff
  · exact (hc t ht).trans (le_max_left _ _)
  · have hz : iteratedFDeriv ℝ j divisionCutoff t = 0 :=
      image_eq_zero_of_notMem_tsupport (f := iteratedFDeriv ℝ j divisionCutoff)
        (fun h => ht (tsupport_iteratedFDeriv_subset j h))
    rw [hz,norm_zero]
    exact le_max_right _ _

theorem division_cutoff_comp_bound (l : E →L[ℝ] ℝ) (j : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖iteratedFDeriv ℝ j (divisionCutoff ∘ l) x‖ ≤ c := by
  obtain ⟨c,hc,h⟩ := division_cutoff_global_bound j
  refine ⟨c * ‖l‖^j,by positivity,fun x => ?_⟩
  rw [l.iteratedFDeriv_comp_right division_cutoff_smooth x (by simp)]
  have h' := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j divisionCutoff (l x)) (fun _ : Fin j => l)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (h _) (by positivity))

theorem division_residual_jet_bound (l : E →L[ℝ] ℝ) (v : E) (K : Compacts E) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E,ℝ)) x,
      ‖iteratedFDeriv ℝ k (divisionResidualFun l v f) x‖ ≤ C *
      ((Finset.range (k+1)).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f := by
  classical
  have hcut := division_cutoff_comp_bound l
  choose c hc hc' using hcut
  let A := divisionSlice l v 0
  let C := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ‖A‖^j * c (k-j)
  refine ⟨1+C,add_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => mul_nonneg (by positivity) (hc _))),?_⟩
  intro f x
  let S := (Finset.range (k+1)).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
  have hS : ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ S f := by
    intro j hj y
    exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      (f := f) (x := y)).trans (Seminorm.le_def.mp
      (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
        (Finset.mem_range.mpr (by omega : j < k+1))) f)
  have hD : ∀ j ∈ Finset.range (k+1),
      ‖iteratedFDeriv ℝ j ((f : E → ℝ) ∘ A) x‖ ≤ S f * ‖A‖^j := by
    intro j hj
    rw [A.iteratedFDeriv_comp_right f.contDiff x (by simp)]
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j f (A x)) (fun _ : Fin j => A)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hS j (by simpa using hj) _) (by positivity))
  have hP : ‖iteratedFDeriv ℝ k ((f : E → ℝ) ∘ A * (divisionCutoff ∘ l)) x‖ ≤ C * S f := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j ((f : E → ℝ) ∘ A) x‖ *
          ‖iteratedFDeriv ℝ (k-j) (divisionCutoff ∘ l) x‖ :=
        norm_iteratedFDeriv_mul_le (f.contDiff.comp A.contDiff)
          (division_cutoff_smooth.comp l.contDiff) x (by simp)
      _ ≤ C * S f := by
        unfold C
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        calc
          _ ≤ (k.choose j : ℝ) * (S f * ‖A‖^j) * c (k-j) := by
            gcongr
            · exact hD j hj
            · exact hc' _ _
          _ = _ := by ring
  have he : divisionResidualFun l v f = (f : E → ℝ) - ((f : E → ℝ) ∘ A * (divisionCutoff ∘ l)) := by
    funext y
    simp [divisionResidualFun,divisionProjectionFun,A,mul_comm]
  rw [he]
  have hprod : ContDiff ℝ ∞ ((f : E → ℝ) ∘ A * (divisionCutoff ∘ l)) :=
    (f.contDiff.comp A.contDiff).mul (division_cutoff_smooth.comp l.contDiff)
  rw [iteratedFDeriv_sub_apply (f.contDiff.of_le (by simp)).contDiffAt
    (hprod.of_le (by simp)).contDiffAt]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k ((f : E → ℝ) ∘ A * (divisionCutoff ∘ l)) x‖ := norm_sub_le _ _
    _ ≤ S f + C * S f := add_le_add (hS k le_rfl x) hP
    _ = (1+C)*S f := by ring

theorem division_quotient_jet_bound (l : E →L[ℝ] ℝ) (v : E) (K : Compacts E) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E,ℝ)) x,
      ‖iteratedFDeriv ℝ k (divisionQuotientFun l v f) x‖ ≤ C *
      ((Finset.range (k+2)).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f := by
  obtain ⟨C,hC,h⟩ := division_residual_jet_bound l v K (k+1)
  let S := (Finset.range (k+2)).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
  refine ⟨‖v‖*C*(1+‖l.smulRight v‖)^k,by positivity,?_⟩
  intro f x
  let g := divisionResidualFun l v f
  have hg : ContDiff ℝ ∞ g := division_residual_smooth l v f f.contDiff
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hb : ∀ y, ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ g y v) y‖ ≤ ‖v‖*C*S f := by
    intro y
    calc
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ :=
        norm_iteratedFDeriv_clm_apply_const (c := v) (n := k) (x := y) hd.contDiffAt (by simp)
      _ = ‖v‖ * ‖iteratedFDeriv ℝ (k+1) g y‖ := by rw [norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖ * (C*S f) := mul_le_mul_of_nonneg_left (h f y) (norm_nonneg _)
      _ = _ := by ring
  change ‖iteratedFDeriv ℝ k (divisionAverage l v (fun y => fderiv ℝ g y v)) x‖ ≤ _
  calc
    _ ≤ (‖v‖*C*S f)*(1+‖l.smulRight v‖)^k := division_average_jet_bound l v _
      (hd.clm_apply contDiff_const) k _ (by positivity) hb x
    _ = _ := by ring

end V14DivisionBound

section V14DivisionCLM
open Set Filter MeasureTheory TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def divisionQuotientTest (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) : FullTests E where
  toFun := divisionQuotientFun l v f
  contDiff' := division_quotient_smooth l v f f.contDiff
  hasCompactSupport' := by
    let K : Compacts E := ⟨tsupport f,f.hasCompactSupport⟩
    apply HasCompactSupport.of_support_subset_isCompact (divisionSupport l v K).isCompact
    intro x hx
    by_contra hn
    exact hx (division_quotient_support l v hv K f f.contDiff
      (fun y hy => image_eq_zero_of_notMem_tsupport hy) hn)
  tsupport_subset' := subset_univ _

/-- Continuous smooth division on the actual LF test space, with a
uniform compact output support and at most one extra derivative. -/
noncomputable def divisionQuotientCLM (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    FullTests E →L[ℝ] FullTests E := by
  classical
  refine TestFunction.mkCLM ℝ (divisionQuotientTest l v hv) ?_ ?_ ?_
  · intro f g
    ext x
    exact congrFun (division_quotient_add l v f g f.contDiff g.contDiff) x
  · intro c f
    ext x
    exact congrFun (division_quotient_smul l v c f f.contDiff) x
  · intro K hK
    let L := divisionSupport l v K
    let M₀ : 𝓓_{K}(E,ℝ) →ₗ[ℝ] 𝓓_{L}(E,ℝ) :=
      { toFun := fun f => ⟨divisionQuotientFun l v f,
          division_quotient_smooth l v f f.contDiff,
          division_quotient_support l v hv K f f.contDiff f.zero_on_compl⟩
        map_add' := by
          intro f g
          ext x
          exact congrFun (division_quotient_add l v f g f.contDiff g.contDiff) x
        map_smul' := by
          intro c f
          ext x
          exact congrFun (division_quotient_smul l v c f f.contDiff) x }
    have hM : Continuous M₀ := by
      refine continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) M₀ (.of_real fun k => ?_)
      obtain ⟨C,hC,h⟩ := division_quotient_jet_bound l v K k
      refine ⟨Finset.range (k+2), C,fun f => ((M₀ f).seminorm_top_le_iff ℝ
        (mul_nonneg hC (apply_nonneg _ _)) k).2 ?_⟩
      exact fun x _ => h f x
    let M : 𝓓_{K}(E,ℝ) →L[ℝ] 𝓓_{L}(E,ℝ) := ⟨M₀,hM⟩
    have he : divisionQuotientTest l v hv ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedIn (K := L) (subset_univ _) ∘ M := by
      funext f
      ext x
      rfl
    rw [he]
    exact (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp M.continuous

theorem division_quotient_clm_apply (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) (x : E) :
    divisionQuotientCLM l v hv f x = divisionQuotientFun l v f x := by
  rfl

noncomputable def linearTestMultiplier (l : E →L[ℝ] ℝ) : FullTests E →L[ℝ] FullTests E :=
  TestFunction.smulLeftCLM (⊤ : Opens E) ℝ ⊤ l

theorem linear_test_multiplier_apply (l : E →L[ℝ] ℝ) (f : FullTests E) (x : E) :
    linearTestMultiplier l f x = l x * f x := by
  exact TestFunction.smulLeftCLM_apply_apply l.contDiff f x

theorem division_quotient_left_inverse (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) : divisionQuotientCLM l v hv (linearTestMultiplier l f) = f := by
  ext x
  have he : divisionResidualFun l v (linearTestMultiplier l f) = fun y => l y * f y := by
    funext y
    simp [divisionResidualFun,divisionProjectionFun,linear_test_multiplier_apply,
      division_slice_linear_value l v hv]
  rw [division_quotient_clm_apply]
  by_cases h : l x = 0
  · have hs : ∀ t : ℝ, divisionSlice l v t x = x := fun t => by simp [division_slice_apply,h]
    have hd : fderiv ℝ (fun y => l y * f y) x v = f x := by
      have hder := (l.hasFDerivAt (x := x)).mul (f.contDiff.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ ((l : E → ℝ) * (f : E → ℝ)) x v = _
      rw [hder.fderiv]
      change l x * fderiv ℝ f x v + f x * l v = f x
      simp [h,hv]
    unfold divisionQuotientFun divisionAverage
    simp [hs,he,hd,MeasureTheory.measureReal_def]
  · have hq := division_quotient_equation l v hv (linearTestMultiplier l f)
      (linearTestMultiplier l f).contDiff x
    rw [he] at hq
    exact mul_left_cancel₀ h hq

/-- Each distribution has an actual continuous distributional
preimage for multiplication by any nonzero linear collision form. -/
theorem continuous_distribution_linear_division (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (T : FullTests E →L[ℝ] ℝ) : ∃ U : FullTests E →L[ℝ] ℝ,
      U.comp (linearTestMultiplier l) = T := by
  refine ⟨T.comp (divisionQuotientCLM l v hv),?_⟩
  ext f
  change T (divisionQuotientCLM l v hv (linearTestMultiplier l f)) = T f
  rw [division_quotient_left_inverse]

end V14DivisionCLM

section V14Tangent
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem division_residual_tangent_multiplier (l b : E →L[ℝ] ℝ) (v : E)
    (hv : b v = 0) (f : FullTests E) :
    divisionResidualFun l v (linearTestMultiplier b f) =
      (b : E → ℝ) * divisionResidualFun l v f := by
  funext x
  have hb : b (divisionSlice l v 0 x) = b x := by
    simp [division_slice_apply,map_smul,hv]
  simp [divisionResidualFun,divisionProjectionFun,linear_test_multiplier_apply,hb]
  ring

theorem division_quotient_tangent_commutes (l b : E →L[ℝ] ℝ) (v : E)
    (hv : l v = 1) (hb : b v = 0) (f : FullTests E) :
    divisionQuotientCLM l v hv (linearTestMultiplier b f) =
      linearTestMultiplier b (divisionQuotientCLM l v hv f) := by
  ext x
  rw [linear_test_multiplier_apply,division_quotient_clm_apply,division_quotient_clm_apply]
  have hr := division_residual_tangent_multiplier l b v hb f
  by_cases h : l x = 0
  · have hs : ∀ t : ℝ, divisionSlice l v t x = x := fun t => by simp [division_slice_apply,h]
    have hg := division_residual_smooth l v f f.contDiff
    have hd := (b.hasFDerivAt (x := x)).mul (hg.differentiable (by simp) x).hasFDerivAt
    have he : fderiv ℝ ((b : E → ℝ) * divisionResidualFun l v f) x v =
        b x * fderiv ℝ (divisionResidualFun l v f) x v := by
      rw [hd.fderiv]
      change b x * fderiv ℝ (divisionResidualFun l v f) x v +
        divisionResidualFun l v f x * b v = _
      simp [hb]
    unfold divisionQuotientFun divisionAverage
    simp [hr,hs,he,MeasureTheory.measureReal_def]
  · have hq := division_quotient_equation l v hv (linearTestMultiplier b f)
      (linearTestMultiplier b f).contDiff x
    have hq' := division_quotient_equation l v hv f f.contDiff x
    rw [hr,Pi.mul_apply,← hq',mul_left_comm] at hq
    exact mul_left_cancel₀ h hq

theorem division_quotient_tangent_commutes_power (l b : E →L[ℝ] ℝ) (v : E)
    (hv : l v = 1) (hb : b v = 0) (p : ℕ) (f : FullTests E) :
    divisionQuotientCLM l v hv ((linearTestMultiplier b)^[p] f) =
      (linearTestMultiplier b)^[p] (divisionQuotientCLM l v hv f) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply',division_quotient_tangent_commutes l b v hv hb,ih,
      Function.iterate_succ_apply']

/-- Division preserves all generalized constraints whose normals
annihilate the chosen division direction, with their powers unchanged. -/
theorem continuous_distribution_tangent_joint_division {I : Type*}
    (s : Finset I) (B : I → E →L[ℝ] ℝ) (l : E →L[ℝ] ℝ) (v : E)
    (hv : l v = 1) (hb : ∀ i ∈ s, B i v = 0)
    (T : FullTests E →L[ℝ] ℝ) (p : ℕ)
    (hT : ∀ i ∈ s, ∀ f, T ((linearTestMultiplier (B i))^[p] f) = 0) :
    ∃ U : FullTests E →L[ℝ] ℝ,
      U.comp (linearTestMultiplier l) = T ∧
      ∀ i ∈ s, ∀ f, U ((linearTestMultiplier (B i))^[p] f) = 0 := by
  refine ⟨T.comp (divisionQuotientCLM l v hv),?_,?_⟩
  · ext f
    change T (divisionQuotientCLM l v hv (linearTestMultiplier l f)) = T f
    rw [division_quotient_left_inverse]
  · intro i hi f
    change T (divisionQuotientCLM l v hv ((linearTestMultiplier (B i))^[p] f)) = 0
    rw [division_quotient_tangent_commutes_power l (B i) v hv (hb i hi)]
    exact hT i hi _

end V14Tangent

section V14Amplitude
open MeasureTheory Set
open scoped BigOperators
variable {n D : ℕ} {ι : Type*} [DecidableEq ι]

/-- Every edge product is retained even when two factors have the
same endpoints. The factorization is by disjoint edge labels. -/
theorem phase_graph_kernel_disjoint_factorization (s t : Finset ι)
    (hst : Disjoint s t) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (X : PhaseConfig n D) :
    phaseGraphKernel (s ∪ t) src dst mass dirs X =
      phaseGraphKernel s src dst mass dirs X * phaseGraphKernel t src dst mass dirs X := by
  exact Finset.prod_union hst

theorem phase_graph_kernel_partition_factorization (edges s : Finset ι)
    (hs : s ⊆ edges) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (X : PhaseConfig n D) :
    phaseGraphKernel edges src dst mass dirs X =
      phaseGraphKernel s src dst mass dirs X * phaseGraphKernel (edges \ s) src dst mass dirs X := by
  rw [← Finset.union_sdiff_of_subset hs,
    phase_graph_kernel_disjoint_factorization _ _ Finset.disjoint_sdiff]
  simp [Finset.union_sdiff_of_subset hs]

/-- For independently integrated factors, with actual integrability
of both, the paired amplitude factors exactly; no divergent product
of distributions is asserted. -/
theorem phase_amplitude_product_integral {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SigmaFinite μ] [SigmaFinite ν]
    (a : E → ℝ) (b : F → ℝ) (ha : Integrable a μ) (hb : Integrable b ν) :
    Integrable (fun z : E × F => a z.1 * b z.2) (μ.prod ν) ∧
      ∫ z : E × F, a z.1 * b z.2 ∂(μ.prod ν) =
        (∫ x, a x ∂μ) * (∫ y, b y ∂ν) := by
  exact ⟨ha.mul_prod hb, integral_prod_mul a b⟩

end V14Amplitude


section V15Operator
open scoped BigOperators
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The annihilator of the powers of a linear endomorphism is a
linear subspace. The exponent may increase under addition. -/
def endNilSpace (L : Module.End ℝ M) : Submodule ℝ M where
  carrier := {x | ∃ p : ℕ, (L^p) x = 0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,?_⟩
    rw [map_add]
    have hx : (L^(p+q)) x = 0 := by
      rw [Nat.add_comm,pow_add,mul_apply_eq_comp,hp,map_zero]
    have hy : (L^(p+q)) y = 0 := by
      rw [pow_add,mul_apply_eq_comp,hq,map_zero]
    rw [hx,hy,add_zero]
  smul_mem' := by
    rintro c x ⟨p,hp⟩
    exact ⟨p,by rw [map_smul,hp,smul_zero]⟩

theorem end_nil_space_mem (L : Module.End ℝ M) (x : M) :
    x ∈ endNilSpace L ↔ ∃ p : ℕ, (L^p) x = 0 := by
  rfl

theorem end_commuting_nil_add (L A : Module.End ℝ M) (h : Commute L A)
    (x : M) (p q : ℕ) (hp : (L^p) x = 0) (hq : (A^q) x = 0) :
    ((L+A)^(p+q)) x = 0 := by
  induction p generalizing q x with
  | zero =>
    have hx : x = 0 := by simpa using hp
    simp [hx]
  | succ p ih =>
    induction q generalizing x with
    | zero =>
      have hx : x = 0 := by simpa using hq
      simp [hx]
    | succ q iq =>
      have he : p+1+(q+1) = (p+(q+1))+1 := by omega
      rw [he,pow_succ,mul_apply_eq_comp,LinearMap.add_apply,map_add]
      have hL : (L^p) (L x) = 0 := by
        simpa only [pow_succ,mul_apply_eq_comp] using hp
      have hAL : (A^(q+1)) (L x) = 0 := by
        rw [← mul_apply_eq_comp, (h.pow_right (q+1)).eq.symm,mul_apply_eq_comp,hq,map_zero]
      rw [ih (L x) (q+1) hL hAL]
      have hLA : (L^(p+1)) (A x) = 0 := by
        rw [← mul_apply_eq_comp, (h.pow_left (p+1)).eq,mul_apply_eq_comp,hp,map_zero]
      have hA : (A^q) (A x) = 0 := by
        simpa only [pow_succ,mul_apply_eq_comp] using hq
      rw [show p+(q+1) = p+1+q by omega,iq (A x) hLA hA,add_zero]

theorem end_nil_scalar (L : Module.End ℝ M) (c : ℝ) (x : M)
    (hx : x ∈ endNilSpace L) : x ∈ endNilSpace (c • L) := by
  obtain ⟨p,hp⟩ := hx
  refine ⟨p,?_⟩
  rw [smul_pow,LinearMap.smul_apply,hp,smul_zero]

/-- Iterated differentiation in the positive-transpose convention:
L D^k = D^k L + k c D^(k-1). -/
theorem end_commutator_derivative_power (L A : Module.End ℝ M) (c : ℝ)
    (h : ∀ x, L (A x) = A (L x) + c • x) (k : ℕ) (x : M) :
    L ((A^(k+1)) x) =
      (A^(k+1)) (L x) + ((k+1 : ℕ) : ℝ) • (c • (A^k) x) := by
  induction k generalizing x with
  | zero => simpa using h x
  | succ k ih =>
    have hp : A ((A^k) x) = (A^(k+1)) x := by rw [pow_succ',mul_apply_eq_comp]
    rw [pow_succ' A (k+1),mul_apply_eq_comp,h,ih,map_add,map_smul,map_smul,hp]
    simp only [mul_apply_eq_comp,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel

/-- Moving a derivative through a power of a linear multiplier. -/
theorem end_commutator_multiplier_power (L A : Module.End ℝ M) (c : ℝ)
    (h : ∀ x, L (A x) = A (L x) + c • x) (k : ℕ) (x : M) :
    (L^(k+1)) (A x) =
      A ((L^(k+1)) x) + ((k+1 : ℕ) : ℝ) • (c • (L^k) x) := by
  induction k generalizing x with
  | zero => simpa using h x
  | succ k ih =>
    have hp : L ((L^k) x) = (L^(k+1)) x := by rw [pow_succ',mul_apply_eq_comp]
    rw [pow_succ' L (k+1),mul_apply_eq_comp,ih,map_add,map_smul,map_smul,h,hp]
    simp only [mul_apply_eq_comp,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel

theorem end_nil_derivative_preserved (L A : Module.End ℝ M) (c : ℝ)
    (h : ∀ x, L (A x) = A (L x) + c • x)
    (x : M) (hx : x ∈ endNilSpace L) : A x ∈ endNilSpace L := by
  obtain ⟨p,hp⟩ := hx
  refine ⟨p+1,?_⟩
  rw [end_commutator_multiplier_power L A c h,pow_succ',mul_apply_eq_comp,hp,
    map_zero,map_zero,smul_zero,smul_zero,add_zero]

theorem end_nil_commuting_preserved (L A : Module.End ℝ M) (h : Commute L A)
    (x : M) (hx : x ∈ endNilSpace L) : A x ∈ endNilSpace L := by
  obtain ⟨p,hp⟩ := hx
  refine ⟨p,?_⟩
  rw [← mul_apply_eq_comp,(h.pow_left p).eq,mul_apply_eq_comp,hp,map_zero]

theorem end_power_submodule_preserved (A : Module.End ℝ M) (S : Submodule ℝ M)
    (h : ∀ x ∈ S, A x ∈ S) (k : ℕ) (x : M) (hx : x ∈ S) :
    (A^k) x ∈ S := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ',mul_apply_eq_comp]; exact h _ ih

/-- Division inside the common generalized kernel, when the dividing
multiplier is itself nilpotent on the input. The construction is a
finite recursion implementing the commutator telescoping identity,
not an analytic series or an iteration to convergence. -/
theorem end_nilpotent_rhs_division (L A : Module.End ℝ M)
    (hcomm : ∀ x, L (A x) = A (L x) + x)
    (S : Submodule ℝ M) (hL : ∀ x ∈ S, L x ∈ S) (hA : ∀ x ∈ S, A x ∈ S)
    (n k : ℕ) (x : M) (hx : x ∈ S) (hn : (L^n) x = 0) :
    ∃ y ∈ S, L y = (A^k) x := by
  induction n generalizing k x with
  | zero =>
    have he : x = 0 := by simpa using hn
    exact ⟨0,S.zero_mem,by simp [he]⟩
  | succ n ih =>
    have hn' : (L^n) (L x) = 0 := by
      simpa only [pow_succ,mul_apply_eq_comp] using hn
    obtain ⟨z,hz,hze⟩ := ih (k+1) (L x) (hL _ hx) hn'
    let a : ℝ := (k+1 : ℕ)
    have ha : a ≠ 0 := by dsimp [a]; positivity
    refine ⟨a⁻¹ • ((A^(k+1)) x - z),
      S.smul_mem _ (S.sub_mem (end_power_submodule_preserved A S hA _ _ hx) hz),?_⟩
    have he := end_commutator_derivative_power L A 1 (by simpa using hcomm) k x
    simp only [one_smul] at he
    rw [map_smul,map_sub,he,hze,add_sub_cancel_left,← mul_smul]
    change (a⁻¹*a) • (A^k) x = _
    rw [inv_mul_cancel₀ ha,one_smul]

end V15Operator

section V15Action
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth scalar functions form a genuine commutative multiplier
monoid. Each multiplier acts through Mathlib's continuous test map. -/
def smoothMultiplierMonoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submonoid (E → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g}
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (1:ℝ))
    exact contDiff_const
  mul_mem' := by
    intro g h hg hh
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ h at hh
    change ContDiff ℝ ∞ (g*h)
    exact hg.mul hh

abbrev SmoothMultiplier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(smoothMultiplierMonoid E)

theorem smooth_multiplier_smooth (g : SmoothMultiplier E) : ContDiff ℝ ∞ g.val := by
  have h := g.property
  rw [← Submonoid.mem_carrier] at h
  exact h

noncomputable def smoothTestMultiplier (g : SmoothMultiplier E) : FullTests E →L[ℝ] FullTests E :=
  TestFunction.smulLeftCLM (⊤ : Opens E) ℝ ⊤ g.val

theorem smooth_test_multiplier_apply (g : SmoothMultiplier E) (f : FullTests E) (x : E) :
    smoothTestMultiplier g f x = g.val x * f x := by
  exact TestFunction.smulLeftCLM_apply_apply (smooth_multiplier_smooth g) f x

theorem smooth_test_multiplier_one (f : FullTests E) :
    smoothTestMultiplier (1 : SmoothMultiplier E) f = f := by
  ext x
  rw [smooth_test_multiplier_apply]
  change 1 * f x = f x
  exact one_mul _

theorem smooth_test_multiplier_mul (g h : SmoothMultiplier E) (f : FullTests E) :
    smoothTestMultiplier (g*h) f = smoothTestMultiplier h (smoothTestMultiplier g f) := by
  ext x
  rw [smooth_test_multiplier_apply,smooth_test_multiplier_apply,smooth_test_multiplier_apply]
  change (g.val x*h.val x)*f x = h.val x*(g.val x*f x)
  ring

noncomputable instance smoothDistributionAction : DistribMulAction (SmoothMultiplier E) (FullDists E) where
  smul g T := T.comp (smoothTestMultiplier g)
  one_smul T := by
    ext f
    change T (smoothTestMultiplier 1 f) = T f
    rw [smooth_test_multiplier_one]
  mul_smul g h T := by
    ext f
    change T (smoothTestMultiplier (g*h) f) = T (smoothTestMultiplier h (smoothTestMultiplier g f))
    rw [smooth_test_multiplier_mul]
  smul_zero g := by
    ext f
    rfl
  smul_add g T U := by
    ext f
    rfl

theorem smooth_dist_action_apply (g : SmoothMultiplier E) (T : FullDists E) (f : FullTests E) :
    (g • T) f = T (smoothTestMultiplier g f) := by
  rfl

theorem smooth_dist_scalar_commute (g : SmoothMultiplier E) (c : ℝ) (T : FullDists E) :
    g • (c • T) = c • (g • T) := by
  ext f
  rfl

variable [FiniteDimensional ℝ E]

noncomputable def linearSmoothMultiplier (l : E →ₗ[ℝ] ℝ) : SmoothMultiplier E :=
  ⟨l,by
    rw [← Submonoid.mem_carrier]
    change ContDiff ℝ ∞ (l : E → ℝ)
    exact l.toContinuousLinearMap.contDiff⟩

theorem linear_smooth_multiplier_test (l : E →ₗ[ℝ] ℝ) (f : FullTests E) :
    smoothTestMultiplier (linearSmoothMultiplier l) f = linearTestMultiplier l.toContinuousLinearMap f := by
  ext x
  rw [smooth_test_multiplier_apply,linear_test_multiplier_apply]
  rfl

/-- The linear-form multiplier acts linearly on the continuous
distribution space. -/
noncomputable def linearDistEnd (l : E →ₗ[ℝ] ℝ) : Module.End ℝ (FullDists E) where
  toFun T := linearSmoothMultiplier l • T
  map_add' := fun _ _ => smul_add _ _ _
  map_smul' := fun c T => smooth_dist_scalar_commute _ c T

theorem linear_dist_end_apply (l : E →ₗ[ℝ] ℝ) (T : FullDists E) (f : FullTests E) :
    linearDistEnd l T f = T (linearTestMultiplier l.toContinuousLinearMap f) := by
  change T (smoothTestMultiplier (linearSmoothMultiplier l) f) = _
  rw [linear_smooth_multiplier_test]

theorem linear_dist_end_power_action (l : E →ₗ[ℝ] ℝ) (p : ℕ) (T : FullDists E) :
    ((linearDistEnd l)^p) T = (linearSmoothMultiplier l)^p • T := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul]
    rfl

theorem linear_dist_end_power_eval (l : E →ₗ[ℝ] ℝ) (p : ℕ) (T : FullDists E) (f : FullTests E) :
    (((linearDistEnd l)^p) T) f = T ((linearTestMultiplier l.toContinuousLinearMap)^[p] f) := by
  induction p generalizing f with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ',mul_apply_eq_comp,linear_dist_end_apply,ih,Function.iterate_succ_apply]

theorem linear_dist_end_commutes (l b : E →ₗ[ℝ] ℝ) :
    Commute (linearDistEnd l) (linearDistEnd b) := by
  change linearDistEnd l * linearDistEnd b = linearDistEnd b * linearDistEnd l
  ext T f
  change (linearSmoothMultiplier l • (linearSmoothMultiplier b • T)) f =
    (linearSmoothMultiplier b • (linearSmoothMultiplier l • T)) f
  rw [← mul_smul,← mul_smul,mul_comm]

theorem linear_dist_end_zero : linearDistEnd (0 : E →ₗ[ℝ] ℝ) = 0 := by
  ext T f
  rw [linear_dist_end_apply]
  have hz : linearTestMultiplier (0 : E →ₗ[ℝ] ℝ).toContinuousLinearMap f = 0 := by
    ext x
    rw [linear_test_multiplier_apply]
    change 0 * f x = 0
    simp
  rw [hz,map_zero]
  rfl

theorem linear_dist_end_add (l b : E →ₗ[ℝ] ℝ) :
    linearDistEnd (l+b) = linearDistEnd l + linearDistEnd b := by
  ext T f
  change linearDistEnd (l+b) T f = linearDistEnd l T f + linearDistEnd b T f
  rw [linear_dist_end_apply,linear_dist_end_apply,linear_dist_end_apply,← map_add]
  congr 1
  ext x
  simp only [add_apply,linear_test_multiplier_apply,LinearMap.coe_toContinuousLinearMap]
  change (l x+b x)*f x = l x*f x+b x*f x
  ring

theorem linear_dist_end_smul (c : ℝ) (l : E →ₗ[ℝ] ℝ) :
    linearDistEnd (c • l) = c • linearDistEnd l := by
  ext T f
  change linearDistEnd (c • l) T f = c * linearDistEnd l T f
  rw [linear_dist_end_apply,linear_dist_end_apply,← smul_eq_mul,← map_smul]
  congr 1
  ext x
  simp only [smul_apply,linear_test_multiplier_apply,LinearMap.coe_toContinuousLinearMap]
  change (c*l x)*f x = c*(l x*f x)
  ring

/-- Positive transpose of test differentiation; this is minus the
usual signed distributional derivative. -/
noncomputable def distDerivativeEnd (v : E) : Module.End ℝ (FullDists E) where
  toFun T := T.comp (TestFunction.lineDerivCLM ℝ v)
  map_add' := by intro T U; ext f; rfl
  map_smul' := by intro c T; ext f; rfl

theorem dist_derivative_end_apply (v : E) (T : FullDists E) (f : FullTests E) :
    distDerivativeEnd v T f = T (TestFunction.lineDerivCLM ℝ v f) := by
  rfl

theorem test_line_derivative_eval (v : E) (f : FullTests E) (x : E) :
    (TestFunction.lineDerivCLM ℝ v f : FullTests E) x = fderiv ℝ f x v := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (f.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

theorem test_linear_multiplier_leibniz (b : E →ₗ[ℝ] ℝ) (v : E) (f : FullTests E) :
    (TestFunction.lineDerivCLM ℝ v (linearTestMultiplier b.toContinuousLinearMap f) : FullTests E) =
      linearTestMultiplier b.toContinuousLinearMap (TestFunction.lineDerivCLM ℝ v f) + b v • f := by
  ext x
  rw [test_line_derivative_eval]
  have he : (linearTestMultiplier b.toContinuousLinearMap f : E → ℝ) =
      (b.toContinuousLinearMap : E → ℝ) * (f : E → ℝ) := by
    funext y
    exact linear_test_multiplier_apply b.toContinuousLinearMap f y
  rw [he]
  have hd := (b.toContinuousLinearMap.hasFDerivAt (x := x)).mul
    (f.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  change b x * fderiv ℝ f x v + f x * b v =
    linearTestMultiplier b.toContinuousLinearMap (TestFunction.lineDerivCLM ℝ v f) x + b v*f x
  rw [linear_test_multiplier_apply,test_line_derivative_eval]
  change b x * fderiv ℝ f x v + f x * b v = b x * fderiv ℝ f x v + b v*f x
  ring

theorem dist_linear_derivative_commutator (b : E →ₗ[ℝ] ℝ) (v : E) (T : FullDists E) :
    linearDistEnd b (distDerivativeEnd v T) =
      distDerivativeEnd v (linearDistEnd b T) + b v • T := by
  ext f
  change T (TestFunction.lineDerivCLM ℝ v (linearTestMultiplier b.toContinuousLinearMap f)) =
    T (linearTestMultiplier b.toContinuousLinearMap (TestFunction.lineDerivCLM ℝ v f)) + b v * T f
  rw [test_linear_multiplier_leibniz,map_add,map_smul,smul_eq_mul]

/-- Kernel annihilation by all linear forms in a span follows from
commuting nilpotence of its generating forms, with no independence
hypothesis on those forms. -/
theorem linear_span_nilpotence (S : Set (E →ₗ[ℝ] ℝ)) (T : FullDists E)
    (hS : ∀ b ∈ S, T ∈ endNilSpace (linearDistEnd b))
    (l : E →ₗ[ℝ] ℝ) (hl : l ∈ Submodule.span ℝ S) :
    T ∈ endNilSpace (linearDistEnd l) := by
  induction hl using Submodule.span_induction with
  | mem b hb => exact hS b hb
  | zero => rw [linear_dist_end_zero]; exact ⟨1,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    rw [linear_dist_end_add]
    exact ⟨p+q,end_commuting_nil_add _ _ (linear_dist_end_commutes a b) T p q hp hq⟩
  | smul c b _ hb =>
    rw [linear_dist_end_smul]
    exact end_nil_scalar _ c _ hb

end V15Action

section V15Joint
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The intersection of the generalized kernels of every retained
linear constraint, with independent exponents allowed. -/
noncomputable def linearJointSpace (B : Finset (E →ₗ[ℝ] ℝ)) : Submodule ℝ (FullDists E) :=
  ⨅ b : B, endNilSpace (linearDistEnd b.val)

theorem linear_joint_space_mem (B : Finset (E →ₗ[ℝ] ℝ)) (T : FullDists E) :
    T ∈ linearJointSpace B ↔ ∀ b ∈ B, T ∈ endNilSpace (linearDistEnd b) := by
  rw [linearJointSpace,Submodule.mem_iInf]
  constructor
  · intro h b hb
    exact h ⟨b,hb⟩
  · intro h b
    exact h b.val b.property

theorem linear_joint_space_mul_preserved (B : Finset (E →ₗ[ℝ] ℝ)) (l : E →ₗ[ℝ] ℝ)
    (T : FullDists E) (hT : T ∈ linearJointSpace B) :
    linearDistEnd l T ∈ linearJointSpace B := by
  rw [linear_joint_space_mem] at hT ⊢
  intro b hb
  exact end_nil_commuting_preserved _ _ (linear_dist_end_commutes b l) T (hT b hb)

theorem linear_joint_space_derivative_preserved (B : Finset (E →ₗ[ℝ] ℝ)) (v : E)
    (T : FullDists E) (hT : T ∈ linearJointSpace B) :
    distDerivativeEnd v T ∈ linearJointSpace B := by
  rw [linear_joint_space_mem] at hT ⊢
  intro b hb
  exact end_nil_derivative_preserved _ _ (b v) (dist_linear_derivative_commutator b v) T (hT b hb)

theorem nonzero_linear_normal_direction (l : E →ₗ[ℝ] ℝ) (hl : l ≠ 0) :
    ∃ v : E, l v = 1 := by
  have he : ∃ w, l w ≠ 0 := by
    by_contra! h
    apply hl
    ext w
    exact h w
  obtain ⟨w,hw⟩ := he
  exact ⟨(l w)⁻¹ • w,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]⟩

/-- Dependent normals can be divided inside all generalized kernels:
the nilpotence of the dividing normal follows from exact linear span,
and the positive derivative commutator solves the equation finitely. -/
theorem continuous_dependent_normal_division (B : Finset (E →ₗ[ℝ] ℝ)) (l : E →ₗ[ℝ] ℝ)
    (hl : l ≠ 0) (hspan : l ∈ Submodule.span ℝ (B : Set (E →ₗ[ℝ] ℝ)))
    (T : FullDists E) (hT : T ∈ linearJointSpace B) :
    ∃ U ∈ linearJointSpace B, linearDistEnd l U = T := by
  obtain ⟨v,hv⟩ := nonzero_linear_normal_direction l hl
  have hnil := linear_span_nilpotence (B : Set (E →ₗ[ℝ] ℝ)) T
    ((linear_joint_space_mem B T).mp hT) l hspan
  obtain ⟨p,hp⟩ := hnil
  have hc : ∀ x : FullDists E, linearDistEnd l (distDerivativeEnd v x) =
      distDerivativeEnd v (linearDistEnd l x) + x := by
    intro x
    rw [dist_linear_derivative_commutator,hv,one_smul]
  obtain ⟨U,hU,he⟩ := end_nilpotent_rhs_division (linearDistEnd l) (distDerivativeEnd v)
    hc (linearJointSpace B) (linear_joint_space_mul_preserved B l)
    (linear_joint_space_derivative_preserved B v) p 0 T hT hp
  exact ⟨U,hU,by simpa using he⟩

theorem linear_normal_span_or_tangent (B : Finset (E →ₗ[ℝ] ℝ)) (l : E →ₗ[ℝ] ℝ) :
    l ∈ Submodule.span ℝ (B : Set (E →ₗ[ℝ] ℝ)) ∨
      ∃ v : E, l v = 1 ∧ ∀ b ∈ B, b v = 0 := by
  classical
  by_cases h : ∃ w : E, l w ≠ 0 ∧ ∀ b ∈ B, b w = 0
  · obtain ⟨w,hw,hB⟩ := h
    right
    refine ⟨(l w)⁻¹ • w,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw],?_⟩
    intro b hb
    rw [map_smul,hB b hb,smul_zero]
  · left
    have hk : (⨅ b : B, LinearMap.ker b.val) ≤ LinearMap.ker l := by
      intro w hw
      apply LinearMap.mem_ker.mpr
      by_contra hne
      apply h
      refine ⟨w,hne,?_⟩
      intro b hb
      exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hw) ⟨b,hb⟩)
    have hs := FiniteDimensional.mem_span_of_iInf_ker_le_ker
      (L := fun b : B => b.val) (K := l) hk
    have he : Set.range (fun b : B => b.val) = (B : Set (E →ₗ[ℝ] ℝ)) := by
      ext b
      exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property,fun hb => ⟨⟨b,hb⟩,rfl⟩⟩
    simpa only [he] using hs

/-- Arbitrary nonzero linear normal division preserves the joint
generalized kernel, with no common coordinate hypothesis. -/
theorem continuous_arbitrary_joint_normal_division (B : Finset (E →ₗ[ℝ] ℝ)) (l : E →ₗ[ℝ] ℝ)
    (hl : l ≠ 0) (T : FullDists E) (hT : T ∈ linearJointSpace B) :
    ∃ U ∈ linearJointSpace B, linearDistEnd l U = T := by
  rcases linear_normal_span_or_tangent B l with hspan | ⟨v,hv,hB⟩
  · exact continuous_dependent_normal_division B l hl hspan T hT
  · have hv' : l.toContinuousLinearMap v = 1 := hv
    let U := T.comp (divisionQuotientCLM l.toContinuousLinearMap v hv')
    refine ⟨U,?_,?_⟩
    · rw [linear_joint_space_mem] at hT ⊢
      intro b hb
      obtain ⟨p,hp⟩ := hT b hb
      refine ⟨p,?_⟩
      ext f
      rw [linear_dist_end_power_eval]
      change T (divisionQuotientCLM l.toContinuousLinearMap v hv'
        ((linearTestMultiplier b.toContinuousLinearMap)^[p] f)) = 0
      rw [division_quotient_tangent_commutes_power _ _ _ hv' (show b.toContinuousLinearMap v = 0 from hB b hb)]
      rw [← linear_dist_end_power_eval b p T,hp]
      rfl
    · ext f
      rw [linear_dist_end_apply]
      change T (divisionQuotientCLM l.toContinuousLinearMap v hv'
        (linearTestMultiplier l.toContinuousLinearMap f)) = T f
      rw [division_quotient_left_inverse]

def validLinearMultiplier (g : SmoothMultiplier E) : Prop :=
  ∃ l : E →ₗ[ℝ] ℝ, l ≠ 0 ∧ g = linearSmoothMultiplier l

theorem joint_power_zero_iff_individual {R M : Type*} [CommMonoid R] [AddCommGroup M]
    [DistribMulAction R M] (B : Finset R) (x : M) :
    jointPowerZero B x ↔ ∀ b ∈ B, ∃ p : ℕ, b^p • x = 0 := by
  constructor
  · rintro ⟨p,hp⟩ b hb
    exact ⟨p,hp b hb⟩
  · intro h
    classical
    have h' : ∀ b : R, ∃ p : ℕ, b ∈ B → b^p • x = 0 := by
      intro b
      by_cases hb : b ∈ B
      · obtain ⟨p,hp⟩ := h b hb
        exact ⟨p,fun _ => hp⟩
      · exact ⟨0,fun hh => (hb hh).elim⟩
    choose p hp using h'
    refine ⟨B.sup p,fun b hb => ?_⟩
    exact power_zero_raise b x (p b) _ (Finset.le_sup hb) (hp b hb)

/-- This is the full unrestricted joint-division hypothesis of V14,
now realized on the actual continuous distribution module. -/
theorem smooth_distribution_joint_division (B : Finset (SmoothMultiplier E))
    (a : SmoothMultiplier E) (T : FullDists E) (hB : ∀ b ∈ B, validLinearMultiplier b)
    (ha : validLinearMultiplier a) (hT : jointPowerZero B T) :
    ∃ U, jointPowerZero B U ∧ a • U = T := by
  classical
  obtain ⟨l,hl,rfl⟩ := ha
  have he : ∀ b : B, ∃ k : E →ₗ[ℝ] ℝ, k ≠ 0 ∧ b.val = linearSmoothMultiplier k :=
    fun b => hB b.val b.property
  choose L hL hEq using he
  let J := B.attach.image L
  have hJ : T ∈ linearJointSpace J := by
    rw [linear_joint_space_mem]
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp⟩ := hT
    refine ⟨p,?_⟩
    rw [linear_dist_end_power_action,← hEq c]
    exact hp c.val c.property
  obtain ⟨U,hU,hUeq⟩ := continuous_arbitrary_joint_normal_division J l hl T hJ
  refine ⟨U,(joint_power_zero_iff_individual B U).mpr ?_,hUeq⟩
  intro b hb
  let c : B := ⟨b,hb⟩
  have hm : L c ∈ J := Finset.mem_image.mpr ⟨c,Finset.mem_attach _ _,rfl⟩
  obtain ⟨p,hp⟩ := (linear_joint_space_mem J U).mp hU (L c) hm
  refine ⟨p,?_⟩
  rw [linear_dist_end_power_action] at hp
  change c.val ^ p • U = 0
  rw [hEq c]
  exact hp

/-- All labels of the arrangement receive actual continuous
distributions. Arbitrary dependencies and overlaps are permitted. -/
theorem smooth_distribution_union_decomposition {A : Type*} (s : Finset A)
    (K : A → Finset (SmoothMultiplier E)) (T : FullDists E)
    (hvalid : ∀ a ∈ s, ∀ g ∈ K a, validLinearMultiplier g)
    (hT : unionPowerZero s K T) :
    ∃ C : A → FullDists E, (∀ a ∈ s, jointPowerZero (K a) (C a)) ∧ T = ∑ a ∈ s,C a := by
  classical
  obtain ⟨C,hC,hrec⟩ := joint_union_power_decomposition validLinearMultiplier
    smooth_distribution_joint_division s K ∅ T hvalid (by simp) ⟨0,by simp⟩ hT
  exact ⟨C,fun a ha => by simpa using hC a ha,hrec⟩

end V15Joint

section V15Union
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The physical zero set of the entire finite constraint family. -/
def multiplierStratum (K : Finset (SmoothMultiplier E)) : Set E :=
  {x | ∀ g ∈ K, g.val x = 0}

theorem smooth_multiplier_prod_eval {A : Type*} (s : Finset A) (K : A → SmoothMultiplier E) (x : E) :
    (∏ a ∈ s,K a).val x = ∏ a ∈ s,(K a).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    change (K a).val x * (∏ b ∈ s,K b).val x = _
    rw [ih]

/-- If a smooth multiplier is zero at x, its (m+1)-st power times
any smooth test has all full derivatives through m zero at x. -/
theorem smooth_power_mul_zero_jet (g f : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (x : E) (hx : g x = 0) (m k : ℕ) (hk : k ≤ m) :
    iteratedFDeriv ℝ k (g^(m+1)*f) x = 0 := by
  have hz : ∀ j ≤ k, iteratedFDeriv ℝ j (g^(m+1)) x = 0 := by
    intro j hj
    have h := finite_zero_jet_comp (fun t : ℝ => t^(m+1)) g (contDiff_id.pow _) hg x j (by
      intro i hi
      rw [hx]
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_fun_pow_zero,
        if_neg (by omega : i ≠ m+1)]
      simp)
    exact h
  have h := norm_iteratedFDeriv_mul_le (hg.pow (m+1)) hf x (by simp : k ≤ (∞ : WithTop ℕ∞))
  have hs : (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (g^(m+1)) x‖ * ‖iteratedFDeriv ℝ (k-j) f x‖) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),norm_zero,mul_zero,zero_mul]
  change ‖iteratedFDeriv ℝ k (g^(m+1)*f) x‖ ≤
    ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (g^(m+1)) x‖ * ‖iteratedFDeriv ℝ (k-j) f x‖ at h
  rw [hs] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- The actual physical finite-jet annihilator implies the complete
union-product annihilator needed by the algebraic splitting. -/
theorem union_jet_implies_power_zero {A : Type*} (s : Finset A)
    (K : A → Finset (SmoothMultiplier E)) (m : ℕ) (T : FullDists E)
    (hT : ∀ f : FullTests E,
      (∀ a ∈ s, ∀ x ∈ multiplierStratum (K a), ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) → T f = 0) :
    unionPowerZero s K T := by
  classical
  refine ⟨m+1,?_⟩
  intro F hF
  let g := ∏ i ∈ s,F i
  ext f
  change T (smoothTestMultiplier (g^(m+1)) f) = 0
  apply hT
  intro a ha x hx k hk
  have hzero : g.val x = 0 := by
    rw [smooth_multiplier_prod_eval]
    exact Finset.prod_eq_zero ha (hx (F a) (hF a ha))
  have he : (smoothTestMultiplier (g^(m+1)) f : E → ℝ) = g.val^(m+1)*(f : E → ℝ) := by
    funext y
    rw [smooth_test_multiplier_apply]
    rfl
  rw [he]
  exact smooth_power_mul_zero_jet g.val f (smooth_multiplier_smooth g) f.contDiff x hzero m k hk

/-- Compact smooth division away from the zero set of a smooth
multiplier; the compact support is not enlarged. -/
noncomputable def awayZeroDivideTest (g : SmoothMultiplier E) (f : FullTests E)
    (h : ∀ x ∈ tsupport f, g.val x ≠ 0) : FullTests E where
  toFun x := f x / g.val x
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : g.val x = 0
    · have hn : x ∉ tsupport f := fun ht => h x ht hx
      have he : ∀ᶠ y in 𝓝 x, f y / g.val y = (0:ℝ) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy,zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact f.contDiff.contDiffAt.div (smooth_multiplier_smooth g).contDiffAt hx
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport
    intro x hx
    by_contra hn
    apply hx
    change f x / g.val x = 0
    rw [image_eq_zero_of_notMem_tsupport hn,zero_div]
  tsupport_subset' := subset_univ _

theorem away_zero_divide_test_inverse (g : SmoothMultiplier E) (f : FullTests E)
    (h : ∀ x ∈ tsupport f, g.val x ≠ 0) :
    smoothTestMultiplier g (awayZeroDivideTest g f h) = f := by
  ext x
  rw [smooth_test_multiplier_apply]
  change g.val x * (f x / g.val x) = f x
  by_cases hx : g.val x = 0
  · have hn : x ∉ tsupport f := fun ht => h x ht hx
    rw [hx,image_eq_zero_of_notMem_tsupport hn,zero_mul]
  · field_simp

/-- Sum of even powers of all defining equations is strictly
positive away from their joint zero set. -/
noncomputable def stratumPositiveMultiplier (K : Finset (SmoothMultiplier E)) (p : ℕ) : SmoothMultiplier E :=
  ⟨∑ b ∈ K,b.val^(2*(p+1)),by
    rw [← Submonoid.mem_carrier]
    change ContDiff ℝ ∞ (∑ b ∈ K,b.val^(2*(p+1)))
    have he : (∑ b ∈ K,b.val^(2*(p+1))) = (fun x => ∑ b ∈ K,(b.val x)^(2*(p+1))) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [he]
    exact ContDiff.sum (fun b _ => (smooth_multiplier_smooth b).pow _)⟩

theorem stratum_positive_multiplier_nonzero (K : Finset (SmoothMultiplier E)) (p : ℕ)
    (x : E) (hx : x ∉ multiplierStratum K) :
    (stratumPositiveMultiplier K p).val x ≠ 0 := by
  classical
  have he : ∃ b ∈ K, b.val x ≠ 0 := by
    by_contra! h
    exact hx h
  obtain ⟨b,hb,hne⟩ := he
  change (∑ c ∈ K,c.val^(2*(p+1))) x ≠ 0
  rw [Finset.sum_apply]
  have hp : 0 < (b.val x)^(2*(p+1)) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hne) _
  have hle : (b.val x)^(2*(p+1)) ≤ ∑ c ∈ K,(c.val x)^(2*(p+1)) :=
    Finset.single_le_sum (f := fun c : SmoothMultiplier E => (c.val x)^(2*(p+1))) (fun c _ => by rw [pow_mul]; positivity) hb
  exact ne_of_gt (hp.trans_le hle)

theorem stratum_positive_multiplier_annihilates (K : Finset (SmoothMultiplier E)) (T : FullDists E)
    (p : ℕ) (hp : ∀ b ∈ K, b^p • T = 0) :
    stratumPositiveMultiplier K p • T = 0 := by
  classical
  ext f
  change T (smoothTestMultiplier (stratumPositiveMultiplier K p) f) = 0
  have he : smoothTestMultiplier (stratumPositiveMultiplier K p) f =
      ∑ b ∈ K,smoothTestMultiplier (b^(2*(p+1))) f := by
    ext x
    rw [smooth_test_multiplier_apply]
    change ((∑ b ∈ K,b.val^(2*(p+1))) x) * f x = _
    rw [Finset.sum_apply,Finset.sum_mul]
    rw [FunLike.coe_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro b hb
    rw [smooth_test_multiplier_apply]
    rfl
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  have hz := power_zero_raise b T p (2*(p+1)) (by omega) (hp b hb)
  exact congrArg (fun U : FullDists E => U f) hz

/-- A joint generalized-kernel distribution vanishes on every
compact test supported entirely outside its assigned stratum. -/
theorem joint_power_zero_distribution_support (K : Finset (SmoothMultiplier E)) (T : FullDists E)
    (hT : jointPowerZero K T) (f : FullTests E)
    (hf : ∀ x ∈ tsupport f, x ∉ multiplierStratum K) : T f = 0 := by
  obtain ⟨p,hp⟩ := hT
  let g := stratumPositiveMultiplier K p
  have hz : g • T = 0 := stratum_positive_multiplier_annihilates K T p hp
  have hg : ∀ x ∈ tsupport f, g.val x ≠ 0 :=
    fun x hx => stratum_positive_multiplier_nonzero K p x (hf x hx)
  have he := congrArg (fun U : FullDists E => U (awayZeroDivideTest g f hg)) hz
  rw [smooth_dist_action_apply,away_zero_divide_test_inverse] at he
  exact he

/-- Main general physical-arrangement theorem. The input is the
full finite union jet; the output consists of continuous local
distributions supported on each ORIGINAL label, with exact sum. -/
theorem arbitrary_linear_union_continuous_decomposition {A : Type*} (s : Finset A)
    (K : A → Finset (SmoothMultiplier E)) (m : ℕ) (T : FullDists E)
    (hvalid : ∀ a ∈ s, ∀ g ∈ K a, validLinearMultiplier g)
    (hT : ∀ f : FullTests E,
      (∀ a ∈ s, ∀ x ∈ multiplierStratum (K a), ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) → T f = 0) :
    ∃ C : A → FullDists E,
      (∀ a ∈ s, jointPowerZero (K a) (C a)) ∧
      (∀ a ∈ s, ∀ f : FullTests E,
        (∀ x ∈ tsupport f, x ∉ multiplierStratum (K a)) → C a f = 0) ∧
      ∀ f, T f = ∑ a ∈ s,C a f := by
  obtain ⟨C,hC,hrec⟩ := smooth_distribution_union_decomposition s K T hvalid
    (union_jet_implies_power_zero s K m T hT)
  refine ⟨C,hC,fun a ha f hf => joint_power_zero_distribution_support (K a) (C a) (hC a ha) f hf,?_⟩
  intro f
  simpa using congrArg (fun U : FullDists E => U f) hrec

end V15Union

section V15Physical
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n D : ℕ}

/-- A retained coordinate of the original displacement of two
physical vertices; no common parent chart is chosen. -/
def physicalCollisionLinearForm (d : Fin D) (i j : Fin n) : PhaseConfig n D →ₗ[ℝ] ℝ where
  toFun X := X d i - X d j
  map_add' X Y := by
    change (X d i + Y d i)-(X d j + Y d j) = (X d i-X d j)+(Y d i-Y d j)
    ring
  map_smul' c X := by
    change c*X d i-c*X d j = c*(X d i-X d j)
    ring

theorem physical_collision_form_nonzero (d : Fin D) (i j : Fin n) (hij : i ≠ j) :
    physicalCollisionLinearForm d i j ≠ 0 := by
  intro h
  let X : PhaseConfig n D := fun _ k => if k=i then 1 else 0
  have he := congrArg (fun l : PhaseConfig n D →ₗ[ℝ] ℝ => l X) h
  change (if i=i then (1:ℝ) else 0)-(if j=i then 1 else 0) = 0 at he
  simp [hij.symm] at he

/-- All nontrivial physical equations, with the original pair family
unchanged in the theorem. A self equality contributes the identity
constraint 0=0 and therefore needs no nonzero dividing operator. -/
noncomputable def physicalCollisionMultipliers (P : Finset (Fin n × Fin n)) :
    Finset (SmoothMultiplier (PhaseConfig n D)) := by
  classical
  exact ((P.filter fun e => e.1 ≠ e.2).product (Finset.univ : Finset (Fin D))).image
    (fun z => linearSmoothMultiplier (physicalCollisionLinearForm z.2 z.1.1 z.1.2))

theorem physical_collision_multipliers_valid (P : Finset (Fin n × Fin n))
    (g : SmoothMultiplier (PhaseConfig n D)) (hg : g ∈ physicalCollisionMultipliers P) :
    validLinearMultiplier g := by
  classical
  obtain ⟨⟨e,d⟩,he,rfl⟩ := Finset.mem_image.mp hg
  have hne := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
  exact ⟨physicalCollisionLinearForm d e.1 e.2,physical_collision_form_nonzero _ _ _ hne,rfl⟩

theorem physical_collision_multiplier_stratum (P : Finset (Fin n × Fin n)) (X : PhaseConfig n D) :
    X ∈ multiplierStratum (physicalCollisionMultipliers P) ↔ X ∈ physicalPairIntersection P := by
  classical
  constructor
  · intro h e he d
    by_cases hne : e.1 = e.2
    · rw [hne]
    · have hm : linearSmoothMultiplier (physicalCollisionLinearForm d e.1 e.2) ∈
          physicalCollisionMultipliers P :=
        Finset.mem_image.mpr ⟨(e,d),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨he,hne⟩,Finset.mem_univ _⟩,rfl⟩
      exact sub_eq_zero.mp (h _ hm)
  · intro h g hg
    obtain ⟨⟨e,d⟩,he,rfl⟩ := Finset.mem_image.mp hg
    exact sub_eq_zero.mpr (h e (Finset.mem_filter.mp (Finset.mem_product.mp he).1).1 d)

/-- Continuous decomposition on ANY finite family of physical
pair intersections, including cyclic, repeated or dependent normals.
The original strata are kept, and the entire distribution is recovered. -/
theorem physical_arbitrary_union_continuous_decomposition {A : Type*}
    (s : Finset A) (P : A → Finset (Fin n × Fin n)) (m : ℕ)
    (T : FullDists (PhaseConfig n D))
    (hT : ∀ f : FullTests (PhaseConfig n D),
      (∀ a ∈ s, ∀ X ∈ physicalPairIntersection (P a), ∀ k ≤ m, iteratedFDeriv ℝ k f X = 0) →
      T f = 0) :
    ∃ C : A → FullDists (PhaseConfig n D),
      (∀ a ∈ s, jointPowerZero (physicalCollisionMultipliers (D := D) (P a)) (C a)) ∧
      (∀ a ∈ s, ∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f, X ∉ physicalPairIntersection (P a)) → C a f = 0) ∧
      ∀ f, T f = ∑ a ∈ s,C a f := by
  obtain ⟨C,hC,hs,hrec⟩ := arbitrary_linear_union_continuous_decomposition s
    (fun a => physicalCollisionMultipliers (D := D) (P a)) m T
    (fun a _ g hg => physical_collision_multipliers_valid (P a) g hg)
    (fun f hf => hT f (fun a ha X hX k hk => hf a ha X
      ((physical_collision_multiplier_stratum (P a) X).mpr hX) k hk))
  refine ⟨C,hC,?_,hrec⟩
  intro a ha f hf
  exact hs a ha f (fun X hX hn => hf X hX
    ((physical_collision_multiplier_stratum (P a) X).mp hn))

theorem physical_collision_pair_union_flat (m : ℕ) (f : PhaseConfig n D → ℝ) :
    collisionJetZero m f ↔
      ∀ e : CollisionPair n, ∀ X ∈ physicalPairIntersection {e.val}, ∀ k ≤ m,
        iteratedFDeriv ℝ k f X = 0 := by
  constructor
  · intro h e X hX k hk
    apply h X _ k hk
    intro hr
    exact e.property (hr (funext (hX e.val (Finset.mem_singleton_self _))))
  · intro h X hX k hk
    change ¬ Function.Injective (vertexCoordinates X) at hX
    rw [Function.Injective] at hX
    push_neg at hX
    obtain ⟨i,j,hij,hne⟩ := hX
    let e : CollisionPair n := ⟨(i,j),hne⟩
    apply h e X _ k hk
    intro b hb d
    rw [Finset.mem_singleton.mp hb]
    exact congrFun hij d

theorem physical_full_collision_union_continuous_decomposition (m : ℕ)
    (T : FullDists (PhaseConfig n D))
    (hT : ∀ f : FullTests (PhaseConfig n D), collisionJetZero m f → T f = 0) :
    ∃ C : CollisionPair n → FullDists (PhaseConfig n D),
      (∀ e, jointPowerZero (physicalCollisionMultipliers (D := D) {e.val}) (C e)) ∧
      (∀ e, ∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f, X ∉ physicalPairIntersection {e.val}) → C e f = 0) ∧
      ∀ f, T f = ∑ e : CollisionPair n,C e f := by
  classical
  obtain ⟨C,hC,hs,hrec⟩ := physical_arbitrary_union_continuous_decomposition
    (Finset.univ : Finset (CollisionPair n)) (fun e => {e.val}) m T
    (fun f hf => hT f ((physical_collision_pair_union_flat m f).mpr
      (fun e => hf e (Finset.mem_univ _))))
  exact ⟨C,fun e => hC e (Finset.mem_univ _),fun e => hs e (Finset.mem_univ _),hrec⟩

/-- Actual phase-ratio counterterm for the entire dimension-four
non-loop graph family, now split into continuous physical pair
distributions rather than merely an algebraic jet functional. -/
theorem dimension_four_actual_continuous_pair_counterterm {ι : Type*}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (external derivative : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (halloc : ∀ B : Finset (Fin n),
      (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) ≤ ∑ v ∈ B, derivative v)
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : FullDists (PhaseConfig n 4),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∃ C : CollisionPair n → FullDists (PhaseConfig n 4),
        (∀ e, jointPowerZero (physicalCollisionMultipliers (D := 4) {e.val}) (C e)) ∧
        (∀ e, ∀ f : FullTests (PhaseConfig n 4),
          (∀ X ∈ tsupport f, X ∉ physicalPairIntersection {e.val}) → C e f = 0) ∧
        ∀ f, (T-U) f = ∑ e : CollisionPair n,C e f := by
  obtain ⟨T,U,hT,hU,hzero⟩ := dimension_four_actual_uniform_jet_counterterm
    (Ω := (⊤ : Opens (PhaseConfig n 4))) edges src dst mass dirs external derivative
    h halloc q q' hq hq1 hq' hq'1 hn hNL
  exact ⟨T,U,hT,hU,physical_full_collision_union_continuous_decomposition 4 (T-U) hzero⟩

end V15Physical


section V16BoundedDivision
open Set Function
open scoped BigOperators
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem end_power_zero_raise (L : Module.End ℝ M) (x : M) (p q : ℕ) (hpq : p ≤ q)
    (hp : (L^p) x = 0) : (L^q) x = 0 := by
  rw [← Nat.sub_add_cancel hpq,pow_add,mul_apply_eq_comp,hp,map_zero]

theorem end_commuting_power_annihilation (L A : Module.End ℝ M) (h : Commute L A)
    (x : M) (p : ℕ) (hp : (L^p) x = 0) : (L^p) (A x) = 0 := by
  rw [← mul_apply_eq_comp,(h.pow_left p).eq,mul_apply_eq_comp,hp,map_zero]

theorem end_derivative_power_annihilation (L A : Module.End ℝ M) (c : ℝ)
    (h : ∀ x, L (A x) = A (L x)+c • x) (p k : ℕ) (x : M) (hp : (L^p) x = 0) :
    (L^(p+k)) ((A^k) x) = 0 := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ' A k,mul_apply_eq_comp,show p+(k+1) = p+k+1 by omega,
      end_commutator_multiplier_power L A c h,pow_succ' L (p+k),mul_apply_eq_comp,ih,
      map_zero,map_zero,smul_zero,smul_zero,add_zero]

/-- Quantitative commutator division. Every joint exponent increases
by at most n+k, not an unspecified existential amount. -/
theorem end_bounded_rhs_division {I : Type*} (s : Finset I) (B : I → Module.End ℝ M)
    (L A : Module.End ℝ M) (hcomm : ∀ x, L (A x) = A (L x)+x)
    (hBL : ∀ i ∈ s, Commute (B i) L)
    (c : I → ℝ) (hBA : ∀ i ∈ s, ∀ x, B i (A x) = A (B i x)+c i • x)
    (p n k : ℕ) (x : M) (hB : ∀ i ∈ s,(B i^p) x = 0) (hn : (L^n) x = 0) :
    ∃ y : M, (∀ i ∈ s,(B i^(p+n+k)) y = 0) ∧ L y = (A^k) x := by
  induction n generalizing k x with
  | zero =>
    have he : x = 0 := by simpa using hn
    exact ⟨0,by simp,by simp [he]⟩
  | succ n ih =>
    have hn' : (L^n) (L x) = 0 := by simpa only [pow_succ,mul_apply_eq_comp] using hn
    have hB' : ∀ i ∈ s,(B i^p) (L x) = 0 := fun i hi =>
      end_commuting_power_annihilation _ _ (hBL i hi) x p (hB i hi)
    obtain ⟨z,hz,hze⟩ := ih (k+1) (L x) hB' hn'
    let a : ℝ := (k+1 : ℕ)
    have ha : a ≠ 0 := by dsimp [a]; positivity
    refine ⟨a⁻¹ • ((A^(k+1)) x-z),?_,?_⟩
    · intro i hi
      have hd := end_derivative_power_annihilation (B i) A (c i) (hBA i hi) p (k+1) x (hB i hi)
      have hd' := end_power_zero_raise (B i) ((A^(k+1)) x) (p+(k+1)) (p+(n+1)+k) (by omega) hd
      have hz' : (B i^(p+(n+1)+k)) z = 0 := by
        rw [show p+(n+1)+k = p+n+(k+1) by omega]
        exact hz i hi
      rw [map_smul,map_sub,hd',hz',sub_zero,smul_zero]
    · have he := end_commutator_derivative_power L A 1 (by simpa using hcomm) k x
      simp only [one_smul] at he
      rw [map_smul,map_sub,he,hze,add_sub_cancel_left,← mul_smul]
      change (a⁻¹*a) • (A^k) x = _
      rw [inv_mul_cancel₀ ha,one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum-of-exponents span bound retains all equations. The extra
one handles the zero span, including an empty family. -/
theorem linear_finset_span_power_bound (B : Finset (E →ₗ[ℝ] ℝ)) (p : ℕ) (T : FullDists E)
    (hB : ∀ b ∈ B,((linearDistEnd b)^p) T = 0)
    (l : E →ₗ[ℝ] ℝ) (hl : l ∈ Submodule.span ℝ (B : Set (E →ₗ[ℝ] ℝ))) :
    ((linearDistEnd l)^(B.card*p+1)) T = 0 := by
  classical
  induction B using Finset.induction_on generalizing l with
  | empty =>
    have he : l = 0 := by simpa using hl
    subst l
    simp [linear_dist_end_zero]
  | insert b B hb ih =>
    rw [Finset.coe_insert,Submodule.mem_span_insert] at hl
    obtain ⟨c,d,hd,rfl⟩ := hl
    have hbase := hB b (Finset.mem_insert_self _ _)
    have hscalar : ((linearDistEnd (c • b))^p) T = 0 := by
      rw [linear_dist_end_smul,smul_pow,LinearMap.smul_apply,hbase,smul_zero]
    have hrest := ih (fun a ha => hB a (Finset.mem_insert_of_mem ha)) d hd
    rw [linear_dist_end_add,Finset.card_insert_of_notMem hb,
      show (B.card+1)*p+1 = p+(B.card*p+1) by ring]
    exact end_commuting_nil_add _ _ (linear_dist_end_commutes _ _) T p _ hscalar hrest

/-- Quantitative linear division, including coincident and dependent
normals. The bound depends only on the existing family cardinal and
the common input exponent. -/
theorem bounded_arbitrary_joint_normal_division (B : Finset (E →ₗ[ℝ] ℝ)) (l : E →ₗ[ℝ] ℝ)
    (hl : l ≠ 0) (p : ℕ) (T : FullDists E)
    (hB : ∀ b ∈ B,((linearDistEnd b)^p) T = 0) :
    ∃ U : FullDists E, (∀ b ∈ B,((linearDistEnd b)^((B.card+1)*p+1)) U = 0) ∧
      linearDistEnd l U = T := by
  rcases linear_normal_span_or_tangent B l with hs | ⟨v,hv,hvB⟩
  · obtain ⟨v,hv⟩ := nonzero_linear_normal_direction l hl
    have hn := linear_finset_span_power_bound B p T hB l hs
    have hc : ∀ x : FullDists E, linearDistEnd l (distDerivativeEnd v x) =
        distDerivativeEnd v (linearDistEnd l x)+x := by
      intro x
      rw [dist_linear_derivative_commutator,hv,one_smul]
    obtain ⟨U,hU,he⟩ := end_bounded_rhs_division B linearDistEnd (linearDistEnd l)
      (distDerivativeEnd v) hc (fun b _ => linear_dist_end_commutes b l)
      (fun b => b v) (fun b _ => dist_linear_derivative_commutator b v)
      p (B.card*p+1) 0 T hB hn
    refine ⟨U,?_,by simpa using he⟩
    intro b hb
    rw [show (B.card+1)*p+1 = p+(B.card*p+1)+0 by ring]
    exact hU b hb
  · have hv' : l.toContinuousLinearMap v = 1 := hv
    let U := T.comp (divisionQuotientCLM l.toContinuousLinearMap v hv')
    refine ⟨U,?_,?_⟩
    · intro b hb
      apply end_power_zero_raise _ _ p _ (by
        calc
          p = 1*p := by simp
          _ ≤ (B.card+1)*p := Nat.mul_le_mul_right p (by omega)
          _ ≤ (B.card+1)*p+1 := by omega)
      ext f
      rw [linear_dist_end_power_eval]
      change T (divisionQuotientCLM l.toContinuousLinearMap v hv'
        ((linearTestMultiplier b.toContinuousLinearMap)^[p] f)) = 0
      rw [division_quotient_tangent_commutes_power _ _ _ hv' (show b.toContinuousLinearMap v = 0 from hvB b hb)]
      rw [← linear_dist_end_power_eval b p T,hB b hb]
      rfl
    · ext f
      rw [linear_dist_end_apply]
      change T (divisionQuotientCLM l.toContinuousLinearMap v hv'
        (linearTestMultiplier l.toContinuousLinearMap f)) = T f
      rw [division_quotient_left_inverse]

theorem bounded_smooth_distribution_joint_division (B : Finset (SmoothMultiplier E))
    (a : SmoothMultiplier E) (T : FullDists E) (p : ℕ)
    (hB : ∀ b ∈ B, validLinearMultiplier b) (ha : validLinearMultiplier a)
    (hT : ∀ b ∈ B,b^p • T = 0) :
    ∃ U : FullDists E, (∀ b ∈ B,b^((B.card+1)*p+1) • U = 0) ∧ a • U = T := by
  classical
  obtain ⟨l,hl,rfl⟩ := ha
  have he : ∀ b : B, ∃ k : E →ₗ[ℝ] ℝ, k ≠ 0 ∧ b.val = linearSmoothMultiplier k :=
    fun b => hB b.val b.property
  choose L hL hEq using he
  let J := B.attach.image L
  have hJ : ∀ b ∈ J,((linearDistEnd b)^p) T = 0 := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    rw [linear_dist_end_power_action,← hEq c]
    exact hT c.val c.property
  obtain ⟨U,hU,hUeq⟩ := bounded_arbitrary_joint_normal_division J l hl p T hJ
  refine ⟨U,?_,hUeq⟩
  intro b hb
  let c : B := ⟨b,hb⟩
  have hm : L c ∈ J := Finset.mem_image.mpr ⟨c,Finset.mem_attach _ _,rfl⟩
  have hj : J.card ≤ B.card := by
    exact (Finset.card_image_le).trans (by simp)
  have h := end_power_zero_raise (linearDistEnd (L c)) U ((J.card+1)*p+1) ((B.card+1)*p+1)
    (by gcongr) (hU _ hm)
  rw [linear_dist_end_power_action] at h
  change c.val ^ ((B.card+1)*p+1) • U = 0
  rw [hEq c]
  exact h

end V16BoundedDivision

section V16QuantUnion
open scoped BigOperators
variable {R M A : Type*} [CommMonoid R] [AddCommGroup M] [DistribMulAction R M]
variable [DecidableEq R] [DecidableEq A]

def jointAt (B : Finset R) (p : ℕ) (x : M) : Prop :=
  ∀ b ∈ B,b^p • x = 0

def unionAt (s : Finset A) (K : A → Finset R) (p : ℕ) (x : M) : Prop :=
  ∀ f : A → R, (∀ i ∈ s,f i ∈ K i) → (∏ i ∈ s,f i)^p • x = 0

theorem joint_at_raise (B : Finset R) (p q : ℕ) (x : M) (hp : p ≤ q) (h : jointAt B p x) :
    jointAt B q x := by
  intro b hb
  exact power_zero_raise b x p q hp (h b hb)

theorem union_at_raise (s : Finset A) (K : A → Finset R) (p q : ℕ) (x : M) (hp : p ≤ q)
    (h : unionAt s K p x) : unionAt s K q x := by
  intro f hf
  exact power_zero_raise _ x p q hp (h f hf)

theorem joint_at_mono (B C : Finset R) (p : ℕ) (x : M) (hBC : B ⊆ C) (h : jointAt C p x) :
    jointAt B p x := by
  exact fun b hb => h b (hBC hb)

theorem joint_at_zero (B : Finset R) (p : ℕ) : jointAt B p (0 : M) := by
  intro b hb
  simp

theorem joint_at_add (B : Finset R) (p : ℕ) (x y : M) (hx : jointAt B p x) (hy : jointAt B p y) :
    jointAt B p (x+y) := by
  intro b hb
  rw [smul_add,hx b hb,hy b hb,add_zero]

theorem joint_at_sub (B : Finset R) (p : ℕ) (x y : M) (hx : jointAt B p x) (hy : jointAt B p y) :
    jointAt B p (x-y) := by
  intro b hb
  rw [smul_sub,hx b hb,hy b hb,sub_zero]

theorem joint_at_smul (B : Finset R) (p : ℕ) (a : R) (x : M) (h : jointAt B p x) :
    jointAt B p (a • x) := by
  intro b hb
  rw [← mul_smul,mul_comm,mul_smul,h b hb,smul_zero]

theorem joint_at_sum (B : Finset R) (p : ℕ) (s : Finset A) (C : A → M)
    (h : ∀ i ∈ s,jointAt B p (C i)) : jointAt B p (∑ i ∈ s,C i) := by
  intro b hb
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero (fun i hi => h i hi b hb)

theorem union_at_sub (s : Finset A) (K : A → Finset R) (p : ℕ) (x y : M)
    (hx : unionAt s K p x) (hy : unionAt s K p y) : unionAt s K p (x-y) := by
  intro f hf
  rw [smul_sub,hx f hf,hy f hf,sub_zero]

theorem joint_at_components_union (s : Finset A) (K : A → Finset R) (p : ℕ) (C : A → M)
    (h : ∀ i ∈ s,jointAt (K i) p (C i)) : unionAt s K p (∑ i ∈ s,C i) := by
  intro f hf
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.prod_erase_mul s f hi,mul_pow,mul_smul,h i hi (f i) (hf i hi),smul_zero]

/-- Iterated quantitative division. N is a fixed cap on the number
of distinct equations in any intermediate joint kernel. -/
def divisionPowerBudget (N p : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 => (N+1)*divisionPowerBudget N p k+1

theorem division_power_budget_ge (N p k : ℕ) : p ≤ divisionPowerBudget N p k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [divisionPowerBudget]
    calc
      p ≤ divisionPowerBudget N p k := ih
      _ = 1*divisionPowerBudget N p k := by simp
      _ ≤ (N+1)*divisionPowerBudget N p k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega

/-- The explicit recurrence for the decomposition budget. w is the
number of remaining labels plus remaining equations. No supremum over
an unknown distribution or choice of coefficients is used. -/
def decompositionPowerBudget (N : ℕ) : ℕ → ℕ → ℕ
  | 0,p => p
  | w+1,p => decompositionPowerBudget N w
      (divisionPowerBudget N (decompositionPowerBudget N w p) p)

theorem decomposition_power_budget_ge (N w p : ℕ) : p ≤ decompositionPowerBudget N w p := by
  induction w generalizing p with
  | zero => exact le_rfl
  | succ w ih =>
    rw [decompositionPowerBudget]
    exact (ih p).trans ((division_power_budget_ge N _ p).trans (ih _))

theorem bounded_joint_divide_power (S : Finset R)
    (hdiv : ∀ (B : Finset R) (a : R) (x : M) (q : ℕ), B ⊆ S → a ∈ S → jointAt B q x →
      ∃ y, jointAt B ((S.card+1)*q+1) y ∧ a • y = x)
    (B : Finset R) (a : R) (x : M) (p k : ℕ) (hB : B ⊆ S) (ha : a ∈ S) (hx : jointAt B p x) :
    ∃ y, jointAt B (divisionPowerBudget S.card p k) y ∧ a^k • y = x := by
  induction k with
  | zero => exact ⟨x,hx,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,hze⟩ := hdiv B a y _ hB ha hy
    exact ⟨z,hz,by rw [pow_succ,mul_smul,hze,he]⟩

/-- Uniform and completely explicit exponent for each original
label's component. The finite recurrence counts every original
constraint, and both recursive branches are added exactly. -/
theorem bounded_union_power_decomposition (S : Finset R)
    (hdiv : ∀ (B : Finset R) (a : R) (x : M) (q : ℕ), B ⊆ S → a ∈ S → jointAt B q x →
      ∃ y, jointAt B ((S.card+1)*q+1) y ∧ a • y = x)
    (s : Finset A) (K : A → Finset R) (B : Finset R) (p : ℕ) (x : M)
    (hS : ∀ i ∈ s,K i ⊆ S) (hB : B ⊆ S) (hxB : jointAt B p x)
    (hx : unionAt s K p x) :
    ∃ C : A → M,
      (∀ i ∈ s, jointAt (B ∪ K i) (decompositionPowerBudget S.card (s.card+∑ j ∈ s,(K j).card) p) (C i)) ∧
      x = ∑ i ∈ s,C i := by
  classical
  let weight (s : Finset A) (K : A → Finset R) := s.card+∑ i ∈ s,(K i).card
  have hrec : ∀ w : ℕ, ∀ (s : Finset A) (K : A → Finset R) (B : Finset R) (p : ℕ) (x : M),
      weight s K ≤ w → (∀ i ∈ s,K i ⊆ S) → B ⊆ S → jointAt B p x → unionAt s K p x →
      ∃ C : A → M,
        (∀ i ∈ s,jointAt (B ∪ K i) (decompositionPowerBudget S.card w p) (C i)) ∧
        x = ∑ i ∈ s,C i := by
    intro w
    induction w with
    | zero =>
      intro s K B p x hw hs hB hb hx
      have hem : s = ∅ := by
        dsimp [weight] at hw
        exact Finset.card_eq_zero.mp (by omega)
      subst s
      refine ⟨fun _ => 0,by simp,?_⟩
      simpa using hx (fun _ => 1) (by simp)
    | succ w ih =>
      intro s K B p x hw hs hB hb hx
      by_cases hse : s = ∅
      · subst s
        refine ⟨fun _ => 0,by simp,?_⟩
        simpa using hx (fun _ => 1) (by simp)
      · by_cases hke : ∃ i ∈ s,K i = ∅
        · obtain ⟨i,hi,hki⟩ := hke
          refine ⟨Function.update (fun _ => 0) i x,?_,?_⟩
          · intro j hj
            by_cases he : j=i
            · subst j
              simp only [hki,Finset.union_empty,Function.update_self]
              exact joint_at_raise B p _ x (decomposition_power_budget_ge _ _ _) hb
            · simpa [Function.update_of_ne he] using joint_at_zero (M := M) (B ∪ K j)
                (decompositionPowerBudget S.card (w+1) p)
          · rw [← Finset.sum_erase_add _ _ hi,Function.update_self]
            have hz : (∑ j ∈ s.erase i,Function.update (fun _ => 0) i x j) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hz,zero_add]
        · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hse
          obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hke ⟨i,hi,h⟩)
          let s' := s.erase i
          let u := a^p • x
          let pU := decompositionPowerBudget S.card w p
          let pD := divisionPowerBudget S.card pU p
          have hpD : p ≤ pD := (decomposition_power_budget_ge _ _ _).trans (division_power_budget_ge _ _ _)
          have hs' : weight s' K ≤ w := by
            have hc := Finset.card_erase_add_one hi
            have hsum := Finset.sum_erase_add s (fun j => (K j).card) hi
            dsimp [weight,s'] at *
            omega
          have hu : unionAt s' K p u := by
            intro f hf
            let f' := Function.update f i a
            have hf' : ∀ j ∈ s,f' j ∈ K j := by
              intro j hj
              by_cases he : j=i
              · subst j
                simpa [f'] using ha
              · simpa [f',Function.update_of_ne he] using hf j (Finset.mem_erase.mpr ⟨he,hj⟩)
            have he : (∏ j ∈ s,f' j) = (∏ j ∈ s',f j)*a := by
              rw [← Finset.prod_erase_mul _ _ hi]
              have he' : (∏ j ∈ s.erase i,f' j) = ∏ j ∈ s',f j := by
                apply Finset.prod_congr rfl
                intro j hj
                simp [f',Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [he']
              simp [f']
            have hh := hx f' hf'
            rw [he,mul_pow,mul_smul] at hh
            exact hh
          obtain ⟨U,hU,hue⟩ := ih s' K B p u hs'
            (fun j hj => hs j (Finset.mem_of_mem_erase hj)) hB (joint_at_smul B p _ x hb) hu
          have he : ∀ j : A,∃ y : M,
              (j ∈ s' → jointAt (B ∪ K j) pD y ∧ a^p • y = U j) ∧ (j ∉ s' → y=0) := by
            intro j
            by_cases hj : j ∈ s'
            · obtain ⟨y,hy,hy'⟩ := bounded_joint_divide_power S hdiv (B ∪ K j) a (U j) pU p
                (Finset.union_subset hB (hs j (Finset.mem_of_mem_erase hj))) (hs i hi ha) (hU j hj)
              exact ⟨y,fun _ => ⟨hy,hy'⟩,fun h => (h hj).elim⟩
            · exact ⟨0,fun h => (hj h).elim,fun _ => rfl⟩
          choose D hD using he
          have hDi : D i=0 := (hD i).2 (Finset.notMem_erase _ _)
          have hDall : ∀ j ∈ s,jointAt (B ∪ K j) pD (D j) := by
            intro j hj
            by_cases he : j=i
            · subst j
              rw [hDi]
              exact joint_at_zero _ _
            · exact ((hD j).1 (Finset.mem_erase.mpr ⟨he,hj⟩)).1
          let v := ∑ j ∈ s,D j
          have hva : a^p • v=u := by
            change a^p • (∑ j ∈ s,D j)=u
            rw [← Finset.sum_erase_add _ _ hi,hDi,add_zero,Finset.smul_sum,hue]
            apply Finset.sum_congr rfl
            intro j hj
            exact ((hD j).1 hj).2
          have hvB : jointAt B pD v := joint_at_sum B pD s D
            (fun j hj => joint_at_mono B (B ∪ K j) _ _ Finset.subset_union_left (hDall j hj))
          let r := x-v
          have hra : a^p • r=0 := by
            change a^p • (x-v)=0
            rw [smul_sub,hva]; exact sub_self _
          have hrB₀ := joint_at_sub B pD x v (joint_at_raise B p pD x hpD hb) hvB
          have hrB : jointAt (insert a B) pD r := by
            intro b hb'
            rcases Finset.mem_insert.mp hb' with he | he
            · subst b
              exact power_zero_raise a r p pD hpD hra
            · exact hrB₀ b he
          have hvu : unionAt s K pD v := joint_at_components_union s K pD D
            (fun j hj => joint_at_mono (K j) (B ∪ K j) _ _ Finset.subset_union_right (hDall j hj))
          have hru : unionAt s K pD r := union_at_sub s K pD x v (union_at_raise s K p pD x hpD hx) hvu
          let K' := Function.update K i ((K i).erase a)
          have hKs : ∀ j,K' j ⊆ K j := by
            intro j
            by_cases he : j=i
            · subst j
              simpa [K'] using Finset.erase_subset a (K i)
            · simp [K',Function.update_of_ne he]
          have hws : weight s K' ≤ w := by
            have hsum : (∑ j ∈ s.erase i,(K' j).card) = ∑ j ∈ s.erase i,(K j).card := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [K',Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have h1 := Finset.sum_erase_add s (fun j => (K j).card) hi
            have h2 := Finset.sum_erase_add s (fun j => (K' j).card) hi
            have hc : (K' i).card+1 = (K i).card := by simpa [K'] using Finset.card_erase_add_one ha
            dsimp [weight] at *
            omega
          have hru' : unionAt s K' pD r := fun f hf => hru f (fun j hj => hKs j (hf j hj))
          obtain ⟨E,hE,he⟩ := ih s K' (insert a B) pD r hws
            (fun j hj => (hKs j).trans (hs j hj))
            (Finset.insert_subset_iff.mpr ⟨hs i hi ha,hB⟩) hrB hru'
          refine ⟨fun j => D j+E j,?_,?_⟩
          · intro j hj
            change jointAt (B ∪ K j) (decompositionPowerBudget S.card w pD) (D j+E j)
            apply joint_at_add _ _ _ _ (joint_at_raise _ _ _ _ (decomposition_power_budget_ge _ _ _) (hDall j hj))
            apply joint_at_mono _ _ _ _ _ (hE j hj)
            intro b hb'
            rcases Finset.mem_union.mp hb' with hb' | hb'
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hb')
            · by_cases hej : j=i
              · subst j
                by_cases hea : b=a
                · subst b
                  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_right _ (by simpa [K'] using Finset.mem_erase.mpr ⟨hea,hb'⟩)
              · exact Finset.mem_union_right _ (by simpa [K',Function.update_of_ne hej] using hb')
          · simp only [Finset.sum_add_distrib]
            change x=v+∑ j ∈ s,E j
            rw [← he]
            dsimp [r]
            abel
  exact hrec (weight s K) s K B p x le_rfl hS hB hxB hx

end V16QuantUnion

section V16QuantPhysical
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def arrangementPowerBudget {A : Type*} (s : Finset A)
    (K : A → Finset (SmoothMultiplier E)) (m : ℕ) : ℕ := by
  classical
  exact decompositionPowerBudget (s.biUnion K).card (s.card+∑ j ∈ s,(K j).card) (m+1)

theorem union_jet_implies_explicit_power {A : Type*} (s : Finset A)
    (K : A → Finset (SmoothMultiplier E)) (m : ℕ) (T : FullDists E)
    (hT : ∀ f : FullTests E,
      (∀ a ∈ s, ∀ x ∈ multiplierStratum (K a), ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) → T f=0) :
    unionAt s K (m+1) T := by
  classical
  intro F hF
  let g := ∏ i ∈ s,F i
  ext f
  change T (smoothTestMultiplier (g^(m+1)) f) = 0
  apply hT
  intro a ha x hx k hk
  have hzero : g.val x=0 := by
    rw [smooth_multiplier_prod_eval]
    exact Finset.prod_eq_zero ha (hx (F a) (hF a ha))
  have he : (smoothTestMultiplier (g^(m+1)) f : E → ℝ) = g.val^(m+1)*(f : E → ℝ) := by
    funext y
    rw [smooth_test_multiplier_apply]
    rfl
  rw [he]
  exact smooth_power_mul_zero_jet g.val f (smooth_multiplier_smooth g) f.contDiff x hzero m k hk

theorem bounded_linear_union_continuous_decomposition {A : Type*} (s : Finset A)
    (K : A → Finset (SmoothMultiplier E)) (m : ℕ) (T : FullDists E)
    (hvalid : ∀ a ∈ s, ∀ g ∈ K a, validLinearMultiplier g)
    (hT : ∀ f : FullTests E,
      (∀ a ∈ s, ∀ x ∈ multiplierStratum (K a), ∀ k ≤ m, iteratedFDeriv ℝ k f x=0) → T f=0) :
    ∃ C : A → FullDists E,
      (∀ a ∈ s,jointAt (K a) (arrangementPowerBudget s K m) (C a)) ∧
      (∀ a ∈ s,∀ f : FullTests E,
        (∀ x ∈ tsupport f,x ∉ multiplierStratum (K a)) → C a f=0) ∧
      ∀ f,T f=∑ a ∈ s,C a f := by
  classical
  let S := s.biUnion K
  have hS : ∀ g ∈ S,validLinearMultiplier g := by
    intro g hg
    obtain ⟨a,ha,hga⟩ := Finset.mem_biUnion.mp hg
    exact hvalid a ha g hga
  have hdiv : ∀ (B : Finset (SmoothMultiplier E)) (a : SmoothMultiplier E)
      (x : FullDists E) (q : ℕ), B ⊆ S → a ∈ S → jointAt B q x →
      ∃ y,jointAt B ((S.card+1)*q+1) y ∧ a • y=x := by
    intro B a x q hB ha hx
    obtain ⟨y,hy,he⟩ := bounded_smooth_distribution_joint_division B a x q
      (fun b hb => hS b (hB hb)) (hS a ha) hx
    refine ⟨y,joint_at_raise B _ _ y ?_ hy,he⟩
    have hc := Finset.card_le_card hB
    gcongr
  obtain ⟨C,hC,he⟩ := bounded_union_power_decomposition S hdiv s K ∅ (m+1) T
    (fun a ha g hg => Finset.mem_biUnion.mpr ⟨a,ha,hg⟩)
    (Finset.empty_subset _) (by intro b hb; simp at hb)
    (union_jet_implies_explicit_power s K m T hT)
  have hC' : ∀ a ∈ s,jointAt (K a) (arrangementPowerBudget s K m) (C a) := by
    intro a ha
    simpa [arrangementPowerBudget,S] using hC a ha
  refine ⟨C,hC',?_,?_⟩
  · intro a ha f hf
    exact joint_power_zero_distribution_support (K a) (C a) ⟨_,hC' a ha⟩ f hf
  · intro f
    simpa using congrArg (fun U : FullDists E => U f) he

variable {n D : ℕ}

noncomputable def physicalArrangementPowerBudget {A : Type*} (s : Finset A)
    (P : A → Finset (Fin n × Fin n)) (m : ℕ) : ℕ :=
  arrangementPowerBudget s (fun a => physicalCollisionMultipliers (D := D) (P a)) m

/-- An explicit component exponent for arbitrary physical collision
arrangements, not only an existential generalized-kernel order. -/
theorem bounded_physical_union_continuous_decomposition {A : Type*}
    (s : Finset A) (P : A → Finset (Fin n × Fin n)) (m : ℕ) (T : FullDists (PhaseConfig n D))
    (hT : ∀ f : FullTests (PhaseConfig n D),
      (∀ a ∈ s,∀ X ∈ physicalPairIntersection (P a),∀ k ≤ m,iteratedFDeriv ℝ k f X=0) → T f=0) :
    ∃ C : A → FullDists (PhaseConfig n D),
      (∀ a ∈ s,jointAt (physicalCollisionMultipliers (D := D) (P a))
        (physicalArrangementPowerBudget (D := D) s P m) (C a)) ∧
      (∀ a ∈ s,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f,X ∉ physicalPairIntersection (P a)) → C a f=0) ∧
      ∀ f,T f=∑ a ∈ s,C a f := by
  obtain ⟨C,hC,hs,hrec⟩ := bounded_linear_union_continuous_decomposition s
    (fun a => physicalCollisionMultipliers (P a)) m T
    (fun a _ g hg => physical_collision_multipliers_valid (P a) g hg)
    (fun f hf => hT f (fun a ha X hX k hk => hf a ha X
      ((physical_collision_multiplier_stratum (P a) X).mpr hX) k hk))
  refine ⟨C,hC,?_,hrec⟩
  intro a ha f hf
  exact hs a ha f (fun X hX hn => hf X hX ((physical_collision_multiplier_stratum (P a) X).mp hn))

noncomputable def physicalPairPowerBudget (n D m : ℕ) : ℕ :=
  physicalArrangementPowerBudget (D := D) (Finset.univ : Finset (CollisionPair n)) (fun e => {e.val}) m

theorem bounded_physical_full_collision_union_decomposition (m : ℕ) (T : FullDists (PhaseConfig n D))
    (hT : ∀ f : FullTests (PhaseConfig n D),collisionJetZero m f → T f=0) :
    ∃ C : CollisionPair n → FullDists (PhaseConfig n D),
      (∀ e,jointAt (physicalCollisionMultipliers (D := D) {e.val}) (physicalPairPowerBudget n D m) (C e)) ∧
      (∀ e,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f,X ∉ physicalPairIntersection {e.val}) → C e f=0) ∧
      ∀ f,T f=∑ e : CollisionPair n,C e f := by
  classical
  obtain ⟨C,hC,hs,hrec⟩ := bounded_physical_union_continuous_decomposition
    (Finset.univ : Finset (CollisionPair n)) (fun e => {e.val}) m T
    (fun f hf => hT f ((physical_collision_pair_union_flat m f).mpr (fun e => hf e (Finset.mem_univ _))))
  exact ⟨C,fun e => hC e (Finset.mem_univ _),fun e => hs e (Finset.mem_univ _),hrec⟩

end V16QuantPhysical

section V16JetBridge
open Set Filter TopologicalSpace Function MeasureTheory
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem full_jet_mul_zero_left (g f : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (x : E) (k : ℕ)
    (hz : ∀ j ≤ k, iteratedFDeriv ℝ j g x = 0) :
    iteratedFDeriv ℝ k (g*f) x = 0 := by
  have h := norm_iteratedFDeriv_mul_le hg hf x (by simp : k ≤ (∞ : WithTop ℕ∞))
  have hs : (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j g x‖ * ‖iteratedFDeriv ℝ (k-j) f x‖) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),norm_zero,mul_zero,zero_mul]
  change ‖iteratedFDeriv ℝ k (g*f) x‖ ≤
    ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j g x‖ * ‖iteratedFDeriv ℝ (k-j) f x‖ at h
  rw [hs] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

noncomputable def divisionProjectionTest (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) : FullTests E :=
  f - linearTestMultiplier l (divisionQuotientCLM l v hv f)

theorem division_projection_test_apply (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) (x : E) :
    divisionProjectionTest l v hv f x = divisionProjectionFun l v f x := by
  change f x - linearTestMultiplier l (divisionQuotientCLM l v hv f) x = _
  rw [linear_test_multiplier_apply,division_quotient_clm_apply,
    division_quotient_equation l v hv f f.contDiff x]
  simp [divisionResidualFun]

theorem division_projection_fun_jet_zero (l : E →L[ℝ] ℝ) (v : E)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (k : ℕ)
    (hz : ∀ j ≤ k,iteratedFDeriv ℝ j f (divisionSlice l v 0 x)=0) :
    iteratedFDeriv ℝ k (divisionProjectionFun l v f) x=0 := by
  have he : divisionProjectionFun l v f = (f ∘ divisionSlice l v 0)*(divisionCutoff ∘ l) := by
    funext y
    simp [divisionProjectionFun,mul_comm]
  rw [he]
  exact full_jet_mul_zero_left _ _ (hf.comp (divisionSlice l v 0).contDiff)
    (division_cutoff_smooth.comp l.contDiff) x k
    (fun j hj => finite_zero_jet_comp f (divisionSlice l v 0) hf (divisionSlice l v 0).contDiff x j
      (fun i hi => hz i (hi.trans hj)))

theorem division_projection_test_jet_zero (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) (x : E) (k : ℕ)
    (hz : ∀ j ≤ k,iteratedFDeriv ℝ j f (divisionSlice l v 0 x)=0) :
    iteratedFDeriv ℝ k (divisionProjectionTest l v hv f) x=0 := by
  rw [show (divisionProjectionTest l v hv f : E → ℝ) = divisionProjectionFun l v f by
    funext y; exact division_projection_test_apply l v hv f y]
  exact division_projection_fun_jet_zero l v f f.contDiff x k hz

theorem division_quotient_test_jet_zero (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (f : FullTests E) (x : E) (hx : l x=0) (k : ℕ)
    (hz : ∀ j ≤ k+1, iteratedFDeriv ℝ j f x=0) :
    iteratedFDeriv ℝ k (divisionQuotientCLM l v hv f) x=0 := by
  let g := divisionResidualFun l v f
  have hA : ∀ t : ℝ,divisionSlice l v t x=x := fun t => by simp [division_slice_apply,hx]
  have hp := division_projection_fun_jet_zero l v f f.contDiff x (k+1) (by simpa [hA] using hz)
  have hP : ContDiff ℝ ∞ (divisionProjectionFun l v f) :=
    (division_cutoff_smooth.comp l.contDiff).mul (f.contDiff.comp (divisionSlice l v 0).contDiff)
  have hg : ContDiff ℝ ∞ g := division_residual_smooth l v f f.contDiff
  have hgzero : iteratedFDeriv ℝ (k+1) g x=0 := by
    change iteratedFDeriv ℝ (k+1) ((f : E → ℝ)-divisionProjectionFun l v f) x=0
    rw [iteratedFDeriv_sub_apply (f.contDiff.of_le (by simp)).contDiffAt
      (hP.of_le (by simp)).contDiffAt,hz _ le_rfl,hp,sub_self]
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞)+1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hd0 : iteratedFDeriv ℝ k (fun y => fderiv ℝ g y v) x=0 := by
    have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := k) (x := x) hd.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv,hgzero,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  change iteratedFDeriv ℝ k (divisionAverage l v (fun y => fderiv ℝ g y v)) x=0
  rw [division_average_jet l v _ (hd.clm_apply contDiff_const) k x]
  simp only [hA,hd0]
  have he : (fun t : ℝ => (0 : E [×k]→L[ℝ] ℝ).compContinuousLinearMap
      (fun _ : Fin k => divisionSlice l v t)) = 0 := by
    funext t; ext w; rfl
  rw [he]; exact integral_zero _ _

end V16JetBridge

section V16WeightedJet
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each normal power controls actual full derivatives, via continuous
division and a finite induction that preserves every independent normal. -/
theorem independent_normal_power_jet_bound {I : Type*} [DecidableEq I]
    (l : I → E →ₗ[ℝ] ℝ) (v : I → E)
    (hdual : ∀ i j, l i (v j) = if i=j then 1 else 0)
    (w : ℕ) (s : Finset I) (p : I → ℕ) (T : FullDists E) (f : FullTests E)
    (hw : s.card+(∑ i ∈ s,p i) ≤ w)
    (hT : ∀ i ∈ s,(linearSmoothMultiplier (l i))^(p i) • T=0)
    (hf : ∀ x, (∀ i ∈ s,l i x=0) → ∀ k ≤ ∑ i ∈ s,p i, iteratedFDeriv ℝ k f x=0) :
    T f=0 := by
  induction w using Nat.strong_induction_on generalizing s p T f with
  | ind w ih =>
    by_cases hs : s=∅
    · subst s
      have he : f=0 := by
        ext x
        have h0 := hf x (by simp) 0 (by simp)
        have hn := congrArg norm h0
        rw [norm_iteratedFDeriv_zero,norm_zero] at hn
        exact norm_eq_zero.mp hn
      rw [he,map_zero]
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      by_cases hp : p i=0
      · have he : T=0 := by simpa [hp] using hT i hi
        rw [he]; rfl
      · let a := (l i).toContinuousLinearMap
        have ha : a (v i)=1 := by simpa [a] using hdual i i
        let P := divisionProjectionTest a (v i) ha f
        let Q := divisionQuotientCLM a (v i) ha f
        let s' := s.erase i
        have hsum : (∑ j ∈ s',p j)+p i=∑ j ∈ s,p j := Finset.sum_erase_add _ _ hi
        have hcard : s'.card+1=s.card := Finset.card_erase_add_one hi
        have hp0 : T P=0 := by
          apply ih (s'.card+∑ j ∈ s',p j) (by omega) s' p T P le_rfl
          · intro j hj
            exact hT j (Finset.mem_of_mem_erase hj)
          · intro x hx k hk
            apply division_projection_test_jet_zero a (v i) ha f x k
            intro j hj
            apply hf _ _ j (by omega)
            intro b hb
            by_cases hbi : b=i
            · subst b
              change a (divisionSlice a (v i) 0 x)=0
              rw [division_slice_linear_value a (v i) ha]; ring
            · have hbx := hx b (Finset.mem_erase.mpr ⟨hbi,hb⟩)
              rw [division_slice_apply,map_add,map_smul,hbx,hdual b i,if_neg hbi,smul_zero,add_zero]
        let p' := Function.update p i (p i-1)
        have heq : ∀ j ∈ s',p' j=p j := by
          intro j hj
          exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        have hsum' : (∑ j ∈ s,p' j)+1=∑ j ∈ s,p j := by
          have hz := Finset.sum_erase_add s p' hi
          change (∑ j ∈ s',p' j)+p' i=∑ j ∈ s,p' j at hz
          have hv : p' i=p i-1 := Function.update_self _ _ _
          rw [← hz,Finset.sum_congr rfl heq,hv,← hsum]
          exact (Nat.add_assoc _ _ _).trans (congrArg (fun z => (∑ j ∈ s',p j)+z)
            (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)))
        have hq0 : (linearSmoothMultiplier (l i) • T) Q=0 := by
          apply ih (s.card+∑ j ∈ s,p' j) (by omega) s p' (linearSmoothMultiplier (l i) • T) Q le_rfl
          · intro j hj
            by_cases hji : j=i
            · subst j
              have hv : p' i=p i-1 := Function.update_self _ _ _
              rw [hv,← mul_smul,← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
              exact hT i hi
            · have hv : p' j=p j := Function.update_of_ne hji _ _
              rw [hv,← mul_smul,mul_comm,mul_smul,hT j hj,smul_zero]
          · intro x hx k hk
            exact division_quotient_test_jet_zero a (v i) ha f x (hx i hi) k
              (fun j hj => hf x hx j (by omega))
        rw [smooth_dist_action_apply,linear_smooth_multiplier_test] at hq0
        have hP := hp0
        change T (f-linearTestMultiplier a Q)=0 at hP
        rw [map_sub,hq0,sub_zero] at hP
        exact hP

end V16WeightedJet

section V16PhysicalJet
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n D : ℕ}

/-- A physical pair has exactly D independent displacement coordinates.
A uniform multiplier exponent p therefore yields a full-jet bound D*p. -/
theorem physical_pair_joint_power_full_jet_bound (e : CollisionPair n) (p : ℕ)
    (T : FullDists (PhaseConfig n D))
    (hT : jointAt (physicalCollisionMultipliers (D := D) {e.val}) p T)
    (f : FullTests (PhaseConfig n D))
    (hf : ∀ X ∈ physicalPairIntersection {e.val},∀ k ≤ D*p,iteratedFDeriv ℝ k f X=0) :
    T f=0 := by
  classical
  let l : Fin D → PhaseConfig n D →ₗ[ℝ] ℝ :=
    fun d => physicalCollisionLinearForm d e.val.1 e.val.2
  let v : Fin D → PhaseConfig n D :=
    fun d d' i => if d'=d ∧ i=e.val.1 then 1 else 0
  have hdual : ∀ i j,l i (v j)=if i=j then 1 else 0 := by
    intro i j
    change ((if i=j ∧ e.val.1=e.val.1 then (1:ℝ) else 0) -
      (if i=j ∧ e.val.2=e.val.1 then 1 else 0)) = _
    simp [Ne.symm e.property]
  let s : Finset (Fin D) := Finset.univ
  have hs : (∑ i ∈ s,p)=D*p := by simp [s,Nat.mul_comm]
  apply independent_normal_power_jet_bound l v hdual (s.card+D*p) s (fun _ => p) T f (by simpa [hs])
  · intro i hi
    apply hT
    exact Finset.mem_image.mpr ⟨(e.val,i),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,e.property⟩,Finset.mem_univ _⟩,rfl⟩
  · intro X hX k hk
    apply hf X _ k (by simpa [hs] using hk)
    intro b hb d
    rw [Finset.mem_singleton.mp hb]
    exact sub_eq_zero.mp (hX d (Finset.mem_univ _))

noncomputable def physicalPairJetBudget (n D m : ℕ) : ℕ :=
  D*physicalPairPowerBudget n D m

theorem physical_full_collision_bounded_pair_jets (m : ℕ) (T : FullDists (PhaseConfig n D))
    (hT : ∀ f : FullTests (PhaseConfig n D),collisionJetZero m f → T f=0) :
    ∃ C : CollisionPair n → FullDists (PhaseConfig n D),
      (∀ e,jointAt (physicalCollisionMultipliers (D := D) {e.val}) (physicalPairPowerBudget n D m) (C e)) ∧
      (∀ e,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ physicalPairIntersection {e.val},∀ k ≤ physicalPairJetBudget n D m,
          iteratedFDeriv ℝ k f X=0) → C e f=0) ∧
      (∀ e,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f,X ∉ physicalPairIntersection {e.val}) → C e f=0) ∧
      ∀ f,T f=∑ e : CollisionPair n,C e f := by
  obtain ⟨C,hC,hs,he⟩ := bounded_physical_full_collision_union_decomposition m T hT
  exact ⟨C,hC,fun e f hf => physical_pair_joint_power_full_jet_bound e _ (C e) (hC e) f hf,hs,he⟩

/-- The actual dimension-four counterterm: all original pairs are
retained, with an explicit finite full derivative order for every
component, continuous on the full LF test space. -/
theorem dimension_four_actual_bounded_pair_counterterm {ι : Type*}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (external derivative : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (halloc : ∀ B : Finset (Fin n),
      (∑ e ∈ blockInternalEdges edges src dst B, (dirs e).length) ≤ ∑ v ∈ B, derivative v)
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T U : FullDists (PhaseConfig n 4),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      ∃ C : CollisionPair n → FullDists (PhaseConfig n 4),
        (∀ e,jointAt (physicalCollisionMultipliers (D := 4) {e.val}) (physicalPairPowerBudget n 4 4) (C e)) ∧
        (∀ e,∀ f : FullTests (PhaseConfig n 4),
          (∀ X ∈ physicalPairIntersection {e.val},∀ k ≤ physicalPairJetBudget n 4 4,
            iteratedFDeriv ℝ k f X=0) → C e f=0) ∧
        (∀ e,∀ f : FullTests (PhaseConfig n 4),
          (∀ X ∈ tsupport f,X ∉ physicalPairIntersection {e.val}) → C e f=0) ∧
        ∀ f,(T-U) f=∑ e : CollisionPair n,C e f := by
  obtain ⟨T,U,hT,hU,hzero⟩ := dimension_four_actual_uniform_jet_counterterm
    (Ω := (⊤ : Opens (PhaseConfig n 4))) edges src dst mass dirs external derivative
    h halloc q q' hq hq1 hq' hq'1 hn hNL
  exact ⟨T,U,hT,hU,physical_full_collision_bounded_pair_jets 4 (T-U) hzero⟩

end V16PhysicalJet

section V16Amplitude
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology BigOperators

/-- Absolute paired-chart integration, including the complete countable
product of labels. No omission, enumeration cutoff, or conditional
reordering is used. -/
theorem absolute_chart_product_factorization {E F I J : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SigmaFinite μ] [SigmaFinite ν]
    (a : I → E → ℝ) (b : J → F → ℝ)
    (ha : ∀ i,Integrable (a i) μ) (hb : ∀ j,Integrable (b j) ν)
    (hA : Summable (fun i => ∫ x, ‖a i x‖ ∂μ))
    (hB : Summable (fun j => ∫ y, ‖b j y‖ ∂ν)) :
    (∀ p : I × J,Integrable (fun z : E × F => a p.1 z.1*b p.2 z.2) (μ.prod ν)) ∧
    Summable (fun p : I × J => ∫ z : E × F, ‖a p.1 z.1*b p.2 z.2‖ ∂(μ.prod ν)) ∧
    (∑' p : I × J, ∫ z : E × F, a p.1 z.1*b p.2 z.2 ∂(μ.prod ν)) =
      (∑' i,∫ x,a i x ∂μ)*(∑' j,∫ y,b j y ∂ν) := by
  refine ⟨fun p => (ha p.1).mul_prod (hb p.2),?_,?_⟩
  · have h := hA.mul_of_nonneg hB (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun j => integral_nonneg fun _ => norm_nonneg _)
    have he : (fun p : I × J => ∫ z : E × F, ‖a p.1 z.1*b p.2 z.2‖ ∂(μ.prod ν)) =
        fun p => (∫ x,‖a p.1 x‖ ∂μ)*(∫ y,‖b p.2 y‖ ∂ν) := by
      funext p
      simp only [norm_mul]
      exact integral_prod_mul (fun x => ‖a p.1 x‖) (fun y => ‖b p.2 y‖)
    rw [he]
    exact h
  · have hAn : Summable (fun i => ‖∫ x,a i x ∂μ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _) hA
    have hBn : Summable (fun j => ‖∫ y,b j y ∂ν‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _) hB
    have he : (fun p : I × J => ∫ z : E × F, a p.1 z.1*b p.2 z.2 ∂(μ.prod ν)) =
        fun p => (∫ x,a p.1 x ∂μ)*(∫ y,b p.2 y ∂ν) := by
      funext p
      exact integral_prod_mul (a p.1) (b p.2)
    rw [he]
    exact (tsum_mul_tsum_of_summable_norm hAn hBn).symm

variable {n D : ℕ} {ι : Type*}

noncomputable def correctedChartDensity (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (f : PhaseConfig n D → ℝ) (a : PhaseCode n) : PhaseConfig n D → ℝ :=
  (phasePhysicalChart r L a.1 a.2).indicator
    (fun X => phaseGraphKernel edges src dst mass dirs X *
      forestCorrectedTest a.1 a.2 r A
        (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X)

theorem corrected_chart_density_integral (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (f : PhaseConfig n D → ℝ) (a : PhaseCode n) :
    (∫ X,correctedChartDensity edges src dst mass dirs r L A f a X) =
      correctedChartIntegral edges src dst mass dirs r L A f a := by
  exact integral_indicator (phase_physical_chart_measurable r L a.1 a.2)

theorem corrected_chart_density_L1 (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n)
    (hL : 0 ≤ L) (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∀ a,Integrable (correctedChartDensity edges src dst mass dirs (q^n) L A f a)) ∧
    Summable (fun a => ∫ X,‖correctedChartDensity edges src dst mass dirs (q^n) L A f a X‖) := by
  refine ⟨?_,?_⟩
  · intro a
    exact (integrable_indicator_iff (phase_physical_chart_measurable (q^n) L a.1 a.2)).2
      (corrected_chart_integrable edges src dst mass dirs (q^n) L A (pow_pos hq _)
        (pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)) hL hA hAb hNL f hf a)
  · have h := forest_corrected_graph_chart_L1_series edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f hf
    have he : (fun a : PhaseCode n => ∫ X,‖correctedChartDensity edges src dst mass dirs (q^n) L A f a X‖) =
        (fun a : PhaseCode n => ∫ X in phasePhysicalChart (q^n) L a.1 a.2,
        ‖phaseGraphKernel edges src dst mass dirs X *
          forestCorrectedTest a.1 a.2 (q^n) A
            (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X‖) := by
      funext a
      unfold correctedChartDensity
      rw [← integral_indicator (phase_physical_chart_measurable (q^n) L a.1 a.2)]
      congr 1
      funext X
      by_cases hX : X ∈ phasePhysicalChart (q^n) L a.1 a.2 <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hX]
    rw [he]
    exact h

variable {m : ℕ} {κ : Type*}

/-- The actual forest-corrected prescriptions of two independent graphs
factor on product tests into an absolutely convergent sum over every
pair of original phase charts, even when the raw kernels are divergent.
This is not an identification with the single combined interacting forest. -/
theorem actual_independent_renormalized_amplitude_factorization
    (e : Finset ι) (s t : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (e' : Finset κ) (s' t' : κ → Fin m) (mass' : κ → ℝ)
    (dirs' : κ → List (EuclideanSpace ℝ (Fin D)))
    (q L A q' L' A' : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L) (hA : 0 < A)
    (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hq' : 0 < q') (hq'1 : q' < 1) (hm : 0 < m) (hL' : 0 ≤ L') (hA' : 0 < A')
    (hAb' : max L' ((m:ℝ)/(q'^m)) ≤ A')
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (T : FullDists (PhaseConfig n D)) (U : FullDists (PhaseConfig m D))
    (hT : forestChartPrescription e s t mass dirs q T)
    (hU : forestChartPrescription e' s' t' mass' dirs' q' U)
    (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D))
    (hf : ∀ X ∈ tsupport f,∀ i,‖vertexCoordinates X i‖ ≤ L)
    (hg : ∀ X ∈ tsupport g,∀ i,‖vertexCoordinates X i‖ ≤ L') :
    let a := correctedChartDensity e s t mass dirs (q^n) L A f
    let b := correctedChartDensity e' s' t' mass' dirs' (q'^m) L' A' g
    (∀ p : PhaseCode n × PhaseCode m,Integrable
      (fun z : PhaseConfig n D × PhaseConfig m D => a p.1 z.1*b p.2 z.2) (volume.prod volume)) ∧
    Summable (fun p : PhaseCode n × PhaseCode m =>
      ∫ z : PhaseConfig n D × PhaseConfig m D, ‖a p.1 z.1*b p.2 z.2‖ ∂(volume.prod volume)) ∧
    T f * U g = ∑' p : PhaseCode n × PhaseCode m,
      ∫ z : PhaseConfig n D × PhaseConfig m D, a p.1 z.1*b p.2 z.2 ∂(volume.prod volume) := by
  dsimp only
  obtain ⟨ha,hsa⟩ := corrected_chart_density_L1 e s t mass dirs q L A hq hq1 hn hL hA hAb hNL f f.contDiff
  obtain ⟨hb,hsb⟩ := corrected_chart_density_L1 e' s' t' mass' dirs' q' L' A' hq' hq'1 hm hL' hA' hAb' hNL' g g.contDiff
  obtain ⟨hp,hs,he⟩ := absolute_chart_product_factorization volume volume _ _ ha hb hsa hsb
  refine ⟨hp,hs,?_⟩
  have htf : T f = ∑' a,correctedChartIntegral e s t mass dirs (q^n) L A f a :=
    hT f L A hL hA hAb hf
  have hug : U g = ∑' a,correctedChartIntegral e' s' t' mass' dirs' (q'^m) L' A' g a :=
    hU g L' A' hL' hA' hAb' hg
  rw [he,htf,hug]
  simp only [corrected_chart_density_integral]

end V16Amplitude


section V17BlockLocalization
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n D : ℕ} {ι : Type*}

/-- The entire physical block diagonal, retaining every pair in B. -/
def blockCollisionPairs (B : Finset (Fin n)) : Finset (Fin n × Fin n) := B.product B

def positiveGainBlocks (g : Finset (Fin n) → ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun B => 0 < g B)

/-- Flatness is required only on strata whose actual prescribed gain
is positive, with the specified finite full derivative order. -/
def positiveBlockJetZero (g : Finset (Fin n) → ℕ) (m : ℕ) (f : PhaseConfig n D → ℝ) : Prop :=
  ∀ B, 0 < g B → ∀ X ∈ physicalPairIntersection (blockCollisionPairs B),
    ∀ k ≤ m, iteratedFDeriv ℝ k f X=0

theorem block_collision_pairs_iff (B : Finset (Fin n)) (X : PhaseConfig n D) :
    X ∈ physicalPairIntersection (blockCollisionPairs B) ↔
      ∀ i ∈ B,∀ j ∈ B,vertexCoordinates X i=vertexCoordinates X j := by
  constructor
  · intro h i hi j hj
    exact funext (h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩))
  · intro h e he d
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp he
    exact congrFun (h e.1 hi e.2 hj) d

theorem forest_parameter_map_face_block_collision (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin n → Fin n) (hp : ∀ i,p i ≤ i) (b : Fin n → ℕ)
    (X : PhaseConfig n D) (hX : X ∈ phasePhysicalChart r L p b)
    (M : ℕ) (B : Finset (Fin n)) (hB : B ∈ persistentForest p b M)
    (A : ℝ) (z : ForestParameter n D → ℝ) (hz : z (Sum.inl B)=0) :
    forestParameterMap p hp (persistentForest p b M) A z ∈
      physicalPairIntersection (blockCollisionPairs B) := by
  obtain ⟨k,hk,a,he,hcard⟩ := (forest_membership_iff p b M B).mp hB
  apply (block_collision_pairs_iff B _).mpr
  intro i hi j hj
  exact forest_component_individual_collapse r L hr hr1 p hp b X hX M k hk a B he hcard
    (fun C => z (Sum.inl C)) hz (fun d i => A*(2*z (Sum.inr (d,i))-1)) i j hi hj

/-- No subtraction is needed for a test flat on every actual
positive-gain block, even when other pairs of vertices collide. -/
theorem forest_corrected_test_positive_block_jets (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin n → Fin n) (b : Fin n → ℕ)
    (X : PhaseConfig n D) (hX : X ∈ phasePhysicalChart r L p b)
    (g : Finset (Fin n) → ℕ) (m : ℕ) (hg : ∀ B,g B ≤ m+1)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (hzero : positiveBlockJetZero g m f) :
    forestCorrectedTest p b r A g f X = f X := by
  classical
  have hvertex : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hvertex
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hvertex hi
  have hp : ∀ i,p i ≤ i := fun i => by rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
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
    let G := forestParameterMap (D := D) p hp F A
    have hG := forest_parameter_map_face_block_collision r L hr hr1 p hp b X hX M B hBF A z hz
    change iteratedFDeriv ℝ k (f ∘ G) z=0
    exact finite_zero_jet_comp f G hf (forest_parameter_map_smooth p hp _ A) z k
      (fun j hj => hzero B hpos _ hG j (hj.trans hkm))
  unfold forestCorrectedTest
  simp only [dif_pos hp]
  change rectForestRemainder (physicalForestStages F g) (forestPullback p hp F A f)
    (forestParameterPoint p b M r A X) = _
  rw [hJ]
  exact forest_pullback_reconstructs_original r L A hr hr1 hA p hp b X hX M
    (fun i => Finset.le_sup (Finset.mem_univ _)) f

/-- Actual graph L1 reconstruction with only positive-gain strata
flat. Accidental collision diagonals are null but need not have zero
test jets. -/
theorem corrected_chart_series_positive_block_jets (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hD : 0 < D)
    (hL : 0 ≤ L) (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (hg : ∀ B,componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1)
    (hzero : positiveBlockJetZero (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) m f)
    (hbound : ∀ X ∈ tsupport f,∀ i,‖vertexCoordinates X i‖ ≤ L) :
    Integrable (fun X => phaseGraphKernel edges src dst mass dirs X*f X) ∧
      (∑' a,correctedChartIntegral edges src dst mass dirs (q^n) L A f a) =
        ∫ X,phaseGraphKernel edges src dst mass dirs X*f X := by
  let r := q^n
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  let S : PhaseCode n → Set (PhaseConfig n D) := fun a => phasePhysicalChart r L a.1 a.2
  let U := ⋃ a,S a
  let H : PhaseConfig n D → ℝ := fun X => phaseGraphKernel edges src dst mass dirs X*f X
  let R (a : PhaseCode n) (X : PhaseConfig n D) := phaseGraphKernel edges src dst mass dirs X *
    forestCorrectedTest a.1 a.2 r A g f X
  have hm : ∀ a,MeasurableSet (S a) := fun a => phase_physical_chart_measurable r L a.1 a.2
  have hd : Pairwise (Disjoint on S) := fun a b hab => phase_physical_charts_disjoint r L hr hr1 a.1 b.1 a.2 b.2 hab
  have hpt : ∀ a X,X ∈ S a → R a X=H X := by
    intro a X hX
    change phaseGraphKernel edges src dst mass dirs X*forestCorrectedTest a.1 a.2 r A g f X=H X
    rw [forest_corrected_test_positive_block_jets r L A hr hr1 hA a.1 a.2 X hX g m hg f hf hzero]
  have hi : ∀ a,IntegrableOn H (S a) := by
    intro a
    apply (corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f hf a).congr
    filter_upwards [ae_restrict_mem (hm a)] with X hX
    exact hpt a X hX
  have hnormeq : ∀ a,(∫ X in S a,‖R a X‖)=∫ X in S a,‖H X‖ :=
    fun a => setIntegral_congr_fun (hm a) (fun X hX => congrArg norm (hpt a X hX))
  have hsum := forest_corrected_graph_chart_L1_series edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f hf
  change Summable (fun a => ∫ X in S a,‖R a X‖) at hsum
  simp_rw [hnormeq] at hsum
  have hU : IntegrableOn H U := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have hreg : ∀ᵐ X : PhaseConfig n D ∂volume,X ∈ phaseRegularLocus n D := by
    rw [ae_iff]
    exact physical_collision_union_null hD
  have hInd : U.indicator H =ᵐ[volume] H := by
    filter_upwards [hreg] with X hX
    by_cases hu : X ∈ U
    · exact indicator_of_mem hu _
    · have hnotsup : X ∉ tsupport f := by
        intro hmem
        obtain ⟨p,b,_,hC⟩ := phase_physical_chart_cover X hX r L hr hr1 (hbound X hmem)
        exact hu (Set.mem_iUnion.mpr ⟨(p,b),hC⟩)
      rw [indicator_of_notMem hu]
      simp [H,image_eq_zero_of_notMem_tsupport hnotsup]
  have hglobal : Integrable H := ((integrable_indicator_iff (MeasurableSet.iUnion hm)).2 hU).congr hInd
  refine ⟨hglobal,?_⟩
  have he : ∀ a,correctedChartIntegral edges src dst mass dirs r L A f a=∫ X in S a,H X :=
    fun a => setIntegral_congr_fun (hm a) (hpt a)
  change (∑' a,correctedChartIntegral edges src dst mass dirs r L A f a)=∫ X,H X
  simp_rw [he]
  rw [← integral_iUnion hm hd hU,← integral_indicator (MeasurableSet.iUnion hm)]
  exact integral_congr_ae hInd

theorem actual_prescription_positive_block_jets (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hD : 0 < D)
    (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (T : FullDists (PhaseConfig n D)) (hT : forestChartPrescription edges src dst mass dirs q T)
    (m : ℕ) (hg : ∀ B,componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1)
    (f : FullTests (PhaseConfig n D))
    (hzero : positiveBlockJetZero (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) m f) :
    Integrable (fun X => phaseGraphKernel edges src dst mass dirs X*f X) ∧
      T f=∫ X,phaseGraphKernel edges src dst mass dirs X*f X := by
  obtain ⟨L,hL,hb⟩ := phase_compact_vertex_bound _ f.hasCompactSupport
  let A := max 1 (max L ((n:ℝ)/(q^n)))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAb : max L ((n:ℝ)/(q^n)) ≤ A := le_max_right _ _
  have H := corrected_chart_series_positive_block_jets edges src dst mass dirs q L A hq hq1 hn hD hL.le hA hAb hNL f f.contDiff m hg hzero hb
  exact ⟨H.1,(hT f L A hL.le hA hAb hb).trans H.2⟩

/-- The difference of two actual prescriptions has continuous,
exactly supported counterterms on the positive-gain blocks only,
including genuinely overlapping interacting subgraphs. -/
theorem actual_positive_block_counterterm (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hD : 0 < D) (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (T U : FullDists (PhaseConfig n D))
    (hT : forestChartPrescription edges src dst mass dirs q T)
    (hU : forestChartPrescription edges src dst mass dirs q' U)
    (m : ℕ) (hg : ∀ B,componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1) :
    let s := positiveGainBlocks (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D)
    ∃ C : Finset (Fin n) → FullDists (PhaseConfig n D),
      (∀ B ∈ s,jointAt (physicalCollisionMultipliers (D := D) (blockCollisionPairs B))
        (physicalArrangementPowerBudget (D := D) s blockCollisionPairs m) (C B)) ∧
      (∀ B ∈ s,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f,X ∉ physicalPairIntersection (blockCollisionPairs B)) → C B f=0) ∧
      ∀ f,(T-U) f=∑ B ∈ s,C B f := by
  dsimp only
  apply bounded_physical_union_continuous_decomposition _ blockCollisionPairs m (T-U)
  intro f hf
  have hz : positiveBlockJetZero (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) m f :=
    fun B hB => hf B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩)
  have h1 := (actual_prescription_positive_block_jets edges src dst mass dirs q hq hq1 hn hD hNL T hT m hg f hz).2
  have h2 := (actual_prescription_positive_block_jets edges src dst mass dirs q' hq' hq'1 hn hD hNL U hU m hg f hz).2
  change T f-U f=0
  rw [h1,h2,sub_self]

end V17BlockLocalization

section V17BlockJetBound
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n D : ℕ}

/-- Every defining pair of B remains in the joint kernel; the anchor
coordinates give a dual normal family for deriving an explicit full-jet
order without imposing any independence assumption on all the pairs. -/
theorem physical_block_joint_power_full_jet_bound (B : Finset (Fin n)) (a : Fin n) (ha : a ∈ B)
    (p : ℕ) (T : FullDists (PhaseConfig n D))
    (hT : jointAt (physicalCollisionMultipliers (D := D) (blockCollisionPairs B)) p T)
    (f : FullTests (PhaseConfig n D))
    (hf : ∀ X ∈ physicalPairIntersection (blockCollisionPairs B),
      ∀ k ≤ D*(B.card-1)*p,iteratedFDeriv ℝ k f X=0) :
    T f=0 := by
  classical
  let I := Fin D × {i : Fin n // i ∈ B.erase a}
  let l : I → PhaseConfig n D →ₗ[ℝ] ℝ :=
    fun z => physicalCollisionLinearForm z.1 z.2.val a
  let v : I → PhaseConfig n D :=
    fun z d i => if d=z.1 ∧ i=z.2.val then 1 else 0
  have hdual : ∀ i j,l i (v j)=if i=j then 1 else 0 := by
    intro i j
    have hna : a ≠ j.2.val := (Finset.ne_of_mem_erase j.2.property).symm
    change ((if i.1=j.1 ∧ i.2.val=j.2.val then (1:ℝ) else 0) -
      (if i.1=j.1 ∧ a=j.2.val then 1 else 0)) = _
    by_cases he : i=j
    · subst j
      simp [hna]
    · have hh : ¬ (i.1=j.1 ∧ i.2.val=j.2.val) := by
        intro hc
        exact he (Prod.ext hc.1 (Subtype.ext hc.2))
      rw [if_neg hh,if_neg (fun h => hna h.2),if_neg he,sub_zero]
  let s : Finset I := Finset.univ
  have hcard : s.card=D*(B.card-1) := by
    change Fintype.card I=D*(B.card-1)
    dsimp only [I]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_erase_of_mem ha]
  have hsum : (∑ i ∈ s,p)=D*(B.card-1)*p := by
    simp [hcard]
  apply independent_normal_power_jet_bound l v hdual (s.card+D*(B.card-1)*p) s (fun _ => p) T f (by simp [hsum])
  · intro i hi
    apply hT
    exact Finset.mem_image.mpr ⟨((i.2.val,a),i.1),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_of_mem_erase i.2.property,ha⟩,Finset.ne_of_mem_erase i.2.property⟩,Finset.mem_univ _⟩,rfl⟩
  · intro X hX k hk
    apply hf X _ k (by simpa [hsum] using hk)
    have hv : ∀ i ∈ B,∀ d,X d i=X d a := by
      intro i hi d
      by_cases he : i=a
      · rw [he]
      · exact sub_eq_zero.mp (hX (d,⟨i,Finset.mem_erase.mpr ⟨he,hi⟩⟩) (Finset.mem_univ _))
    intro e he d
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp he
    exact (hv e.1 hi d).trans (hv e.2 hj d).symm

/-- Actual positive block counterterms have explicit finite full-jet
orders on their original entire block strata, even for overlapping
positive-gain blocks. -/
theorem actual_positive_block_counterterm_jet_bound {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hD : 0 < D) (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (T U : FullDists (PhaseConfig n D))
    (hT : forestChartPrescription edges src dst mass dirs q T)
    (hU : forestChartPrescription edges src dst mass dirs q' U)
    (m : ℕ) (hg : ∀ B,componentRequiredGain edges src dst (fun e => (dirs e).length+2) D B ≤ m+1) :
    let s := positiveGainBlocks (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D)
    let p := physicalArrangementPowerBudget (D := D) s blockCollisionPairs m
    ∃ C : Finset (Fin n) → FullDists (PhaseConfig n D),
      (∀ B ∈ s,jointAt (physicalCollisionMultipliers (D := D) (blockCollisionPairs B)) p (C B)) ∧
      (∀ B ∈ s,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ physicalPairIntersection (blockCollisionPairs B),∀ k ≤ D*(B.card-1)*p,
          iteratedFDeriv ℝ k f X=0) → C B f=0) ∧
      (∀ B ∈ s,∀ f : FullTests (PhaseConfig n D),
        (∀ X ∈ tsupport f,X ∉ physicalPairIntersection (blockCollisionPairs B)) → C B f=0) ∧
      ∀ f,(T-U) f=∑ B ∈ s,C B f := by
  dsimp only
  obtain ⟨C,hC,hs,he⟩ := actual_positive_block_counterterm edges src dst mass dirs q q'
    hq hq1 hq' hq'1 hn hD hNL T U hT hU m hg
  refine ⟨C,hC,?_,hs,he⟩
  intro B hB f hf
  have hpos := (Finset.mem_filter.mp hB).2
  have hcard : 1 < B.card := by
    by_contra hn
    simp [componentRequiredGain,hn] at hpos
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  exact physical_block_joint_power_full_jet_bound B a ha _ (C B) (hC B hB) f hf

end V17BlockJetBound

section V17Split
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ}

def phaseRowSplit (n m : ℕ) : (Fin (n+m) → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin m → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin m => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ))

theorem phase_row_split_apply (x : Fin (n+m) → ℝ) :
    phaseRowSplit n m x = (fun i => x (Fin.castAdd m i),fun j => x (Fin.natAdd n j)) := by
  apply Prod.ext
  · funext i
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin m => ℝ) finSumFinEquiv.symm) x (Sum.inl i) = _
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ⊕ Fin m => ℝ) finSumFinEquiv.symm x (Fin.castAdd m i)
  · funext j
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin m => ℝ) finSumFinEquiv.symm) x (Sum.inr j) = _
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ⊕ Fin m => ℝ) finSumFinEquiv.symm x (Fin.natAdd n j)

theorem phase_row_split_preserves_volume (n m : ℕ) :
    MeasurePreserving (phaseRowSplit n m) := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin m => ℝ) finSumFinEquiv.symm)

def phaseConfigSplit (n m D : ℕ) :
    PhaseConfig (n+m) D ≃ᵐ (PhaseConfig n D × PhaseConfig m D) :=
  (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin D)) (phaseRowSplit n m)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) (Fin m → ℝ) (Fin D))

theorem phase_config_split_apply (X : PhaseConfig (n+m) D) :
    phaseConfigSplit n m D X =
      (fun d i => X d (Fin.castAdd m i),fun d j => X d (Fin.natAdd n j)) := by
  apply Prod.ext
  · funext d i
    change (phaseRowSplit n m (X d)).1 i=_
    rw [phase_row_split_apply]
  · funext d j
    change (phaseRowSplit n m (X d)).2 j=_
    rw [phase_row_split_apply]

theorem phase_config_split_preserves_volume (n m D : ℕ) :
    MeasurePreserving (phaseConfigSplit n m D) := by
  exact (volume_measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) (Fin m → ℝ) (Fin D)).comp
    (volume_preserving_arrowCongr' (Equiv.refl (Fin D)) (phaseRowSplit n m)
      (phase_row_split_preserves_volume n m))

theorem phase_split_eq_projections (X : PhaseConfig (n+m) D) :
    phaseConfigSplit n m D X=(phaseLeft n m D X,phaseRight n m D X) := by
  rw [phase_config_split_apply]
  rfl

theorem phase_product_test_apply (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D))
    (X : PhaseConfig (n+m) D) :
    phaseProductTest f g X=f (phaseLeft n m D X)*g (phaseRight n m D X) := by
  rfl

theorem phase_product_test_left_jet_zero (f : FullTests (PhaseConfig n D))
    (g : FullTests (PhaseConfig m D)) (X : PhaseConfig (n+m) D) (k : ℕ)
    (hf : ∀ j ≤ k,iteratedFDeriv ℝ j f (phaseLeft n m D X)=0) :
    iteratedFDeriv ℝ k (phaseProductTest f g) X=0 := by
  change iteratedFDeriv ℝ k (((f : PhaseConfig n D → ℝ) ∘ phaseLeft n m D)*
    ((g : PhaseConfig m D → ℝ) ∘ phaseRight n m D)) X=0
  exact full_jet_mul_zero_left _ _ (f.contDiff.comp (phaseLeft n m D).contDiff)
    (g.contDiff.comp (phaseRight n m D).contDiff) X k
    (fun j hj => finite_zero_jet_comp f (phaseLeft n m D) f.contDiff (phaseLeft n m D).contDiff X j
      (fun i hi => hf i (hi.trans hj)))

theorem phase_product_test_right_jet_zero (f : FullTests (PhaseConfig n D))
    (g : FullTests (PhaseConfig m D)) (X : PhaseConfig (n+m) D) (k : ℕ)
    (hg : ∀ j ≤ k,iteratedFDeriv ℝ j g (phaseRight n m D X)=0) :
    iteratedFDeriv ℝ k (phaseProductTest f g) X=0 := by
  have he : (phaseProductTest f g : PhaseConfig (n+m) D → ℝ) =
    ((g : PhaseConfig m D → ℝ) ∘ phaseRight n m D)*
      ((f : PhaseConfig n D → ℝ) ∘ phaseLeft n m D) := by
    funext x; exact mul_comm _ _
  rw [he]
  exact full_jet_mul_zero_left _ _ (g.contDiff.comp (phaseRight n m D).contDiff)
    (f.contDiff.comp (phaseLeft n m D).contDiff) X k
    (fun j hj => finite_zero_jet_comp g (phaseRight n m D) g.contDiff (phaseRight n m D).contDiff X j
      (fun i hi => hg i (hi.trans hj)))

end V17Split

section V17GraphSplit
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ} {ι κ : Type*}

def combinedEndpoint (s : ι → Fin n) (t : κ → Fin m) : ι ⊕ κ → Fin (n+m) :=
  Sum.elim (fun i => Fin.castAdd m (s i)) (fun j => Fin.natAdd n (t j))

def blockLeft (B : Finset (Fin (n+m))) : Finset (Fin n) :=
  (B.map finSumFinEquiv.symm.toEmbedding).toLeft

def blockRight (B : Finset (Fin (n+m))) : Finset (Fin m) :=
  (B.map finSumFinEquiv.symm.toEmbedding).toRight

theorem block_left_mem (B : Finset (Fin (n+m))) (i : Fin n) :
    i ∈ blockLeft B ↔ Fin.castAdd m i ∈ B := by
  simp [blockLeft,Finset.mem_map,← finSumFinEquiv_symm_apply_castAdd]

theorem block_right_mem (B : Finset (Fin (n+m))) (i : Fin m) :
    i ∈ blockRight B ↔ Fin.natAdd n i ∈ B := by
  simp [blockRight,Finset.mem_map,← finSumFinEquiv_symm_apply_natAdd]

theorem block_split_card (B : Finset (Fin (n+m))) :
    (blockLeft B).card+(blockRight B).card=B.card := by
  rw [blockLeft,blockRight,Finset.card_toLeft_add_card_toRight,Finset.card_map]

theorem combined_endpoint_nonloop (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m)
    (h : ∀ i ∈ e,s i ≠ t i) (h' : ∀ i ∈ e',s' i ≠ t' i) :
    ∀ i ∈ e.disjSum e',combinedEndpoint s s' i ≠ combinedEndpoint t t' i := by
  intro i hi
  rcases i with i|j
  · exact fun he => h i (Finset.inl_mem_disjSum.mp hi) (Fin.castAdd_injective n m he)
  · exact fun he => h' j (Finset.inr_mem_disjSum.mp hi) (Fin.natAdd_injective m n he)

theorem combined_block_internal_edges (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m) (B : Finset (Fin (n+m))) :
    blockInternalEdges (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t') B =
      (blockInternalEdges e s t (blockLeft B)).disjSum (blockInternalEdges e' s' t' (blockRight B)) := by
  ext x
  rcases x with i|j
  · unfold blockInternalEdges
    rw [Finset.mem_filter,Finset.inl_mem_disjSum,Finset.inl_mem_disjSum,Finset.mem_filter]
    simp [combinedEndpoint,block_left_mem]
  · unfold blockInternalEdges
    rw [Finset.mem_filter,Finset.inr_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_filter]
    simp [combinedEndpoint,block_right_mem]

theorem combined_block_edge_weight (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m) (w : ι → ℕ) (w' : κ → ℕ)
    (B : Finset (Fin (n+m))) :
    componentEdgeWeight (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t') (Sum.elim w w') B =
      componentEdgeWeight e s t w (blockLeft B)+componentEdgeWeight e' s' t' w' (blockRight B) := by
  unfold componentEdgeWeight
  rw [combined_block_internal_edges,Finset.sum_disjSum]
  rfl

/-- Arithmetic reason why a cross-component block with positive gain
must contain an actually positive-gain block on at least one side. -/
theorem split_block_clearance (D a b u v : ℕ) (hD : 0 < D)
    (hu0 : a ≤ 1 → u=0) (hv0 : b ≤ 1 → v=0)
    (hu : 1 < a → u < D*(a-1)) (hv : 1 < b → v < D*(b-1))
    (hab : 1 < a+b) :
    u+v < D*(a+b-1) := by
  by_cases ha : a ≤ 1
  · rw [hu0 ha,zero_add]
    by_cases hb : b ≤ 1
    · rw [hv0 hb]
      exact Nat.mul_pos hD (by omega)
    · have H := hv (by omega)
      exact H.trans_le (Nat.mul_le_mul_left D (by omega))
  · by_cases hb : b ≤ 1
    · rw [hv0 hb,add_zero]
      exact (hu (by omega)).trans_le (Nat.mul_le_mul_left D (by omega))
    · have h1 := hu (by omega)
      have h2 := hv (by omega)
      calc
        u+v < D*(a-1)+D*(b-1) := Nat.add_lt_add h1 h2
        _ = D*((a-1)+(b-1)) := (Nat.mul_add _ _ _).symm
        _ ≤ D*(a+b-1) := Nat.mul_le_mul_left _ (by omega)

theorem combined_positive_gain_has_positive_side (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m) (w : ι → ℕ) (w' : κ → ℕ)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (hD : 0 < D) (B : Finset (Fin (n+m)))
    (h : 0 < componentRequiredGain (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim w w') D B) :
    0 < componentRequiredGain e s t w D (blockLeft B) ∨
      0 < componentRequiredGain e' s' t' w' D (blockRight B) := by
  by_contra hn
  push_neg at hn
  have hc : 1 < B.card := by
    by_contra hsmall
    simp [componentRequiredGain,hsmall] at h
  have hu : 1 < (blockLeft B).card →
      componentEdgeWeight e s t w (blockLeft B) < D*((blockLeft B).card-1) := by
    intro hh
    apply (required_scale_gain_zero_iff _ _).mp
    simpa [componentRequiredGain,hh] using Nat.eq_zero_of_le_zero hn.1
  have hv : 1 < (blockRight B).card →
      componentEdgeWeight e' s' t' w' (blockRight B) < D*((blockRight B).card-1) := by
    intro hh
    apply (required_scale_gain_zero_iff _ _).mp
    simpa [componentRequiredGain,hh] using Nat.eq_zero_of_le_zero hn.2
  have hb := split_block_clearance D (blockLeft B).card (blockRight B).card
    (componentEdgeWeight e s t w (blockLeft B)) (componentEdgeWeight e' s' t' w' (blockRight B))
    hD (component_weight_small_zero e s t w _ hNL) (component_weight_small_zero e' s' t' w' _ hNL') hu hv
    (by rwa [block_split_card])
  rw [block_split_card] at hb
  rw [componentRequiredGain,if_pos hc,combined_block_edge_weight,
    (required_scale_gain_zero_iff _ _).mpr hb] at h
  omega

theorem combined_kernel_factorization (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (dirs' : κ → List (EuclideanSpace ℝ (Fin D)))
    (X : PhaseConfig (n+m) D) :
    phaseGraphKernel (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') X =
      phaseGraphKernel e s t mass dirs (phaseLeft n m D X) *
      phaseGraphKernel e' s' t' mass' dirs' (phaseRight n m D X) := by
  unfold phaseGraphKernel
  rw [Finset.prod_disjSum]
  rfl

theorem combined_block_flat_tensor (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m) (w : ι → ℕ) (w' : κ → ℕ)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i) (hD : 0 < D)
    (k : ℕ) (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D))
    (hf : positiveBlockJetZero (componentRequiredGain e s t w D) k f)
    (hg : positiveBlockJetZero (componentRequiredGain e' s' t' w' D) k g) :
    positiveBlockJetZero (componentRequiredGain (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim w w') D) k (phaseProductTest f g) := by
  intro B hB X hX j hj
  have hX' := (block_collision_pairs_iff B X).mp hX
  rcases combined_positive_gain_has_positive_side e e' s t s' t' w w' hNL hNL' hD B hB with hL|hR
  · apply phase_product_test_left_jet_zero
    intro l hl
    apply hf _ hL _ _ l (hl.trans hj)
    apply (block_collision_pairs_iff _ _).mpr
    intro i hi j hj
    exact hX' _ ((block_left_mem B i).mp hi) _ ((block_left_mem B j).mp hj)
  · apply phase_product_test_right_jet_zero
    intro l hl
    apply hg _ hR _ _ l (hl.trans hj)
    apply (block_collision_pairs_iff _ _).mpr
    intro i hi j hj
    exact hX' _ ((block_right_mem B i).mp hi) _ ((block_right_mem B j).mp hj)

end V17GraphSplit

section V17Factorization
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ} {ι κ : Type*}

theorem combined_derivative_weight (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (dirs' : κ → List (EuclideanSpace ℝ (Fin D))) :
    (fun e : ι ⊕ κ => ((Sum.elim dirs dirs') e).length+2) =
      Sum.elim (fun e => (dirs e).length+2) (fun e => (dirs' e).length+2) := by
  funext x
  cases x <;> rfl

theorem combined_graph_jet_order (e : Finset ι) (e' : Finset κ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (dirs' : κ → List (EuclideanSpace ℝ (Fin D))) :
    graphJetOrder (e.disjSum e') (Sum.elim dirs dirs') =
      graphJetOrder e dirs+graphJetOrder e' dirs' := by
  unfold graphJetOrder
  rw [Finset.sum_disjSum]
  rfl

/-- The actual combined forest prescription agrees with two actual
separate prescriptions on product tests flat through the stated
order only on their own positive-gain blocks. Cross-component
collisions are allowed. Raw graph kernels need not be integrable
on general tests. -/
theorem actual_combined_forest_factorization_on_block_flat_tests
    (e : Finset ι) (e' : Finset κ) (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (dirs' : κ → List (EuclideanSpace ℝ (Fin D)))
    (q q' Q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (T : FullDists (PhaseConfig n D)) (U : FullDists (PhaseConfig m D))
    (V : FullDists (PhaseConfig (n+m) D))
    (hT : forestChartPrescription e s t mass dirs q T)
    (hU : forestChartPrescription e' s' t' mass' dirs' q' U)
    (hV : forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') Q V)
    (k : ℕ)
    (hga : ∀ B,componentRequiredGain e s t (fun i => (dirs i).length+2) D B ≤ k+1)
    (hgb : ∀ B,componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D B ≤ k+1)
    (hgv : ∀ B,componentRequiredGain (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
       (fun i => ((Sum.elim dirs dirs') i).length+2) D B ≤ k+1)
    (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D))
    (hf : positiveBlockJetZero (componentRequiredGain e s t (fun i => (dirs i).length+2) D) k f)
    (hg : positiveBlockJetZero (componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D) k g) :
    V (phaseProductTest f g)=T f*U g := by
  have hflat : positiveBlockJetZero (componentRequiredGain (e.disjSum e') (combinedEndpoint s s')
      (combinedEndpoint t t') (fun i => ((Sum.elim dirs dirs') i).length+2) D) k (phaseProductTest f g) := by
    rw [combined_derivative_weight]
    exact combined_block_flat_tensor e e' s t s' t' _ _ hNL hNL' hD k f g hf hg
  obtain ⟨hi,ht⟩ := actual_prescription_positive_block_jets e s t mass dirs q hq hq1 hn hD hNL T hT k hga f hf
  obtain ⟨hj,hu⟩ := actual_prescription_positive_block_jets e' s' t' mass' dirs' q' hq' hq'1 hm hD hNL' U hU k hgb g hg
  obtain ⟨hvint,hv⟩ := actual_prescription_positive_block_jets (e.disjSum e') (combinedEndpoint s s')
    (combinedEndpoint t t') (Sum.elim mass mass') (Sum.elim dirs dirs') Q hQ hQ1 (by omega) hD
    (combined_endpoint_nonloop e e' s t s' t' hNL hNL') V hV k hgv (phaseProductTest f g) hflat
  let a : PhaseConfig n D → ℝ := fun X => phaseGraphKernel e s t mass dirs X*f X
  let b : PhaseConfig m D → ℝ := fun X => phaseGraphKernel e' s' t' mass' dirs' X*g X
  have he : (fun X => phaseGraphKernel (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') X*phaseProductTest f g X) =
      fun X => a (phaseConfigSplit n m D X).1*b (phaseConfigSplit n m D X).2 := by
    funext X
    rw [combined_kernel_factorization,phase_product_test_apply,phase_split_eq_projections]
    dsimp [a,b]
    ring
  have hI := (phase_config_split_preserves_volume n m D).integral_comp
    (phaseConfigSplit n m D).measurableEmbedding
    (fun z : PhaseConfig n D × PhaseConfig m D => a z.1*b z.2)
  have hF := (phase_amplitude_product_integral volume volume a b hi hj).2
  calc
    V (phaseProductTest f g) = _ := hv
    _ = ∫ X,a (phaseConfigSplit n m D X).1*b (phaseConfigSplit n m D X).2 := by rw [he]
    _ = ∫ z : PhaseConfig n D × PhaseConfig m D,a z.1*b z.2 := hI
    _ = (∫ x,a x)*(∫ y,b y) := hF
    _ = T f*U g := congrArg₂ (·*·) ht.symm hu.symm

/-- Explicit sufficient common order with no extra gain-bound
hypotheses, derived from the complete original edge ledger. -/
theorem actual_combined_forest_factorization_graph_order
    (e : Finset ι) (e' : Finset κ) (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (dirs' : κ → List (EuclideanSpace ℝ (Fin D)))
    (q q' Q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (T : FullDists (PhaseConfig n D)) (U : FullDists (PhaseConfig m D))
    (V : FullDists (PhaseConfig (n+m) D))
    (hT : forestChartPrescription e s t mass dirs q T)
    (hU : forestChartPrescription e' s' t' mass' dirs' q' U)
    (hV : forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') Q V)
    (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D))
    (hf : positiveBlockJetZero (componentRequiredGain e s t (fun i => (dirs i).length+2) D)
      (graphJetOrder e dirs+graphJetOrder e' dirs') f)
    (hg : positiveBlockJetZero (componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D)
      (graphJetOrder e dirs+graphJetOrder e' dirs') g) :
    V (phaseProductTest f g)=T f*U g := by
  apply actual_combined_forest_factorization_on_block_flat_tests e e' s t s' t' mass mass' dirs dirs'
    q q' Q hq hq1 hq' hq'1 hQ hQ1 hn hm hD hNL hNL' T U V hT hU hV (graphJetOrder e dirs+graphJetOrder e' dirs')
  · intro B
    have h := component_required_gain_le_total_succ e s t (fun i => (dirs i).length+2) D B
    change _ ≤ graphJetOrder e dirs + 1 at h
    omega
  · intro B
    have h := component_required_gain_le_total_succ e' s' t' (fun i => (dirs' i).length+2) D B
    change _ ≤ graphJetOrder e' dirs' + 1 at h
    omega
  · intro B
    have h := component_required_gain_le_total_succ (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (fun i => ((Sum.elim dirs dirs') i).length+2) D B
    change _ ≤ graphJetOrder (e.disjSum e') (Sum.elim dirs dirs') + 1 at h
    rwa [combined_graph_jet_order] at h
  · exact hf
  · exact hg

/-- In the no-positive-gain sector this is an unrestricted identity
on every product test, with arbitrary three admissible phase ratios.
There are no cross-component subtractions if neither side needs one. -/
theorem actual_combined_zero_gain_forest_factorization
    (e : Finset ι) (e' : Finset κ) (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (dirs' : κ → List (EuclideanSpace ℝ (Fin D)))
    (q q' Q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (hga : ∀ B,componentRequiredGain e s t (fun i => (dirs i).length+2) D B=0)
    (hgb : ∀ B,componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D B=0)
    (T : FullDists (PhaseConfig n D)) (U : FullDists (PhaseConfig m D))
    (V : FullDists (PhaseConfig (n+m) D))
    (hT : forestChartPrescription e s t mass dirs q T)
    (hU : forestChartPrescription e' s' t' mass' dirs' q' U)
    (hV : forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') Q V)
    (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D)) :
    V (phaseProductTest f g)=T f*U g := by
  apply actual_combined_forest_factorization_graph_order e e' s t s' t' mass mass' dirs dirs'
    q q' Q hq hq1 hq' hq'1 hQ hQ1 hn hm hD hNL hNL' T U V hT hU hV f g
  · intro B hB
    rw [hga] at hB
    omega
  · intro B hB
    rw [hgb] at hB
    omega

end V17Factorization

section V17DimensionFour
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m : ℕ} {ι κ : Type*}

/-- A useful graph-size independent sufficient input order four for
the actual dimension-four positive-block counterterm decomposition. -/
theorem dimension_four_actual_positive_block_counterterm
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (external derivative : Fin n → ℕ)
    (h : dimensionFourVertexBudget edges src dst external derivative)
    (halloc : ∀ B : Finset (Fin n),
      (∑ e ∈ blockInternalEdges edges src dst B,(dirs e).length) ≤ ∑ v ∈ B,derivative v)
    (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hNL : ∀ e ∈ edges,src e ≠ dst e) :
    ∃ T U : FullDists (PhaseConfig n 4),
      forestChartPrescription edges src dst mass dirs q T ∧
      forestChartPrescription edges src dst mass dirs q' U ∧
      let s := positiveGainBlocks (componentRequiredGain edges src dst (fun e => (dirs e).length+2) 4)
      let p := physicalArrangementPowerBudget (D := 4) s blockCollisionPairs 4
      ∃ C : Finset (Fin n) → FullDists (PhaseConfig n 4),
        (∀ B ∈ s,jointAt (physicalCollisionMultipliers (D := 4) (blockCollisionPairs B)) p (C B)) ∧
        (∀ B ∈ s,∀ f : FullTests (PhaseConfig n 4),
          (∀ X ∈ physicalPairIntersection (blockCollisionPairs B),∀ k ≤ 4*(B.card-1)*p,
            iteratedFDeriv ℝ k f X=0) → C B f=0) ∧
        (∀ B ∈ s,∀ f : FullTests (PhaseConfig n 4),
          (∀ X ∈ tsupport f,X ∉ physicalPairIntersection (blockCollisionPairs B)) → C B f=0) ∧
        ∀ f,(T-U) f=∑ B ∈ s,C B f := by
  obtain ⟨T,U,hT,hU,_⟩ := actual_graph_block_jet_counterterm (Ω := (⊤ : Opens (PhaseConfig n 4)))
    edges src dst mass dirs q q' hq hq1 hq' hq'1 hn hNL
  refine ⟨T,U,hT,hU,actual_positive_block_counterterm_jet_bound edges src dst mass dirs q q'
    hq hq1 hq' hq'1 hn (by decide) hNL T U hT hU 4 ?_⟩
  intro B
  exact (graph_block_jet_order_bounds_gain edges src dst dirs B).trans
    (Nat.add_le_add_right (dimension_four_all_block_jet_order edges src dst dirs external derivative h halloc) 1)

theorem dimension_four_weight_from_gain (e : Finset ι) (s t : ι → Fin n)
    (w : ι → ℕ) (hNL : ∀ i ∈ e,s i ≠ t i)
    (hg : ∀ B,componentRequiredGain e s t w 4 B ≤ 5) (B : Finset (Fin n)) :
    componentEdgeWeight e s t w B ≤ 4*B.card := by
  by_cases hb : B.card ≤ 1
  · rw [component_weight_small_zero e s t w B hNL hb]
    omega
  · have H := component_gain_clearance e s t w 4 B hNL
    have hg' := hg B
    rw [if_pos (by omega : 1 < B.card)] at H
    omega

theorem combined_dimension_four_gain_bound (e : Finset ι) (e' : Finset κ)
    (s t : ι → Fin n) (s' t' : κ → Fin m) (w : ι → ℕ) (w' : κ → ℕ)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (hga : ∀ B,componentRequiredGain e s t w 4 B ≤ 5)
    (hgb : ∀ B,componentRequiredGain e' s' t' w' 4 B ≤ 5)
    (B : Finset (Fin (n+m))) :
    componentRequiredGain (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim w w') 4 B ≤ 5 := by
  have hL := dimension_four_weight_from_gain e s t w hNL hga (blockLeft B)
  have hR := dimension_four_weight_from_gain e' s' t' w' hNL' hgb (blockRight B)
  have hW : componentEdgeWeight (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
    (Sum.elim w w') B ≤ 4*B.card := by
    rw [combined_block_edge_weight,← block_split_card B,Nat.mul_add]
    exact Nat.add_le_add hL hR
  unfold componentRequiredGain requiredScaleGain
  split <;> omega

/-- Exact agreement with the actual combined prescription on order-four
positive-block-flat product tests for every weighted four-dimensional
non-loop pair in the previous renormalizable graph class. -/
theorem dimension_four_actual_combined_forest_factorization
    (e : Finset ι) (e' : Finset κ) (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (dirs' : κ → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ) (external' derivative' : Fin m → ℕ)
    (h : dimensionFourVertexBudget e s t external derivative)
    (h' : dimensionFourVertexBudget e' s' t' external' derivative')
    (halloc : ∀ B : Finset (Fin n),
      (∑ i ∈ blockInternalEdges e s t B,(dirs i).length) ≤ ∑ v ∈ B,derivative v)
    (halloc' : ∀ B : Finset (Fin m),
      (∑ i ∈ blockInternalEdges e' s' t' B,(dirs' i).length) ≤ ∑ v ∈ B,derivative' v)
    (q q' Q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hn : 0 < n) (hm : 0 < m)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (T : FullDists (PhaseConfig n 4)) (U : FullDists (PhaseConfig m 4))
    (V : FullDists (PhaseConfig (n+m) 4))
    (hT : forestChartPrescription e s t mass dirs q T)
    (hU : forestChartPrescription e' s' t' mass' dirs' q' U)
    (hV : forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') Q V)
    (f : FullTests (PhaseConfig n 4)) (g : FullTests (PhaseConfig m 4))
    (hf : positiveBlockJetZero (componentRequiredGain e s t (fun i => (dirs i).length+2) 4) 4 f)
    (hg : positiveBlockJetZero (componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) 4) 4 g) :
    V (phaseProductTest f g)=T f*U g := by
  have h1 : ∀ B,componentRequiredGain e s t (fun i => (dirs i).length+2) 4 B ≤ 5 := fun B =>
    (graph_block_jet_order_bounds_gain e s t dirs B).trans
      (Nat.add_le_add_right (dimension_four_all_block_jet_order e s t dirs external derivative h halloc) 1)
  have h2 : ∀ B,componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) 4 B ≤ 5 := fun B =>
    (graph_block_jet_order_bounds_gain e' s' t' dirs' B).trans
      (Nat.add_le_add_right (dimension_four_all_block_jet_order e' s' t' dirs' external' derivative' h' halloc') 1)
  apply actual_combined_forest_factorization_on_block_flat_tests e e' s t s' t' mass mass' dirs dirs'
    q q' Q hq hq1 hq' hq'1 hQ hQ1 hn hm (by decide) hNL hNL' T U V hT hU hV 4 h1 h2
  · rw [combined_derivative_weight]
    exact combined_dimension_four_gain_bound e e' s t s' t' _ _ hNL hNL' h1 h2
  · exact hf
  · exact hg

end V17DimensionFour

section V17Defect
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ}

abbrev PositiveBlockJetSpace (n D : ℕ) (gain : Finset (Fin n) → ℕ) (k : ℕ) :=
  ∀ (B : {B : Finset (Fin n) // 0 < gain B})
    (_ : {X : PhaseConfig n D // X ∈ physicalPairIntersection (blockCollisionPairs B.val)})
    (j : Fin (k+1)),
    ContinuousMultilinearMap ℝ (fun _ : Fin (j:ℕ) => PhaseConfig n D) ℝ

/-- Complete actual jet ledger on every positive-gain block, with all
compatibilities retained by using the realizable range. -/
noncomputable def positiveBlockJetMap (gain : Finset (Fin n) → ℕ) (k : ℕ) :
    FullTests (PhaseConfig n D) →ₗ[ℝ] PositiveBlockJetSpace n D gain k where
  toFun f B X j := iteratedFDeriv ℝ (j:ℕ) f X.val
  map_add' f g := by
    funext B X j
    change iteratedFDeriv ℝ (j:ℕ) ((f : PhaseConfig n D → ℝ)+(g : PhaseConfig n D → ℝ)) X.val =
      iteratedFDeriv ℝ (j:ℕ) f X.val+iteratedFDeriv ℝ (j:ℕ) g X.val
    exact iteratedFDeriv_add_apply (f.contDiff.of_le (by simp)).contDiffAt (g.contDiff.of_le (by simp)).contDiffAt
  map_smul' c f := by
    funext B X j
    change iteratedFDeriv ℝ (j:ℕ) (c • (f : PhaseConfig n D → ℝ)) X.val =
      c • iteratedFDeriv ℝ (j:ℕ) f X.val
    exact iteratedFDeriv_const_smul_apply (f.contDiff.of_le (by simp)).contDiffAt

theorem positive_block_jet_map_zero_iff (gain : Finset (Fin n) → ℕ) (k : ℕ)
    (f : FullTests (PhaseConfig n D)) :
    positiveBlockJetMap gain k f=0 ↔ positiveBlockJetZero gain k f := by
  constructor
  · intro h B hB X hX j hj
    exact congrFun (congrFun (congrFun h ⟨B,hB⟩) ⟨X,hX⟩) (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (k+1))
  · intro h
    funext B X j
    exact h B.val B.property X.val X.property (j:ℕ) (Nat.le_of_lt_succ j.isLt)

theorem combined_factorization_defect_apply (T : FullDists (PhaseConfig n D))
    (U : FullDists (PhaseConfig m D)) (V : FullDists (PhaseConfig (n+m) D))
    (f : FullTests (PhaseConfig n D)) (g : FullTests (PhaseConfig m D)) :
    combinedFactorizationDefect T U V f g=V (phaseProductTest f g)-T f*U g := by
  rfl

/-- A bilinear defect that vanishes on the product of two jet kernels
splits exactly into two bilinear corrections, each depending on at
least one realizable jet range. Choices of linear sections are purely
algebraic; no topological splitting is asserted. -/
theorem bilinear_defect_through_two_jet_ranges {E F G H : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
    (J : E →ₗ[ℝ] G) (K : F →ₗ[ℝ] H) (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hB : ∀ x y,J x=0 → K y=0 → B x y=0) :
    ∃ A : LinearMap.range J →ₗ[ℝ] F →ₗ[ℝ] ℝ,
      ∃ C : E →ₗ[ℝ] LinearMap.range K →ₗ[ℝ] ℝ,
        ∀ x y,B x y=A (J.rangeRestrict x) y+C x (K.rangeRestrict y) := by
  obtain ⟨S,hS⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  obtain ⟨R,hR⟩ := K.rangeRestrict.exists_rightInverse_of_surjective K.range_rangeRestrict
  let P : E →ₗ[ℝ] E := LinearMap.id-S.comp J.rangeRestrict
  let Q : F →ₗ[ℝ] F := LinearMap.id-R.comp K.rangeRestrict
  have hp : ∀ x,J (P x)=0 := by
    intro x
    have he : J (S (J.rangeRestrict x))=J x :=
      congrArg Subtype.val (LinearMap.congr_fun hS (J.rangeRestrict x))
    change J (x-S (J.rangeRestrict x))=0
    rw [map_sub,he,sub_self]
  have hq : ∀ y,K (Q y)=0 := by
    intro y
    have he : K (R (K.rangeRestrict y))=K y :=
      congrArg Subtype.val (LinearMap.congr_fun hR (K.rangeRestrict y))
    change K (y-R (K.rangeRestrict y))=0
    rw [map_sub,he,sub_self]
  let A := B.comp S
  let C : E →ₗ[ℝ] LinearMap.range K →ₗ[ℝ] ℝ :=
    { toFun := fun x => (B (P x)).comp R
      map_add' := by
        intro x y
        ext z
        change B (P (x+y)) (R z)=B (P x) (R z)+B (P y) (R z)
        simp only [map_add,LinearMap.add_apply]
      map_smul' := by
        intro c x
        ext z
        change B (P (c • x)) (R z)=c • B (P x) (R z)
        simp only [map_smul,LinearMap.smul_apply] }
  refine ⟨A,C,?_⟩
  intro x y
  have hz := hB (P x) (Q y) (hp x) (hq y)
  change B (P x) (y-R (K.rangeRestrict y))=0 at hz
  rw [map_sub] at hz
  have he : B (P x) y=B x y-B (S (J.rangeRestrict x)) y := by
    change B (x-S (J.rangeRestrict x)) y=_
    rw [map_sub,LinearMap.sub_apply]
  change B x y=B (S (J.rangeRestrict x)) y+B (P x) (R (K.rangeRestrict y))
  linarith

/-- For actual combined and separate prescriptions, on arbitrary
product tests the entire factorization defect is the sum of two
bilinear corrections through their realizable positive-block jet
ranges. Thus no nonlocal remainder is asserted to vanish and no
unknown correction is silently discarded. -/
theorem actual_combined_forest_jet_defect {ι κ : Type*}
    (e : Finset ι) (e' : Finset κ) (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (dirs' : κ → List (EuclideanSpace ℝ (Fin D)))
    (q q' Q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i)
    (T : FullDists (PhaseConfig n D)) (U : FullDists (PhaseConfig m D))
    (V : FullDists (PhaseConfig (n+m) D))
    (hT : forestChartPrescription e s t mass dirs q T)
    (hU : forestChartPrescription e' s' t' mass' dirs' q' U)
    (hV : forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') Q V)
    (k : ℕ)
    (hga : ∀ B,componentRequiredGain e s t (fun i => (dirs i).length+2) D B ≤ k+1)
    (hgb : ∀ B,componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D B ≤ k+1)
    (hgv : ∀ B,componentRequiredGain (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
       (fun i => ((Sum.elim dirs dirs') i).length+2) D B ≤ k+1) :
    let J := positiveBlockJetMap (D := D) (componentRequiredGain e s t (fun i => (dirs i).length+2) D) k
    let K := positiveBlockJetMap (D := D) (componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D) k
    ∃ A : LinearMap.range J →ₗ[ℝ] FullTests (PhaseConfig m D) →ₗ[ℝ] ℝ,
      ∃ C : FullTests (PhaseConfig n D) →ₗ[ℝ] LinearMap.range K →ₗ[ℝ] ℝ,
        ∀ f g,V (phaseProductTest f g)=T f*U g+A (J.rangeRestrict f) g+C f (K.rangeRestrict g) := by
  dsimp only
  let J := positiveBlockJetMap (D := D) (componentRequiredGain e s t (fun i => (dirs i).length+2) D) k
  let K := positiveBlockJetMap (D := D) (componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) D) k
  have hB : ∀ f g,J f=0 → K g=0 → combinedFactorizationDefect T U V f g=0 := by
    intro f g hf hg
    rw [combined_factorization_defect_apply,
      actual_combined_forest_factorization_on_block_flat_tests e e' s t s' t' mass mass' dirs dirs'
      q q' Q hq hq1 hq' hq'1 hQ hQ1 hn hm hD hNL hNL' T U V hT hU hV k hga hgb hgv f g
      ((positive_block_jet_map_zero_iff _ _ _).mp hf)
      ((positive_block_jet_map_zero_iff _ _ _).mp hg),sub_self]
  obtain ⟨A,C,h⟩ := bilinear_defect_through_two_jet_ranges J K (combinedFactorizationDefect T U V) hB
  refine ⟨A,C,?_⟩
  intro f g
  have he := h f g
  rw [combined_factorization_defect_apply] at he
  linarith

end V17Defect

section V17Final
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m : ℕ} {ι κ : Type*}

/-- The three actual dimension-four prescriptions exist. Their
factorization defect on every product test is exactly accounted for
by the two realizable order-four positive-block jet ranges. -/
theorem dimension_four_actual_combined_forest_jet_defect
    (e : Finset ι) (e' : Finset κ) (s t : ι → Fin n) (s' t' : κ → Fin m)
    (mass : ι → ℝ) (mass' : κ → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin 4))) (dirs' : κ → List (EuclideanSpace ℝ (Fin 4)))
    (external derivative : Fin n → ℕ) (external' derivative' : Fin m → ℕ)
    (h : dimensionFourVertexBudget e s t external derivative)
    (h' : dimensionFourVertexBudget e' s' t' external' derivative')
    (halloc : ∀ B : Finset (Fin n),
      (∑ i ∈ blockInternalEdges e s t B,(dirs i).length) ≤ ∑ v ∈ B,derivative v)
    (halloc' : ∀ B : Finset (Fin m),
      (∑ i ∈ blockInternalEdges e' s' t' B,(dirs' i).length) ≤ ∑ v ∈ B,derivative' v)
    (q q' Q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hn : 0 < n) (hm : 0 < m)
    (hNL : ∀ i ∈ e,s i ≠ t i) (hNL' : ∀ i ∈ e',s' i ≠ t' i) :
    ∃ (T : FullDists (PhaseConfig n 4)) (U : FullDists (PhaseConfig m 4))
      (V : FullDists (PhaseConfig (n+m) 4)),
      forestChartPrescription e s t mass dirs q T ∧
      forestChartPrescription e' s' t' mass' dirs' q' U ∧
      forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
        (Sum.elim mass mass') (Sum.elim dirs dirs') Q V ∧
      let J := positiveBlockJetMap (D := 4) (componentRequiredGain e s t (fun i => (dirs i).length+2) 4) 4
      let K := positiveBlockJetMap (D := 4) (componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) 4) 4
      ∃ A : LinearMap.range J →ₗ[ℝ] FullTests (PhaseConfig m 4) →ₗ[ℝ] ℝ,
        ∃ C : FullTests (PhaseConfig n 4) →ₗ[ℝ] LinearMap.range K →ₗ[ℝ] ℝ,
          ∀ f g,V (phaseProductTest f g)=T f*U g+A (J.rangeRestrict f) g+C f (K.rangeRestrict g) := by
  obtain ⟨T,hT,_⟩ := forest_global_renormalized_distribution (Ω := (⊤ : Opens (PhaseConfig n 4)))
    e s t mass dirs q hq hq1 hn hNL
  obtain ⟨U,hU,_⟩ := forest_global_renormalized_distribution (Ω := (⊤ : Opens (PhaseConfig m 4)))
    e' s' t' mass' dirs' q' hq' hq'1 hm hNL'
  obtain ⟨V,hV,_⟩ := forest_global_renormalized_distribution (Ω := (⊤ : Opens (PhaseConfig (n+m) 4)))
    (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t') (Sum.elim mass mass') (Sum.elim dirs dirs')
    Q hQ hQ1 (by omega) (combined_endpoint_nonloop e e' s t s' t' hNL hNL')
  have hT' : forestChartPrescription e s t mass dirs q T := fun f L A hL hA hAb hb => (hT f L A hL hA hAb hb).2
  have hU' : forestChartPrescription e' s' t' mass' dirs' q' U := fun f L A hL hA hAb hb => (hU f L A hL hA hAb hb).2
  have hV' : forestChartPrescription (e.disjSum e') (combinedEndpoint s s') (combinedEndpoint t t')
      (Sum.elim mass mass') (Sum.elim dirs dirs') Q V :=
    fun f L A hL hA hAb hb => (hV f L A hL hA hAb hb).2
  have h1 : ∀ B,componentRequiredGain e s t (fun i => (dirs i).length+2) 4 B ≤ 5 := fun B =>
    (graph_block_jet_order_bounds_gain e s t dirs B).trans
      (Nat.add_le_add_right (dimension_four_all_block_jet_order e s t dirs external derivative h halloc) 1)
  have h2 : ∀ B,componentRequiredGain e' s' t' (fun i => (dirs' i).length+2) 4 B ≤ 5 := fun B =>
    (graph_block_jet_order_bounds_gain e' s' t' dirs' B).trans
      (Nat.add_le_add_right (dimension_four_all_block_jet_order e' s' t' dirs' external' derivative' h' halloc') 1)
  refine ⟨T,U,V,hT',hU',hV',actual_combined_forest_jet_defect e e' s t s' t' mass mass' dirs dirs'
    q q' Q hq hq1 hq' hq'1 hQ hQ1 hn hm (by decide) hNL hNL' T U V hT' hU' hV' 4 h1 h2 ?_⟩
  rw [combined_derivative_weight]
  exact combined_dimension_four_gain_bound e e' s t s' t' _ _ hNL hNL' h1 h2

/-- Even with no connecting edge a mixed block can have positive
gain: four parallel weight-two edges between the two left vertices,
with one isolated right vertex, give mixed three-vertex gain one.
This is a power-count example, not a claim of a nonzero actual
factorization defect. -/
theorem mixed_disconnected_block_positive_gain_example :
    componentRequiredGain
      ((Finset.univ : Finset (Fin 4)).disjSum (∅ : Finset (Fin 0)))
      (combinedEndpoint (fun _ : Fin 4 => (0 : Fin 2)) (fun j : Fin 0 => Fin.elim0 j : Fin 0 → Fin 1))
      (combinedEndpoint (fun _ : Fin 4 => (1 : Fin 2)) (fun j : Fin 0 => Fin.elim0 j : Fin 0 → Fin 1))
      (Sum.elim (fun _ : Fin 4 => 2) (fun j : Fin 0 => Fin.elim0 j)) 4
      (Finset.univ : Finset (Fin 3))=1 := by
  unfold componentRequiredGain componentEdgeWeight blockInternalEdges requiredScaleGain
  simp [Finset.sum_disjSum]

end V17Final


section V18Geometry
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
variable {D : ℕ}

/-- Two parallel undifferentiated edges between vertices 1 and 2,
with vertex 0 retained as an isolated spectator. -/
abbrev spectatorPair : Finset (Fin 3) := {1,2}

noncomputable def spectatorGain (B : Finset (Fin 3)) : ℕ :=
  componentRequiredGain (Finset.univ : Finset (Fin 2))
    (fun _ => (1 : Fin 3)) (fun _ => (2 : Fin 3)) (fun _ => 2) 4 B

theorem spectator_gain_exact (B : Finset (Fin 3)) :
    spectatorGain B = if B = spectatorPair then 1 else 0 := by
  classical
  have hB : B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {2} ∨
    B = {0,1} ∨ B = {0,2} ∨ B = {1,2} ∨ B = Finset.univ := by
    by_cases h0 : (0:Fin 3) ∈ B <;> by_cases h1 : (1:Fin 3) ∈ B <;>
      by_cases h2 : (2:Fin 3) ∈ B
    · right; right; right; right; right; right; right; ext i; fin_cases i <;> simp_all
    · right; right; right; right; left; ext i; fin_cases i <;> simp_all
    · right; right; right; right; right; left; ext i; fin_cases i <;> simp_all
    · right; left; ext i; fin_cases i <;> simp_all
    · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp_all
    · right; right; left; ext i; fin_cases i <;> simp_all
    · right; right; right; left; ext i; fin_cases i <;> simp_all
    · left; ext i; fin_cases i <;> simp_all
  rcases hB with h|h|h|h|h|h|h|h <;> subst B <;>
    simp [spectatorGain, spectatorPair, componentRequiredGain, componentEdgeWeight,
      blockInternalEdges, requiredScaleGain, Finset.sum_const] <;> decide

/-- No mixed-block subtraction can replace the actual logarithmic pair
stage: its presence is exactly the presence of the isolated pair in the
persistent forest. -/
theorem spectator_stages_exact (F : Finset (Finset (Fin 3))) :
    physicalForestStages (D := D) F spectatorGain =
      if spectatorPair ∈ F then [(Sum.inl spectatorPair,0)] else [] := by
  classical
  unfold physicalForestStages
  simp_rw [spectator_gain_exact]
  by_cases h : spectatorPair ∈ F
  · rw [if_pos h]
    have he : F.filter (fun B => 0 < if B = spectatorPair then 1 else 0) = {spectatorPair} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      by_cases hB : B = spectatorPair <;> simp_all
    rw [he]
    simp [spectator_gain_exact]
  · rw [if_neg h]
    have he : F.filter (fun B => 0 < if B = spectatorPair then 1 else 0) = ∅ := by
      ext B
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      by_cases hB : B = spectatorPair <;> simp_all
    simp [he]

/-- The geometric stage is present precisely when some sampled scale
has the pair connected but not connected to the spectator. -/
theorem spectator_pair_present_iff (r L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (p : Fin 3 → Fin 3) (b : Fin 3 → ℕ) (X : PhaseConfig 3 D)
    (hX : X ∈ phasePhysicalChart r L p b) :
    spectatorPair ∈ persistentForest p b (Finset.univ.sup b) ↔
      ∃ k : ℕ, phaseConnected (vertexCoordinates X) (r^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) (r^k) 1 0 := by
  classical
  rw [forest_membership_iff]
  constructor
  · rintro ⟨k,hk,a,hB,hc⟩
    rw [coded_component_actual r L hr hr1 p b X hX k] at hB
    have h1 : (1:Fin 3) ∈ phaseComponent X r k a := hB ▸ (by simp [spectatorPair])
    have h2 : (2:Fin 3) ∈ phaseComponent X r k a := hB ▸ (by simp [spectatorPair])
    have h0 : (0:Fin 3) ∉ phaseComponent X r k a := by rw [← hB]; decide
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    refine ⟨k,(phase_representative_eq_iff _ _ _ _).mp (h1'.trans h2'.symm),?_⟩
    intro he
    exact h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((phase_representative_eq_iff _ _ _ _).mpr he).symm.trans h1'⟩)
  · rintro ⟨k,h12,h10⟩
    let a := phaseRepresentative (vertexCoordinates X) (r^k) 1
    have hB : spectatorPair = phaseComponent X r k a := by
      ext i
      simp only [phaseComponent,Finset.mem_filter,Finset.mem_univ,true_and]
      fin_cases i
      · change (0:Fin 3) ∈ spectatorPair ↔ _ 
        have hn : phaseRepresentative (vertexCoordinates X) (r^k) 0 ≠ a := by
          intro he
          exact h10 ((phase_representative_eq_iff _ _ _ _).mp he.symm)
        simp [spectatorPair,hn]
      · simp [spectatorPair,a]
      · simp [spectatorPair,a,(phase_representative_eq_iff _ _ _ _).mpr
          ((phase_connected_equivalence _ _).symm h12)]
    have hv : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
    have hi := phase_vertex_chart_injective r L hr.le p b _ hv
    obtain ⟨hb,_⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hv hi
    have hk : k < Finset.univ.sup b := by
      by_contra hn
      have hle : ∀ i, b i ≤ k := fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)
      have hr1' := (phase_birth_exact _ hi r hr hr1 (1:Fin 3) k).mpr (by rw [hb]; exact hle 1)
      have hr2' := (phase_birth_exact _ hi r hr hr1 (2:Fin 3) k).mpr (by rw [hb]; exact hle 2)
      have h := (phase_representative_eq_iff _ _ _ _).mpr h12
      rw [hr1',hr2'] at h
      exact (by decide : (1:Fin 3) ≠ 2) h
    exact ⟨k,hk,a,hB.trans (coded_component_actual r L hr hr1 p b X hX k a).symm,by decide⟩

/-- Every pair stage sampled on a coarse r² grid is sampled on the
original r grid. No contributor is removed, duplicated or reweighted. -/
theorem spectator_sampled_pair_nested (X : PhaseConfig 3 D) (r : ℝ)
    (h : ∃ k : ℕ, phaseConnected (vertexCoordinates X) ((r^2)^k) 1 2 ∧
      ¬ phaseConnected (vertexCoordinates X) ((r^2)^k) 1 0) :
    ∃ k : ℕ, phaseConnected (vertexCoordinates X) (r^k) 1 2 ∧
      ¬ phaseConnected (vertexCoordinates X) (r^k) 1 0 := by
  obtain ⟨k,hk,hk'⟩ := h
  refine ⟨2*k,?_,?_⟩ <;> simpa only [pow_mul] using ‹_›

end V18Geometry

section V18Collapse
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
variable {D : ℕ}

/-- The spectator and the first endpoint retain their positions.
Only the later endpoint is identified with the first one. -/
def spectatorCollapse (X : PhaseConfig 3 D) : PhaseConfig 3 D :=
  fun d i => X d (if i=2 then 1 else i)

theorem spectator_collapse_face (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : A ≠ 0) (p : Fin 3 → Fin 3) (hp : ∀ i,p i ≤ i) (b : Fin 3 → ℕ)
    (X : PhaseConfig 3 D) (hX : X ∈ phasePhysicalChart r L p b)
    (hB : spectatorPair ∈ persistentForest p b (Finset.univ.sup b)) :
    forestParameterMap p hp (persistentForest p b (Finset.univ.sup b)) A
      (Function.update (forestParameterPoint p b (Finset.univ.sup b) r A X)
        (Sum.inl spectatorPair) 0) = spectatorCollapse X := by
  classical
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  let z := forestParameterPoint p b M r A X
  let z' := Function.update z (Sum.inl spectatorPair) 0
  let Y := forestParameterMap p hp F A z'
  have hcollapse : vertexCoordinates Y 1 = vertexCoordinates Y 2 := by
    have h := forest_parameter_map_face_block_collision r L hr hr1 p hp b X hX M
      spectatorPair hB A z' (by simp [z'])
    exact (block_collision_pairs_iff _ _).mp h 1 (by simp [spectatorPair]) 2 (by simp [spectatorPair])
  have hdisp : ∀ d (i : Fin 3), ¬ forestActs p spectatorPair i →
      phaseCoordinateDisplacement p Y d i = phaseCoordinateDisplacement p X d i := by
    intro d i hi
    have hz : ∀ C : Finset (Fin 3), C ≠ spectatorPair →
        z' (Sum.inl C) = z (Sum.inl C) := by
      intro C hC
      exact Function.update_of_ne (fun he => hC (Sum.inl.inj he)) _ _
    have hs : forestScaleFactor p F (fun C => z' (Sum.inl C)) i =
        forestScaleFactor p F (fun C => z (Sum.inl C)) i := by
      unfold forestScaleFactor
      apply Finset.prod_congr rfl
      intro C hC
      by_cases he : C=spectatorPair
      · subst C
        simp [hi]
      · simp only [hz C he]
    have hnorm : A*(2*z' (Sum.inr (d,i))-1) = forestNormalizedCoordinates p b r X d i := by
      rw [show z' (Sum.inr (d,i)) = z (Sum.inr (d,i)) from Function.update_of_ne (by simp) _ _]
      exact forest_parameter_normalization_decode p b M r A hA X d i
    change phaseCoordinateDisplacement p
      (forestApply p hp F (fun C => z' (Sum.inl C)) (fun d i => A*(2*z' (Sum.inr (d,i))-1))) d i = _
    rw [forest_apply_exact_parent_coordinates,hs,hnorm]
    change forestScaleFactor p F (fun C => r^(forestLifetime p b M C)) i *
      forestNormalizedCoordinates p b r X d i = _
    rw [forest_scale_factor_at_lifetimes r L hr hr1 p b X hX M
      (fun j => Finset.le_sup (Finset.mem_univ j)) i]
    unfold forestNormalizedCoordinates
    field_simp [(pow_pos hr (b i)).ne']
  have hp0 : p 0=0 := Fin.le_zero_iff.mp (hp 0)
  have h0 : ∀ d,Y d 0=X d 0 := by
    intro d
    have h := hdisp d 0 (by simp [forestActs,spectatorPair])
    simpa [phaseCoordinateDisplacement,parentDisplacement,hp0] using h
  have h1 : ∀ d,Y d 1=X d 1 := by
    intro d
    have hp1 : p 1=0 ∨ p 1=1 := by
      have h : (p 1).val ≤ 1 := hp 1
      interval_cases hval : (p 1).val <;> (first | exact Or.inl (Fin.ext hval) | exact Or.inr (Fin.ext hval) | omega)
    rcases hp1 with hp1|hp1
    · have h := hdisp d 1 (by simp [forestActs,spectatorPair,hp1])
      simp [phaseCoordinateDisplacement,parentDisplacement,hp1] at h
      rw [h0] at h
      linarith
    · have h := hdisp d 1 (by simp [forestActs,hp1])
      simpa [phaseCoordinateDisplacement,parentDisplacement,hp1] using h
  change Y = spectatorCollapse X
  funext d i
  fin_cases i
  · exact h0 d
  · exact h1 d
  · exact (congrFun hcollapse d).symm.trans (h1 d)

noncomputable def spectatorCut (r : ℝ) (X : PhaseConfig 3 D) (f : PhaseConfig 3 D → ℝ) : ℝ := by
  classical
  exact if (∃ k : ℕ, phaseConnected (vertexCoordinates X) (r^k) 1 2 ∧
    ¬ phaseConnected (vertexCoordinates X) (r^k) 1 0) then f (spectatorCollapse X) else 0

/-- Exact value of the real forest correction, including the case where
the only positive-gain block does not occur on the sampled scale grid. -/
theorem spectator_actual_corrected_test (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin 3 → Fin 3) (b : Fin 3 → ℕ)
    (X : PhaseConfig 3 D) (hX : X ∈ phasePhysicalChart r L p b)
    (f : PhaseConfig 3 D → ℝ) :
    forestCorrectedTest p b r A spectatorGain f X =
      f X - spectatorCut r X f := by
  classical
  have hv : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
  have hi := phase_vertex_chart_injective r L hr.le p b _ hv
  obtain ⟨_,hparent⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hv hi
  have hp : ∀ i,p i ≤ i := fun i => by rw [← hparent i]; exact phase_parent_le _ hi r hr hr1 i
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  let z := forestParameterPoint p b M r A X
  have hrec := forest_pullback_reconstructs_original r L A hr hr1 hA p hp b X hX M
    (fun i => Finset.le_sup (Finset.mem_univ _)) f
  unfold forestCorrectedTest
  rw [dif_pos hp]
  change rectForestRemainder (physicalForestStages F spectatorGain) (forestPullback p hp F A f) z = _
  unfold spectatorCut
  rw [spectator_stages_exact, ← spectator_pair_present_iff r L hr hr1 p b X hX]
  by_cases h : spectatorPair ∈ F
  · rw [if_pos h,if_pos h]
    simp only [rectForestRemainder,rectRemainder,rectJet,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
      Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul,rectPartialN]
    rw [hrec]
    congr 1
    exact congrArg f (spectator_collapse_face r L A hr hr1 hA.ne' p hp b X hX h)
  · rw [if_neg h,if_neg h,rectForestRemainder,sub_zero]
    exact hrec

end V18Collapse

section V18Shell
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

/-- An isolated set cannot be crossed by any threshold walk. -/
theorem phase_connected_invariant {P V : Type*} [MetricSpace P] (x : V → P)
    (r : ℝ) (S : Set V)
    (hS : ∀ i j, i ∈ S → dist (x i) (x j) ≤ r → j ∈ S)
    {i j : V} (hc : phaseConnected x r i j) (hi : i ∈ S) : j ∈ S := by
  have hw : ∀ {u v : V}, (collisionGraph x r).Walk u v → u ∈ S → v ∈ S := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v w hav p ih => exact fun hu => ih (hS u v hu hav.2)
  exact hc.elim (fun p => hw p hi)

/-- Open shell: on the fine grid the pair is isolated at depth one;
on the coarse grid the three vertices merge at depth zero and are all
separate from depth one onward. All three labeled distances are used. -/
def spectatorShell (X : PhaseConfig 3 4) : Prop :=
  (1/64:ℝ) < dist (vertexCoordinates X 1) (vertexCoordinates X 2) ∧
  dist (vertexCoordinates X 1) (vertexCoordinates X 2) < 1/8 ∧
  (1/8:ℝ) < dist (vertexCoordinates X 1) (vertexCoordinates X 0) ∧
  (1/8:ℝ) < dist (vertexCoordinates X 2) (vertexCoordinates X 0) ∧
  dist (vertexCoordinates X 1) (vertexCoordinates X 0) < 1

theorem spectator_shell_regular (X : PhaseConfig 3 4) (h : spectatorShell X) :
    X ∈ phaseRegularLocus 3 4 := by
  change Function.Injective (vertexCoordinates X)
  intro i j he
  rcases h with ⟨h12,_,h10,h20,_⟩
  have hn12 : vertexCoordinates X 1 ≠ vertexCoordinates X 2 := by
    intro h; rw [h,dist_self] at h12; norm_num at h12
  have hn10 : vertexCoordinates X 1 ≠ vertexCoordinates X 0 := by
    intro h; rw [h,dist_self] at h10; norm_num at h10
  have hn20 : vertexCoordinates X 2 ≠ vertexCoordinates X 0 := by
    intro h; rw [h,dist_self] at h20; norm_num at h20
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hn12 he).elim
    | exact (hn12 he.symm).elim
    | exact (hn10 he).elim
    | exact (hn10 he.symm).elim
    | exact (hn20 he).elim
    | exact (hn20 he.symm).elim

theorem spectator_shell_fine_not_coarse (X : PhaseConfig 3 4) (h : spectatorShell X) :
    (∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 2 ∧
      ¬ phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 0) ∧
    ¬ (∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 2 ∧
      ¬ phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 0) := by
  rcases h with ⟨h12,h12',h10,h20,h10'⟩
  constructor
  · refine ⟨1,phase_connected_of_dist_le _ _ (by simpa using h12'.le),?_⟩
    intro hc
    have hs : ∀ i j : Fin 3, i ≠ 0 →
        dist (vertexCoordinates X i) (vertexCoordinates X j) ≤ (1/8:ℝ)^1 → j ≠ 0 := by
      intro i j hi hd hj
      subst j
      fin_cases i
      · exact hi rfl
      · norm_num at hd; linarith
      · norm_num at hd; linarith
    have h := phase_connected_invariant (vertexCoordinates X) _ {i | i ≠ 0} hs hc (by decide)
    exact h rfl
  · rintro ⟨k,hc,hn⟩
    by_cases hk : k=0
    · subst k
      exact hn (phase_connected_of_dist_le _ _ (by simpa using h10'.le))
    · have hr : (1/64:ℝ)^k ≤ 1/64 := by
        simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/64:ℝ))
          (by norm_num : (1/64:ℝ) ≤ 1) (show 1 ≤ k by omega)
      have hs : ∀ i j : Fin 3, i ∈ ({1} : Set (Fin 3)) →
          dist (vertexCoordinates X i) (vertexCoordinates X j) ≤ (1/64:ℝ)^k →
          j ∈ ({1} : Set (Fin 3)) := by
        intro i j hi hd
        have hi' : i=1 := hi
        subst i
        fin_cases j
        · have hh : dist (vertexCoordinates X 1) (vertexCoordinates X 0) ≤ 1/64 := hd.trans hr
          exfalso
          linarith
        · exact rfl
        · have hh : dist (vertexCoordinates X 1) (vertexCoordinates X 2) ≤ 1/64 := hd.trans hr
          exfalso
          linarith
      have he := phase_connected_invariant (vertexCoordinates X) _ {1} hs hc (by rfl)
      exact (by decide : (2:Fin 3) ∉ ({1} : Set (Fin 3))) he

theorem spectator_shell_open : IsOpen {X | spectatorShell X} := by
  have hc : ∀ i j : Fin 3, Continuous (fun X : PhaseConfig 3 4 =>
      dist (vertexCoordinates X i) (vertexCoordinates X j)) := by
    intro i j
    unfold vertexCoordinates
    fun_prop
  change IsOpen ({X | (1/64:ℝ) < dist (vertexCoordinates X 1) (vertexCoordinates X 2)} ∩
    ({X | dist (vertexCoordinates X 1) (vertexCoordinates X 2) < 1/8} ∩
      ({X | (1/8:ℝ) < dist (vertexCoordinates X 1) (vertexCoordinates X 0)} ∩
        ({X | (1/8:ℝ) < dist (vertexCoordinates X 2) (vertexCoordinates X 0)} ∩
          {X | dist (vertexCoordinates X 1) (vertexCoordinates X 0) < 1}))))
  exact (isOpen_lt continuous_const (hc 1 2)).inter
    ((isOpen_lt (hc 1 2) continuous_const).inter ((isOpen_lt continuous_const (hc 1 0)).inter
      ((isOpen_lt continuous_const (hc 2 0)).inter (isOpen_lt (hc 1 0) continuous_const))))

/-- A rational witness inside the open shell; the other coordinates are
kept, and the norm is the original phase-machine sup metric. -/
noncomputable def spectatorWitness : PhaseConfig 3 4 := fun d i =>
  if d = 0 then if i=0 then 1/2 else if i=1 then 0 else 1/16 else 0

theorem spectator_witness_shell : spectatorShell spectatorWitness := by
  have hd (i j : Fin 3) :
      dist (vertexCoordinates spectatorWitness i) (vertexCoordinates spectatorWitness j) =
        |spectatorWitness 0 i - spectatorWitness 0 j| := by
    apply le_antisymm
    · apply (dist_pi_le_iff (abs_nonneg _)).mpr
      intro d
      fin_cases d <;> simp [vertexCoordinates,spectatorWitness,Real.dist_eq]
    · exact (show |spectatorWitness 0 i - spectatorWitness 0 j| =
        dist (vertexCoordinates spectatorWitness i 0) (vertexCoordinates spectatorWitness j 0) by rfl).le.trans
          (dist_le_pi_dist _ _ 0)
  unfold spectatorShell
  simp only [hd]
  norm_num [spectatorWitness]

end V18Shell

section V18Integral
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

noncomputable def spectatorKernel (X : PhaseConfig 3 4) : ℝ :=
  phaseGraphKernel (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
    (fun _ => 0) (fun _ => []) X

theorem spectator_kernel_positive (X : PhaseConfig 3 4)
    (hX : X ∈ phaseRegularLocus 3 4) : 0 < spectatorKernel X := by
  have hne : phaseEuclideanDisplacement X 1 2 ≠ 0 := by
    intro he
    apply (by decide : (1:Fin 3) ≠ 2)
    apply hX
    have hh := phase_euclidean_dominates X 1 2
    rw [he,norm_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  unfold spectatorKernel phaseGraphKernel
  simp only [mixedDerivative, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [spatial_heat_kernel_identity 0 _ hne, heat_radial_massless]
  positivity

noncomputable def spectatorIntegrand (r : ℝ) (f : FullTests (PhaseConfig 3 4))
    (X : PhaseConfig 3 4) : ℝ :=
  (phaseRegularLocus 3 4).indicator
    (fun Y => spectatorKernel Y * (f Y - spectatorCut r Y f)) X

/-- Integrate the exact original chart integrands without splitting
the singular raw/Taylor terms into separately divergent integrals. -/
theorem spectator_actual_integral (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (T : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) q T)
    (f : FullTests (PhaseConfig 3 4)) :
    Integrable (spectatorIntegrand (q^3) f) ∧ T f = ∫ X,spectatorIntegrand (q^3) f X := by
  classical
  let r := q^3
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  obtain ⟨L0,hL0,hb0⟩ := phase_compact_vertex_bound _ f.hasCompactSupport
  let L := L0+3
  let A := max 1 (max L ((3:ℝ)/r))
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAb : max L ((3:ℝ)/r) ≤ A := le_max_right _ _
  have hb : ∀ X ∈ tsupport f,∀ i,‖vertexCoordinates X i‖ ≤ L := by
    intro X hX i
    exact (hb0 X hX i).trans (by dsimp [L]; linarith)
  let S : PhaseCode 3 → Set (PhaseConfig 3 4) := fun a => phasePhysicalChart r L a.1 a.2
  let U := ⋃ a, S a
  let H := spectatorIntegrand r f
  let R (a : PhaseCode 3) (X : PhaseConfig 3 4) :=
    spectatorKernel X * forestCorrectedTest a.1 a.2 r A spectatorGain f X
  have hNL : ∀ i ∈ (Finset.univ : Finset (Fin 2)),(1:Fin 3) ≠ 2 := by decide
  have hm : ∀ a, MeasurableSet (S a) := fun a => phase_physical_chart_measurable r L a.1 a.2
  have hd : Pairwise (Disjoint on S) := fun a b hab =>
    phase_physical_charts_disjoint r L hr hr1 a.1 b.1 a.2 b.2 hab
  have hpt : ∀ a X,X ∈ S a → R a X = H X := by
    intro a X hX
    have hv : vertexCoordinates X ∈ phaseVertexChart r L a.1 a.2 := hX
    have hreg : X ∈ phaseRegularLocus 3 4 := phase_vertex_chart_injective r L hr.le a.1 a.2 _ hv
    change spectatorKernel X * forestCorrectedTest a.1 a.2 r A spectatorGain f X =
      spectatorIntegrand r f X
    rw [spectator_actual_corrected_test r L A hr hr1 hA a.1 a.2 X hX]
    simp [spectatorIntegrand,hreg]
  have hi : ∀ a, IntegrableOn H (S a) := by
    intro a
    have h := corrected_chart_integrable (Finset.univ : Finset (Fin 2)) (fun _ => (1:Fin 3))
      (fun _ => 2) (fun _ => 0) (fun _ => ([] : List (EuclideanSpace ℝ (Fin 4)))) r L A
      hr hr1 hL hA hAb hNL f f.contDiff a
    change IntegrableOn (R a) (S a) at h
    exact h.congr (by filter_upwards [ae_restrict_mem (hm a)] with X hX; exact hpt a X hX)
  have hsum := forest_corrected_graph_chart_L1_series (Finset.univ : Finset (Fin 2))
    (fun _ => (1:Fin 3)) (fun _ => 2) (fun _ => 0)
    (fun _ => ([] : List (EuclideanSpace ℝ (Fin 4)))) q L A hq hq1 (by decide) hL hA hAb hNL f f.contDiff
  change Summable (fun a => ∫ X in S a, ‖R a X‖) at hsum
  have he : ∀ a,(∫ X in S a, ‖R a X‖) = ∫ X in S a, ‖H X‖ :=
    fun a => setIntegral_congr_fun (hm a) (fun X hX => congrArg norm (hpt a X hX))
  simp_rw [he] at hsum
  have hU := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have hcompl : ∀ X ∉ U,H X=0 := by
    intro X hx
    by_cases hreg : X ∈ phaseRegularLocus 3 4
    · by_contra h
      have hn : f X - spectatorCut r X f ≠ 0 := by
        intro hz
        exact h (by simp [H,spectatorIntegrand,hreg,hz])
      have hbound : ∀ i,‖vertexCoordinates X i‖ ≤ L := by
        by_cases hf : f X=0
        · have hc : spectatorCut r X f ≠ 0 := by simpa [hf] using hn
          unfold spectatorCut at hc
          split at hc
          next hh =>
            have hB := hb0 (spectatorCollapse X) (subset_tsupport _ hc)
            obtain ⟨k,h12,_⟩ := hh
            have hdist := phase_cluster_diameter (vertexCoordinates X) (r^k) (pow_nonneg hr.le _) h12
            have hdist' : dist (vertexCoordinates X 2) (vertexCoordinates X 1) ≤ 3 := by
              rw [dist_comm]
              exact hdist.trans (by simp; nlinarith [pow_le_one₀ hr.le hr1.le (n := k)])
            intro i
            fin_cases i
            · exact (hB 0).trans (by dsimp [L]; linarith)
            · exact (hB 1).trans (by dsimp [L]; linarith)
            · calc
                ‖vertexCoordinates X 2‖ ≤ dist (vertexCoordinates X 2) (vertexCoordinates X 1) +
                    ‖vertexCoordinates X 1‖ := by
                      simpa only [dist_zero_right] using dist_triangle (vertexCoordinates X 2) (vertexCoordinates X 1) 0
                _ ≤ L := by have h1 : ‖vertexCoordinates X 1‖ ≤ L0 := hB 1; have hh := add_le_add hdist' h1; change _ ≤ L0+3; linarith
          next hh => exact (hc rfl).elim
        · exact hb X (subset_tsupport _ hf)
      obtain ⟨p,b,_,hX⟩ := phase_physical_chart_cover X hreg r L hr hr1 hbound
      exact hx (Set.mem_iUnion.mpr ⟨(p,b),hX⟩)
    · simp [H,spectatorIntegrand,hreg]
  have hInd : U.indicator H = H := by
    funext X
    by_cases hX : X ∈ U
    · exact indicator_of_mem hX _
    · rw [indicator_of_notMem hX,hcompl X hX]
  have hglobal : Integrable H := by
    rw [← hInd]
    exact (integrable_indicator_iff (MeasurableSet.iUnion hm)).mpr hU
  refine ⟨hglobal,?_⟩
  refine (hT f L A hL hA hAb hb).trans ?_
  have hev : ∀ a, correctedChartIntegral (Finset.univ : Finset (Fin 2))
      (fun _ => (1:Fin 3)) (fun _ => 2) (fun _ => 0) (fun _ => []) r L A f a =
        ∫ X in S a,H X := fun a => setIntegral_congr_fun (hm a) (hpt a)
  change (∑' a, correctedChartIntegral (Finset.univ : Finset (Fin 2))
      (fun _ => (1:Fin 3)) (fun _ => 2) (fun _ => 0) (fun _ => []) r L A f a) = ∫ X,H X
  simp_rw [hev]
  rw [← integral_iUnion hm hd hU,← integral_indicator (MeasurableSet.iUnion hm),hInd]

end V18Integral

section V18Positive
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

/-- The coarser phase grid can only omit a pair stage of the finer
grid, not introduce another one. Difference of the actual integrands
has a definite sign for a nonnegative test. -/
theorem spectator_integrand_monotone (f : FullTests (PhaseConfig 3 4))
    (hf : ∀ X, 0 ≤ f X) (X : PhaseConfig 3 4) :
    0 ≤ spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X := by
  classical
  by_cases hreg : X ∈ phaseRegularLocus 3 4
  · have hK := spectator_kernel_positive X hreg
    have hincl : (∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 0) →
        ∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 2 ∧
          ¬ phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 0 := by
      intro h
      have H := spectator_sampled_pair_nested X (1/8) (by convert h using 1 <;> norm_num)
      exact H
    simp only [spectatorIntegrand,indicator_of_mem hreg,spectatorCut]
    split <;> split <;> rename_i h1 h2
    · linarith
    · exact (h2 (hincl h1)).elim
    · have he : spectatorKernel X * (f X-0) -
          spectatorKernel X * (f X-f (spectatorCollapse X)) =
          spectatorKernel X*f (spectatorCollapse X) := by ring
      rw [he]
      exact mul_nonneg hK.le (hf _)
    · linarith
  · simp [spectatorIntegrand,hreg]

theorem spectator_integrand_strict_on_shell (f : FullTests (PhaseConfig 3 4))
    (X : PhaseConfig 3 4) (hX : spectatorShell X)
    (hf : 0 < f (spectatorCollapse X)) :
    0 < spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X := by
  classical
  have hreg := spectator_shell_regular X hX
  obtain ⟨hfine,hcoarse⟩ := spectator_shell_fine_not_coarse X hX
  simp only [spectatorIntegrand,indicator_of_mem hreg,spectatorCut,if_neg hcoarse,if_pos hfine]
  have he : spectatorKernel X*(f X-0)-spectatorKernel X*(f X-f (spectatorCollapse X)) =
      spectatorKernel X*f (spectatorCollapse X) := by ring
  rw [he]
  exact mul_pos (spectator_kernel_positive X hreg) hf

theorem spectator_collapse_continuous : Continuous (spectatorCollapse (D := 4)) := by
  unfold spectatorCollapse
  fun_prop

/-- Both actual convergent chart prescriptions are evaluated on the
same test. Their difference is genuinely positive, not an artefact of
subtracting two divergent integrals. -/
theorem spectator_actual_phase_ratio_strict
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) (1/2) U)
    (f : FullTests (PhaseConfig 3 4)) (hf : ∀ X,0 ≤ f X)
    (hpos : 0 < f (spectatorCollapse spectatorWitness)) : U f < T f := by
  have hTc := spectator_actual_integral (1/4) (by norm_num) (by norm_num) T hT f
  have hUc := spectator_actual_integral (1/2) (by norm_num) (by norm_num) U hU f
  norm_num at hTc hUc
  let H : PhaseConfig 3 4 → ℝ := fun X => spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X
  let S : Set (PhaseConfig 3 4) := {X | spectatorShell X} ∩ {X | 0 < f (spectatorCollapse X)}
  have hS : IsOpen S := spectator_shell_open.inter (isOpen_lt continuous_const
    (f.contDiff.continuous.comp spectator_collapse_continuous))
  have hSnon : S.Nonempty := ⟨spectatorWitness,spectator_witness_shell,hpos⟩
  have hSsub : S ⊆ Function.support H := by
    intro X hX
    exact (spectator_integrand_strict_on_shell f X hX.1 hX.2).ne'
  have hm : 0 < volume (Function.support H) :=
    (hS.measure_pos volume hSnon).trans_le (measure_mono hSsub)
  have hHi : Integrable H := hTc.1.sub hUc.1
  have hHp : 0 < ∫ X,H X := (integral_pos_iff_support_of_nonneg
    (fun X => spectator_integrand_monotone f hf X) hHi).mpr hm
  have he : ∫ X,H X = T f - U f := by
    change ∫ X, (spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X) = _
    rw [integral_sub hTc.1 hUc.1,← hTc.2,← hUc.2]
  rw [he] at hHp
  linarith

end V18Positive

section V18Final
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

abbrev spectatorLeftEdges : Finset (Fin 0) := ∅
abbrev spectatorRightEdges : Finset (Fin 2) := Finset.univ
abbrev spectatorLeftEndpoint : Fin 0 → Fin 1 := Fin.elim0
abbrev spectatorRightSrc : Fin 2 → Fin 2 := fun _ => 0
abbrev spectatorRightDst : Fin 2 → Fin 2 := fun _ => 1

/-- No edge is discarded by the relabeling: the two original right
edge occurrences are exactly the two combined internal occurrences. -/
theorem spectator_combined_gain_eq :
    componentRequiredGain (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 2) 4 = spectatorGain := by
  funext B
  unfold componentRequiredGain spectatorGain
  have hsrc : (Fin.natAdd 1 (0:Fin 2)) = (1:Fin 3) := rfl
  have hdst : (Fin.natAdd 1 (1:Fin 2)) = (2:Fin 3) := rfl
  have he : componentEdgeWeight (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 2) B =
      componentEdgeWeight (Finset.univ : Finset (Fin 2)) (fun _ => (1:Fin 3)) (fun _ => 2)
        (fun _ => 2) B := by
    unfold componentEdgeWeight
    rw [combined_block_internal_edges,Finset.sum_disjSum]
    simp [blockInternalEdges,block_right_mem,hsrc,hdst]
  rw [he]
  rfl

theorem spectator_combined_kernel_eq (X : PhaseConfig 3 4) :
    phaseGraphKernel (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) X = spectatorKernel X := by
  unfold spectatorKernel
  simp only [phaseGraphKernel]
  rw [Finset.prod_disjSum]
  simp [combinedEndpoint]
  rw [pow_two]
  rfl

theorem spectator_combined_prescription_eq (q : ℝ) (V : FullDists (PhaseConfig 3 4)) :
    forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) q V ↔
    forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) q V := by
  have he (r L A : ℝ) (f : FullTests (PhaseConfig 3 4)) (a : PhaseCode 3) :
    correctedChartIntegral (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) r L A f a =
    correctedChartIntegral (Finset.univ : Finset (Fin 2)) (fun _ => (1:Fin 3)) (fun _ => 2)
      (fun _ => 0) (fun _ => []) r L A f a := by
    unfold correctedChartIntegral
    simp only [List.length_nil,zero_add]
    rw [spectator_combined_gain_eq]
    simp_rw [spectator_combined_kernel_eq]
    rfl
  constructor <;> intro h f L A hL hA hAb hb
  · exact (h f L A hL hA hAb hb).trans (tsum_congr (he _ _ _ f))
  · exact (h f L A hL hA hAb hb).trans (tsum_congr (fun a => (he _ _ _ f a).symm))

noncomputable def spectatorScalarBump (x : ℝ) : ContDiffBump x :=
  ⟨1,2,by norm_num,by norm_num⟩

/-- Product of real one-coordinate smooth bumps; no existence of a
norm-radial smooth bump in the configuration sup norm is required. -/
noncomputable def spectatorBumpTest {n D : ℕ} (x : PhaseConfig n D) : FullTests (PhaseConfig n D) where
  toFun := fun Y => ∏ d : Fin D, ∏ i : Fin n, spectatorScalarBump (x d i) (Y d i)
  contDiff' := by
    apply contDiff_prod
    intro d hd
    apply contDiff_prod
    intro i hi
    exact (spectatorScalarBump (x d i)).contDiff.comp (by fun_prop)
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 2)
    intro Y hY
    change (∏ d : Fin D, ∏ i : Fin n, spectatorScalarBump (x d i) (Y d i)) ≠ 0 at hY
    rw [Metric.mem_closedBall]
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro d
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    by_contra hn
    have hz := (spectatorScalarBump (x d i)).zero_of_le_dist (show 2 ≤ dist (Y d i) (x d i) from le_of_lt (lt_of_not_ge hn))
    exact hY (Finset.prod_eq_zero (Finset.mem_univ d)
      (Finset.prod_eq_zero (Finset.mem_univ i) hz))
  tsupport_subset' := subset_univ _

theorem spectator_bump_nonnegative {n D : ℕ} (x y : PhaseConfig n D) :
    0 ≤ spectatorBumpTest x y := by
  change 0 ≤ ∏ d : Fin D, ∏ i : Fin n, spectatorScalarBump (x d i) (y d i)
  exact Finset.prod_nonneg (fun d _ => Finset.prod_nonneg (fun i _ => (spectatorScalarBump (x d i)).nonneg))

theorem spectator_bump_center {n D : ℕ} (x : PhaseConfig n D) :
    spectatorBumpTest x x = 1 := by
  change (∏ d : Fin D, ∏ i : Fin n, spectatorScalarBump (x d i) (x d i)) = 1
  have he (t : ℝ) : spectatorScalarBump t t=1 :=
    (spectatorScalarBump t).one_of_mem_closedBall (by simp [spectatorScalarBump])
  simp [he]

/-- A pair of actual compact tests, not constant or noncompact formal
inputs. They evaluate to one on the collapsed witness. -/
noncomputable def spectatorLeftTest : FullTests (PhaseConfig 1 4) :=
  spectatorBumpTest (phaseLeft 1 2 4 (spectatorCollapse spectatorWitness))
noncomputable def spectatorRightTest : FullTests (PhaseConfig 2 4) :=
  spectatorBumpTest (phaseRight 1 2 4 (spectatorCollapse spectatorWitness))

theorem spectator_product_nonnegative (X : PhaseConfig 3 4) :
    0 ≤ phaseProductTest spectatorLeftTest spectatorRightTest X := by
  rw [phase_product_test_apply]
  exact mul_nonneg (spectator_bump_nonnegative _ _) (spectator_bump_nonnegative _ _)

theorem spectator_product_collapsed_witness :
    phaseProductTest spectatorLeftTest spectatorRightTest (spectatorCollapse spectatorWitness) = 1 := by
  rw [phase_product_test_apply]
  unfold spectatorLeftTest spectatorRightTest
  rw [spectator_bump_center,spectator_bump_center,one_mul]

/-- The concrete separate graphs satisfy the original four-dimensional
vertex budget with zero external and derivative allocations. -/
theorem spectator_budgets :
    dimensionFourVertexBudget spectatorLeftEdges spectatorLeftEndpoint spectatorLeftEndpoint
      (fun _ => 0) (fun _ => 0) ∧
    dimensionFourVertexBudget spectatorRightEdges spectatorRightSrc spectatorRightDst
      (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro v
    simp [labeledIncidence]
  · intro v
    fin_cases v <;> norm_num [labeledIncidence,Finset.sum_const]

/-- Two actual combined-graph prescriptions differ strictly on a single
fixed product test. Consequently no fixed pair of independent amplitudes
can factorize both, irrespective of the choice of the independent
prescriptions. -/
theorem spectator_actual_combined_nonfactorization
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/2) U) :
    U (phaseProductTest spectatorLeftTest spectatorRightTest) <
      T (phaseProductTest spectatorLeftTest spectatorRightTest) ∧
    ∀ (A : FullDists (PhaseConfig 1 4)) (B : FullDists (PhaseConfig 2 4)),
      ¬ (T (phaseProductTest spectatorLeftTest spectatorRightTest) =
        A spectatorLeftTest * B spectatorRightTest ∧
        U (phaseProductTest spectatorLeftTest spectatorRightTest) =
        A spectatorLeftTest * B spectatorRightTest) := by
  have ht := (spectator_combined_prescription_eq (1/4) T).mp hT
  have hu := (spectator_combined_prescription_eq (1/2) U).mp hU
  have hs := spectator_actual_phase_ratio_strict T U ht hu _ spectator_product_nonnegative
    (by rw [spectator_product_collapsed_witness]; norm_num)
  refine ⟨hs,?_⟩
  rintro A B ⟨ha,hb⟩
  rw [ha,hb] at hs
  exact (lt_irrefl _) hs

/-- The counterexample prescriptions themselves exist by the earlier
all-order extension theorem. No extra existence or normalization axiom
is introduced. -/
theorem spectator_counterexample_exists :
    ∃ (T U : FullDists (PhaseConfig 3 4)),
      forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
        (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
        (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
        (fun _ => 0) (fun _ => []) (1/4) T ∧
      forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
        (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
        (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
        (fun _ => 0) (fun _ => []) (1/2) U ∧
      ∀ (A : FullDists (PhaseConfig 1 4)) (B : FullDists (PhaseConfig 2 4)),
        combinedFactorizationDefect A B T spectatorLeftTest spectatorRightTest ≠ 0 ∨
        combinedFactorizationDefect A B U spectatorLeftTest spectatorRightTest ≠ 0 := by
  have hNL : ∀ i ∈ (Finset.univ : Finset (Fin 2)),(1:Fin 3) ≠ 2 := by decide
  obtain ⟨T,hT,_⟩ := forest_global_renormalized_distribution (Ω := (⊤ : Opens (PhaseConfig 3 4)))
    (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => [])
    (1/4) (by norm_num) (by norm_num) (by decide) hNL
  obtain ⟨U,hU,_⟩ := forest_global_renormalized_distribution (Ω := (⊤ : Opens (PhaseConfig 3 4)))
    (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => [])
    (1/2) (by norm_num) (by norm_num) (by decide) hNL
  have hTc := (spectator_combined_prescription_eq (1/4) T).mpr
    (fun f L A hL hA hAb hb => (hT f L A hL hA hAb hb).2)
  have hUc := (spectator_combined_prescription_eq (1/2) U).mpr
    (fun f L A hL hA hAb hb => (hU f L A hL hA hAb hb).2)
  refine ⟨T,U,hTc,hUc,?_⟩
  intro A B
  by_contra h
  have ht := not_not.mp (not_or.mp h).1
  have hu := not_not.mp (not_or.mp h).2
  change T (phaseProductTest spectatorLeftTest spectatorRightTest) - A spectatorLeftTest * B spectatorRightTest = 0 at ht
  change U (phaseProductTest spectatorLeftTest spectatorRightTest) - A spectatorLeftTest * B spectatorRightTest = 0 at hu
  rw [sub_eq_zero] at ht hu
  exact (spectator_actual_combined_nonfactorization T U hTc hUc).2 A B ⟨ht,hu⟩

end V18Final

section V18Ledger
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

/-- The precise non-cancelling region. Every sampled pair stage of the
coarse grid is also on the fine grid. The difference is a geometric
shell contribution, not a missing edge in the graph. -/
def spectatorUnmatchedRegion : Set (PhaseConfig 3 4) :=
  {X | X ∈ phaseRegularLocus 3 4 ∧
    (∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 0) ∧
    ¬ (∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 0)}

theorem spectator_unmatched_measurable : MeasurableSet spectatorUnmatchedRegion := by
  have hm (r : ℝ) (i j : Fin 3) :
      MeasurableSet {X : PhaseConfig 3 4 | phaseConnected (vertexCoordinates X) r i j} := by
    exact (phase_connected_closed r i j).measurableSet.preimage
      (by unfold vertexCoordinates; fun_prop)
  have hs (r : ℝ) : MeasurableSet {X : PhaseConfig 3 4 |
      ∃ k : ℕ, phaseConnected (vertexCoordinates X) (r^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) (r^k) 1 0} := by
    have he : {X : PhaseConfig 3 4 |
      ∃ k : ℕ, phaseConnected (vertexCoordinates X) (r^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) (r^k) 1 0} =
      ⋃ k : ℕ, {X | phaseConnected (vertexCoordinates X) (r^k) 1 2} ∩
        {X | phaseConnected (vertexCoordinates X) (r^k) 1 0}ᶜ := by
      ext X; simp
    rw [he]
    exact MeasurableSet.iUnion (fun k => (hm (r^k) 1 2).inter (hm (r^k) 1 0).compl)
  exact (phase_regular_locus_open 3 4).measurableSet.inter ((hs (1/8)).inter (hs (1/64)).compl)

theorem spectator_unmatched_integrand_exact (f : FullTests (PhaseConfig 3 4)) (X : PhaseConfig 3 4) :
    spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X =
    spectatorUnmatchedRegion.indicator (fun Y => spectatorKernel Y * f (spectatorCollapse Y)) X := by
  classical
  by_cases hreg : X ∈ phaseRegularLocus 3 4
  · have hincl : (∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 2 ∧
        ¬ phaseConnected (vertexCoordinates X) ((1/64:ℝ)^k) 1 0) →
        ∃ k : ℕ, phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 2 ∧
          ¬ phaseConnected (vertexCoordinates X) ((1/8:ℝ)^k) 1 0 := by
      intro h
      exact spectator_sampled_pair_nested X (1/8) (by convert h using 1 <;> norm_num)
    simp only [spectatorIntegrand,indicator_of_mem hreg,spectatorCut]
    split <;> split <;> rename_i h1 h2
    · have hnot : X ∉ spectatorUnmatchedRegion := by
        intro hh; exact hh.2.2 h1
      rw [indicator_of_notMem hnot]; ring
    · exact (h2 (hincl h1)).elim
    · have hmem : X ∈ spectatorUnmatchedRegion := ⟨hreg,h2,h1⟩
      rw [indicator_of_mem hmem]; ring
    · have hnot : X ∉ spectatorUnmatchedRegion := by
        intro hh; exact h2 hh.2.1
      rw [indicator_of_notMem hnot]; ring
  · have hnot : X ∉ spectatorUnmatchedRegion := by
      intro hh; exact hreg hh.1
    simp [spectatorIntegrand,hreg,hnot]

/-- Exact retained finite counterterm between the actual combined
prescriptions. Its integral uses the same original kernel and only
the unmatched region of the existing scale ledger; not an added
renormalization constant, and not a separately divergent branch. -/
theorem spectator_unmatched_counterterm_exact
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/2) U)
    (f : FullTests (PhaseConfig 3 4)) :
    IntegrableOn (fun X => spectatorKernel X * f (spectatorCollapse X)) spectatorUnmatchedRegion ∧
      T f - U f = ∫ X in spectatorUnmatchedRegion,spectatorKernel X * f (spectatorCollapse X) := by
  have hTc := spectator_actual_integral (1/4) (by norm_num) (by norm_num) T
    ((spectator_combined_prescription_eq _ _).mp hT) f
  have hUc := spectator_actual_integral (1/2) (by norm_num) (by norm_num) U
    ((spectator_combined_prescription_eq _ _).mp hU) f
  norm_num at hTc hUc
  have he : (fun X => spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X) =
    spectatorUnmatchedRegion.indicator (fun X => spectatorKernel X * f (spectatorCollapse X)) :=
      funext (spectator_unmatched_integrand_exact f)
  have hi := hTc.1.sub hUc.1
  change Integrable (fun X => spectatorIntegrand (1/64) f X - spectatorIntegrand (1/8) f X) at hi
  rw [he] at hi
  refine ⟨(integrable_indicator_iff spectator_unmatched_measurable).mp hi,?_⟩
  rw [hTc.2,hUc.2,← integral_sub hTc.1 hUc.1,he,integral_indicator spectator_unmatched_measurable]

/-- The surviving discrepancy is an order-zero counterterm on the
original pair diagonal. Higher derivatives or new contributors are not
needed to explain this specific failure. -/
theorem spectator_unmatched_counterterm_value_local
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/2) U)
    (f : FullTests (PhaseConfig 3 4))
    (hf : ∀ X,vertexCoordinates X 1 = vertexCoordinates X 2 → f X=0) :
    (T-U) f = 0 := by
  have h := (spectator_unmatched_counterterm_exact T U hT hU f).2
  have hz : ∀ X, f (spectatorCollapse X)=0 := by
    intro X
    apply hf
    funext d
    rfl
  change T f - U f=0
  rw [h]
  simp [hz]

end V18Ledger


section V19Orientation

/-- False is CCW, true is CW. The inverse permutation is the opposite
direction. The eight positions are amplitude addresses, not chart scales. -/
def d4Shift (cw : Bool) : Fin 8 ≃ Fin 8 where
  toFun i := if cw then i + 1 else i - 1
  invFun i := if cw then i - 1 else i + 1
  left_inv := by
    cases cw <;> intro i <;> fin_cases i <;> decide
  right_inv := by
    cases cw <;> intro i <;> fin_cases i <;> decide

/-- Full signed unwrapped corridor count; it is not replaced by its residue. -/
def d4Unwrapped (cw : Bool) (n : ℕ) : ℤ :=
  if cw then (n : ℤ) else -(n : ℤ)

/-- Amplitude address for a completed corridor count. -/
def d4Address (z : ℤ) : Fin 8 :=
  ⟨(z % 8).toNat, by omega⟩

def d4Position (cw : Bool) (n : ℕ) : Fin 8 :=
  d4Address (d4Unwrapped cw n)

/-- Distinct phase and corridor positions on the alternating 16-address ring.
A corridor is indexed by its starting phase in the positive direction. -/
def d4PhaseSlot (i : Fin 8) : Fin 16 := ⟨2*i.val, by omega⟩
def d4CorridorSlot (i : Fin 8) : Fin 16 := ⟨2*i.val+1, by omega⟩

theorem d4_phase_corridor_distinct (i j : Fin 8) :
    d4PhaseSlot i ≠ d4CorridorSlot j := by
  intro h
  have hv := congrArg Fin.val h
  change 2*i.val = 2*j.val+1 at hv
  omega

theorem d4_slot_complete (k : Fin 16) :
    (∃ i : Fin 8, k = d4PhaseSlot i) ∨ (∃ i : Fin 8, k = d4CorridorSlot i) := by
  let i : Fin 8 := ⟨k.val/2, by omega⟩
  by_cases h : k.val % 2 = 0
  · left
    refine ⟨i, Fin.ext ?_⟩
    change k.val = 2*(k.val/2)
    omega
  · right
    refine ⟨i, Fin.ext ?_⟩
    change k.val = 2*(k.val/2)+1
    omega

theorem d4_shift_inverse (cw : Bool) (i : Fin 8) :
    d4Shift (!cw) (d4Shift cw i) = i := by
  cases cw <;> fin_cases i <;> decide

theorem d4_unwrapped_step (cw : Bool) (n : ℕ) :
    d4Unwrapped cw (n+1) = d4Unwrapped cw n + (if cw then 1 else -1) := by
  cases cw <;> simp [d4Unwrapped] <;> omega

theorem d4_unwrapped_injective (cw : Bool) : Function.Injective (d4Unwrapped cw) := by
  cases cw <;> intro n m h <;> simp [d4Unwrapped] at h <;> omega

theorem d4_position_lap (cw : Bool) (n : ℕ) :
    d4Position cw (n+8) = d4Position cw n := by
  apply Fin.ext
  cases cw <;> simp [d4Position,d4Address,d4Unwrapped] <;> omega

theorem d4_position_step (cw : Bool) (n : ℕ) :
    d4Position cw (n+1) = d4Shift cw (d4Position cw n) := by
  apply Fin.ext
  cases cw
  · change ((-(↑(n+1):ℤ)) % 8).toNat = ((8-1) + ((-(↑n:ℤ)) % 8).toNat) % 8
    omega
  · change (((↑(n+1):ℤ)) % 8).toNat = ((((↑n:ℤ)) % 8).toNat + 1) % 8
    omega

/-- Both oriented closed trips visit all eight distinct phases. -/
theorem d4_full_phase_coverage (cw : Bool) :
    Function.Bijective (fun i : Fin 8 => d4Position cw i.val) := by
  cases cw
  · constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    · intro i
      fin_cases i
      all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩ | exact ⟨4,by decide⟩ | exact ⟨5,by decide⟩ | exact ⟨6,by decide⟩ | exact ⟨7,by decide⟩
  · constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    · intro i
      fin_cases i
      all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩ | exact ⟨4,by decide⟩ | exact ⟨5,by decide⟩ | exact ⟨6,by decide⟩ | exact ⟨7,by decide⟩

/-- The canonical corridor crossed by the oriented trip. Reverse motion
crosses the same corridor from its opposite endpoint. -/
def d4Crossing (cw : Bool) (n : ℕ) : Fin 8 :=
  if cw then d4Position cw n else d4Position cw (n+1)

theorem d4_full_corridor_coverage (cw : Bool) :
    Function.Bijective (fun i : Fin 8 => d4Crossing cw i.val) := by
  cases cw
  · have h : (fun i : Fin 8 => d4Crossing false i.val) =
        fun i : Fin 8 => d4Shift false (d4Position false i.val) := by
      funext i
      exact d4_position_step false i.val
    rw [h]
    exact (d4Shift false).bijective.comp (d4_full_phase_coverage false)
  · exact d4_full_phase_coverage true

theorem d4_source_sink_passages :
    d4Position true 0 = 0 ∧ d4Position false 0 = 0 ∧
    d4Position true 2 = 2 ∧ d4Position false 2 = 6 ∧
    d4Position true 4 = 4 ∧ d4Position false 4 = 4 ∧
    d4Position true 8 = 0 ∧ d4Position false 8 = 0 := by
  decide

/-- The manuscript's signed displacement and normalized Pascal transfer.
Corridor values are never independent amplitude ports. -/
noncomputable def d4Corridor (cw : Bool) (a : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  a (d4Shift cw i) - a i

noncomputable def d4Transfer (cw : Bool) (a : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  (a i + a (d4Shift cw i))/2

noncomputable def d4Mass (a : Fin 8 → ℝ) : ℝ := ∑ i, a i
noncomputable def d4Energy (a : Fin 8 → ℝ) : ℝ := ∑ i, (a i)^2

theorem d4_reverse_corridor (cw : Bool) (a : Fin 8 → ℝ) (i : Fin 8) :
    d4Corridor (!cw) a (d4Shift cw i) = -d4Corridor cw a i := by
  unfold d4Corridor
  rw [d4_shift_inverse]
  ring

theorem d4_corridor_sum_zero (cw : Bool) (a : Fin 8 → ℝ) :
    d4Mass (d4Corridor cw a) = 0 := by
  simp only [d4Mass,d4Corridor,Finset.sum_sub_distrib,Equiv.sum_comp,sub_self]

theorem d4_transfer_mass (cw : Bool) (a : Fin 8 → ℝ) :
    d4Mass (d4Transfer cw a) = d4Mass a := by
  unfold d4Mass d4Transfer
  calc
    (∑ i : Fin 8, (a i+a (d4Shift cw i))/2) =
        (∑ i : Fin 8, (a i+a (d4Shift cw i)))/2 :=
      (Finset.sum_div _ _ _).symm
    _ = d4Mass a := by
      rw [Finset.sum_add_distrib,Equiv.sum_comp]
      unfold d4Mass
      ring

theorem d4_step_energy (cw : Bool) (a : Fin 8 → ℝ) :
    d4Energy (d4Transfer cw a) + d4Energy (d4Corridor cw a)/4 = d4Energy a := by
  unfold d4Energy d4Transfer d4Corridor
  have hdiv : (∑ i : Fin 8, (a (d4Shift cw i)-a i)^2)/4 =
      ∑ i : Fin 8, ((a (d4Shift cw i)-a i)^2/4) :=
    Finset.sum_div _ _ _
  rw [hdiv,← Finset.sum_add_distrib]
  have h : (∑ i : Fin 8, (((a i + a (d4Shift cw i))/2)^2 +
      (a (d4Shift cw i)-a i)^2/4)) =
      ∑ i : Fin 8, (a i^2 + a (d4Shift cw i)^2)/2 := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h]
  calc
    (∑ i : Fin 8, (a i^2+a (d4Shift cw i)^2)/2) =
      (∑ i : Fin 8, (a i^2+a (d4Shift cw i)^2))/2 := (Finset.sum_div _ _ _).symm
    _ = ∑ i : Fin 8, a i^2 := by
      rw [Finset.sum_add_distrib]
      have hshift : (∑ i : Fin 8, a (d4Shift cw i)^2) = ∑ i : Fin 8, a i^2 :=
        (d4Shift cw).sum_comp (fun i : Fin 8 => a i^2)
      rw [hshift]
      ring

/-- The endpoint and the directed displacement reconstruct the input:
the Pascal averaging is not invertible by itself but this ledger is. -/
theorem d4_step_reconstruct (cw : Bool) (a : Fin 8 → ℝ) (i : Fin 8) :
    d4Transfer cw a i - d4Corridor cw a i/2 = a i := by
  unfold d4Transfer d4Corridor
  ring

noncomputable def d4Iterate (cw : Bool) (a : Fin 8 → ℝ) : ℕ → Fin 8 → ℝ
  | 0 => a
  | n+1 => d4Transfer cw (d4Iterate cw a n)

noncomputable def d4History (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) (i : Fin 8) : ℝ :=
  d4Corridor cw (d4Iterate cw a n) i

theorem d4_all_depth_mass (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) :
    d4Mass (d4Iterate cw a n) = d4Mass a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [d4Iterate,d4_transfer_mass,ih]

theorem d4_all_depth_energy (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) :
    d4Energy (d4Iterate cw a n) +
      (∑ j ∈ Finset.range n, d4Energy (d4History cw a j))/4 = d4Energy a := by
  induction n with
  | zero => simp [d4Iterate]
  | succ n ih =>
    rw [d4Iterate,Finset.sum_range_succ]
    have h := d4_step_energy cw (d4Iterate cw a n)
    change d4Energy (d4Transfer cw (d4Iterate cw a n)) +
      d4Energy (d4History cw a n)/4 = _ at h
    linarith

/-- Reconstruction even if the terminal average has lost nonuniform modes.
All directed corridor values at their original depths are retained. -/
theorem d4_all_depth_reconstruct (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) (i : Fin 8) :
    d4Iterate cw a n i - (∑ j ∈ Finset.range n, d4History cw a j i)/2 = a i := by
  induction n with
  | zero => simp [d4Iterate]
  | succ n ih =>
    rw [d4Iterate,Finset.sum_range_succ]
    have h := d4_step_reconstruct cw (d4Iterate cw a n) i
    change d4Transfer cw (d4Iterate cw a n) i - d4History cw a n i/2 = _ at h
    linarith

/-- Both independently valued channels complete one full turn.
Add a retained independent axial contribution z only if the physical
model supplies one; no weight or coupling to the circular channels is inferred. -/
theorem d4_three_channel_balance (cw ccw : Fin 8 → ℝ) (z : ℝ) (n : ℕ) :
    d4Mass (d4Iterate true cw n) + d4Mass (d4Iterate false ccw n) + z =
      d4Mass cw + d4Mass ccw + z := by
  rw [d4_all_depth_mass,d4_all_depth_mass]

theorem d4_full_bidirectional_energy (cw ccw : Fin 8 → ℝ) :
    d4Energy (d4Iterate true cw 8) + d4Energy (d4Iterate false ccw 8) +
      (∑ j ∈ Finset.range 8, (d4Energy (d4History true cw j) +
        d4Energy (d4History false ccw j)))/4 =
      d4Energy cw + d4Energy ccw := by
  rw [Finset.sum_add_distrib]
  linarith [d4_all_depth_energy true cw 8,d4_all_depth_energy false ccw 8]

end V19Orientation

section V19PascalPaths

/-- One exact, recursively expanded Pascal path ledger per output phase.
False is stay; true is the directed shift. Even zero-valued paths are kept.
A path's bit list, external orientation and output phase identify the
history. This expansion is not needed computationally to evaluate the
iterate; it certifies the retained mathematical contributors. -/
noncomputable def d4PascalPaths (cw : Bool) (a : Fin 8 → ℝ) :
    ℕ → Fin 8 → List (List Bool × ℝ)
  | 0, i => [([],a i)]
  | n+1, i =>
    ((d4PascalPaths cw a n i).map (fun t => (false::t.1,t.2/2))) ++
    ((d4PascalPaths cw a n (d4Shift cw i)).map (fun t => (true::t.1,t.2/2)))

theorem d4_pascal_path_count (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) (i : Fin 8) :
    (d4PascalPaths cw a n i).length = 2^n := by
  induction n generalizing i with
  | zero => simp [d4PascalPaths]
  | succ n ih =>
    simp only [d4PascalPaths,List.length_append,List.length_map,ih,pow_succ]
    omega

theorem d4_pascal_path_length (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) (i : Fin 8)
    (p : List Bool × ℝ) (hp : p ∈ d4PascalPaths cw a n i) :
    p.1.length = n := by
  induction n generalizing i p with
  | zero => simp [d4PascalPaths] at hp; rw [hp]; rfl
  | succ n ih =>
    simp only [d4PascalPaths,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩ <;> simp [ih _ _ ht]

theorem d4_pascal_paths_sum (cw : Bool) (a : Fin 8 → ℝ) (n : ℕ) (i : Fin 8) :
    ((d4PascalPaths cw a n i).map Prod.snd).sum = d4Iterate cw a n i := by
  induction n generalizing i with
  | zero => simp [d4PascalPaths,d4Iterate]
  | succ n ih =>
    simp only [d4PascalPaths,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      d4Iterate,d4Transfer,div_eq_mul_inv]
    rw [List.sum_map_mul_right,List.sum_map_mul_right,ih,ih]
    ring

/-- Distinct pass histories may have identical completed phase addresses,
but the signed unwrapped count retains them. The fractional residual
alpha is stored separately from the integer part, not inferred to be zero. -/
noncomputable def d4ContinuousMemory (z : ℤ) (alpha : ℝ) : ℝ :=
  (Real.pi/4)*(z:ℝ)+alpha

/-- If both the count and residual are retained, reconstruct physical
displacement exactly; the angular residual is not silently set to zero. -/
theorem d4_continuous_memory_reconstruct (z : ℤ) (alpha : ℝ) :
    d4ContinuousMemory z alpha - (Real.pi/4)*(z:ℝ) = alpha := by
  unfold d4ContinuousMemory
  ring

theorem d4_memory_lap_displacement (z : ℤ) (alpha : ℝ) :
    d4Address (z+8) = d4Address z ∧
      d4ContinuousMemory (z+8) alpha - d4ContinuousMemory z alpha = 2*Real.pi := by
  constructor
  · apply Fin.ext
    change ((z+8)%8).toNat = (z%8).toNat
    omega
  · unfold d4ContinuousMemory
    push_cast
    ring

end V19PascalPaths

section V19TaylorGeometry
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

/-- Diagnostic injection of ONE original scalar contributor at phase 0.
Each directional view is independently a full copy of its value, never
two independent additions to the physical field. The phase dynamics
are applied without asserting a physical orientation allocation. -/
noncomputable def d4AtSource (v : ℝ) (i : Fin 8) : ℝ :=
  if i=0 then v else 0

theorem d4_source_mass (v : ℝ) : d4Mass (d4AtSource v) = v := by
  simp [d4Mass,d4AtSource]

noncomputable def d4Read (cw : Bool) (n : ℕ) (v : ℝ) : ℝ :=
  d4Mass (d4Iterate cw (d4AtSource v) n)

theorem d4_read_exact (cw : Bool) (n : ℕ) (v : ℝ) :
    d4Read cw n v = v := by
  rw [d4Read,d4_all_depth_mass,d4_source_mass]

/-- A label-preserving lift of actual ordered Taylor leaves. The list
index is retained even when distinct leaf functions agree. -/
noncomputable def d4TaylorReadout {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (x : I → ℝ) : List (List Bool × ℝ) :=
  (rectForestLedger s f).map (fun a => (a.1,d4Read cw n (K*a.2 x)))

theorem d4_taylor_every_label_exact {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    d4TaylorReadout cw n K s f x = (rectForestLedger s f).map (fun a => (a.1,K*a.2 x)) := by
  simp [d4TaylorReadout,d4_read_exact]

theorem d4_taylor_label_count {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    (d4TaylorReadout cw n K s f x).length = 2^s.length := by
  rw [d4TaylorReadout,List.length_map,rect_forest_ledger_count]

theorem d4_taylor_weighted_reconstruction {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    ((d4TaylorReadout cw n K s f x).map Prod.snd).sum = K*f x := by
  rw [d4_taylor_every_label_exact,List.map_map]
  change ((rectForestLedger s f).map (fun a => K*a.2 x)).sum = _
  rw [List.sum_map_mul_left,rect_forest_ledger_reconstruct]

theorem d4_taylor_corrected_branch_retained {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    (List.replicate s.length true,K*rectForestRemainder s f x) ∈ d4TaylorReadout cw n K s f x := by
  rw [d4_taylor_every_label_exact]
  exact List.mem_map.mpr ⟨_,rect_forest_ledger_retains_corrected s f,rfl⟩

theorem d4_taylor_full_bidirectional {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (s : List (I × ℕ)) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    d4TaylorReadout true 8 K s f x = d4TaylorReadout false 8 K s f x ∧
    ((d4TaylorReadout true 8 K s f x).map Prod.snd).sum = K*f x ∧
    ((d4TaylorReadout false 8 K s f x).map Prod.snd).sum = K*f x := by
  refine ⟨?_,d4_taylor_weighted_reconstruction _ _ _ _ _ _,d4_taylor_weighted_reconstruction _ _ _ _ _ _⟩
  rw [d4_taylor_every_label_exact,d4_taylor_every_label_exact]

/-- Every degree of the actual Taylor polynomial is independently
recoverable through both complete directional geometries, at any order. -/
noncomputable def d4TaylorMonomial {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (k : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ((k.factorial : ℝ)⁻¹ * (x i)^k) * rectPartialN i k f (Function.update x i 0)

theorem d4_jet_monomials_exact {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (i : I) (w : ℕ)
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    (∑ k ∈ Finset.range (w+1), d4Read cw n (K*d4TaylorMonomial i k f x)) = K*rectJet i w f x := by
  simp only [d4_read_exact,d4TaylorMonomial,rectJet,Finset.mul_sum]

/-- No rescaling of the original remainder, polynomial, or monomials. -/
theorem d4_jet_and_remainder_exact {I : Type*} [Fintype I] [DecidableEq I]
    (cw : Bool) (n : ℕ) (K : ℝ) (i : I) (w : ℕ)
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    d4Read cw n (K*rectRemainder i w f x) +
      (∑ k ∈ Finset.range (w+1), d4Read cw n (K*d4TaylorMonomial i k f x)) = K*f x := by
  rw [d4_jet_monomials_exact,d4_read_exact,rectRemainder]
  ring

/-- Specialize the exact labeled readout to the ORIGINAL physical chart.
There is no new forest or arbitrary Taylor coefficient. The original
kernel K may be any actual graph-kernel value at X. -/
theorem d4_actual_chart_retained {n D : ℕ}
    (cw : Bool) (depth : ℕ) (K : ℝ) (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hA : 0 < A) (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (b : Fin n → ℕ)
    (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D)
    (hX : X ∈ phasePhysicalChart r L p b) :
    let M := Finset.univ.sup b
    let F := persistentForest p b M
    let s := physicalForestStages (D := D) F g
    let Ld := d4TaylorReadout cw depth K s (forestPullback p hp F A f)
      (forestParameterPoint p b M r A X)
    Ld.length = 2^s.length ∧
    (List.replicate s.length true,K*forestCorrectedTest p b r A g f X) ∈ Ld ∧
    (Ld.map Prod.snd).sum = K*f X := by
  dsimp only
  let M := Finset.univ.sup b
  let F := persistentForest p b M
  let s := physicalForestStages (D := D) F g
  let pull := forestPullback p hp F A f
  let z := forestParameterPoint p b M r A X
  have hc : forestCorrectedTest p b r A g f X = rectForestRemainder s pull z := by
    simp [forestCorrectedTest,hp,M,F,s,pull,z]
  have hrec : pull z = f X :=
    forest_pullback_reconstructs_original r L A hr hr1 hA p hp b X hX M
      (fun i => Finset.le_sup (Finset.mem_univ _)) f
  refine ⟨d4_taylor_label_count _ _ _ _ _ _,?_,?_⟩
  · rw [hc]
    exact d4_taylor_corrected_branch_retained _ _ _ _ _ _
  · rw [d4_taylor_weighted_reconstruction]
    exact congrArg (K*·) hrec

end V19TaylorGeometry

section V19Series
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

/-- The directional phase readout commutes with the actual finite
corrected chart integrals, preserving their absolute integrability. -/
theorem d4_corrected_chart_integral_readout {n D : ℕ} {ι : Type*}
    (cw : Bool) (depth : ℕ) (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/r) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) (a : PhaseCode n) :
    let H := fun X : PhaseConfig n D => phaseGraphKernel edges src dst mass dirs X *
      forestCorrectedTest a.1 a.2 r A
        (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X
    IntegrableOn (fun X => d4Read cw depth (H X)) (phasePhysicalChart r L a.1 a.2) ∧
      (∫ X in phasePhysicalChart r L a.1 a.2, d4Read cw depth (H X)) =
        correctedChartIntegral edges src dst mass dirs r L A f a := by
  simp only [d4_read_exact]
  exact ⟨corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f hf a,rfl⟩

/-- All infinitely many chart codes remain in the summation. Both
directions and all depths recover the original prescribed distribution
with the same absolute chart summability, not a truncated approximation. -/
theorem d4_actual_forest_series_readout {n D : ℕ} {ι : Type*}
    (cw : Bool) (depth : ℕ) (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e)
    (T : FullDists (PhaseConfig n D)) (hT : forestChartPrescription edges src dst mass dirs q T)
    (f : FullTests (PhaseConfig n D))
    (hb : ∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) :
    Summable (fun a : PhaseCode n =>
      ‖d4Read cw depth (correctedChartIntegral edges src dst mass dirs (q^n) L A f a)‖) ∧
    T f = ∑' a : PhaseCode n, d4Read cw depth (correctedChartIntegral edges src dst mass dirs (q^n) L A f a) := by
  simp only [d4_read_exact]
  refine ⟨?_,hT f L A hL hA hAb hb⟩
  simpa [correctedChartIntegral,Real.norm_eq_abs] using
    forest_corrected_graph_chart_series_infty edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f f.contDiff

end V19Series

section V19Closure
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology

/-- Converse to closed corridor conservation: precisely zero-total vectors
are realizable as signed endpoint differences. This is an explicit
discrete antiderivative, not an assumed cancellation law. -/
noncomputable def d4Prefix (r : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  ∑ j ∈ Finset.range i.val, r (Fin.ofNat 8 j)

theorem d4_cw_corridor_image (r : Fin 8 → ℝ) :
    (∃ a : Fin 8 → ℝ, d4Corridor true a = r) ↔ d4Mass r = 0 := by
  constructor
  · rintro ⟨a,ha⟩
    rw [← ha,d4_corridor_sum_zero]
  · intro h
    refine ⟨d4Prefix r,?_⟩
    funext i
    unfold d4Corridor d4Prefix
    have hi : (i : ℕ) < 8 := i.isLt
    have he : (d4Shift true i).val = (i.val+1)%8 := rfl
    rw [he]
    by_cases hlast : i.val=7
    · have htotal : ∑ j ∈ Finset.range 8, r (Fin.ofNat 8 j) = 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        have ee : (fun i : Fin 8 => r (Fin.ofNat 8 i.val)) = r := by
          funext i
          congr 1
          apply Fin.ext
          exact Nat.mod_eq_of_lt i.isLt
        rw [ee]
        exact h
      rw [hlast]
      change 0 - (∑ j ∈ Finset.range 7, r (Fin.ofNat 8 j)) = r i
      have hs : (∑ j ∈ Finset.range 8,r (Fin.ofNat 8 j)) =
          (∑ j ∈ Finset.range 7,r (Fin.ofNat 8 j)) + r (Fin.ofNat 8 7) :=
        Finset.sum_range_succ _ 7
      have hh : Fin.ofNat 8 7 = i := by apply Fin.ext; exact hlast.symm
      rw [hh] at hs
      rw [hs] at htotal
      linarith
    · have hb : i.val+1 < 8 := by omega
      rw [Nat.mod_eq_of_lt hb,Finset.sum_range_succ]
      have hh : Fin.ofNat 8 i.val = i := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hi
      rw [hh]
      ring

theorem d4_ccw_corridor_image (r : Fin 8 → ℝ) :
    (∃ a : Fin 8 → ℝ, d4Corridor false a = r) ↔ d4Mass r = 0 := by
  constructor
  · rintro ⟨a,ha⟩
    rw [← ha,d4_corridor_sum_zero]
  · intro h
    let q : Fin 8 → ℝ := fun i => -r (d4Shift true i)
    have hq : d4Mass q=0 := by
      unfold d4Mass q
      rw [Finset.sum_neg_distrib,Equiv.sum_comp]
      change -d4Mass r=0
      rw [h,neg_zero]
    obtain ⟨a,ha⟩ := (d4_cw_corridor_image q).mpr hq
    refine ⟨a,?_⟩
    funext i
    have hr := congrFun ha (d4Shift false i)
    have hinv := d4_shift_inverse false i
    have hd := d4_reverse_corridor false a i
    change d4Corridor true a (d4Shift false i) = -d4Corridor false a i at hd
    change d4Corridor true a (d4Shift false i) = -r (d4Shift true (d4Shift false i)) at hr
    change d4Shift true (d4Shift false i) = i at hinv
    rw [hinv,hd] at hr
    linarith

/-- A closed CW+CCW flow has no net amplitude port. Inserting axial
amplitude or a local response changes the readout only by that actual
separately retained contribution. -/
theorem d4_closed_flow_boundary (a b : Fin 8 → ℝ) (axial : ℝ) :
    d4Mass (d4Corridor true a) + d4Mass (d4Corridor false b) + axial = axial := by
  rw [d4_corridor_sum_zero,d4_corridor_sum_zero,zero_add,zero_add]

/-- For the actual spectator graph the missing response for ANY two
admissible scale grids is the signed difference of their original
Taylor cuts. This formula retains both cuts even for incomparable grids. -/
noncomputable def spectatorScaleResponse (q q' : ℝ) (f : FullTests (PhaseConfig 3 4))
    (X : PhaseConfig 3 4) : ℝ :=
  (phaseRegularLocus 3 4).indicator
    (fun Y => spectatorKernel Y * (spectatorCut (q'^3) Y f - spectatorCut (q^3) Y f)) X

theorem spectator_scale_response_pointwise (q q' : ℝ)
    (f : FullTests (PhaseConfig 3 4)) (X : PhaseConfig 3 4) :
    spectatorIntegrand (q^3) f X - spectatorIntegrand (q'^3) f X =
      spectatorScaleResponse q q' f X := by
  classical
  by_cases h : X ∈ phaseRegularLocus 3 4
  · simp only [spectatorIntegrand,spectatorScaleResponse,indicator_of_mem h]
    ring
  · simp [spectatorIntegrand,spectatorScaleResponse,h]

theorem spectator_scale_response_chain (q q' q'' : ℝ)
    (f : FullTests (PhaseConfig 3 4)) (X : PhaseConfig 3 4) :
    spectatorScaleResponse q q' f X + spectatorScaleResponse q' q'' f X =
      spectatorScaleResponse q q'' f X := by
  rw [← spectator_scale_response_pointwise,← spectator_scale_response_pointwise,
    ← spectator_scale_response_pointwise]
  ring

/-- No separately divergent raw or Taylor integral is taken:
integrability follows from the difference of the actual L1 prescriptions. -/
theorem spectator_scale_response_integral (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hq' : 0 < q') (hq'1 : q' < 1) (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) q T)
    (hU : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) q' U)
    (f : FullTests (PhaseConfig 3 4)) :
    Integrable (spectatorScaleResponse q q' f) ∧
      T f - U f = ∫ X,spectatorScaleResponse q q' f X := by
  have h₁ := spectator_actual_integral q hq hq1 T hT f
  have h₂ := spectator_actual_integral q' hq' hq'1 U hU f
  have he : (fun X => spectatorIntegrand (q^3) f X - spectatorIntegrand (q'^3) f X) =
      spectatorScaleResponse q q' f := funext (spectator_scale_response_pointwise q q' f)
  have hi := h₁.1.sub h₂.1
  change Integrable (fun X => spectatorIntegrand (q^3) f X - spectatorIntegrand (q'^3) f X) at hi
  rw [he] at hi
  refine ⟨hi,?_⟩
  rw [h₁.2,h₂.2,← integral_sub h₁.1 h₂.1,he]

/-- Derived correction, not an arbitrary coefficient. Both complete
directional readouts carry each of the two actual finite amplitudes
and the entire computed Taylor-cut difference. Zero is an exact
relative scheme reconciliation for this graph, not absolute
renormalization or a claim that the original counterterm is zero. -/
theorem spectator_oriented_relative_closure (q q' : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hq' : 0 < q') (hq'1 : q' < 1) (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) q T)
    (hU : forestChartPrescription (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (fun _ => []) q' U)
    (f : FullTests (PhaseConfig 3 4)) (cw : Bool) (depth : ℕ) :
    d4Read cw depth (T f) - d4Read cw depth (U f) -
      d4Read cw depth (∫ X,spectatorScaleResponse q q' f X) = 0 := by
  simp only [d4_read_exact]
  linarith [(spectator_scale_response_integral q q' hq hq1 hq' hq'1 T U hT hU f).2]

/-- The exact nested-grid witness rules out the proposed interpretation
of its *unchanged* nonzero physical discrepancy as any sum of closed
CW and CCW corridor differences, regardless of the chosen phase values. -/
theorem spectator_not_closed_corridors
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/2) U) :
    let f := phaseProductTest spectatorLeftTest spectatorRightTest
    ∀ a b : Fin 8 → ℝ,
      T f - U f ≠ d4Mass (d4Corridor true a) + d4Mass (d4Corridor false b) := by
  intro f a b
  have hpos := (spectator_actual_combined_nonfactorization T U hT hU).1
  rw [d4_corridor_sum_zero,d4_corridor_sum_zero,zero_add]
  change U f < T f at hpos
  linarith

/-- More generally, any putative lossless allocation of that known
discrepancy into independent oriented phase values and an axial value
must retain its original nonzero total at EVERY completed depth.
No assumption about the allocation of individual terms is necessary;
the equality is the explicitly stated meaning of preserving the
original physical observable. -/
theorem spectator_no_lossless_zero_readout
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/2) U)
    (a b : Fin 8 → ℝ) (axial : ℝ) (n : ℕ)
    (hpres : d4Mass a + d4Mass b + axial =
      T (phaseProductTest spectatorLeftTest spectatorRightTest) -
      U (phaseProductTest spectatorLeftTest spectatorRightTest)) :
    0 < d4Mass (d4Iterate true a n) + d4Mass (d4Iterate false b n) + axial := by
  rw [d4_three_channel_balance,hpres]
  linarith [(spectator_actual_combined_nonfactorization T U hT hU).1]

end V19Closure


section V20PriceEdge

/-- Wells's Price/Edge budget. It is a common L1 normalization, not a
new amplitude and not a normalization by the potentially zero net. -/
noncomputable def peGross (p e : ℝ) : ℝ := |p|+|e|
noncomputable def peSigned (p e : ℝ) : ℝ × ℝ :=
  (p/peGross p e,e/peGross p e)

/-- Keep the gross and both signs via signed shares (zero is kept). -/
noncomputable def peRecord (p e : ℝ) : ℝ × (ℝ × ℝ) :=
  (peGross p e,peSigned p e)

theorem pe_gross_nonnegative (p e : ℝ) : 0 ≤ peGross p e := by
  unfold peGross
  positivity

theorem pe_gross_zero_iff (p e : ℝ) : peGross p e = 0 ↔ p=0 ∧ e=0 := by
  constructor
  · intro h
    unfold peGross at h
    have hp : |p|=0 := by linarith [abs_nonneg p,abs_nonneg e]
    have he : |e|=0 := by linarith [abs_nonneg p,abs_nonneg e]
    exact ⟨abs_eq_zero.mp hp,abs_eq_zero.mp he⟩
  · rintro ⟨rfl,rfl⟩
    simp [peGross]

theorem pe_reconstruct (p e : ℝ) :
    (peRecord p e).1 * (peRecord p e).2.1 = p ∧
      (peRecord p e).1 * (peRecord p e).2.2 = e := by
  by_cases h : peGross p e=0
  · obtain ⟨rfl,rfl⟩ := (pe_gross_zero_iff p e).mp h
    simp [peRecord,peSigned,peGross]
  · unfold peRecord peSigned
    constructor <;> dsimp <;> field_simp [h]

theorem pe_record_injective : Function.Injective (fun x : ℝ × ℝ => peRecord x.1 x.2) := by
  intro x y h
  have h₁ := congrArg (fun v : ℝ × (ℝ × ℝ) => v.1*v.2.1) h
  have h₂ := congrArg (fun v : ℝ × (ℝ × ℝ) => v.1*v.2.2) h
  rw [(pe_reconstruct x.1 x.2).1,(pe_reconstruct y.1 y.2).1] at h₁
  rw [(pe_reconstruct x.1 x.2).2,(pe_reconstruct y.1 y.2).2] at h₂
  exact Prod.ext h₁ h₂

theorem pe_signed_budget (p e : ℝ) (h : peGross p e ≠ 0) :
    |(peSigned p e).1| + |(peSigned p e).2| = 1 := by
  have hg := pe_gross_nonnegative p e
  simp only [peSigned,abs_div,abs_of_nonneg hg,← add_div]
  exact div_self h

theorem pe_signed_zero (p e : ℝ) (h : peGross p e = 0) :
    peSigned p e = (0,0) := by
  obtain ⟨rfl,rfl⟩ := (pe_gross_zero_iff p e).mp h
  simp [peSigned,peGross]

theorem pe_resultant_exact (p e : ℝ) :
    p+e = peGross p e * ((peSigned p e).1 + (peSigned p e).2) := by
  rw [mul_add]
  exact (congrArg₂ (·+·) (pe_reconstruct p e).1 (pe_reconstruct p e).2).symm

theorem pe_normalized_cancellation_iff (p e : ℝ) :
    (peSigned p e).1+(peSigned p e).2=0 ↔ p+e=0 := by
  constructor
  · intro h
    rw [pe_resultant_exact p e,h,mul_zero]
  · intro h
    change p/peGross p e + e/peGross p e = 0
    rw [← add_div,h,zero_div]

theorem pe_normalized_antipode (p e : ℝ) :
    peSigned (-p) (-e) = (-(peSigned p e).1,-(peSigned p e).2) := by
  simp [peGross,peSigned,neg_div]

theorem pe_balance_equal_opposite_shares (p e : ℝ)
    (h : p+e=0) (hg : peGross p e ≠ 0) :
    peSigned p e = (1/2,-1/2) ∨ peSigned p e = (-1/2,1/2) := by
  have hn := (pe_normalized_cancellation_iff p e).mpr h
  have hb := pe_signed_budget p e hg
  by_cases hp : 0 ≤ (peSigned p e).1
  · have he : (peSigned p e).2 ≤ 0 := by linarith
    rw [abs_of_nonneg hp,abs_of_nonpos he] at hb
    left
    exact Prod.ext (by linarith) (by linarith)
  · have he : 0 ≤ (peSigned p e).2 := by linarith
    rw [abs_of_nonpos (le_of_not_ge hp),abs_of_nonneg he] at hb
    right
    exact Prod.ext (by linarith) (by linarith)

/-- Exact reference-address convention from the Price/Edge observer.
Even addresses are the eight reference phases, odd are the eight open
corridors. The exact zero vector has no phase, not an invented 50/50. -/
noncomputable def peAddress (p e : ℝ) : Option (Fin 16) := by
  classical
  exact if p=0 then (if e=0 then none else if e>0 then some 14 else some 6)
    else if e=0 then (if p>0 then some 2 else some 10)
    else if p>0 then
      if e>0 then (if p=e then some 0 else if p>e then some 1 else some 15)
      else (if p = -e then some 4 else if p > -e then some 3 else some 5)
    else if e<0 then (if p=e then some 8 else if p<e then some 9 else some 7)
    else (if -p=e then some 12 else if -p>e then some 11 else some 13)

theorem pe_address_zero_iff (p e : ℝ) :
    peAddress p e = none ↔ p=0 ∧ e=0 := by
  classical
  unfold peAddress
  split_ifs <;> simp_all

theorem pe_address_positive_scale (p e s : ℝ) (hs : 0 < s) :
    peAddress (s*p) (s*e) = peAddress p e := by
  classical
  have hn := hs.ne'
  have he (a b : ℝ) : s*a=s*b ↔ a=b := mul_right_inj' hn
  have hl (a b : ℝ) : s*a<s*b ↔ a<b := by
    constructor
    · intro h
      by_contra h'
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt h') hs.le)) h
    · intro h
      exact mul_lt_mul_of_pos_left h hs
  have hp (a : ℝ) : 0 < s*a ↔ 0 < a := by simpa using hl 0 a
  have hm (a : ℝ) : s*a < 0 ↔ a < 0 := by simpa using hl a 0
  simp only [peAddress,mul_eq_zero,hn,false_or,← mul_neg,he,hl,hp,hm]

theorem pe_address_normalization (p e : ℝ) :
    peAddress (peSigned p e).1 (peSigned p e).2 = peAddress p e := by
  by_cases h : peGross p e = 0
  · obtain ⟨rfl,rfl⟩ := (pe_gross_zero_iff p e).mp h
    simp [peSigned,peGross]
  · have hp : 0 < (peGross p e)⁻¹ := inv_pos.mpr (lt_of_le_of_ne (pe_gross_nonnegative p e) (Ne.symm h))
    simpa only [peSigned,div_eq_mul_inv,mul_comm] using
      pe_address_positive_scale p e (peGross p e)⁻¹ hp

theorem pe_nonzero_cancellation_phases (p e : ℝ) (hg : peGross p e ≠ 0) :
    p+e=0 ↔ peAddress p e = some 4 ∨ peAddress p e = some 12 := by
  classical
  constructor
  · intro h
    have hs := pe_balance_equal_opposite_shares p e h hg
    rw [← pe_address_normalization p e]
    rcases hs with hs|hs <;> rw [hs] <;> norm_num [peAddress]
  · intro h
    unfold peAddress at h
    split_ifs at h <;> simp_all <;> linarith

/-- Canonical eight signed states, from the actual original ABTS table. -/
noncomputable def peReference (i : Fin 8) : ℝ × ℝ :=
  match i.val with
  | 0 => (1/2,1/2)
  | 1 => (1,0)
  | 2 => (1/2,-1/2)
  | 3 => (0,-1)
  | 4 => (-1/2,-1/2)
  | 5 => (-1,0)
  | 6 => (-1/2,1/2)
  | _ => (0,1)

theorem pe_reference_budget (i : Fin 8) :
    peGross (peReference i).1 (peReference i).2 = 1 := by
  fin_cases i <;> norm_num [peReference,peGross]

theorem pe_reference_address (i : Fin 8) :
    peAddress (peReference i).1 (peReference i).2 = some (d4PhaseSlot i) := by
  classical
  fin_cases i <;> norm_num [peReference,peAddress,d4PhaseSlot] <;> decide

theorem pe_reference_antipodal (i : Fin 8) :
    peReference (i+4) = (-(peReference i).1,-(peReference i).2) := by
  fin_cases i <;> norm_num [peReference] <;> rfl

theorem pe_reference_net_zero_iff (i : Fin 8) :
    (peReference i).1+(peReference i).2=0 ↔ i=2 ∨ i=6 := by
  fin_cases i <;> norm_num [peReference] <;> decide

end V20PriceEdge

section V20Rotation

/-- The 45-degree orientation of the manuscript's contribution plane.
This is an exact orthogonal map, not a choice of Taylor weight. -/
noncomputable def peCos : ℝ := Real.sqrt 2 / 2

theorem pe_cos_pos : 0 < peCos := by
  unfold peCos
  positivity

theorem pe_cos_square : peCos^2 = 1/2 := by
  unfold peCos
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  nlinarith

noncomputable def peStep (cw : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  if cw then (peCos*(v.1+v.2),peCos*(v.2-v.1))
  else (peCos*(v.1-v.2),peCos*(v.1+v.2))

noncomputable def peQuarter (cw : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  if cw then (v.2,-v.1) else (-v.2,v.1)

def peAntipode (v : ℝ × ℝ) : ℝ × ℝ := (-v.1,-v.2)

theorem pe_step_twice (cw : Bool) (v : ℝ × ℝ) :
    peStep cw (peStep cw v) = peQuarter cw v := by
  cases cw <;> rcases v with ⟨p,e⟩ <;> apply Prod.ext <;> simp only [peStep,peQuarter,Bool.false_eq_true,if_false,if_true]
  all_goals
    have h : 2*peCos^2=1 := by rw [pe_cos_square]; norm_num
    first
    | calc peCos*(peCos*(p-e)-peCos*(p+e)) = (2*peCos^2)*(-e) := by ring
           _ = -e := by rw [h,one_mul]
    | calc peCos*(peCos*(p-e)+peCos*(p+e)) = (2*peCos^2)*p := by ring
           _ = p := by rw [h,one_mul]
    | calc peCos*(peCos*(p+e)+peCos*(e-p)) = (2*peCos^2)*e := by ring
           _ = e := by rw [h,one_mul]
    | calc peCos*(peCos*(e-p)-peCos*(p+e)) = (2*peCos^2)*(-p) := by ring
           _ = -p := by rw [h,one_mul]

theorem pe_quarter_twice (cw : Bool) (v : ℝ × ℝ) :
    peQuarter cw (peQuarter cw v) = peAntipode v := by
  cases cw <;> rcases v with ⟨p,e⟩ <;> simp [peQuarter,peAntipode]

theorem pe_antipode_twice (v : ℝ × ℝ) : peAntipode (peAntipode v) = v := by
  rcases v with ⟨p,e⟩
  simp [peAntipode]

theorem pe_step_squared_magnitude (cw : Bool) (v : ℝ × ℝ) :
    (peStep cw v).1^2+(peStep cw v).2^2=v.1^2+v.2^2 := by
  have h : 2*peCos^2=1 := by rw [pe_cos_square]; norm_num
  cases cw
  · calc
      _ = (2*peCos^2)*(v.1^2+v.2^2) := by simp only [peStep,Bool.false_eq_true,if_false]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (2*peCos^2)*(v.1^2+v.2^2) := by simp only [peStep,if_true]; ring
      _ = _ := by rw [h,one_mul]

noncomputable def peOrbit (cw : Bool) (v : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => v
  | n+1 => peStep cw (peOrbit cw v n)

theorem pe_orbit_add (cw : Bool) (v : ℝ × ℝ) (m n : ℕ) :
    peOrbit cw v (m+n) = peOrbit cw (peOrbit cw v m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change peStep cw (peOrbit cw v (m+n)) = peStep cw (peOrbit cw (peOrbit cw v m) n)
    rw [ih]

theorem pe_orbit_two (cw : Bool) (v : ℝ × ℝ) :
    peOrbit cw v 2 = peQuarter cw v := by
  exact pe_step_twice cw v

theorem pe_orbit_four (cw : Bool) (v : ℝ × ℝ) :
    peOrbit cw v 4 = peAntipode v := by
  change peOrbit cw v (2+2) = _
  rw [pe_orbit_add,pe_orbit_two,pe_orbit_two,pe_quarter_twice]

theorem pe_orbit_antipodal (cw : Bool) (v : ℝ × ℝ) (n : ℕ) :
    peOrbit cw v (n+4) = peAntipode (peOrbit cw v n) := by
  rw [pe_orbit_add,pe_orbit_four]

theorem pe_orbit_eight (cw : Bool) (v : ℝ × ℝ) (n : ℕ) :
    peOrbit cw v (n+8) = peOrbit cw v n := by
  change peOrbit cw v ((n+4)+4) = _
  rw [pe_orbit_antipodal,pe_orbit_antipodal,pe_antipode_twice]

theorem pe_orbit_norm_preserved (cw : Bool) (v : ℝ × ℝ) (n : ℕ) :
    (peOrbit cw v n).1^2+(peOrbit cw v n).2^2=v.1^2+v.2^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [peOrbit,pe_step_squared_magnitude,ih]

theorem pe_orbit_gross_antipodal (cw : Bool) (v : ℝ × ℝ) (n : ℕ) :
    peGross (peOrbit cw v (n+4)).1 (peOrbit cw v (n+4)).2 =
      peGross (peOrbit cw v n).1 (peOrbit cw v n).2 := by
  rw [pe_orbit_antipodal]
  simp [peAntipode,peGross]

theorem pe_orbit_normalized_antipodal (cw : Bool) (v : ℝ × ℝ) (n : ℕ) :
    peSigned (peOrbit cw v (n+4)).1 (peOrbit cw v (n+4)).2 =
      peAntipode (peSigned (peOrbit cw v n).1 (peOrbit cw v n).2) := by
  rw [pe_orbit_antipodal]
  exact pe_normalized_antipode _ _

/-- All raw and normalized contributions of a complete bipartite turn
are paired with their exact antipodes, including their gross values.
No amplitude of the initial pair has been altered or thrown away. -/
theorem pe_orbit_raw_cancellation (cw : Bool) (v : ℝ × ℝ) :
    (∑ n ∈ Finset.range 8,(peOrbit cw v n).1) = 0 ∧
    (∑ n ∈ Finset.range 8,(peOrbit cw v n).2) = 0 := by
  constructor
  · rw [show (8:ℕ)=4+4 by decide,Finset.sum_range_add]
    simp only [Nat.add_comm 4,pe_orbit_antipodal,peAntipode]
    rw [Finset.sum_neg_distrib,add_neg_cancel]
  · rw [show (8:ℕ)=4+4 by decide,Finset.sum_range_add]
    simp only [Nat.add_comm 4,pe_orbit_antipodal,peAntipode]
    rw [Finset.sum_neg_distrib,add_neg_cancel]

theorem pe_orbit_normalized_cancellation (cw : Bool) (v : ℝ × ℝ) :
    (∑ n ∈ Finset.range 8,(peSigned (peOrbit cw v n).1 (peOrbit cw v n).2).1)=0 ∧
    (∑ n ∈ Finset.range 8,(peSigned (peOrbit cw v n).1 (peOrbit cw v n).2).2)=0 := by
  constructor
  · rw [show (8:ℕ)=4+4 by decide,Finset.sum_range_add]
    simp only [Nat.add_comm 4,pe_orbit_normalized_antipodal,peAntipode]
    rw [Finset.sum_neg_distrib,add_neg_cancel]
  · rw [show (8:ℕ)=4+4 by decide,Finset.sum_range_add]
    simp only [Nat.add_comm 4,pe_orbit_normalized_antipodal,peAntipode]
    rw [Finset.sum_neg_distrib,add_neg_cancel]

/-- The axial representation is the endpoint antipode, not a derived
physical z-axis trajectory. Both surface half-turns reach this endpoint.
The two retained endpoint vectors cancel separately, including each
normalized share. -/
theorem pe_axial_endpoint_cancellation (v : ℝ × ℝ) :
    peOrbit true v 4 = peAntipode v ∧ peOrbit false v 4 = peAntipode v ∧
    v.1+(peAntipode v).1=0 ∧ v.2+(peAntipode v).2=0 ∧
    (peSigned v.1 v.2).1 + (peSigned (peAntipode v).1 (peAntipode v).2).1 = 0 ∧
    (peSigned v.1 v.2).2 + (peSigned (peAntipode v).1 (peAntipode v).2).2 = 0 := by
  refine ⟨pe_orbit_four true v,pe_orbit_four false v,?_,?_,?_,?_⟩
  · simp [peAntipode]
  · simp [peAntipode]
  · rw [peAntipode,pe_normalized_antipode]; simp
  · rw [peAntipode,pe_normalized_antipode]; simp

end V20Rotation

section V20Reference

theorem pe_signed_positive_scale (p e s : ℝ) (hs : 0 < s) :
    peSigned (s*p) (s*e)=peSigned p e := by
  have hg : peGross (s*p) (s*e) = s*peGross p e := by
    simp [peGross,abs_mul,abs_of_pos hs,mul_add]
  unfold peSigned
  rw [hg,mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ hs.ne']

noncomputable def peStepDir (cw : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  if cw then (v.1+v.2,v.2-v.1) else (v.1-v.2,v.1+v.2)

theorem pe_step_direction (cw : Bool) (v : ℝ × ℝ) :
    peStep cw v = (peCos*(peStepDir cw v).1,peCos*(peStepDir cw v).2) := by
  cases cw <;> rfl

theorem pe_step_scale (cw : Bool) (v : ℝ × ℝ) (s : ℝ) :
    peStep cw (s*v.1,s*v.2) = (s*(peStep cw v).1,s*(peStep cw v).2) := by
  cases cw <;> apply Prod.ext <;> simp only [peStep,Bool.false_eq_true,if_false,if_true] <;> ring

theorem pe_reference_step (cw : Bool) (i : Fin 8) :
    peSigned (peStep cw (peReference i)).1 (peStep cw (peReference i)).2 =
      peReference (d4Shift cw i) := by
  rw [pe_step_direction]
  change peSigned (peCos*(peStepDir cw (peReference i)).1)
    (peCos*(peStepDir cw (peReference i)).2) = _
  rw [pe_signed_positive_scale _ _ _ pe_cos_pos]
  cases cw <;> fin_cases i <;> norm_num [peStepDir,peReference,peSigned,peGross,d4Shift]

theorem pe_normalized_reference_step (cw : Bool) (v : ℝ × ℝ) (i : Fin 8)
    (h : peSigned v.1 v.2 = peReference i) :
    peSigned (peStep cw v).1 (peStep cw v).2 = peReference (d4Shift cw i) := by
  have hg : 0 < peGross v.1 v.2 := by
    refine lt_of_le_of_ne (pe_gross_nonnegative _ _) ?_
    intro hh
    have hz := pe_signed_zero _ _ hh.symm
    rw [h] at hz
    have hbudget := pe_reference_budget i
    rw [hz] at hbudget
    norm_num [peGross] at hbudget
  have  hrec := pe_reconstruct v.1 v.2
  change peGross v.1 v.2 * (peSigned v.1 v.2).1 = v.1 ∧
    peGross v.1 v.2 * (peSigned v.1 v.2).2 = v.2 at  hrec
  rw [h] at  hrec
  let s := peGross v.1 v.2
  have hv : v = (s*(peReference i).1,s*(peReference i).2) :=
    Prod.ext  hrec.1.symm  hrec.2.symm
  -- rewrite the input without rewriting the definition of s
  calc
    _ = peSigned (peStep cw (s*(peReference i).1,s*(peReference i).2)).1
          (peStep cw (s*(peReference i).1,s*(peReference i).2)).2 :=
        congrArg (fun u => peSigned (peStep cw u).1 (peStep cw u).2) hv
    _ = peReference (d4Shift cw i) := by
      rw [pe_step_scale]
      change peSigned (s*(peStep cw (peReference i)).1) (s*(peStep cw (peReference i)).2) = _
      rw [pe_signed_positive_scale _ _ _ hg,pe_reference_step]

def peWalk (cw : Bool) (i : Fin 8) : ℕ → Fin 8
  | 0 => i
  | n+1 => d4Shift cw (peWalk cw i n)

theorem pe_shift_translation (cw : Bool) (i j : Fin 8) :
    d4Shift cw (i+j) = i+d4Shift cw j := by
  cases cw <;> fin_cases i <;> fin_cases j <;> decide

theorem pe_walk_translation (cw : Bool) (i : Fin 8) (n : ℕ) :
    peWalk cw i n = i+d4Position cw n := by
  induction n with
  | zero => cases cw <;> fin_cases i <;> decide
  | succ n ih => rw [peWalk,ih,d4_position_step,pe_shift_translation]

def peTranslate (i : Fin 8) : Fin 8 ≃ Fin 8 where
  toFun j := i+j
  invFun j := j-i
  left_inv := by intro j; fin_cases i <;> fin_cases j <;> decide
  right_inv := by intro j; fin_cases i <;> fin_cases j <;> decide

theorem pe_walk_all_phases (cw : Bool) (i : Fin 8) :
    Function.Bijective (fun j : Fin 8 => peWalk cw i j.val) := by
  have h : (fun j : Fin 8 => peWalk cw i j.val) =
      fun j : Fin 8 => peTranslate i (d4Position cw j.val) :=
    funext (fun j => pe_walk_translation cw i j.val)
  rw [h]
  exact (peTranslate i).bijective.comp (d4_full_phase_coverage cw)

def peWalkCorridor (cw : Bool) (i : Fin 8) (n : ℕ) : Fin 8 :=
  if cw then peWalk cw i n else peWalk cw i (n+1)

theorem pe_walk_all_corridors (cw : Bool) (i : Fin 8) :
    Function.Bijective (fun j : Fin 8 => peWalkCorridor cw i j.val) := by
  cases cw
  · have h : (fun j : Fin 8 => peWalkCorridor false i j.val) =
      fun j : Fin 8 => d4Shift false (peWalk false i j.val) := by
      funext j
      rfl
    rw [h]
    exact (d4Shift false).bijective.comp (pe_walk_all_phases false i)
  · exact pe_walk_all_phases true i

/-- Any nonzero normalized field pair already at an actual reference
phase (in particular an equilibrium phase) determines the phase of
every exact orthogonal geometric step and both complete routes. -/
theorem pe_orbit_reference (cw : Bool) (v : ℝ × ℝ) (i : Fin 8) (n : ℕ)
    (h : peSigned v.1 v.2 = peReference i) :
    peSigned (peOrbit cw v n).1 (peOrbit cw v n).2 =
      peReference (peWalk cw i n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [peOrbit,peWalk]
    exact pe_normalized_reference_step cw (peOrbit cw v n) (peWalk cw i n) ih

theorem pe_orbit_actual_equilibrium_phase (v : ℝ × ℝ) (h : v.1+v.2=0)
    (hg : peGross v.1 v.2 ≠ 0) :
    ∃ i : Fin 8, (i=2 ∨ i=6) ∧
    ∀ cw : Bool,∀ n : ℕ,
      peAddress (peOrbit cw v n).1 (peOrbit cw v n).2 =
        some (d4PhaseSlot (peWalk cw i n)) := by
  obtain hs|hs := pe_balance_equal_opposite_shares v.1 v.2 h hg
  · refine ⟨2,Or.inl rfl,?_⟩
    intro cw n
    have hh : peSigned v.1 v.2=peReference 2 := hs
    rw [← pe_address_normalization (peOrbit cw v n).1 (peOrbit cw v n).2,
      pe_orbit_reference cw v 2 n hh,pe_reference_address]
  · refine ⟨6,Or.inr rfl,?_⟩
    intro cw n
    have hh : peSigned v.1 v.2=peReference 6 := hs
    rw [← pe_address_normalization (peOrbit cw v n).1 (peOrbit cw v n).2,
      pe_orbit_reference cw v 6 n hh,pe_reference_address]

/-- After two full surface trips and the direct antipodal endpoint map,
the actual resultant is zero when the original balanced field pair is
proved zero. This theorem does not claim an arbitrary nonzero field
observable becomes zero or that the physical trajectory is orthogonal. -/
theorem pe_three_route_end_residuals (v : ℝ × ℝ) (h : v.1+v.2=0) (n : ℕ) :
    (peOrbit true v (8*n)).1+(peOrbit true v (8*n)).2=0 ∧
    (peOrbit false v (8*n)).1+(peOrbit false v (8*n)).2=0 ∧
    (peAntipode v).1+(peAntipode v).2=0 := by
  have hcycle (cw : Bool) : peOrbit cw v (8*n)=v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,pe_orbit_eight,ih]
  rw [hcycle true,hcycle false]
  exact ⟨h,h,by simp [peAntipode,← neg_add,h]⟩

end V20Reference

section V20Taylor
open scoped BigOperators

/-- Every label in a finite signed contribution budget has its own share.
The gross denominator is a sum of magnitudes; zero contributions remain
labeled, and a zero gross is handled without a fictitious phase. -/
noncomputable def peLedgerGross {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, |a i|

noncomputable def peLedgerShare {ι : Type*} (s : Finset ι) (a : ι → ℝ) (i : ι) : ℝ :=
  a i/peLedgerGross s a

theorem pe_ledger_reconstruct {ι : Type*} (s : Finset ι) (a : ι → ℝ) (i : ι)
    (hi : i ∈ s) : peLedgerGross s a * peLedgerShare s a i = a i := by
  by_cases h : peLedgerGross s a=0
  · have hz : |a i|=0 := zero_gross_entries s (fun j => |a j|) (fun j _ => abs_nonneg _) h i hi
    have ha := abs_eq_zero.mp hz
    simp [peLedgerShare,ha]
  · unfold peLedgerShare
    field_simp [h]

theorem pe_ledger_budget {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h : peLedgerGross s a ≠ 0) :
    (∑ i ∈ s, |peLedgerShare s a i|)=1 := by
  have hn : 0 ≤ peLedgerGross s a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  simp only [peLedgerShare,abs_div,abs_of_nonneg hn,← Finset.sum_div]
  exact div_self h

theorem pe_ledger_directed_reconstruct {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    peLedgerGross s a * (∑ i ∈ s,peLedgerShare s a i) = ∑ i ∈ s,a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => pe_ledger_reconstruct s a i hi)

/-- The actual ordered Taylor parent splits into the current remainder
(Price) and exact jet (Edge), with their original sign and kernel factor. -/
noncomputable def peTaylorSplit {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ × ℝ :=
  (K*rectRemainder i w f x,K*rectJet i w f x)

theorem pe_taylor_split_parent {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    (peTaylorSplit K i w f x).1+(peTaylorSplit K i w f x).2 = K*f x := by
  unfold peTaylorSplit rectRemainder
  dsimp
  ring

/-- A separate record per original parent label, not normalization of an
already recombined total. Return the two original child labels in the
same order as the forest's actual rectLedgerStep (jet, remainder). -/
noncomputable def peTaylorRecords {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (x : I → ℝ)
    (xs : List (List Bool × ((I → ℝ) → ℝ))) : List (List Bool × (ℝ × (ℝ × ℝ))) :=
  xs.map (fun a => (a.1,peRecord (peTaylorSplit K i w a.2 x).1 (peTaylorSplit K i w a.2 x).2))

noncomputable def peDecodeTaylor (xs : List (List Bool × (ℝ × (ℝ × ℝ)))) :
    List (List Bool × ℝ) :=
  xs.flatMap (fun a => [(false::a.1,a.2.1*a.2.2.2),(true::a.1,a.2.1*a.2.2.1)])

theorem pe_taylor_records_reconstruct {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (x : I → ℝ)
    (xs : List (List Bool × ((I → ℝ) → ℝ))) :
    peDecodeTaylor (peTaylorRecords K i w x xs) =
      (rectLedgerStep i w xs).map (fun a => (a.1,K*a.2 x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨h,f⟩
    have hpair := pe_reconstruct (peTaylorSplit K i w f x).1 (peTaylorSplit K i w f x).2
    simp only [peDecodeTaylor,peTaylorRecords,List.map_cons,List.flatMap_cons,
      List.cons_append,List.nil_append,rectLedgerStep]
    rw [hpair.1,hpair.2]
    -- use the induction statement with the same decoded tail
    rw [show (List.flatMap (fun a : List Bool × (ℝ × (ℝ × ℝ)) =>
        [(false::a.1,a.2.1*a.2.2.2),(true::a.1,a.2.1*a.2.2.1)])
        (List.map (fun a : List Bool × ((I → ℝ) → ℝ) =>
          (a.1,peRecord (peTaylorSplit K i w a.2 x).1 (peTaylorSplit K i w a.2 x).2)) xs)) =
        (rectLedgerStep i w xs).map (fun a => (a.1,K*a.2 x)) from ih]
    rfl

/-- The complete original forest branch list is reconstructed by normalizing
each actual parent independently at the final stage. This works for
arbitrary preceding Taylor history and does not invent orientation weights. -/
theorem pe_actual_forest_step_retained {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (s : List (I × ℕ))
    (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    peDecodeTaylor (peTaylorRecords K i w x (rectForestLedger s f)) =
      (rectForestLedger ((i,w)::s) f).map (fun a => (a.1,K*a.2 x)) := by
  exact pe_taylor_records_reconstruct K i w x (rectForestLedger s f)

/-- Normalize the actual remainder and EACH Taylor monomial using one
absolute denominator. None is the remainder; some k is the original
degree k. No monomial is discarded, even when it evaluates to zero. -/
noncomputable def peJetTerm {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    Option (Fin (w+1)) → ℝ
  | none => K*rectRemainder i w f x
  | some k => K*d4TaylorMonomial i k.val f x

theorem pe_jet_every_degree_reconstruct {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) (k : Option (Fin (w+1))) :
    peLedgerGross Finset.univ (peJetTerm K i w f x) *
      peLedgerShare Finset.univ (peJetTerm K i w f x) k = peJetTerm K i w f x k := by
  exact pe_ledger_reconstruct _ _ _ (Finset.mem_univ _)

theorem pe_jet_all_degrees_parent {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    (∑ k : Option (Fin (w+1)), peJetTerm K i w f x k)=K*f x := by
  rw [Fintype.sum_option]
  change K*rectRemainder i w f x + ∑ k : Fin (w+1), K*d4TaylorMonomial i k.val f x = _
  have he := Fin.sum_univ_eq_sum_range (fun k : ℕ => K*d4TaylorMonomial i k f x) (w+1)
  rw [he,← Finset.mul_sum]
  unfold d4TaylorMonomial rectRemainder rectJet
  ring

theorem pe_jet_normalized_full_reconstruction {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ) (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    peLedgerGross Finset.univ (peJetTerm K i w f x) *
      (∑ k : Option (Fin (w+1)),peLedgerShare Finset.univ (peJetTerm K i w f x) k) =
      K*f x := by
  rw [pe_ledger_directed_reconstruct,pe_jet_all_degrees_parent]

end V20Taylor

section V20Field
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}

/-- The actual outer chart union is independent of the internal scale
ratio: the root condition is at r^0 = 1, not at a variable grid scale.
All roots are retained; nonroot coordinates need not be bounded by L. -/
theorem pe_chart_union_exact (r L : ℝ) (hr : 0 < r) (hr1 : r < 1) (X : PhaseConfig n D) :
    (∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2) ↔
      Function.Injective (vertexCoordinates X) ∧
      (∀ i, phaseRepresentative (vertexCoordinates X) 1 i=i → ‖vertexCoordinates X i‖ ≤ L) := by
  constructor
  · rintro ⟨⟨p,b⟩,hX⟩
    have hv : vertexCoordinates X ∈ phaseVertexChart r L p b := hX
    have hi := phase_vertex_chart_injective r L hr.le p b _ hv
    obtain ⟨hB,_⟩ := phase_vertex_chart_parent r L hr hr1 p b _ hv hi
    refine ⟨hi,?_⟩
    intro i hrep
    have hz : phaseBirth (vertexCoordinates X) hi r hr hr1 i ≤ 0 :=
      (phase_birth_exact (vertexCoordinates X) hi r hr hr1 i 0).mp (by simpa using hrep)
    rw [hB i] at hz
    have hb : b i=0 := Nat.le_zero.mp hz
    have hv' := (hv i).2
    rw [if_pos hb] at hv'
    exact hv'.2
  · rintro ⟨hi,hroot⟩
    let x := vertexCoordinates X
    let p := phaseParent x hi r hr hr1
    let b := phaseBirth x hi r hr hr1
    refine ⟨(p,b),?_⟩
    change x ∈ phaseVertexChart r L p b
    intro i
    refine ⟨(phase_birth_exact x hi r hr hr1 i _).mpr le_rfl,?_⟩
    by_cases h : b i=0
    · have hrep : phaseRepresentative x 1 i=i := by
        have hh := (phase_birth_exact x hi r hr hr1 i 0).mpr (by change b i ≤ 0; omega)
        simpa using hh
      rw [if_pos h]
      refine ⟨?_,hroot i hrep⟩
      change phaseParent x hi r hr hr1 i = i
      unfold phaseParent
      rw [if_pos h]
    · rw [if_neg h]
      refine ⟨?_,?_⟩
      · change phaseRepresentative x (r^(b i-1)) i = phaseParent x hi r hr hr1 i
        unfold phaseParent
        rw [if_neg h]
      · exact ne_of_lt (phase_parent_connected_before_birth x hi r hr hr1 i 0 (by change 0 < b i; omega)).2

theorem pe_chart_union_independent (r r' L : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hr' : 0 < r') (hr'1 : r' < 1) (X : PhaseConfig n D) :
    (∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2) ↔
    (∃ a : PhaseCode n, X ∈ phasePhysicalChart r' L a.1 a.2) := by
  rw [pe_chart_union_exact r L hr hr1,pe_chart_union_exact r' L hr' hr'1]

/-- There is exactly one chart on the covered set. The choice here is an
implementation of that unique actual chart code, never a selection of
which physical contributors to retain. -/
noncomputable def peChartCorrected (r L A : ℝ) (g : Finset (Fin n) → ℕ)
    (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ := by
  classical
  exact if h : ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2 then
    forestCorrectedTest (Classical.choose h).1 (Classical.choose h).2 r A g f X else 0

noncomputable def peChartCut (r L A : ℝ) (g : Finset (Fin n) → ℕ)
    (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ := by
  classical
  exact if ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2 then
    f X - peChartCorrected r L A g f X else 0

theorem pe_chart_corrected_on (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D)
    (a : PhaseCode n) (hX : X ∈ phasePhysicalChart r L a.1 a.2) :
    peChartCorrected r L A g f X = forestCorrectedTest a.1 a.2 r A g f X := by
  classical
  have h : ∃ a : PhaseCode n,X ∈ phasePhysicalChart r L a.1 a.2 := ⟨a,hX⟩
  unfold peChartCorrected
  rw [dif_pos h]
  have he := phase_physical_chart_code_unique r L hr hr1
    (Classical.choose h).1 a.1 (Classical.choose h).2 a.2 X (Classical.choose_spec h) hX
  rw [he.1,he.2]

theorem pe_chart_cut_on (r L A : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D)
    (a : PhaseCode n) (hX : X ∈ phasePhysicalChart r L a.1 a.2) :
    peChartCut r L A g f X = f X - forestCorrectedTest a.1 a.2 r A g f X := by
  classical
  have h : ∃ a : PhaseCode n,X ∈ phasePhysicalChart r L a.1 a.2 := ⟨a,hX⟩
  rw [peChartCut,if_pos h,pe_chart_corrected_on r L A hr hr1 g f X a hX]

/-- On each actual chart the cut is exactly the total of the retained
Taylor responses, complementing the all-remainder branch of the ledger.
Its integrability separately from the original raw kernel is not asserted. -/
theorem pe_chart_price_edge_exact (r L A K : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (g : Finset (Fin n) → ℕ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D)
    (a : PhaseCode n) (hX : X ∈ phasePhysicalChart r L a.1 a.2) :
    K*peChartCorrected r L A g f X + K*peChartCut r L A g f X = K*f X := by
  rw [pe_chart_corrected_on r L A hr hr1 g f X a hX,
    pe_chart_cut_on r L A hr hr1 g f X a hX]
  ring

noncomputable def peGraphDensity (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ :=
  phaseGraphKernel edges src dst mass dirs X *
    peChartCorrected r L A (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X

/-- General global corrected density: retains every original chart,
integrates the full absolutely summable series, and never integrates
a divergent raw/Taylor component alone. -/
theorem pe_graph_density_integral (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 ≤ L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (f : PhaseConfig n D → ℝ) (hf : ContDiff ℝ ∞ f) :
    Integrable (peGraphDensity edges src dst mass dirs (q^n) L A f) ∧
      (∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a) =
      ∫ X,peGraphDensity edges src dst mass dirs (q^n) L A f X := by
  classical
  let r := q^n
  have hr : 0 < r := pow_pos hq _
  have hr1 : r < 1 := pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn)
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  let S : PhaseCode n → Set (PhaseConfig n D) := fun a => phasePhysicalChart r L a.1 a.2
  let U := ⋃ a,S a
  let H := peGraphDensity edges src dst mass dirs r L A f
  let R (a : PhaseCode n) (X : PhaseConfig n D) :=
    phaseGraphKernel edges src dst mass dirs X * forestCorrectedTest a.1 a.2 r A g f X
  have hm : ∀ a,MeasurableSet (S a) := fun a => phase_physical_chart_measurable r L a.1 a.2
  have hd : Pairwise (Disjoint on S) := fun a b hab =>
    phase_physical_charts_disjoint r L hr hr1 a.1 b.1 a.2 b.2 hab
  have hpt : ∀ a X,X ∈ S a → R a X=H X := by
    intro a X hX
    change _ = phaseGraphKernel edges src dst mass dirs X * peChartCorrected r L A g f X
    rw [pe_chart_corrected_on r L A hr hr1 g f X a hX]
  have hi : ∀ a,IntegrableOn H (S a) := by
    intro a
    apply (corrected_chart_integrable edges src dst mass dirs r L A hr hr1 hL hA hAb hNL f hf a).congr
    filter_upwards [ae_restrict_mem (hm a)] with X hX
    exact hpt a X hX
  have hsum := forest_corrected_graph_chart_L1_series edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f hf
  change Summable (fun a => ∫ X in S a, ‖R a X‖) at hsum
  have he : ∀ a,(∫ X in S a, ‖R a X‖) = ∫ X in S a, ‖H X‖ :=
    fun a => setIntegral_congr_fun (hm a) (fun X hX => congrArg norm (hpt a X hX))
  simp_rw [he] at hsum
  have hU := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have hcompl : ∀ X ∉ U,H X=0 := by
    intro X hX
    have hh : ¬ ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2 := by
      intro ⟨a,ha⟩
      exact hX (Set.mem_iUnion.mpr ⟨a,ha⟩)
    change phaseGraphKernel edges src dst mass dirs X * peChartCorrected r L A g f X=0
    simp [peChartCorrected,hh]
  have hInd : U.indicator H = H := by
    funext X
    by_cases hX : X ∈ U
    · exact indicator_of_mem hX _
    · rw [indicator_of_notMem hX,hcompl X hX]
  have hglobal : Integrable H := by
    rw [← hInd]
    exact (integrable_indicator_iff (MeasurableSet.iUnion hm)).mpr hU
  refine ⟨hglobal,?_⟩
  have hev : ∀ a,correctedChartIntegral edges src dst mass dirs r L A f a =
      ∫ X in S a,H X := fun a => setIntegral_congr_fun (hm a) (hpt a)
  change (∑' a,correctedChartIntegral edges src dst mass dirs r L A f a) = ∫ X,H X
  simp_rw [hev]
  rw [← integral_iUnion hm hd hU,← integral_indicator (MeasurableSet.iUnion hm),hInd]

/-- Define the relative correction directly from the TWO original local
Taylor-cut functions, not from a desired zero or a chosen constant. -/
noncomputable def peGraphResponse (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r r' L A A' : ℝ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ :=
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  phaseGraphKernel edges src dst mass dirs X *
    (peChartCut r' L A' g f X - peChartCut r L A g f X)

/-- On the common chart union the raw field cancels exactly, with the
signed difference of the actual Taylor cuts retained. Outside, both
corrected densities and cuts are zero. No assumption of matching cuts. -/
theorem pe_graph_response_pointwise (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r r' L A A' : ℝ) (hr : 0 < r) (hr1 : r < 1) (hr' : 0 < r') (hr'1 : r' < 1)
    (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) :
    peGraphDensity edges src dst mass dirs r L A f X -
      peGraphDensity edges src dst mass dirs r' L A' f X =
      peGraphResponse edges src dst mass dirs r r' L A A' f X := by
  classical
  have he := pe_chart_union_independent r r' L hr hr1 hr' hr'1 X
  by_cases h : ∃ a : PhaseCode n,X ∈ phasePhysicalChart r L a.1 a.2
  · have h' := he.mp h
    simp only [peGraphDensity,peGraphResponse,peChartCut,if_pos h,if_pos h']
    ring
  · have h' : ¬ ∃ a : PhaseCode n,X ∈ phasePhysicalChart r' L a.1 a.2 := fun hh => h (he.mpr hh)
    simp [peGraphDensity,peGraphResponse,peChartCut,peChartCorrected,h,h']

/-- This is the all-graph extension of V19's spectator response.
The two prescribed nonloop forest extensions and their original
absolute L1 estimates are sufficient. No cancellation axiom. -/
theorem pe_actual_response_integral (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' L A A' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hL : 0 ≤ L) (hA : 0 < A) (hA' : 0 < A')
    (hAb : max L ((n:ℝ)/(q^n)) ≤ A) (hAb' : max L ((n:ℝ)/(q'^n)) ≤ A')
    (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (T U : FullDists (PhaseConfig n D))
    (hT : forestChartPrescription edges src dst mass dirs q T)
    (hU : forestChartPrescription edges src dst mass dirs q' U)
    (f : FullTests (PhaseConfig n D))
    (hb : ∀ X ∈ tsupport f,∀ i,‖vertexCoordinates X i‖ ≤ L) :
    Integrable (peGraphResponse edges src dst mass dirs (q^n) (q'^n) L A A' f) ∧
    T.toLinearMap.toFun f - U.toLinearMap.toFun f =
      ∫ X,peGraphResponse edges src dst mass dirs (q^n) (q'^n) L A A' f X := by
  have ht := pe_graph_density_integral edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL f f.contDiff
  have hu := pe_graph_density_integral edges src dst mass dirs q' L A' hq' hq'1 hn hL hA' hAb' hNL f f.contDiff
  have he : (fun X => peGraphDensity edges src dst mass dirs (q^n) L A f X -
      peGraphDensity edges src dst mass dirs (q'^n) L A' f X) =
      peGraphResponse edges src dst mass dirs (q^n) (q'^n) L A A' f :=
    funext (pe_graph_response_pointwise edges src dst mass dirs (q^n) (q'^n) L A A'
      (pow_pos hq _) (pow_lt_one₀ hq.le hq1 (Nat.ne_of_gt hn))
      (pow_pos hq' _) (pow_lt_one₀ hq'.le hq'1 (Nat.ne_of_gt hn)) f)
  have hi := ht.1.sub hu.1
  change Integrable (fun X => peGraphDensity edges src dst mass dirs (q^n) L A f X -
      peGraphDensity edges src dst mass dirs (q'^n) L A' f X) at hi
  rw [he] at hi
  refine ⟨hi,?_⟩
  have eqT : T f = ∫ X,peGraphDensity edges src dst mass dirs (q^n) L A f X :=
    (hT f L A hL hA hAb hb).trans ht.2
  have eqU : U f = ∫ X,peGraphDensity edges src dst mass dirs (q'^n) L A' f X :=
    (hU f L A' hL hA' hAb' hb).trans hu.2
  calc
    T f - U f = _ := congrArg₂ (·-·) eqT eqU
    _ = _ := (integral_sub ht.1 hu.1).symm
    _ = _ := congrArg (fun g : PhaseConfig n D → ℝ => ∫ X,g X) he

end V20Field

section V20Application

variable {n D : ℕ} {ι : Type*}

/-- All three mathematical route endpoints have residual zero for the
actual *relative* field with its independently evaluated Taylor response.
Neither of the two original prescriptions is altered or dropped. -/
theorem pe_actual_all_three_relative_cancellation (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q q' L A A' : ℝ) (hq : 0 < q) (hq1 : q < 1) (hq' : 0 < q') (hq'1 : q' < 1)
    (hn : 0 < n) (hL : 0 ≤ L) (hA : 0 < A) (hA' : 0 < A')
    (hAb : max L ((n:ℝ)/(q^n)) ≤ A) (hAb' : max L ((n:ℝ)/(q'^n)) ≤ A')
    (hNL : ∀ e ∈ edges,src e ≠ dst e)
    (T U : FullDists (PhaseConfig n D))
    (hT : forestChartPrescription edges src dst mass dirs q T)
    (hU : forestChartPrescription edges src dst mass dirs q' U)
    (f : FullTests (PhaseConfig n D))
    (hb : ∀ X ∈ tsupport f,∀ i,‖vertexCoordinates X i‖ ≤ L) :
    let p := T f - U f
    let e := -(∫ X,peGraphResponse edges src dst mass dirs (q^n) (q'^n) L A A' f X)
    p+e=0 ∧
    (peSigned p e).1+(peSigned p e).2=0 ∧
    ((peRecord p e).1*(peRecord p e).2.1=p ∧
      (peRecord p e).1*(peRecord p e).2.2=e) ∧
    (∀ k : ℕ,
      (peOrbit true (p,e) (8*k)).1+(peOrbit true (p,e) (8*k)).2=0 ∧
      (peOrbit false (p,e) (8*k)).1+(peOrbit false (p,e) (8*k)).2=0 ∧
      (peAntipode (p,e)).1+(peAntipode (p,e)).2=0) ∧
    (peGross p e ≠ 0 → ∃ i : Fin 8, (i=2 ∨ i=6) ∧
      ∀ cw : Bool,∀ k : ℕ,
        peAddress (peOrbit cw (p,e) k).1 (peOrbit cw (p,e) k).2 =
          some (d4PhaseSlot (peWalk cw i k))) := by
  intro p e
  have hcut := (pe_actual_response_integral edges src dst mass dirs q q' L A A'
    hq hq1 hq' hq'1 hn hL hA hA' hAb hAb' hNL T U hT hU f hb).2
  have h : p+e=0 := by
    change (T f-U f) + -(∫ X,peGraphResponse edges src dst mass dirs (q^n) (q'^n) L A A' f X)=0
    exact add_eq_zero_iff_eq_neg.mpr (by rw [neg_neg]; exact hcut)
  exact ⟨h,(pe_normalized_cancellation_iff p e).mpr h,pe_reconstruct p e,
    fun k => pe_three_route_end_residuals (p,e) h k,
    fun hg => pe_orbit_actual_equilibrium_phase (p,e) h hg⟩

/-- Direct path-composition identity of the original Taylor cuts. No
hypothesis of coincident chart codes or normalization constants. -/
theorem pe_response_cocycle_pointwise (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r s t L A B C : ℝ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) :
    peGraphResponse edges src dst mass dirs r s L A B f X +
    peGraphResponse edges src dst mass dirs s t L B C f X =
    peGraphResponse edges src dst mass dirs r t L A C f X := by
  unfold peGraphResponse
  ring

theorem pe_response_reverse_pointwise (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r s L A B : ℝ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) :
    peGraphResponse edges src dst mass dirs r s L A B f X =
      - peGraphResponse edges src dst mass dirs s r L B A f X := by
  unfold peGraphResponse
  ring

/-- A nonzero actual discrepancy without a balancing contributor must
remain nonzero in the user's exact normalization. -/
theorem pe_positive_unbalanced (p : ℝ) (hp : 0 < p) :
    peSigned p 0 = (1,0) ∧ peAddress p 0 = some 2 := by
  simp [peSigned,peGross,peAddress,abs_of_pos hp,hp,hp.ne']

/-- Keep the established V18 obstruction as a negative control: the
unchanged actual distribution discrepancy cannot be normalized away. -/
theorem pe_spectator_unchanged_not_cancelled
    (T U : FullDists (PhaseConfig 3 4))
    (hT : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/4) T)
    (hU : forestChartPrescription (spectatorLeftEdges.disjSum spectatorRightEdges)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightSrc)
      (combinedEndpoint spectatorLeftEndpoint spectatorRightDst)
      (fun _ => 0) (fun _ => []) (1/2) U) :
    let f := phaseProductTest spectatorLeftTest spectatorRightTest
    let p := T f - U f
    peSigned p 0 = (1,0) ∧ peAddress p 0 = some 2 := by
  intro f p
  exact pe_positive_unbalanced p
    (sub_pos.mpr (spectator_actual_combined_nonfactorization T U hT hU).1)

end V20Application

end Wells.ContributionField
