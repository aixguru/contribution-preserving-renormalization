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
import ProofLibrary
@[expose] public section
namespace Wells.ContributionField
open scoped BigOperators
open Set TopologicalSpace
open scoped Distributions
open LineDeriv
open MeasureTheory
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable def massLaplaceMoment (k : ℕ) (m s : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, t^k * Real.exp (-s*t-m^2/(4*t))

private theorem bridge_massLaplaceMoment : @massLaplaceMoment = @Internal.massLaplaceMoment := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [massLaplaceMoment, Internal.massLaplaceMoment]

open Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology RealInnerProductSpace ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def spatialHeatKernel (m : ℝ) (x : E) : ℝ :=
  massLaplaceMoment 0 m (‖x‖^2) / (4*Real.pi^2)

private theorem bridge_spatialHeatKernel : @spatialHeatKernel = @Internal.spatialHeatKernel := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spatialHeatKernel, Internal.spatialHeatKernel, bridge_massLaplaceMoment]

noncomputable def mixedDerivative (f : E → ℝ) : List E → E → ℝ
  | [], x => f x
  | v::vs, x => deriv (fun t : ℝ => mixedDerivative f vs (x+t • v)) 0

private theorem bridge_mixedDerivative : @mixedDerivative = @Internal.mixedDerivative := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [mixedDerivative, Internal.mixedDerivative]
  |
    funext E instN instI f vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      funext x
      simp only [mixedDerivative, Internal.mixedDerivative, ih]

open Set Filter TopologicalSpace MeasureTheory
open scoped BigOperators Topology ENNReal
section Collision
variable {V P : Type*} [MetricSpace P]
def collisionGraph (x : V → P) (ρ : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ dist (x i) (x j) ≤ ρ
  symm := ⟨by intro i j h; exact ⟨Ne.symm h.1, by simpa [dist_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

private theorem bridge_collisionGraph : @collisionGraph = @Internal.collisionGraph := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [collisionGraph, Internal.collisionGraph]

def phaseConnected (x : V → P) (ρ : ℝ) (i j : V) : Prop :=
  (collisionGraph x ρ).Reachable i j

private theorem bridge_phaseConnected : @phaseConnected = @Internal.phaseConnected := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseConnected, Internal.phaseConnected, bridge_collisionGraph]

end Collision
section Parent
variable {P : Type*} [MetricSpace P] {n : ℕ}
noncomputable def phaseRepresentative (x : Fin n → P) (ρ : ℝ) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j => phaseConnected x ρ i j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl i⟩⟩

private theorem bridge_phaseRepresentative : @phaseRepresentative = @Internal.phaseRepresentative := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseRepresentative, Internal.phaseRepresentative, bridge_phaseConnected]

end Parent
section DisplacementVolume
variable {n D : ℕ}
def parentDisplacement (p : Fin n → Fin n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if p i = i then x i else x i - x (p i)

private theorem bridge_parentDisplacement : @parentDisplacement = @Internal.parentDisplacement := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [parentDisplacement, Internal.parentDisplacement]

def phaseCoordinateDisplacement (p : Fin n → Fin n) (X : Fin D → Fin n → ℝ) :
    Fin D → Fin n → ℝ := fun d => parentDisplacement p (X d)

private theorem bridge_phaseCoordinateDisplacement : @phaseCoordinateDisplacement = @Internal.phaseCoordinateDisplacement := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseCoordinateDisplacement, Internal.phaseCoordinateDisplacement, bridge_parentDisplacement]

theorem phase_coordinate_bijective (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    Function.Bijective (phaseCoordinateDisplacement (D := D) p) := by
  exact Internal.phase_coordinate_bijective p hp
end DisplacementVolume
section MeasurableCharts
variable {P : Type*} [MetricSpace P] {n D : ℕ}
def phaseVertexChart (r L : ℝ) (p : Fin n → Fin n) (b : Fin n → ℕ) :
    Set (Fin n → (Fin D → ℝ)) :=
  {x | ∀ i, phaseRepresentative x (r^(b i)) i = i ∧
    if b i = 0 then p i = i ∧ ‖x i‖ ≤ L
    else phaseRepresentative x (r^(b i-1)) i = p i ∧ p i ≠ i}

private theorem bridge_phaseVertexChart : @phaseVertexChart = @Internal.phaseVertexChart := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseVertexChart, Internal.phaseVertexChart, bridge_phaseRepresentative]

def vertexCoordinates (X : Fin D → Fin n → ℝ) (i : Fin n) (d : Fin D) : ℝ := X d i

private theorem bridge_vertexCoordinates : @vertexCoordinates = @Internal.vertexCoordinates := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [vertexCoordinates, Internal.vertexCoordinates]

def phasePhysicalChart (r L : ℝ) (p : Fin n → Fin n) (b : Fin n → ℕ) :
    Set (Fin D → Fin n → ℝ) :=
  vertexCoordinates ⁻¹' phaseVertexChart r L p b

private theorem bridge_phasePhysicalChart : @phasePhysicalChart = @Internal.phasePhysicalChart := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phasePhysicalChart, Internal.phasePhysicalChart, bridge_phaseVertexChart, bridge_vertexCoordinates]

end MeasurableCharts
section MultiscaleGraph
variable {n D : ℕ}
def codedPhaseLink (p : Fin n → Fin n) (b : Fin n → ℕ) (k : ℕ) (i j : Fin n) : Prop :=
  (j = p i ∧ k < b i) ∨ (i = p j ∧ k < b j)

private theorem bridge_codedPhaseLink : @codedPhaseLink = @Internal.codedPhaseLink := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [codedPhaseLink, Internal.codedPhaseLink]

noncomputable def phaseEuclideanDisplacement (X : Fin D → Fin n → ℝ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (vertexCoordinates X i - vertexCoordinates X j)

private theorem bridge_phaseEuclideanDisplacement : @phaseEuclideanDisplacement = @Internal.phaseEuclideanDisplacement := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseEuclideanDisplacement, Internal.phaseEuclideanDisplacement, bridge_vertexCoordinates]

end MultiscaleGraph
open Set MeasureTheory
section NestedPowerCounting
variable {n D : ℕ}
def requiredScaleGain (dimension singularity : ℕ) : ℕ :=
  singularity + 1 - dimension

private theorem bridge_requiredScaleGain : @requiredScaleGain = @Internal.requiredScaleGain := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [requiredScaleGain, Internal.requiredScaleGain]

end NestedPowerCounting
section ChartIntegration
variable {n D : ℕ}
noncomputable def phaseGraphKernel {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (X : Fin D → Fin n → ℝ) : ℝ :=
  ∏ e ∈ edges, mixedDerivative (spatialHeatKernel (mass e)) (dirs e)
    (phaseEuclideanDisplacement X (src e) (dst e))

private theorem bridge_phaseGraphKernel : @phaseGraphKernel = @Internal.phaseGraphKernel := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D ι edges src dst mass dirs X
    simp only [phaseGraphKernel, Internal.phaseGraphKernel, bridge_spatialHeatKernel, bridge_mixedDerivative, bridge_phaseEuclideanDisplacement]

end ChartIntegration
section ComponentPowerCounting
variable {n D : ℕ}
def blockInternalEdges {ι : Type*} (edges : Finset ι) (src dst : ι → Fin n)
    (B : Finset (Fin n)) : Finset ι :=
  edges.filter (fun e => src e ∈ B ∧ dst e ∈ B)

private theorem bridge_blockInternalEdges : @blockInternalEdges = @Internal.blockInternalEdges := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [blockInternalEdges, Internal.blockInternalEdges]

end ComponentPowerCounting
section ComponentGain
variable {n D : ℕ}
noncomputable def componentEdgeWeight {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (B : Finset (Fin n)) : ℕ :=
  ∑ e ∈ blockInternalEdges edges src dst B, weight e

private theorem bridge_componentEdgeWeight : @componentEdgeWeight = @Internal.componentEdgeWeight := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [componentEdgeWeight, Internal.componentEdgeWeight, bridge_blockInternalEdges]

noncomputable def componentRequiredGain {ι : Type*} (edges : Finset ι)
    (src dst : ι → Fin n) (weight : ι → ℕ) (D : ℕ) (B : Finset (Fin n)) : ℕ :=
  if 1 < B.card then requiredScaleGain (D*(B.card-1)) (componentEdgeWeight edges src dst weight B)
  else 0

private theorem bridge_componentRequiredGain : @componentRequiredGain = @Internal.componentRequiredGain := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [componentRequiredGain, Internal.componentRequiredGain, bridge_requiredScaleGain, bridge_componentEdgeWeight]

end ComponentGain
section CodedGain
variable {n D : ℕ}
noncomputable def codedRepresentative (p : Fin n → Fin n) (b : Fin n → ℕ)
    (k : ℕ) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j => Relation.ReflTransGen (codedPhaseLink p b k) i j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩

private theorem bridge_codedRepresentative : @codedRepresentative = @Internal.codedRepresentative := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [codedRepresentative, Internal.codedRepresentative, bridge_codedPhaseLink]

noncomputable def codedComponent (p : Fin n → Fin n) (b : Fin n → ℕ)
    (k : ℕ) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => codedRepresentative p b k i = a)

private theorem bridge_codedComponent : @codedComponent = @Internal.codedComponent := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [codedComponent, Internal.codedComponent, bridge_codedRepresentative]

end CodedGain
open Set MeasureTheory
section PersistentForest
variable {n D : ℕ}
noncomputable def forestOccurrences (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) :
    Finset (ℕ × Fin n) :=
  ((Finset.range M).product Finset.univ).filter
    (fun ka => 1 < (codedComponent p b ka.1 ka.2).card)

private theorem bridge_forestOccurrences : @forestOccurrences = @Internal.forestOccurrences := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestOccurrences, Internal.forestOccurrences, bridge_codedComponent]

noncomputable def persistentForest (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ) :
    Finset (Finset (Fin n)) :=
  (forestOccurrences p b M).image (fun ka => codedComponent p b ka.1 ka.2)

private theorem bridge_persistentForest : @persistentForest = @Internal.persistentForest := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [persistentForest, Internal.persistentForest, bridge_codedComponent, bridge_forestOccurrences]

noncomputable def forestLifetime (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (B : Finset (Fin n)) : ℕ :=
  ((forestOccurrences p b M).filter (fun ka => codedComponent p b ka.1 ka.2 = B)).card

private theorem bridge_forestLifetime : @forestLifetime = @Internal.forestLifetime := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestLifetime, Internal.forestLifetime, bridge_codedComponent, bridge_forestOccurrences]

end PersistentForest
section ForestDilation
variable {n D : ℕ}
abbrev forestActs (p : Fin n → Fin n) (B : Finset (Fin n)) (i : Fin n) : Prop :=
  p i ≠ i ∧ i ∈ B ∧ p i ∈ B
noncomputable def forestScaleFactor (p : Fin n → Fin n) (F : Finset (Finset (Fin n)))
    (t : Finset (Fin n) → ℝ) (i : Fin n) : ℝ := by
  classical
  exact ∏ B ∈ F, if forestActs p B i then t B else 1

private theorem bridge_forestScaleFactor : @forestScaleFactor = @Internal.forestScaleFactor := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestScaleFactor, Internal.forestScaleFactor]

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

private theorem bridge_forestParentLinear : @forestParentLinear = @Internal.forestParentLinear := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestParentLinear, Internal.forestParentLinear, bridge_parentDisplacement, bridge_phaseCoordinateDisplacement]

noncomputable def forestParentEquiv (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) :
    (Fin D → Fin n → ℝ) ≃ₗ[ℝ] (Fin D → Fin n → ℝ) :=
  LinearEquiv.ofBijective (forestParentLinear p) (phase_coordinate_bijective p hp)

private theorem bridge_forestParentEquiv : @forestParentEquiv = @Internal.forestParentEquiv := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestParentEquiv, Internal.forestParentEquiv, bridge_forestParentLinear]

noncomputable def forestApply (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ)
    (Y : Fin D → Fin n → ℝ) : Fin D → Fin n → ℝ :=
  (forestParentEquiv p hp).symm (fun d i => forestScaleFactor p F t i * Y d i)

private theorem bridge_forestApply : @forestApply = @Internal.forestApply := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestApply, Internal.forestApply, bridge_forestScaleFactor, bridge_forestParentEquiv]

noncomputable def forestNormalizedCoordinates (p : Fin n → Fin n) (b : Fin n → ℕ)
    (r : ℝ) (X : Fin D → Fin n → ℝ) : Fin D → Fin n → ℝ :=
  fun d i => phaseCoordinateDisplacement p X d i / r^(b i)

private theorem bridge_forestNormalizedCoordinates : @forestNormalizedCoordinates = @Internal.forestNormalizedCoordinates := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestNormalizedCoordinates, Internal.forestNormalizedCoordinates, bridge_phaseCoordinateDisplacement]

end ForestDilation
section RectangularTaylor
variable {I : Type*} [Fintype I] [DecidableEq I]
def scaleAxis (i : I) : I → ℝ := Pi.single i 1

private theorem bridge_scaleAxis : @scaleAxis = @Internal.scaleAxis := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [scaleAxis, Internal.scaleAxis]

noncomputable def rectPartial (i : I) (f : (I → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (scaleAxis i)

private theorem bridge_rectPartial : @rectPartial = @Internal.rectPartial := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [rectPartial, Internal.rectPartial, bridge_scaleAxis]

noncomputable def rectPartialN (i : I) : ℕ → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | 0, f => f
  | k+1, f => rectPartial i (rectPartialN i k f)

private theorem bridge_rectPartialN : @rectPartialN = @Internal.rectPartialN := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [rectPartialN, Internal.rectPartialN, bridge_rectPartial]
  |
    funext I instD i k
    induction k with
    | zero => rfl
    | succ k ih =>
      funext f
      simp only [rectPartialN, Internal.rectPartialN, ih, bridge_rectPartial]

noncomputable def rectJet (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (w+1), ((k.factorial : ℝ)⁻¹ * (x i)^k) *
    rectPartialN i k f (Function.update x i 0)

private theorem bridge_rectJet : @rectJet = @Internal.rectJet := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext I instD i w f x
    simp only [rectJet, Internal.rectJet, bridge_rectPartialN]

noncomputable def rectRemainder (i : I) (w : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  f x - rectJet i w f x

private theorem bridge_rectRemainder : @rectRemainder = @Internal.rectRemainder := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext I instD i w f x
    simp only [rectRemainder, Internal.rectRemainder, bridge_rectJet]

noncomputable def rectForestRemainder : List (I × ℕ) → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | [], f => f
  | (i,w)::s, f => rectRemainder i w (rectForestRemainder s f)

private theorem bridge_rectForestRemainder : @rectForestRemainder = @Internal.rectForestRemainder := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [rectForestRemainder, Internal.rectForestRemainder, bridge_rectRemainder]
  |
    funext I instD s
    induction s with
    | nil => rfl
    | cons v s ih =>
      rcases v with ⟨i,w⟩
      funext f
      simp only [rectForestRemainder, Internal.rectForestRemainder, ih, bridge_rectRemainder]

end RectangularTaylor
section PhysicalForestTaylor
variable {n D : ℕ}
abbrev ForestParameter (n D : ℕ) := Sum (Finset (Fin n)) (Fin D × Fin n)
noncomputable def physicalForestStages (F : Finset (Finset (Fin n)))
    (g : Finset (Fin n) → ℕ) : List (ForestParameter n D × ℕ) :=
  ((F.filter (fun B => 0 < g B)).toList.map (fun B => (Sum.inl B,g B-1)))

private theorem bridge_physicalForestStages : @physicalForestStages = @Internal.physicalForestStages := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [physicalForestStages, Internal.physicalForestStages]

noncomputable def forestPullback (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (F : Finset (Finset (Fin n))) (A : ℝ) (f : (Fin D → Fin n → ℝ) → ℝ)
    (z : ForestParameter n D → ℝ) : ℝ :=
  f (forestApply p hp F (fun B => z (Sum.inl B))
    (fun d i => A*(2*z (Sum.inr (d,i))-1)))

private theorem bridge_forestPullback : @forestPullback = @Internal.forestPullback := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestPullback, Internal.forestPullback, bridge_forestApply]

noncomputable def forestParameterPoint (p : Fin n → Fin n) (b : Fin n → ℕ) (M : ℕ)
    (r A : ℝ) (X : Fin D → Fin n → ℝ) : ForestParameter n D → ℝ :=
  Sum.elim (fun B => r^(forestLifetime p b M B))
    (fun di => (forestNormalizedCoordinates p b r X di.1 di.2/A+1)/2)

private theorem bridge_forestParameterPoint : @forestParameterPoint = @Internal.forestParameterPoint := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [forestParameterPoint, Internal.forestParameterPoint, bridge_forestLifetime, bridge_forestNormalizedCoordinates]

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

private theorem bridge_forestCorrectedTest : @forestCorrectedTest = @Internal.forestCorrectedTest := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D p b r A g f X
    simp only [forestCorrectedTest, Internal.forestCorrectedTest, bridge_persistentForest, bridge_rectForestRemainder, bridge_physicalForestStages, bridge_forestPullback, bridge_forestParameterPoint]

end PhysicalForestTaylor
open scoped ContDiff
open scoped ContDiff
open Set MeasureTheory
section V8OffDiagonal
open Set Filter TopologicalSpace
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {n D : ℕ}
def phaseRegularLocus (n D : ℕ) : Set (Fin D → Fin n → ℝ) :=
  {X | Function.Injective (vertexCoordinates X)}

private theorem bridge_phaseRegularLocus : @phaseRegularLocus = @Internal.phaseRegularLocus := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseRegularLocus, Internal.phaseRegularLocus, bridge_vertexCoordinates]

end V8OffDiagonal
section V8Seminorm
open Set TopologicalSpace
open scoped Distributions
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {n D : ℕ}
abbrev PhaseConfig (n D : ℕ) := Fin D → Fin n → ℝ
end V8Seminorm
section V8Chart
open Set MeasureTheory TopologicalSpace
open scoped Distributions
variable {n D : ℕ}
variable {ι : Type*}
abbrev PhaseCode (n : ℕ) := (Fin n → Fin n) × (Fin n → ℕ)
noncomputable def correctedChartIntegral (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r L A : ℝ) (f : PhaseConfig n D → ℝ) (a : PhaseCode n) : ℝ :=
  ∫ X in phasePhysicalChart r L a.1 a.2,
    phaseGraphKernel edges src dst mass dirs X *
    forestCorrectedTest a.1 a.2 r A (componentRequiredGain edges src dst (fun e => (dirs e).length+2) D) f X

private theorem bridge_correctedChartIntegral : @correctedChartIntegral = @Internal.correctedChartIntegral := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D ι edges src dst mass dirs r L A f a
    simp only [correctedChartIntegral, Internal.correctedChartIntegral, bridge_phasePhysicalChart, bridge_phaseGraphKernel, bridge_componentRequiredGain, bridge_forestCorrectedTest]

end V8Chart
section V8Local
open Set MeasureTheory TopologicalSpace
open scoped Distributions
variable {n D : ℕ} {ι : Type*}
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
  simpa only [bridge_correctedChartIntegral, bridge_phaseRegularLocus, bridge_phaseGraphKernel] using
    Internal.forest_renormalized_bounded_ball edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL
/-- Expose the absolute summability already proved in V20 and certify the
    chart sum with HasSum, for the same bounded-ball distribution. -/
theorem forest_renormalized_bounded_ball_hasSum {ι : Type*}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (q L A : ℝ) (hq : 0 < q) (hq1 : q < 1) (hn : 0 < n) (hL : 0 < L)
    (hA : 0 < A) (hAb : max L ((n:ℝ)/(q^n)) ≤ A)
    (hNL : ∀ e ∈ edges, src e ≠ dst e) :
    ∃ T : 𝓓'(⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩, ℝ),
      (∀ f : 𝓓(⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩, ℝ),
        Summable (fun a => ‖correctedChartIntegral edges src dst mass dirs (q^n) L A f a‖) ∧
        HasSum (fun a => correctedChartIntegral edges src dst mass dirs (q^n) L A f a) (T f)) ∧
      (∀ f : 𝓓(⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩, ℝ), tsupport f ⊆ phaseRegularLocus n D →
        T f = ∫ X, phaseGraphKernel edges src dst mass dirs X * f X) := by
  obtain ⟨T,hT,hreg⟩ := forest_renormalized_bounded_ball edges src dst mass dirs q L A hq hq1 hn hL hA hAb hNL
  obtain ⟨_,hInternal,_⟩ := Internal.forest_renormalized_distribution
    (Ω := ⟨Metric.ball (0 : PhaseConfig n D) L, Metric.isOpen_ball⟩)
    edges src dst mass dirs q L A hq hq1 hn hL.le hA hAb hNL
  refine ⟨T, ?_, hreg⟩
  intro f
  have ha : Summable (fun a => ‖correctedChartIntegral edges src dst mass dirs (q^n) L A f a‖) := by
    simpa only [bridge_correctedChartIntegral] using (hInternal f).1
  refine ⟨ha, ?_⟩
  rw [hT f]
  exact ha.of_norm.hasSum
end V8Local
section V9Global
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}
theorem phase_compact_vertex_bound (K : Set (PhaseConfig n D)) (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ X ∈ K, ∀ i, ‖vertexCoordinates X i‖ ≤ L := by
  exact Internal.phase_compact_vertex_bound K hK
end V9Global
section V10Counterterms
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
variable {n D : ℕ} {ι : Type*}
def forestChartPrescription {Ω : Opens (PhaseConfig n D)}
    (edges : Finset ι) (src dst : ι → Fin n) (mass : ι → ℝ)
    (dirs : ι → List (EuclideanSpace ℝ (Fin D))) (q : ℝ) (T : 𝓓'(Ω, ℝ)) : Prop :=
  ∀ (f : 𝓓(Ω, ℝ)) (L A : ℝ), 0 ≤ L → 0 < A →
    max L ((n:ℝ)/(q^n)) ≤ A →
    (∀ X ∈ tsupport f, ∀ i, ‖vertexCoordinates X i‖ ≤ L) →
    T f = ∑' a, correctedChartIntegral edges src dst mass dirs (q^n) L A f a

private theorem bridge_forestChartPrescription : @forestChartPrescription = @Internal.forestChartPrescription := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D ι Ω edges src dst mass dirs q T
    simp only [forestChartPrescription, Internal.forestChartPrescription, bridge_vertexCoordinates, bridge_correctedChartIntegral]

end V10Counterterms
section V14TestDivision
open Set Filter MeasureTheory TopologicalSpace Function WithSeminorms
open scoped ContDiff Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
abbrev FullTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  TestFunction (⊤ : Opens E) ℝ ⊤
end V14TestDivision
section V15Action
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev FullDists (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  FullTests E →L[ℝ] ℝ
variable [FiniteDimensional ℝ E]
end V15Action
section V17Split
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ}
noncomputable def phaseLeft (n m D : ℕ) : PhaseConfig (n+m) D →L[ℝ] PhaseConfig n D :=
  (show PhaseConfig (n+m) D →ₗ[ℝ] PhaseConfig n D from
    {toFun := fun X d i => X d (Fin.castAdd m i)
     map_add' := by intros; rfl
     map_smul' := by intros; rfl}).toContinuousLinearMap

private theorem bridge_phaseLeft : @phaseLeft = @Internal.phaseLeft := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseLeft, Internal.phaseLeft]

noncomputable def phaseRight (n m D : ℕ) : PhaseConfig (n+m) D →L[ℝ] PhaseConfig m D :=
  (show PhaseConfig (n+m) D →ₗ[ℝ] PhaseConfig m D from
    {toFun := fun X d i => X d (Fin.natAdd n i)
     map_add' := by intros; rfl
     map_smul' := by intros; rfl}).toContinuousLinearMap

private theorem bridge_phaseRight : @phaseRight = @Internal.phaseRight := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseRight, Internal.phaseRight]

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

private theorem bridge_phaseProductTest : @phaseProductTest = @Internal.phaseProductTest := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseProductTest, Internal.phaseProductTest, bridge_vertexCoordinates, bridge_phaseLeft, bridge_phaseRight]

end V17Split
section V17GraphSplit
open Set Filter MeasureTheory TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ} {ι κ : Type*}
def combinedEndpoint (s : ι → Fin n) (t : κ → Fin m) : ι ⊕ κ → Fin (n+m) :=
  Sum.elim (fun i => Fin.castAdd m (s i)) (fun j => Fin.natAdd n (t j))

private theorem bridge_combinedEndpoint : @combinedEndpoint = @Internal.combinedEndpoint := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [combinedEndpoint, Internal.combinedEndpoint]

end V17GraphSplit
section V17Defect
open Set Filter TopologicalSpace Function
open scoped ContDiff Distributions Topology BigOperators
variable {n m D : ℕ}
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

private theorem bridge_phaseProductBilinear : @phaseProductBilinear = @Internal.phaseProductBilinear := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [phaseProductBilinear, Internal.phaseProductBilinear, bridge_phaseLeft, bridge_phaseRight, bridge_phaseProductTest]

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

private theorem bridge_combinedFactorizationDefect : @combinedFactorizationDefect = @Internal.combinedFactorizationDefect := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [combinedFactorizationDefect, Internal.combinedFactorizationDefect, bridge_phaseProductBilinear]

end V17Defect
section V18Collapse
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
variable {D : ℕ}
def spectatorCollapse (X : PhaseConfig 3 D) : PhaseConfig 3 D :=
  fun d i => X d (if i=2 then 1 else i)

private theorem bridge_spectatorCollapse : @spectatorCollapse = @Internal.spectatorCollapse := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spectatorCollapse, Internal.spectatorCollapse]

end V18Collapse
section V18Shell
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
noncomputable def spectatorWitness : PhaseConfig 3 4 := fun d i =>
  if d = 0 then if i=0 then 1/2 else if i=1 then 0 else 1/16 else 0

private theorem bridge_spectatorWitness : @spectatorWitness = @Internal.spectatorWitness := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spectatorWitness, Internal.spectatorWitness]

end V18Shell
section V18Final
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
abbrev spectatorLeftEdges : Finset (Fin 0) := ∅
abbrev spectatorRightEdges : Finset (Fin 2) := Finset.univ
abbrev spectatorLeftEndpoint : Fin 0 → Fin 1 := Fin.elim0
abbrev spectatorRightSrc : Fin 2 → Fin 2 := fun _ => 0
abbrev spectatorRightDst : Fin 2 → Fin 2 := fun _ => 1
noncomputable def spectatorScalarBump (x : ℝ) : ContDiffBump x :=
  ⟨1,2,by norm_num,by norm_num⟩

private theorem bridge_spectatorScalarBump : @spectatorScalarBump = @Internal.spectatorScalarBump := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spectatorScalarBump, Internal.spectatorScalarBump]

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

private theorem bridge_spectatorBumpTest : @spectatorBumpTest = @Internal.spectatorBumpTest := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spectatorBumpTest, Internal.spectatorBumpTest, bridge_spectatorScalarBump]

noncomputable def spectatorLeftTest : FullTests (PhaseConfig 1 4) :=
  spectatorBumpTest (phaseLeft 1 2 4 (spectatorCollapse spectatorWitness))

private theorem bridge_spectatorLeftTest : @spectatorLeftTest = @Internal.spectatorLeftTest := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spectatorLeftTest, Internal.spectatorLeftTest, bridge_phaseLeft, bridge_spectatorCollapse, bridge_spectatorWitness, bridge_spectatorBumpTest]

noncomputable def spectatorRightTest : FullTests (PhaseConfig 2 4) :=
  spectatorBumpTest (phaseRight 1 2 4 (spectatorCollapse spectatorWitness))

private theorem bridge_spectatorRightTest : @spectatorRightTest = @Internal.spectatorRightTest := by
  first
  | rfl
  | with_unfolding_all rfl
  | simp only [spectatorRightTest, Internal.spectatorRightTest, bridge_phaseRight, bridge_spectatorCollapse, bridge_spectatorWitness, bridge_spectatorBumpTest]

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
  simpa only [bridge_forestChartPrescription, bridge_combinedEndpoint, bridge_combinedFactorizationDefect,
    bridge_spectatorLeftTest, bridge_spectatorRightTest] using Internal.spectator_counterexample_exists
end V18Final
section V20Taylor
open scoped BigOperators
noncomputable def peLedgerGross {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, |a i|
noncomputable def peLedgerShare {ι : Type*} (s : Finset ι) (a : ι → ℝ) (i : ι) : ℝ :=
  a i/peLedgerGross s a
theorem pe_ledger_reconstruct {ι : Type*} (s : Finset ι) (a : ι → ℝ) (i : ι)
    (hi : i ∈ s) : peLedgerGross s a * peLedgerShare s a i = a i := by
  exact Internal.pe_ledger_reconstruct s a i hi
end V20Taylor
section V20Field
open Set MeasureTheory Filter TopologicalSpace Function
open scoped BigOperators ContDiff Distributions Topology
variable {n D : ℕ} {ι : Type*}
noncomputable def peChartCorrected (r L A : ℝ) (g : Finset (Fin n) → ℕ)
    (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ := by
  classical
  exact if h : ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2 then
    forestCorrectedTest (Classical.choose h).1 (Classical.choose h).2 r A g f X else 0

private theorem bridge_peChartCorrected : @peChartCorrected = @Internal.peChartCorrected := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D r L A g f X
    unfold peChartCorrected Internal.peChartCorrected
    by_cases h : ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2
    · have h' : ∃ a : Internal.PhaseCode n, X ∈ Internal.phasePhysicalChart r L a.1 a.2 := by exact h
      simp only [dif_pos h, dif_pos h', bridge_forestCorrectedTest] <;> rfl
    · have h' : ¬ ∃ a : Internal.PhaseCode n, X ∈ Internal.phasePhysicalChart r L a.1 a.2 := by exact h
      simp only [dif_neg h, dif_neg h'] <;> rfl

noncomputable def peChartCut (r L A : ℝ) (g : Finset (Fin n) → ℕ)
    (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ := by
  classical
  exact if ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2 then
    f X - peChartCorrected r L A g f X else 0

private theorem bridge_peChartCut : @peChartCut = @Internal.peChartCut := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D r L A g f X
    unfold peChartCut Internal.peChartCut
    by_cases h : ∃ a : PhaseCode n, X ∈ phasePhysicalChart r L a.1 a.2
    · have h' : ∃ a : Internal.PhaseCode n, X ∈ Internal.phasePhysicalChart r L a.1 a.2 := by exact h
      simp only [if_pos h, if_pos h', bridge_peChartCorrected] <;> rfl
    · have h' : ¬ ∃ a : Internal.PhaseCode n, X ∈ Internal.phasePhysicalChart r L a.1 a.2 := by exact h
      simp only [if_neg h, if_neg h'] <;> rfl

noncomputable def peGraphResponse (edges : Finset ι)
    (src dst : ι → Fin n) (mass : ι → ℝ) (dirs : ι → List (EuclideanSpace ℝ (Fin D)))
    (r r' L A A' : ℝ) (f : PhaseConfig n D → ℝ) (X : PhaseConfig n D) : ℝ :=
  let g := componentRequiredGain edges src dst (fun e => (dirs e).length+2) D
  phaseGraphKernel edges src dst mass dirs X *
    (peChartCut r' L A' g f X - peChartCut r L A g f X)

private theorem bridge_peGraphResponse : @peGraphResponse = @Internal.peGraphResponse := by
  first
  | rfl
  | with_unfolding_all rfl
  |
    funext n D ι edges src dst mass dirs r r' L A A' f X
    simp only [peGraphResponse, Internal.peGraphResponse, bridge_phaseGraphKernel, bridge_componentRequiredGain, bridge_peChartCut]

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
  have hTi : Internal.forestChartPrescription edges src dst mass dirs q T := by
    simpa only [bridge_forestChartPrescription] using hT
  have hUi : Internal.forestChartPrescription edges src dst mass dirs q' U := by
    simpa only [bridge_forestChartPrescription] using hU
  simpa only [bridge_peGraphResponse] using
    Internal.pe_actual_response_integral edges src dst mass dirs q q' L A A' hq hq1 hq' hq'1 hn hL hA hA' hAb hAb' hNL T U hTi hUi f hb
end V20Field
end Wells.ContributionField
