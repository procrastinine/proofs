module

public import Kpz.Profile.WaveSquarePolynomialMoments

/-!
# Integrability of the random Cauchy projection

The norm of either multiplier is controlled by finitely many suprema
of the entries of the four analytic curves on a fixed disk. This gives
all moments, including the cubic moments for the rotation identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {n : ℕ}

lemma Disk.Dominated.continuous_map {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [TopologicalSpace X] [CompactSpace X] [Nonempty X] {F : Ω → C(X,ℂ)}
    (h : Disk.Dominated μ univ (fun x ω => F ω x))
    (hm : AEStronglyMeasurable F μ) : Disk.PolynomialMoments μ F := by
  refine ⟨hm,fun k => ?_⟩
  obtain ⟨M,hM,hb⟩ := h k
  apply ((integrable_const (μ:=μ) (1:ℝ)).add hM).mono' (hm.norm.pow k)
  filter_upwards [hb] with ω hω
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=X))
    (F ω).continuous.norm.continuousOn
  have hn : ‖F ω‖ ≤ ‖F ω x‖ := (ContinuousMap.norm_le_of_nonempty (F ω)).mpr
    fun y => hx (mem_univ y)
  rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),Pi.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn k).trans ?_
  have hg := hω x (mem_univ _)
  rw [Nat.mul_comm,pow_mul] at hg
  nlinarith [sq_nonneg (‖F ω x‖^k - 1)]

namespace Circle

open Square.Cauchy Disk Symbol

variable {μ : Measure (Disk.Table n)} [IsFiniteMeasure μ]

lemma wave_continuous : Continuous (wave (n:=n)) := by
  apply continuous_matrix
  intro i j
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hf := (Disk.Table.ratio_continuous (n:=n)).comp
    (continuous_fst.prodMk (((continuous_coordinate false).comp continuous_snd).prodMk
      ((continuous_coordinate true).comp continuous_snd)))
  convert hf.matrix_elem i j using 1
  funext p
  exact congrArg (fun M => M i j) (wave_at p.1 p.2)

lemma dualWave_continuous : Continuous (dualWave (n:=n)) := by
  apply continuous_matrix
  intro i j
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hf := (Disk.Table.reverse_continuous (n:=n)).comp
    (continuous_fst.prodMk (((continuous_coordinate false).comp continuous_snd).prodMk
      ((continuous_coordinate true).comp continuous_snd)))
  convert hf.matrix_elem i j using 1
  funext p
  exact congrArg (fun M => M i j) (dualWave_at p.1 p.2)

omit [IsFiniteMeasure μ] in
private lemma strong {E : Type*} [NormedAddCommGroup E] {f : Disk.Table n → E}
    (hc : Continuous f) : AEStronglyMeasurable f μ := hc.aestronglyMeasurable

lemma symbol_moments {F : Disk.Table n → Symbol.Table n} (hc : Continuous F)
    (h : MatrixBound μ univ (fun x A => value x (F A))) :
    PolynomialMoments μ (fun A => applyMatrix (F A)) := by
  have he (i j : Fin n) : Continuous (fun A => applyMatrix (F A) i j) :=
    continuous_multiplier.comp (hc.matrix_elem i j)
  refine PolynomialMoments.matrix (strong (continuous_matrix he)) ?_
  intro i j
  have hu := Disk.Dominated.continuous_map (F := fun A => F A i j) (h i j)
    (hc.matrix_elem i j).aestronglyMeasurable
  exact hu.mono (he i j).aestronglyMeasurable (.of_forall fun A => multiplier_norm (F A i j))

lemma wave_moments (h : Local μ) :
    PolynomialMoments μ (fun A => applyMatrix (wave A)) ∧
    PolynomialMoments μ (fun A => applyMatrix (dualWave A)) := by
  have hb : ∀ x ∈ (univ : Set Point), ‖near 1 (mode 1 x)‖ ≤ 2 ∧ ‖far 1 (mode 1 x)‖ ≤ 2 := by
    intro x _
    constructor
    · apply (norm_sub_le _ _).trans
      simp
      norm_num
    · apply (norm_add_le _ _).trans
      simp
      norm_num
  obtain ⟨h₁,h₂⟩ := h.both 1 2 hb
  constructor
  · apply symbol_moments wave_continuous
    simpa only [wave_at] using h₁
  apply symbol_moments dualWave_continuous
  simpa only [dualWave_at] using h₂

lemma rotor_moments (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization) (K₀ : Op Space) :
    PolynomialMoments μ (rotor K₀) := by
  obtain ⟨hw,hv⟩ := wave_moments h
  refine ((hv.mul (.constant μ (block n (hardy K₀)))).mul hw).congr ?_
  filter_upwards [hf] with A hA
  rw [rotor,projection,loopUnit_val hA,loopUnit_inverse hA]

end Circle

end Kpz.Profile.UniformColour.Certificate.Square
