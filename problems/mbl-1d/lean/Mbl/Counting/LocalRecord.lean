module

public import Mbl.Limits.Dynamics
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith

/-!
# Local records of a conserved block fluctuation

A finite-dimensional space of centered local observables is embedded
isometrically into the trace Hilbert space. The part of a local density
orthogonal to all conserved vectors is tested on disjoint translates.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.LocalRecord

open Mbl.Limits MeasureTheory Filter Finset
open scoped InnerProductSpace Topology

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Conserved part of the local observable at this location. -/
def record (D : Dynamics E) (e : K →ₗᵢ[ℂ] E) : K →L[ℂ] E :=
  D.fixed.starProjection ∘L e.toContinuousLinearMap

/-- The component of y that cannot be detected by any invariant observable. -/
def missing (D : Dynamics E) (e : K →ₗᵢ[ℂ] E) (y : K) : K :=
  (record D e).ker.starProjection y

theorem missing_zero (D : Dynamics E) (e : K →ₗᵢ[ℂ] E) (y : K) :
    D.conserved (e (missing D e y)) = 0 :=
  (record D e).ker.starProjection_apply_mem y

theorem missing_pair (D : Dynamics E) (e : K →ₗᵢ[ℂ] E) (y : K) :
    ⟪missing D e y, y⟫_ℂ = (‖missing D e y‖ ^ 2 : ℝ) := by
  have hp := (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := (record D e).ker) y) _
    ((record D e).ker.starProjection_apply_mem y)
  change ⟪missing D e y,y - missing D e y⟫_ℂ = 0 at hp
  rw [inner_sub_right,sub_eq_zero] at hp
  rw [hp,inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- A local density with zero missing part can be realized exactly as
the local restriction of the conserved part of a local observable. -/
theorem lift {D : Dynamics E} {e : K →ₗᵢ[ℂ] E} {y : K} (hz : missing D e y = 0) :
    ∃ g : K, ∀ f : K, ⟪e f, D.conserved (e g)⟫_ℂ = ⟪f,y⟫_ℂ := by
  let := FiniteDimensional.completeSpace ℂ K
  let A := record D e
  let B := (ContinuousLinearMap.adjoint A) ∘L A
  have hk : B.rangeᗮ = A.ker := by
    rw [B.orthogonal_range]
    simp only [B,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
    exact A.ker_adjoint_comp_self
  have hy : y ∈ A.kerᗮ := by
    have hh := Submodule.sub_starProjection_mem_orthogonal (K := A.ker) y
    change y - missing D e y ∈ A.kerᗮ at hh
    simpa only [hz,sub_zero] using hh
  rw [← hk,Submodule.orthogonal_orthogonal] at hy
  obtain ⟨g,hg⟩ := hy
  refine ⟨g,fun f => ?_⟩
  change (ContinuousLinearMap.adjoint A) (A g) = y at hg
  rw [← hg,ContinuousLinearMap.adjoint_inner_right]
  have ho := Submodule.starProjection_inner_eq_zero (e f) (D.conserved (e g))
    (D.fixed.starProjection_apply_mem (e g))
  rw [inner_sub_left,sub_eq_zero] at ho
  exact ho

/-- Every local vector with nonzero overlap has positive time memory. -/
theorem positive {D : Dynamics E} {e : K →ₗᵢ[ℂ] E} {y : K} (hz : missing D e y = 0)
    {f : K} (hf : ⟪f,y⟫_ℂ ≠ 0) : 0 < D.memory (e f) := by
  have h : D.conserved (e f) ≠ 0 := by
    intro hx
    have hmem : f ∈ (record D e).ker := hx
    have ha := Submodule.sub_starProjection_mem_orthogonal (K := (record D e).ker) y
    change y - missing D e y ∈ _ at ha
    rw [hz,sub_zero] at ha
    exact hf ((Submodule.mem_orthogonal _ _).mp ha _ hmem)
  exact pow_pos (norm_pos_iff.mpr h) 2

/-- A family of disjoint local subspaces loses at most the squared
norm of the nonconserved part of a single large fluctuation. -/
theorem packing {n : ℕ} (D : Dynamics E) (e : Fin n → K →ₗᵢ[ℂ] E)
    (y : Fin n → K) (Y : E)
    (ho : ∀ i j, i ≠ j → ∀ f g, ⟪e i f,e j g⟫_ℂ = 0)
    (hy : ∀ i f, ⟪e i f,Y⟫_ℂ = ⟪f,y i⟫_ℂ) :
    ∑ i, ‖missing D (e i) (y i)‖^2 ≤ ‖Y - D.conserved Y‖^2 := by
  let u := fun i => missing D (e i) (y i)
  let w := fun i => e i (u i)
  let W := ∑ i, w i
  have hw (i) : ⟪w i,D.conserved Y⟫_ℂ = 0 := by
    have h := Submodule.starProjection_inner_eq_zero (w i) (D.conserved Y)
      (D.fixed.starProjection_apply_mem Y)
    change ⟪w i - D.conserved (e i (u i)), D.conserved Y⟫_ℂ = 0 at h
    rw [show D.conserved (e i (u i)) = 0 from missing_zero _ _ _,sub_zero] at h
    exact h
  have hY (i) : ⟪w i,Y - D.conserved Y⟫_ℂ = (‖u i‖^2 : ℝ) := by
    rw [inner_sub_right,hw,sub_zero,hy i]
    exact missing_pair D (e i) (y i)
  have hW (i) : ⟪w i,W⟫_ℂ = (‖u i‖^2 : ℝ) := by
    unfold W
    rw [inner_sum, sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      simp only [w, LinearIsometry.norm_map]
      rfl
    · exact fun j _ hji => ho i j hji.symm _ _
    · simp
  have h₁ : ⟪W,Y - D.conserved Y⟫_ℂ = ⟪W,W⟫_ℂ := by
    change ⟪∑ i, w i,Y - D.conserved Y⟫_ℂ = ⟪∑ i, w i,W⟫_ℂ
    rw [sum_inner, sum_inner]
    exact sum_congr rfl fun i _ => (hY i).trans (hW i).symm
  have h₂ : ∑ i, ‖u i‖^2 = ‖W‖^2 := by
    apply Complex.ofReal_injective
    have hx : ⟪W,W⟫_ℂ = (‖W‖^2:ℝ) := by
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    rw [Complex.ofReal_sum,← hx]
    change _ = ⟪∑ i, w i,W⟫_ℂ
    rw [sum_inner]
    exact sum_congr rfl fun i _ => (hW i).symm
  have h₃ := norm_inner_le_norm W (Y - D.conserved Y) (𝕜 := ℂ)
  rw [h₁,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _)] at h₃
  refine h₂.trans_le ?_
  nlinarith [sq_nonneg (‖W‖ - ‖Y - D.conserved Y‖)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For n disjoint translates, stationarity makes the expected missing
weight n times its value at the original location. The hypothesis on
Y says that the mean lost squared norm per translate tends to zero. -/
theorem ae_missing {D : Ω → Dynamics E} {e : ℕ → K →ₗᵢ[ℂ] E} {y : ℕ → Ω → K}
    {Y : ℕ → Ω → E}
    (ho : ∀ i j, i ≠ j → ∀ f g, ⟪e i f,e j g⟫_ℂ = 0)
    (hy : ∀ n i, i < n → ∀ ω f, ⟪e i f,Y n ω⟫_ℂ = ⟪f,y i ω⟫_ℂ)
    (hm : ∀ i, Integrable (fun ω => ‖missing (D ω) (e i) (y i ω)‖^2) μ)
    (hs : ∀ i, (∫ ω, ‖missing (D ω) (e i) (y i ω)‖^2 ∂μ) =
      ∫ ω, ‖missing (D ω) (e 0) (y 0 ω)‖^2 ∂μ)
    (hi : ∀ n, Integrable (fun ω => ‖Y n ω - (D ω).conserved (Y n ω)‖^2) μ)
    (ht : Tendsto (fun n => (∫ ω, ‖Y n ω - (D ω).conserved (Y n ω)‖^2 ∂μ) / (n:ℝ))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, missing (D ω) (e 0) (y 0 ω) = 0 := by
  let w := fun i ω => ‖missing (D ω) (e i) (y i ω)‖^2
  have hn : 0 ≤ w 0 := fun _ => sq_nonneg _
  have hle : (∫ ω, w 0 ω ∂μ) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
    rw [le_div_iff₀ (Nat.cast_pos.mpr hpos)]
    have hb : (∫ ω, ∑ i : Fin n, w i.val ω ∂μ) ≤
        ∫ ω, ‖Y n ω - (D ω).conserved (Y n ω)‖^2 ∂μ := by
      refine integral_mono (integrable_finsetSum _ fun i _ => hm i.val) (hi n) ?_
      exact fun ω => packing (D ω) (fun i : Fin n => e i.val) (fun i => y i.val ω)
        (Y n ω) (fun i j h => ho _ _ (fun hh => h (Fin.ext hh)))
        (fun i => hy n i.val i.isLt ω)
    rw [integral_finsetSum _ (fun i _ => hm i.val)] at hb
    have hw (i : Fin n) : (∫ ω, w i.val ω ∂μ) = ∫ ω, w 0 ω ∂μ := hs _
    simp only [hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    rwa [mul_comm]
  have ha := (integral_eq_zero_iff_of_nonneg hn (hm 0)).mp
    (le_antisymm hle (integral_nonneg hn))
  filter_upwards [ha] with ω hω
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

end Mbl.Counting.LocalRecord

