import Kpz.Fluctuation.Diagonal
import Kpz.Fluctuation.Sampling

/-!
# Passing to integrated fluctuation vectors

Testing against an arbitrary strong sequence reduces the limit of a vector
integral to scalar dominated convergence.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
  {F : ℕ → ι → Hs d} {w : ι → ℝ} {f : ι → Space d}

lemma Dominated.vec_integral (h : Dominated μ F w) (hf : Integrable f μ)
    (he : ∀ᵐ i ∂μ, ∃ hi : Strong (fun N => F N i), hi.vec = f i) :
    h.strong.vec = ∫ i, f i ∂μ := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨X,hx,rfl⟩ := representative x
  obtain ⟨C,hC⟩ := hx.bounded
  let P := fun N i => ⟪X N,F N i⟫_ℂ
  have hm (N) : AEStronglyMeasurable (P N) μ :=
    aestronglyMeasurable_const.inner (h.measurable N)
  have hn (N) : ∀ᵐ i ∂μ, ‖P N i‖ ≤ C * w i := by
    filter_upwards [h.bound N] with i hi
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hC N) hi (norm_nonneg _) ((norm_nonneg _).trans (hC N)))
  have hp : ∀ᵐ i ∂μ, Tendsto (fun N => P N i) atTop (𝓝 ⟪hx.vec,f i⟫_ℂ) := by
    filter_upwards [he] with i hi
    obtain ⟨hi,hv⟩ := hi
    rw [← hv]
    exact hx.vec_inner hi
  rw [← integral_inner hf]
  refine tendsto_nhds_unique (hx.vec_inner h.strong)
    ((tendsto_integral_of_dominated_convergence _ hm (h.weight.const_mul C) hn hp).congr'
      (.of_forall fun N => ?_))
  exact integral_inner (h.integrable N) _


lemma strong_continuous {E : Type*} [MetricSpace E] {g : E → Space d}
    (Y : ℕ → E → Hs d)
    (h : ∀ (p : E) (s : ℕ → E), Tendsto s atTop (𝓝 p) →
      ∃ hy : Strong (fun N => Y N (s N)), hy.vec = g p) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  obtain ⟨hx,he⟩ := h p _ tendsto_const_nhds
  have hc : ContinuousAt (fun q => ‖g q - g p‖) p := by
    refine continuous_of_diagonal (fun N q => ‖Y N q - Y N p‖) (fun q => ?_) ?_
    · obtain ⟨hy,hy'⟩ := h q _ tendsto_const_nhds
      rw [← he,← hy']
      exact hy.vec_distance hx
    · intro s hs
      obtain ⟨hy,hy'⟩ := h p s hs
      simpa only [he,hy'] using hy.vec_distance hx
  simpa only [sub_self,norm_zero] using hc.tendsto

lemma floor_scaled {x a : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    (ha : Tendsto a atTop atTop) (hn : ∀ᶠ n in atTop, 0 ≤ x n) :
    Tendsto (fun n => (⌊a n*x n⌋₊ : ℝ) / a n) atTop (𝓝 y) := by
  have h := hx.sub (tendsto_const_nhds.div_atTop (a:=1) ha)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hx ?_ ?_
  · filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
    rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith [Nat.lt_floor_add_one (a n*x n)]
  · filter_upwards [ha.eventually (eventually_gt_atTop 0),hn] with n h₁ h₂
    rw [div_le_iff₀ h₁,mul_comm (x n)]
    exact Nat.floor_le (mul_nonneg h₁.le h₂)

end Kpz.Fluctuation
