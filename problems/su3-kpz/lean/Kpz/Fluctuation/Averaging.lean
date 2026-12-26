import Kpz.Fluctuation.InnerLimit

/-!
# Weak limits of averages

Suppose that for almost every label a family of fluctuations
converges strongly, with one integrable bound on its norm. Dominated
convergence gives the limit of the scalar product of the average
against every strongly converging vector.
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

open MeasureTheory

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
  {F : ℕ → ι → Hs d} {X Y : ℕ → Hs d} {w : ι → ℝ}

lemma Strong.real_smul (hx : Strong X) (c : ℝ) : Strong (fun N => c • X N) := by
  refine (hx.smul (c:ℂ)).congr (.of_forall fun N => ?_)
  ext1
  funext i
  exact (show c • X N i = (c:ℂ) * X N i from Complex.real_smul).symm

lemma Strong.bounded (hx : Strong X) : ∃ C, ∀ N, ‖X N‖ ≤ C := by
  obtain ⟨a,ha⟩ := hx.norm_limit
  obtain ⟨C,hC⟩ := ha.bddAbove_range
  exact ⟨C,fun N => hC (Set.mem_range_self _)⟩

def Paired (X Y : ℕ → Hs d) := ∃ x, Tendsto (fun N => ⟪X N,Y N⟫_ℝ) atTop (𝓝 x)

lemma Strong.paired (hx : Strong X) (hy : Strong Y) : Paired X Y := by
  obtain ⟨a,ha⟩ := (hx.add hy).norm_limit
  obtain ⟨b,hb⟩ := hx.norm_limit
  obtain ⟨c,hc⟩ := hy.norm_limit
  refine ⟨_,((((ha.pow 2).sub (hb.pow 2)).sub (hc.pow 2)).div_const 2).congr'
    (.of_forall fun N => ?_)⟩
  rw [norm_add_sq_real]
  ring

lemma Paired.symm (h : Paired X Y) : Paired Y X := by
  simpa only [Paired,real_inner_comm] using h

structure Dominated (μ : Measure ι) (F : ℕ → ι → Hs d) (w : ι → ℝ) : Prop where
  weight : Integrable w μ
  measurable : ∀ N, AEStronglyMeasurable (F N) μ
  bound : ∀ N, ∀ᵐ z ∂μ, ‖F N z‖ ≤ w z
  converges : ∀ᵐ z ∂μ, Strong (fun N => F N z)

def average (μ : Measure ι) (F : ℕ → ι → Hs d) (N : ℕ) := ∫ z, F N z ∂μ

namespace Dominated

variable (h : Dominated μ F w)

include h

lemma integrable (N : ℕ) : Integrable (F N) μ :=
  h.weight.mono' (h.measurable N) (h.bound N)

lemma norm_bound (N : ℕ) : ‖average μ F N‖ ≤ ∫ z, w z ∂μ :=
  norm_integral_le_of_norm_le h.weight (h.bound N)

lemma tested (hb : ∃ C, ∀ N, ‖X N‖ ≤ C)
    (hp : ∀ᵐ z ∂μ, Paired X (fun N => F N z)) :
    ∃ g : ι → ℝ, Integrable g μ ∧
      (∀ᵐ z ∂μ, Tendsto (fun N => ⟪X N,F N z⟫_ℝ) atTop (𝓝 (g z))) ∧
      Tendsto (fun N => ⟪X N,average μ F N⟫_ℝ) atTop (𝓝 (∫ z, g z ∂μ)) := by
  obtain ⟨C,hC⟩ := hb
  let P := fun N z => ⟪X N,F N z⟫_ℝ
  let g := fun z => limUnder atTop fun N => P N z
  have hg : ∀ᵐ z ∂μ, Tendsto (fun N => P N z) atTop (𝓝 (g z)) :=
    hp.mono fun _ hz => tendsto_nhds_limUnder hz
  have hm (N) : AEStronglyMeasurable (P N) μ :=
    aestronglyMeasurable_const.inner (h.measurable N)
  have hn (N) : ∀ᵐ z ∂μ, ‖P N z‖ ≤ C * w z := by
    filter_upwards [h.bound N] with z hz
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hC N) hz (norm_nonneg _) ((norm_nonneg _).trans (hC N)))
  have hw := h.weight.const_mul C
  refine ⟨g,hw.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hg) ?_,hg,?_⟩
  · filter_upwards [hg,ae_all_iff.mpr hn] with z hz h₁
    exact le_of_tendsto hz.norm (.of_forall h₁)
  · refine (tendsto_integral_of_dominated_convergence _ hm hw hn hg).congr' (.of_forall fun N => ?_)
    exact integral_inner (h.integrable N) _

lemma weak (hx : Strong X) : Paired X (average μ F) := by
  obtain ⟨_,_,_,ht⟩ := h.tested hx.bounded (h.converges.mono fun _ hz => hx.paired hz)
  exact ⟨_,ht⟩

end Dominated

end Kpz.Fluctuation
