module

public import Quench.Three.Characters.Count

/-!
# Thermal weights in each spectral window

The momentum of every matching line is exact. Therefore the mean
Boltzmann weight at a fixed tilt and aspect ratio is controlled by
the continuous dependence on the scaled energy alone.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

variable {n : ℕ} (S : RowSpectrum Colour n) (A w : ℝ) (a : Label)
  {ι : Type*} {N : ι → ℕ} {f : Filter ι} {m : Label → ℕ}

def Label.tilt (a : Label) (w : ℝ) :=
  cosh (π*w) * a.rate + sinh (π*w) * a.momentum

def Label.weight (a : Label) (A w : ℝ) := exp (-A * a.tilt w)

def term (i : Fin n → Colour) :=
  exp (-A * (cosh (π*w) * S.scaled normalization i + sinh (π*w) * (n * (S.line i).momentum)))

def mass := ∑ i ∈ window S a, term S A w i

theorem term_pos (i : Fin n → Colour) : 0 < term S A w i := exp_pos _

theorem oblique_sum : S.oblique normalization A w = ∑ i, term S A w i :=
  S.oblique_expansion _ _ _

theorem mass_lower (F : Finset Label) :
    ∑ a ∈ F, mass S A w a ≤ S.oblique normalization A w := by
  rw [oblique_sum]
  unfold mass
  rw [← sum_biUnion (disjoint_windows S (F : Set Label))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (term_pos S A w i).le)

theorem term_approx {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, ∀ i ∈ window S a,
      |term S A w i - a.weight A w| ≤ ε := by
  let g (r : ℝ) := exp (-A * (cosh (π*w)*r + sinh (π*w)*a.momentum))
  have h : Continuous g := by unfold g;fun_prop
  obtain ⟨δ,hδ,hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((h.continuousAt (x := a.rate)).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  filter_upwards [a.matching_near hδ] with n hn
  intro S i hi
  have hx := (mem_window S a i).mp hi
  rw [term,hx.2]
  have ht := hg (show S.scaled normalization i ∈ Metric.closedBall a.rate δ by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact hn _ hx)
  rw [Set.mem_preimage,Metric.mem_ball,Real.dist_eq] at ht
  exact ht.le

theorem Agrees.mass_limit {S : ∀ i, RowSpectrum Colour (N i)} (h : Agrees f S m)
    (hn : Tendsto N f atTop) :
    Tendsto (fun i => mass (S i) A w a) f (𝓝 (m a * a.weight A w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < (m a:ℝ)+1 := by positivity
  let δ := ε/(m a+1)
  have hd : 0 < δ := div_pos hε hp
  filter_upwards [h a,hn.eventually (term_approx A w a hd)] with i hx hg
  rw [Real.dist_eq,← hx,mass,multiplicity,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (sum_le_sum (fun j hj => hg (S i) j hj)) ?_
  rw [sum_const,nsmul_eq_mul,← multiplicity,hx]
  calc
    _ < ((m a:ℝ)+1)*δ := by gcongr;linarith
    _ = ε := mul_div_cancel₀ _ hp.ne'

end Quench.Potts.Three.Modular
end
