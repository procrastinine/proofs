module

public import Quench.Three.Characters.ThermalMoments

/-!
# Convergence with moving aspect ratio and real twist

The coefficient of each line may encode a partial trace. It is
enough that these coefficients be bounded by one in modulus and
eventually fixed in each joint window.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

def ringMoment (R : RowSpectrum Colour n) (c : (Fin n → Colour) → ℂ)
    (k m : ℕ) (u y : ℝ) :=
  ∑ j, c j * modeMoment k m u y (R.scaled normalization j) (n*(R.line j).momentum)

def levelMoment (b : Label → ℂ) (k m : ℕ) (u y : ℝ) (a : Label) :=
  (count a : ℂ) * (b a * modeMoment k m u y a.rate a.momentum)

def seriesMoment (b : Label → ℂ) (k m : ℕ) (u y : ℝ) :=
  ∑' a, levelMoment b k m u y a

def Resolved {l : Filter ι} (S : ∀ i, RowSpectrum Colour (N i)) (c : ∀ i, (Fin (N i) → Colour) → ℂ)
    (b : Label → ℂ) : Prop :=
  (∀ i j, ‖c i j‖ ≤ 1) ∧ (∀ a, ‖b a‖ ≤ 1) ∧
  ∀ a, ∀ᶠ i in l, ∀ j ∈ window (S i) a, c i j = b a

variable {b : Label → ℂ} {c : ∀ i, (Fin (N i) → Colour) → ℂ}
  {u y : ℝ} {U Y : ι → ℝ}

theorem Resolved.moment [l.NeBot] (h : Resolved (l := l) S c b) (hn : Tendsto N l atTop)
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) (k m : ℕ) :
    Tendsto (fun i => ringMoment (S i) (c i) k m (U i) (Y i)) l
      (𝓝 (seriesMoment b k m u y)) := by
  let W (i : ι) (j : Fin (N i) → Colour) :=
    c i j * modeMoment k m (U i) (Y i) ((S i).scaled normalization j)
      (N i*((S i).line j).momentum)
  let B (a : Label) := b a * modeMoment k m u y a.rate a.momentum
  have hW : ∀ᶠ i in l, ∀ j, ‖W i j‖ ≤
      momentCost (k+m) (y/2) (y+1) * Real.exp (-(y/2/2) * (S i).scaled normalization j) := by
    filter_upwards [hy.eventually (Icc_mem_nhds (half_lt_self hp) (lt_add_one _)),
      hn.eventually (eventually_gt_atTop 0)] with i hi hi'
    intro j
    unfold W
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.1 i j)).trans
      (moment_dominated _ _ _ (half_pos hp) hi (line_cone hi' _))
  have hB (a : Label) : Tendsto (fun p : Fibres (fun i => window (S i) a) => W p.1 p.2.val)
      (fibres l (fun i => window (S i) a)) (𝓝 (B a)) := by
    have hf := fibres_fst l (fun i => window (S i) a)
    have he := ((hu.prodMk_nhds hy).comp hf).prodMk_nhds (window_fibres hn S a)
    have hc : Tendsto (fun p : Fibres (fun i => window (S i) a) => c p.1 p.2.val)
        (fibres l (fun i => window (S i) a)) (𝓝 (b a)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hf.eventually (h.2.2 a)] with p hp'
      exact (hp' _ p.2.property).symm
    exact hc.mul (((moment_continuous k m).tendsto _).comp he)
  have ht := (tested_spectrum (S := S) hn W B (half_pos (half_pos hp))
    (momentCost_pos _ (half_pos hp) _) hW hB).2
  simpa only [nsmul_eq_mul,seriesMoment,levelMoment,ringMoment,W,B] using ht

theorem resolved_all (l : Filter ι) (S : ∀ i, RowSpectrum Colour (N i)) :
    Resolved (l := l) S (fun _ _ => 1) (fun _ => 1) := by simp [Resolved]

end Quench.Potts.Three.Modular
end
