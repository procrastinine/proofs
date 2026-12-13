module

public import Squeezing.WaveLocalizationGraph

@[expose] public section

/-!
# Polynomial localization in both time directions
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}

variable {A C' L : Operator ι} {B t : ℝ}

omit [PseudoMetricSpace ι] in
theorem wave_negative (A : Operator ι) (t : ℝ) : wave (-A) t = wave A (-t) := by
  rw [wave,wave,smul_neg]
  congr 1
  module

theorem Decay.neg (h : Decay A K d σ) : Decay (-A) K d σ := by
  intro i j
  change |-(entry A i j)| ≤ _
  rw [abs_neg]
  exact h i j

theorem both (g : Growth ι C d) (h : Decay A K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (hB : 0 ≤ B)
    (hw : ∀ u : ℝ, ‖wave A u‖ ≤ B*(1+|u|)) (t : ℝ) :
    DiffuseSpin.Schur (fun i j => |entry (wave A t) i j|)
      (prefactor C d σ δ K B * (1+|t|)^(1+d/δ)) := by
  have hh (u : ℝ) (hu : 0 ≤ u) : ‖wave A u‖ ≤ B*(1+u) := by
    simpa only [abs_of_nonneg hu] using hw u
  have hh' (u : ℝ) (hu : 0 ≤ u) : ‖wave (-A) u‖ ≤ B*(1+u) := by
    rw [wave_negative]
    simpa only [abs_neg,abs_of_nonneg hu] using hw (-u)
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact localization g h hk hδ hu hs hB hh ht
  have hv := localization g h.neg hk hδ hu hs hB hh' (neg_nonneg.mpr ht)
  rw [abs_of_nonpos ht]
  simpa only [wave_negative,neg_neg] using hv

namespace Pair

omit [PseudoMetricSpace ι] in
theorem stable_abs (hC : C'.IsPositive) (hL : L.IsPositive) (hC' : ‖C'‖ ≤ B)
    (hL' : ‖L‖ ≤ B) (hb : 0 < B) (t : ℝ) :
    ‖wave (generator C' L) t‖ ≤ 1+B*|t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact stable hC hL hC' hL' hb ht
  rw [abs_of_nonpos ht,show wave (generator C' L) t = wave (-(rotation ι)*energy C' L) (-t)
    by rw [neg_mul (rotation ι) _,wave_negative,neg_neg,factor]]
  refine hamiltonian_stability (energy_positive hC hL) ?_ ?_
    (energy_norm hC' hL') hb (neg_nonneg.mpr ht)
  · intro v
    rw [neg_apply,inner_neg_right,rotation_skew,neg_zero]
  intro v
  rw [neg_apply,norm_neg,rotation_norm]

theorem localized_abs (g : Growth ι C d) (hC : C'.IsPositive) (hL : L.IsPositive)
    (hc : Decay C' K d σ) (hl : Decay L K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (t : ℝ) :
    DiffuseSpin.Schur (fun i j => |entry (wave (generator C' L) t) i j|)
      (prefactor (2*C) d σ δ K (speed C K d σ) * (1+|t|)^(1+d/δ)) := by
  let := coords (ι:=ι)
  have hp := hδ.trans hs
  have hh := speed_ge (d:=d) g.constant hk hp
  have he : K*volume C d (d+σ) ≤ speed C K d σ := le_add_of_nonneg_left zero_le_one
  apply both (growth g) (decay hc hl hk) hk hδ hu hs (zero_le_one.trans hh) _ t
  intro u
  apply (stable_abs hC hL ((hc.norm g hk hp).trans he) ((hl.norm g hk hp).trans he)
    (one_pos.trans_le hh) u).trans
  linarith only [hh]

end Pair
end Squeezing.WaveLocalization
