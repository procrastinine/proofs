import Kpz.YangianCorrected.CrossingVariables
import Kpz.YangianCorrected.TrialFusion

/-!
# A common rapidity disc and size threshold

The same truncation and analytic bounds work for every short
interval in a chain, independently of the ambient volume.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

open Filter

structure Ready (L : ℕ) (K b : ℝ) (p s : ℕ) : Prop where
  positive : 0 < b
  small : b ≤ 1
  disc : Real.exp (4 * budget L K * b) ≤ 3/2
  size : 1 < s
  scale : 2 * (Real.exp (4 * budget L K)^2 + 1) ≤ (s:ℝ)^p
  admissible : ∀ x : ℂ, ‖x‖ ≤ 2 / s →
    Doublet.admissible (budget L K) (Real.sqrt s) (Doublet.order p s) x

theorem eventually_ready (L : ℕ) (K : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : ℕ, 0 < p → ∀ᶠ s : ℕ in atTop, Ready L K b p s := by
  let D := budget L K
  have hD : 1 ≤ D := le_max_left ..
  have hd : 0 < D := zero_lt_one.trans_le hD
  let b := min 1 (Real.log (3/2)/(4*D))
  have hb : 0 < b := lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by positivity))
  have he : Real.exp (4 * D * b) ≤ 3/2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (by norm_num : (0:ℝ)<3/2)).le
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right ..
  refine ⟨b,hb,fun p hp => ?_⟩
  have hl : Tendsto (fun s : ℕ => (s:ℝ)^p) atTop atTop :=
    (tendsto_pow_atTop hp.ne').comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,
      hl.eventually (eventually_ge_atTop (2*(Real.exp (4*D)^2 + 1))),
      Doublet.eventual_admissible hD p] with s hs hh ha
  exact ⟨hb,min_le_left ..,he,hs,hh,ha⟩

namespace Cartesian.Family
variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}
open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [Nonempty α] {b : ℝ} {j : ℕ}

def Windows (F : Family ι (Mat α)) (t : Finset ι) (L : ℕ) (K : ℝ) : Prop :=
  ∀ m n, m ≤ n → n-m ≤ L → F.Bounded m n (F.active t m n) L K

theorem Tested.controlled (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ Real.sqrt s) :
    Doublet.Controlled (coefficients (F.stepSeries t m n c) s) label
      (Doublet.order p s) (budget L K) (Real.sqrt s) := by
  have hs : 0 < s := Nat.zero_lt_one.trans hR.size
  have h₁ : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
  have hi := F.inside_active t m n
  refine ⟨hs,le_max_left ..,h₁,bounded_labels,hR.admissible,
    coefficients_initial (h.solution hm c),?_⟩
  exact fun i n' => (coefficients_bound _ i n').trans ((hw m n hm hn).majorant
    h.hermitian hm hi (h.all hm (filter_subset ..) hi) h₁ (fun i _ => hc i) n')

theorem Tested.approximation (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L) :
    Approximation (F.stepSeries t m n (fun _ => 1)) p s (budget L K)
      (polished (F.stepSeries t m n (fun _ => 1)) p s) := by
  have hs : 0 < s := Nat.zero_lt_one.trans hR.size
  exact approximate (h.solution hm _) (h.compact m n)
    (h.controlled hw hR hm hn fun _ => by
      rw [norm_one]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hs)) hR.scale

def Tested.trial (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L) (j : ℕ) :
    Trial (PairM (SymIdx 2 s) α) (Fin (2*p)) p s b :=
  build (fun v => F.stepSeries t m n (F.varyAcross r j v))
    (Nat.zero_lt_one.trans hR.size) hR.small hR.disc
    (fun v a => F.encoded.passage_diff m n (F.active t m n) (F.varying_differentiable r j v a))
    (fun _ hv => h.controlled hw hR hm hn
      (varyAcross_bound (Nat.zero_lt_one.trans hR.size) hv))

end Cartesian.Family
end Kpz.Yangian.Corrected
