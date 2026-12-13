module

public import Squeezing.DiffuseCorrespondence

@[expose] public section

/-!
# The sharp input threshold for a variable time within the controlled interval
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}

theorem Estimate.cost_bound {ρ : Op N} {s e q : ℝ} (h : Estimate ρ p s e)
    (hp : 0 ≤ p) (he : e ≤ 1) (hw : Witness ρ q) :
    (1-e)^2 ≤ q * ((p+e)*(|s|+1))^2 := by
  have hm := ((detector_plane h.centered).mp hw).1
  have ht := (div_le_iff₀ (sq_pos_of_ne_zero hm)).mp (h.lower he hw)
  have hq := h.centered.witness_nonnegative hw
  have hm' : |magnetization ρ| ≤ p+e := by
    have hx := (abs_sub_abs_le_abs_sub _ _).trans h.contrast
    rw [abs_of_nonneg hp] at hx
    linarith only [hx]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (root_pos s))
  rw [←mul_pow]
  refine ht.trans ?_
  rw [mul_assoc,←mul_pow,←sq_abs (magnetization ρ)]
  apply mul_le_mul_of_nonneg_left _ hq
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine hm'.trans ?_
  rw [mul_assoc]
  apply le_mul_of_one_le_right (add_nonneg hp h.nonneg)
  rw [add_mul,one_mul]
  nlinarith only [root_identity s,mul_le_mul_of_nonneg_right (root_le_one s) (root_pos s).le]

variable {d C : ℝ} {t : ℕ → ℝ}

theorem necessity
    (hf : ∀ᶠ i in atTop, Estimate (ρ i) (r i) (shear (r i) d (t i)) (e i))
    (hp : ∀ᶠ i in atTop, 0 ≤ r i) (hu : ∀ᶠ i in atTop, r i ≤ 1)
    (ht : ∀ᶠ i in atTop, 0 ≤ t i) (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, e i * t i ≤ C) (hw : Vanishing ρ) :
    Tendsto (fun i => t i * r i^2) atTop atTop := by
  obtain ⟨q,hq,hw⟩ := hw
  apply tendsto_atTop.mpr
  intro B
  have hh := hq.mul_const (((B+C)*|d|/2+2)^2)
  rw [zero_mul] at hh
  filter_upwards [hf,hp,hu,ht,hc,hw,he.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with i hi hpi hui hti hci hwi hei hh'
  by_contra! hb
  have hv := hi.nonneg
  have hr : (r i+e i)*(|shear (r i) d (t i)|+1) ≤ (B+C)*|d|/2+2 := by
    rw [shear,abs_mul,abs_of_nonneg hti,abs_div,abs_mul,abs_of_nonneg hpi,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hm := (mul_le_of_le_one_right (mul_nonneg hv hti) hui).trans hci
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hb.le hm) (abs_nonneg d),hui,hei]
  refine hh'.not_ge (le_trans ?_ ((hi.cost_bound hpi (by linarith only [hei]) hwi).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2)
      (hi.centered.witness_nonnegative hwi))))
  nlinarith only [hei,sq_nonneg (e i-1/2)]

theorem threshold (hd : d ≠ 0)
    (hf : ∀ᶠ i in atTop, Estimate (ρ i) (r i) (shear (r i) d (t i)) (e i))
    (hp : ∀ᶠ i in atTop, 0 ≤ r i) (hu : ∀ᶠ i in atTop, r i ≤ 1)
    (ht : ∀ᶠ i in atTop, 0 ≤ t i) (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, e i * t i ≤ C) :
    Vanishing ρ ↔ Tendsto (fun i => t i * r i^2) atTop atTop := by
  refine ⟨necessity hf hp hu ht he hc,fun h => ?_⟩
  have hv := h.eventually (eventually_gt_atTop 0)
  have hr : ∀ᶠ i in atTop, 0 < r i := by
    filter_upwards [hp,hv] with i hi hi'
    exact hi.lt_of_ne (fun hx => by rw [←hx,sq,zero_mul,mul_zero] at hi';exact hi'.false)
  have hrel : Tendsto (fun i => e i / r i) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (h.const_div_atTop C)
    · filter_upwards [hf,hr] with i hi hi'
      exact div_nonneg hi.nonneg hi'.le
    filter_upwards [hf,hr,hu,ht,hc,hv] with i hi hi' hui hti hci hvi
    rw [div_le_div_iff₀ hi' hvi]
    calc
      _ = e i * t i * r i * r i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (mul_nonneg hi.nonneg hti) hui).trans hci) hi'.le
  have ha : Tracking ρ r (fun i => shear (r i) d (t i)) e := ⟨hf,hr,hu,hrel⟩
  apply ha.gain_iff.mpr
  apply (h.const_mul_atTop (show 0 < |d|/2 by positivity)).congr'
  filter_upwards [hr,ht] with i hi hti
  rw [shear,abs_mul,abs_of_nonneg hti,abs_div,abs_mul,abs_of_pos hi,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

end Squeezing.DiffuseSpin
