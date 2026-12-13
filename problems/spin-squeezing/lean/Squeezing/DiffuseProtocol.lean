module

public import Squeezing.DiffuseClock

@[expose] public section

/-!
# A quench with a physical readout and a uniform prior contrast bound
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

def Maintains {n : ℕ → ℕ} (H : ∀ i, Op (n i)) (r t : ℕ → ℝ) (p : ℝ) :=
  ∀ δ > 0, ∀ᶠ i in atTop, ∀ u ∈ Set.Icc 0 (t i),
    |magnetization (output (H i) (r i) u) - p| ≤ δ

structure Protocol {n : ℕ → ℕ} (H : ∀ i, Op (n i)) (r t : ℕ → ℝ) (p d : ℝ) : Prop where
  positive : 0 < p
  growing : Tendsto t atTop atTop
  short : ∀ᶠ i in atTop, t i ≤ Real.log (n i)
  retained : Maintains H r t p
  gain : Vanishing (fun i => output (H i) (r i) (t i))
  asymptotic : Tendsto (fun i => t i ^2 * Mixed.cost (output (H i) (r i) (t i)))
    atTop (𝓝 (4/(p^4*d^2)))

theorem tracking {H : ∀ i, Op (n i)} {t : ℕ → ℝ} {d : ℝ}
    (h : ∀ᶠ i in atTop, Estimate (output (H i) (r i) (t i))
      (r i) (shear (r i) d (t i)) (e i)) (he : Tendsto e atTop (𝓝 0))
    (hp : 0 < p) (hr : Tendsto r atTop (𝓝 p)) (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    Tracking (fun i => output (H i) (r i) (t i)) r (fun i => shear (r i) d (t i)) e := by
  refine ⟨h,hr.eventually_const_lt hp,hu,?_⟩
  have hq := he.div hr hp.ne'
  rw [zero_div] at hq
  exact hq

theorem uniform_protocol {H : ∀ i, Op (n i)} {t : ℕ → ℝ} {d : ℝ}
    (hd : d ≠ 0) (ht : Tendsto t atTop atTop) (hs : ∀ᶠ i in atTop, t i ≤ Real.log (n i))
    (h : ∀ᶠ i in atTop, ∀ u ∈ Set.Icc 0 (t i),
      Estimate (output (H i) (r i) u) (r i) (shear (r i) d u) (e i))
    (he : Tendsto e atTop (𝓝 0)) (hp : 0 < p) (hr : Tendsto r atTop (𝓝 p))
    (hu : ∀ᶠ i in atTop, r i ≤ 1) : Protocol H r t p d := by
  have hh : ∀ᶠ i in atTop, Estimate (output (H i) (r i) (t i))
      (r i) (shear (r i) d (t i)) (e i) := by
    filter_upwards [h,ht.eventually (eventually_ge_atTop 0)] with i hi ht'
    exact hi _ ⟨ht',le_rfl⟩
  have hq := (tracking hh he hp hr hu).clock hd (fun i => rfl) hp hr ht
  refine ⟨hp,ht,hs,?_,hq.1,hq.2⟩
  intro δ hδ
  have hv := he.add ((hr.sub_const p).abs)
  rw [sub_self,abs_zero,zero_add] at hv
  filter_upwards [h,hv.eventually_le_const hδ] with i hi hv' u hu'
  exact (abs_sub_le _ (r i) _).trans ((add_le_add (hi u hu').contrast le_rfl).trans hv')

theorem Estimate.grow {ρ : Op N} {u s e e' : ℝ} (h : Estimate ρ u s e)
    (he : e ≤ e') : Estimate ρ u s e' :=
  ⟨h.centered,h.contrast.trans he,fun i j => (h.noise i j).trans
    (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

theorem protocol (g : Diffuse P c) (hd : Jz ≠ J)
    (hp : 0 < p) (hr : Tendsto r atTop (𝓝 p)) (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    Protocol (fun i => xxz 0 J Jz (P i)) r (fun i => sampleTime (P i) J Jz) p (J-Jz) := by
  have hj : 0 ≤ 2*|J| := by positivity
  have hl := abs_nonneg (J-Jz)
  refine uniform_protocol (sub_ne_zero.mpr hd.symm) (duration_top g 2 hj hl)
    ?_ ?_ (window_error g (J-Jz) 2 hj) hp hr hu
  · filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0)] with i hi hn
    exact duration_bound hi hn _ hj hl
  filter_upwards [g.regular,g.growing.eventually (eventually_ge_atTop 2),
    hr.eventually_const_lt hp,hu] with i hi hn hpi hui u h'
  have hv : |u| ≤ |sampleTime (P i) J Jz| :=
    (abs_of_nonneg h'.1).le.trans (h'.2.trans (le_abs_self _))
  exact (xxz_estimate hn hi hpi.le hui J Jz u).grow (error_mono _ hj hl _ _ hv)

theorem protocol_with_exchange (g : Diffuse P c) (hd : Jz ≠ J)
    {K : ∀ i, Op (n i)} (hk : ∀ᶠ i in atTop, Rotational (K i))
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ᶠ i in atTop, ∃ T, Expansion (K i) k B T)
    (hp : 0 < p) (hr : Tendsto r atTop (𝓝 p)) (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    Protocol (fun i => xxz (K i) J Jz (P i)) r
      (fun i => duration (P i) (max k 2) (B+2*|J|) |J-Jz|) p (J-Jz) := by
  have hj : 0 ≤ B+2*|J| := by positivity
  have hl := abs_nonneg (J-Jz)
  refine uniform_protocol (sub_ne_zero.mpr hd.symm) (duration_top g (max k 2) hj hl)
    ?_ ?_ (window_error g (J-Jz) (max k 2) hj) hp hr hu
  · filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0)] with i hi hn
    exact duration_bound hi hn _ hj hl
  filter_upwards [g.regular,g.growing.eventually (eventually_ge_atTop 2),
    hr.eventually_const_lt hp,hu,hk,ha] with i hi hn hpi hui hki ⟨T,hai⟩ u h'
  rw [xxz_system]
  have hf := (hai.grow (le_max_left k 2) le_rfl le_rfl).add
    ((iso_expansion hi J).grow (le_max_right k 2) le_rfl le_rfl)
  exact (estimate hn (hki.add (iso_rot _ _)) (regular_bonds hi _) hf hpi.le hui _ _).grow
    (error_mono _ hj hl _ _ ((abs_of_nonneg h'.1).le.trans (h'.2.trans (le_abs_self _))))

end Squeezing.DiffuseSpin
