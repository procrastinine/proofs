module

public import Squeezing.GraphEnergyConstrainedBound

@[expose] public section

/-!
# Thermodynamic pressure for heterogeneous signed bonds
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}

open GraphSpin.Sparse (centered Kernels restore_rows)
open Filter
open scoped Topology
variable {T U : Mat N} {J Jz δ C η m u r b L q ε : ℝ}

variable {n : ℕ → ℕ} {X Z : ∀ k, Mat (n k)} {ρ : ∀ k, Op (n k)}
variable (g : Network X Z J Jz δ C) (hp : Phase (β*J/2) m)

namespace Network

include g

theorem ceiling (hs : Support u (r*J+b) q)
    (hr : 0 ≤ r) (hb : -r*δ ≤ b) (hL : 0 < r*J+b) (hε : 0 < ε) :
    ∀ᶠ k in atTop, Capped (test (X k) (Z k) Jz r b) (n k*(q+ε)) := by
  let M := |r| * C+|b|+(|r| * C+|-r*Jz|)
  let D := 3*M/2
  have hC := g.bound
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let a := min 1 (ε/2/(8+D))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left _ _
  have hh : (8+D)*a ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8+D)).mp (min_le_right _ _)
  let x := fun k => perturbed (X k) r b
  let z := fun k => perturbed (Z k) r (-r*Jz)
  have hsx := vanishing g.growing g.smallX r b
  have hsz := vanishing g.growing g.smallZ r (-r*Jz)
  have ht := ((((hsx.add hsx).add hsz).div_const (16*a^2))).add (g.sizes.const_div_atTop 1)
  simp only [add_zero,zero_div] at ht
  filter_upwards [g.planar,g.axial,g.localX,g.localZ,g.growing.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (half_pos hε))] with k hx hz hl hr' hn hu
  have hn' : (0:ℝ)<n k := by exact_mod_cast hn
  have lx : Local (x k) M := perturbed_signed hl hn (le_add_of_nonneg_right (by positivity))
  have lz : Local (z k) M := perturbed_signed hr' hn (le_add_of_nonneg_left (by positivity))
  obtain ⟨tx,tz⟩ := perturbed_spectral hx hz hn hr hb hL
  rw [test_eq]
  intro σ d
  apply (upper_bound hs hM lx lx lz tx tx tz ha ha' _ d).trans
  rw [←add_div,←add_div,div_right_comm,←add_div] at hu
  have hu' := (div_lt_iff₀ hn').mp hu
  change sizeSq (x k) (x k) (z k)/(16*a^2)+1 < _ at hu'
  change _ + MeanField.error _ D _ (sizeSq (x k) (x k) (z k)) ≤ _
  unfold MeanField.error
  linarith only [hu',mul_le_mul_of_nonneg_right hh hn'.le]

theorem constrained_ceiling (hs : Support u (r*J+b) q)
    (hr : 0 ≤ r) (hb : -r*δ ≤ b) (hL : 0 < r*J+b) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ σ : Op (n k), ∀ d : Density σ, FixedCharge σ →
      d.entropy - 2*r*mean σ (graph (X k) (Z k)).H + b/n k*mean σ (HybridGibbs.planar (n k)) ≤
        n k*(q+ε) := by
  have ht := g.sizes.const_div_atTop (r*Jz/4)
  filter_upwards [g.ceiling hs hr hb hL (half_pos hε),
    g.growing.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (half_pos hε))] with k hu hn hv
  have hn' : (0:ℝ)<n k := by exact_mod_cast hn
  intro σ d h
  have hh := hu σ d
  rw [mean_test _ _ _ _ _ h hn] at hh
  linarith only [hh,(div_lt_iff₀ hn').mp hv]

include hp

theorem beta_pos : 0 < β :=
  pos_of_mul_pos_left (show 0 < β*J by linarith only [hp.positive]) g.positive.le

theorem upper (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ σ : Op (n k), ∀ d : Density σ, FixedCharge σ →
      d.entropy - β*mean σ (graph (X k) (Z k)).H ≤
        n k*(Layer.Thermal.pressure (β*J/2) m+ε) := by
  have he : β/2*J+0 = β*J/2 := by ring
  have hr := half_pos (g.beta_pos hp)
  have hs : Support (β*J/2) (β/2*J+0) (Layer.Thermal.pressure (β*J/2) m) := by
    rw [he]; exact hp.supports
  have hh := g.constrained_ceiling hs hr.le (neg_product hr.le g.gap.le)
    (he.symm ▸ hp.positive) hε
  simpa only [zero_div,zero_mul,add_zero,show 2*(β/2)=β by ring] using hh

theorem lower :
    ∀ᶠ k in atTop, ∀ f : (graph (X k) (Z k)).Frame,
      n k*Layer.Thermal.pressure (β*J/2) m ≤ pressure f β := by
  filter_upwards [g.planar,g.hollow,g.growing.eventually (eventually_gt_atTop 0)] with k hx hh hn
  exact fun f => graph_lower f hh.1 hh.2 (restore_rows hn hx).2 hp

theorem pressure_limit (f : ∀ k, (graph (X k) (Z k)).Frame) :
    Tendsto (fun k => pressure (f k) β/n k) atTop
      (𝓝 (Layer.Thermal.pressure (β*J/2) m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [g.lower hp,g.upper hp (half_pos hε),g.sizes.eventually (eventually_gt_atTop 0)]
    with k hl hu hn
  have hh := hu _ (density (f k) β) (charge (f k) rfl β)
  rw [←identity (f k) rfl β] at hh
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hl _))),sub_lt_iff_lt_add,div_lt_iff₀ hn]
  linarith only [hh,mul_pos hn hε]

end Network


end Squeezing.GraphEnergy.Constrained
