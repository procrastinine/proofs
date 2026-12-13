module

public import Squeezing.GraphEnergyThermalFloorTwirl
public import Squeezing.GraphEnergyGaussianGraphs

@[expose] public section

/-!
# An absolute lower bound on the squeezing of a thermal orientation

When the temperature is in or above the critical window, every state
whose charge blocks coincide with the Gibbs blocks obeys the same
positive bound, regardless of its mean direction or its preparation.
-/

noncomputable section
namespace Squeezing.GraphEnergy.ThermalFloor
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT Ward GraphDynamics GibbsSymmetry
open Exchange FieldRotation Filter
open scoped InnerProductSpace Topology
open Gaussian (step step_pos step_sq step_normal)
open Radial (shortProj band cutoff shortCost shortCap shortCost_pos shortCap_one)
variable {N : ℕ} {σ A B H : Op N} {P : Mat N} {K c q u v J Jz β τ C : ℝ}


def minimum (C K c τ : ℝ) :=
  min (shortCost C K c τ/(64*shortCap C K c τ)) (1/(262144*shortCap C K c τ))

theorem minimum_pos (C K c τ : ℝ) : 0 < minimum C K c τ := by
  have hs := shortCost_pos C K c τ
  have hc := zero_lt_one.trans_le (shortCap_one C K c τ)
  unfold minimum
  positivity

theorem finite (h : Regular P 0) (hg : Gap P c) (hn : 2 ≤ N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hx : β*J/2 ≤ 2 + C*step N)
    (hy : β*Jz/2+2*τ ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hs : step N ≤ shortCost C K c τ/16)
    (d : Density σ) (hw : ∀ A, Commute (jz N) A → mean σ A = gibbs (xxz 0 J Jz P) A β)
    (hq : Witness σ q) : minimum C K c τ ≤ q := by
  obtain ⟨η,dη,h₀,he,hq'⟩ := orient d (ferro_symm J Jz P) hw hq
  obtain ⟨ha,hb,hd⟩ := Radial.short_bounds h hg hn hc hK hC hN hz hj hβ hx hy ht ht'
  refine witness dη (by omega) (zero_lt_one.trans_le (shortCap_one C K c τ))
    (shortCost_pos _ _ _ _) hs h₀ ?_ ?_ ?_ ?_ hq'
  · rw [he _ (Commute.refl _),charge_zero]
  · have hh := Sharp.casimir_mean dη
    rw [he _ (Gaussian.Balance.casimir_charge N).symm] at hh
    exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans ha
  · rwa [he _ ((Commute.refl _).pow_right 2)]
  rwa [he _ (observed_commutes N)]


theorem necessary {n : ℕ → ℕ} {P : ∀ k, Mat (n k)}
    {σ : ∀ k, Op (n k)} {b r : ℕ → ℝ}
    (hn : Tendsto n atTop atTop)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (h : ∀ᶠ k in atTop, Regular (P k) 0 ∧ Gap (P k) c ∧ frob (P k) ≤ K)
    (hβ : ∀ᶠ k in atTop, 0 < b k)
    (hw : ∀ᶠ k in atTop, Density (σ k) ∧
      (∀ A, Commute (jz (n k)) A → mean (σ k) A = gibbs (xxz 0 J Jz (P k)) A (b k)) ∧
      Witness (σ k) (r k))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => Real.sqrt (n k) * (b k * J - 4)) atTop atTop := by
  have hJ := hz.trans_lt hj
  let τ := (J-Jz)/(2*J)
  have ht : 0 < τ := div_pos (by linarith) (by positivity)
  have ht' : τ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : 2*τ*J = J-Jz := by unfold τ; field_simp
  apply tendsto_atTop.2
  intro x
  let C := |x|
  have hC : 0 ≤ C := abs_nonneg _
  have hs := Gaussian.step_tendsto hn
  have hℓ := hs.const_mul (C+2)
  rw [mul_zero] at hℓ
  filter_upwards [h,hβ,hw,hn.eventually (eventually_ge_atTop 2),
    hs.eventually (gt_mem_nhds (show 0 < shortCost C K c τ/16 by
      have := shortCost_pos C K c τ; positivity)),
    hℓ.eventually (gt_mem_nhds ht),hr.eventually (gt_mem_nhds (minimum_pos C K c τ))]
      with k ha hb hσ hn' hs' hl hr'
  have hp : 0 < n k := by omega
  have hd := step_pos hp
  by_contra! hn''
  have hu : b k*J/2 ≤ 2+C*step (n k) := by
    have hf := lt_of_lt_of_le hn'' (le_abs_self x)
    have hmul := mul_lt_mul_of_pos_right hf hd
    have h1 : Real.sqrt (n k)*step (n k) = 1 := by
      rw [Gaussian.step,mul_inv_cancel₀ (by positivity)]
    change Real.sqrt (n k)*(b k*J-4)*step (n k) < C*step (n k) at hmul
    rw [mul_right_comm,h1,one_mul] at hmul
    linarith only [hmul,mul_nonneg hC hd.le]
  have hv : b k*Jz/2+2*τ ≤ 2 := by
    have hx : b k*J/2 ≤ 2+τ := by linarith only [hu,hl,hd]
    apply le_of_mul_le_mul_right _ hJ
    linarith only [mul_le_mul_of_nonneg_right hx hz,
      mul_le_mul_of_nonneg_left hj.le ht.le,he,hj.le]
  exact hr'.not_ge (finite ha.1 ha.2.1 hn' hc ha.2.2 hC (hl.le.trans ht')
    hz hj hb hu hv ht ht' hs'.le hσ.1 hσ.2.1 hσ.2.2)

end Squeezing.GraphEnergy.ThermalFloor
