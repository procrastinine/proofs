module

public import Squeezing.MixedLimit
public import Squeezing.MixedChannel

@[expose] public section

/-!
# Sharp mixed-state spin squeezing after two axial dephasings

Between the two dephasings an arbitrary spin Hamiltonian commuting
with total $X$ and $Z$ may act alongside the twist. At the resulting
readout the common axis has the optimal leading Wineland coefficient.
The time under the spin Hamiltonian may depend on size without any
restriction.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Filter OAT
open scoped Topology

variable {p q a : ℝ}

theorem polarization_limit (hp : 0 < p) (hp' : p ≤ 1) (a : ℝ) :
    Tendsto (fun n => 2 * mean (state (n+2) p (twistAngle a n)) (jx (n+2)) / particles n)
      atTop (𝓝 p) := by
  apply ((fixed_window a).polarization_limit p).congr'
  filter_upwards with n
  rw [state,(signs (n+2) hp.le hp').mean_x]
  have hn := CubicTime.size_pos n
  field_simp

theorem sharp_channel (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (ha : 0 < a) (K : (n : ℕ) → Op (n+2))
    (hK : ∀ n, (K n).toLinearMap.IsSymmetric)
    (hx : ∀ n, Commute (K n) (jx (n+2))) (hz : ∀ n, Commute (K n) (jz (n+2)))
    (t : ℕ → ℝ) :
    let ρ n := output (propagator (K n) (t n)) p q (twistAngle a n)
    (∀ n, ρ n = state (n+2) (p*q) (twistAngle a n)) ∧
    Tendsto (fun n => 2 * mean (ρ n) (jx (n+2))/particles n) atTop (𝓝 (p*q)) ∧
    Tendsto (fun n => particles n^(2/3:ℝ)*cost (ρ n)) atTop (𝓝 (coefficient (p*q) a)) ∧
    ∀ᶠ n in atTop,
      (p*q)*particles n/4 ≤ mean (ρ n) (jx (n+2)) ∧
      Witness (ρ n) (2*coefficient (p*q) a/particles n^(2/3:ℝ)) ∧
      ∀ c, Witness (ρ n) c → (coefficient (p*q) a/2)/particles n^(2/3:ℝ) < c := by
  have h := mul_pos hp hq
  have h' : p*q ≤ 1 := (mul_le_of_le_one_right hp.le hq').trans hp'
  have he (n : ℕ) := exchange (hK n) (hx n) (hz n) (t n) p q (twistAngle a n)
  dsimp only
  refine ⟨he,?_⟩
  simp_rw [he]
  exact ⟨polarization_limit h h' _,sharp h h' ha,scalable h h' ha⟩

end Squeezing.Mixed
