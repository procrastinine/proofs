module

public import Squeezing.GraphEnergyClippedQuench
public import Squeezing.GraphEnergyClippedNearest
public import Squeezing.GraphEnergyClippedPower

@[expose] public section

/-!
# Uniform physical quench bounds

For each positive anisotropy the bounds hold for all real times. Their
coefficients are independent of time and of the side length. The
reference intensity is fixed by the equatorial product input.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)


open Torus (Point)
variable {d L : ℕ} [NeZero L] {α C : ℝ}

theorem extensive (q : Fin N ≃ Γ) (hg : 0 < g) (h : p.trace g ≤ C * volume Γ) (t : ℝ) :
    let u := Radius.flow (p.matrix q) (1-g) t (plusX N)
    Radius.singletCost (p.matrix q) u ≤ 410*C*g^2*N ∧
      ∑ k, |structureFactor q u k - 1/4| ≤ 425*C*g*N := by
  rw [volume_eq q] at h
  obtain ⟨he,hs⟩ := p.polarized q hg t
  exact ⟨he.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 410*g^2)).trans_eq
    (by ring)), hs.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 425*g)).trans_eq
    (by ring))⟩

theorem cubic [NeZero d] (q : Fin N ≃ Point d L) (hd : 3 ≤ d) (hL : 2 ≤ L)
    (hg : 0 < g) (t : ℝ) :
    let W := (nearest d hL).matrix q
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 410*nearestCost d*g^2*N ∧
      ∑ k, |structureFactor q u k - 1/4| ≤ 425*nearestCost d*g*N :=
  (nearest d hL).extensive q hg (nearest_trace hd hL hg.le) t

theorem summable_power (q : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hs : (d:ℝ) < α) (ht : α < 2*d) (hg : 0 < g) (t : ℝ) :
    let W := Torus.profile q α
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 410*powerCost d α*g^2*N ∧
      ∑ k, |structureFactor q u k - 1/4| ≤ 425*powerCost d α*g*N := by
  have ha := (Nat.cast_nonneg d).trans hs.le
  rw [←power_matrix q hd hL ha]
  exact (power hd hL ha).extensive q hg (power_trace hd hL ha hs ht hg.le) t

theorem dipolar (q : Fin N ≃ Point 2 L) (hL : 2 ≤ L) (hg : 0 < g) (t : ℝ) :
    let W := Torus.profile q 3
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 410*powerCost 2 3*g^2*N ∧
      ∑ k, |structureFactor q u k - 1/4| ≤ 425*powerCost 2 3*g*N :=
  summable_power q (by decide) hL (by norm_num) (by norm_num) hg t

end Walk


end Squeezing.GraphEnergy.Clipped
