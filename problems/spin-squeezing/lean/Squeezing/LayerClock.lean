module

public import Squeezing.LayerFloor
public import Squeezing.LayerEnergy
public import Squeezing.MixedLimit

@[expose] public section

/-!
# The two cubic clocks

For the uncoupled Hamiltonian the measured spins follow an ordinary
twist exactly. For the coupled Hamiltonian the clock is chosen so
that the full register is read at its cubic time. The measured
optimum at this clock is an affine function of the full optimum.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed OAT CubicTime Filter
open scoped Topology

variable {n M : ℕ} {a b τ : ℝ} {K : Op (n+2)}

/-- Cubic time of the measured layer alone. -/
def goodTime (a τ : ℝ) (n : ℕ) := (2*τ/a)*scale n

/-- Time at which the joint twist angle is $\tau/(N+M)^{2/3}$. -/
def badTime (b τ : ℝ) (n M : ℕ) := particles n/b * twistAngle τ (n+M)

def full (k : ℕ) (τ : ℝ) := state (k+2) 1 (twistAngle τ k)

def fullMean (k : ℕ) (τ : ℝ) := polarization k 1 (twistAngle τ k)

theorem good_clock (hK : Rotational K) (ha : 0 < a) (b τ : ℝ) (V : Config M → ℝ) :
    reduced M (good K M a b + hidden V) (goodTime a τ n) = full n τ := by
  have hs := scale_positive n
  rw [good_reduced hK,goodTime,full,twistAngle,←scale_square]
  congr 1
  push_cast
  rw [show (n:ℝ)+2 = scale n^3 from (scale_cube n).symm]
  field_simp

theorem bad_clock (hK : Rotational K) (hb : 0 < b) (τ : ℝ) (V : Config M → ℝ) :
    reduced M (bad K M b + hidden V) (badTime b τ n M) =
      observed n M 1 (twistAngle τ (n+M)) := by
  have hn := size_pos n
  have he : badTime b τ n M*(b/((n+2:ℕ):ℝ)) = twistAngle τ (n+M) := by
    rw [badTime,show ((n+2:ℕ):ℝ) = particles n by simp [particles]]
    field_simp
  rw [bad_reduced hK,he,observed]

theorem good_mean (hK : Rotational K) (ha : 0 < a) (b τ : ℝ) (V : Config M → ℝ) :
    mean (reduced M (good K M a b + hidden V) (goodTime a τ n)) (jx (n+2)) =
      particles n/2 * fullMean n τ := by
  rw [good_clock hK ha,full,state,(signs (n+2) zero_le_one le_rfl).mean_x,fullMean]

theorem bad_mean (hK : Rotational K) (hb : 0 < b) (τ : ℝ) (V : Config M → ℝ) :
    mean (reduced M (bad K M b + hidden V) (badTime b τ n M)) (jx (n+2)) =
      particles n/2 * fullMean (n+M) τ := by
  rw [bad_clock hK hb,mean_x _ _ zero_le_one le_rfl,fullMean]

theorem bad_cost (hK : Rotational K) (hb : 0 < b) (V : Config M → ℝ)
    (hP : 0 < fullMean (n+M) τ) :
    cost (reduced M (bad K M b + hidden V) (badTime b τ n M)) =
      loss n M / fullMean (n+M) τ ^ 2 + retained n M*cost (full (n+M) τ) := by
  rw [bad_clock hK hb]
  exact cost_eq zero_le_one le_rfl hP

theorem fullMean_limit (τ : ℝ) :
    Tendsto (fun k => fullMean k τ) atTop (𝓝 1) :=
  (fixed_window τ).polarization_limit 1

theorem full_limit (hτ : 0 < τ) :
    Tendsto (fun k => particles k^(2/3:ℝ)*cost (full k τ)) atTop (𝓝 (coefficient 1 τ)) :=
  sharp zero_lt_one le_rfl hτ

theorem full_vanishes (hτ : 0 < τ) :
    Tendsto (fun k => cost (full k τ)) atTop (𝓝 0) := by
  have he := (full_limit hτ).mul (MixedNoise.inverse_square)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with k
  rw [←scale_square]
  have hs := scale_positive k
  field_simp

section Families

variable {n M : ℕ → ℕ}
  {K : (k : ℕ) → Op (n k+2)} {V : (k : ℕ) → Config (M k) → ℝ}

theorem good_limit (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (ha : 0 < a) (b : ℝ) (hτ : 0 < τ) (V : (k : ℕ) → Config (M k) → ℝ) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) *
      cost (reduced (M k) (good (K k) (M k) a b + hidden (V k)) (goodTime a τ (n k))))
      atTop (𝓝 (coefficient 1 τ)) := by
  apply ((full_limit hτ).comp hn).congr'
  filter_upwards with k
  rw [good_clock (hK k) ha]
  rfl

theorem good_readout (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (ha : 0 < a) (b : ℝ) (hτ : 0 < τ) (V : (k : ℕ) → Config (M k) → ℝ) :
    ∀ᶠ k in atTop,
      let ρ := reduced (M k) (good (K k) (M k) a b + hidden (V k)) (goodTime a τ (n k))
      particles (n k)/4 ≤ mean ρ (jx (n k+2)) ∧
      Witness ρ (2*coefficient 1 τ/particles (n k)^(2/3:ℝ)) ∧
      ∀ q, Witness ρ q → (coefficient 1 τ/2)/particles (n k)^(2/3:ℝ) < q := by
  filter_upwards [hn.eventually (scalable zero_lt_one le_rfl hτ)] with k hk
  dsimp only
  rw [good_clock (hK k) ha]
  simpa only [one_mul,full] using! hk

end Families

end Squeezing.Layer
