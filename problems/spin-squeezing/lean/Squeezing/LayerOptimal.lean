module

public import Squeezing.LayerCrossover
public import Squeezing.MixedOptimalFloor

@[expose] public section

/-!
# Optimal measured cost uniformly in the hidden size

For any sequence of hidden register sizes the asymptotically optimal
cost is the sum of the loss fraction and the retained fraction times
the optimal cubic cost on the joint register. A single explicit clock
attains this value to relative error tending to zero. The lower bound
holds simultaneously at every time, including revivals.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed OAT CubicTime Filter
open scoped Topology

def benchmark (n M : ℕ) :=
  loss n M + retained n M*(Optimal.minimum 1 / particles (n+M)^(2/3:ℝ))

theorem benchmark_pos (n M : ℕ) : 0 < benchmark n M := by
  have hL := loss_nonnegative n M
  have hR := retained_positive n M
  have hC := Optimal.minimum_pos zero_lt_one
  have hn := size_pos (n+M)
  unfold benchmark
  positivity

theorem optimal_lower {n M : ℕ} {K : Op (n+2)} (hK : Rotational K)
    (V : Config M → ℝ) {b t q : ℝ} (hw : Witness (reduced M (bad K M b + hidden V) t) q) :
    loss n M + retained n M*Optimal.floor (n+M) 1 ≤ q := by
  rw [bad_reduced hK] at hw
  obtain ⟨hp,u,v,he,hq⟩ := (witness_iff zero_le_one le_rfl).mp
    (show Witness (observed n M 1 (t*(b/((n+2:ℕ):ℝ)))) q from hw)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hp)
  have hl := loss_nonnegative n M
  have hr := retained_positive n M
  unfold form at hq
  linear_combination hq +
    loss n M * polarization_bound (n+M) zero_le_one le_rfl (t*(b/((n+2:ℕ):ℝ))) +
    retained n M * Optimal.axis (n+M) zero_lt_one le_rfl (t*(b/((n+2:ℕ):ℝ))) he

variable {n M : ℕ → ℕ} {b ε c : ℝ} {K : (k : ℕ) → Op (n k+2)}

theorem crossover_lower (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (b : ℝ) (V : (k : ℕ) → Config (M k) → ℝ)
    (hc : Tendsto (fun k => (M k:ℝ)/scale (n k)) atTop (𝓝 c))
    {L : ℝ} (hL : L < c + Optimal.minimum 1) :
    ∀ᶠ k in atTop, ∀ t q : ℝ, Witness (reduced (M k)
      (bad (K k) (M k) b + hidden (V k)) t) q → L < particles (n k)^(2/3:ℝ)*q := by
  have ht := (total_grows hn M)
  have hu := (scaled_loss hn hc).add ((scaled_retained (subextensive hn hc)).mul
    ((Optimal.floor_limit zero_lt_one).comp ht))
  rw [one_mul] at hu
  filter_upwards [hu.eventually (eventually_gt_nhds hL)] with k hk t q hq
  apply lt_of_lt_of_le hk
  have hs := Real.rpow_pos_of_pos (size_pos (n k+M k)) (2/3:ℝ)
  rw [Function.comp_apply,scale_square,←mul_assoc _ (particles _ ^ _),
    div_mul_cancel₀ _ hs.ne',mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (optimal_lower (hK k) _ hq)
    (Real.rpow_nonneg (size_pos _).le _)

theorem uniform_lower (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (b : ℝ) (V : (k : ℕ) → Config (M k) → ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t q : ℝ, Witness (reduced (M k)
      (bad (K k) (M k) b + hidden (V k)) t) q → (1-ε)*benchmark (n k) (M k) ≤ q := by
  have hC := Optimal.minimum_pos zero_lt_one
  have hu := (Optimal.floor_limit zero_lt_one).comp (total_grows hn M)
  filter_upwards [hu.eventually (eventually_gt_nhds
    (show (1-ε)*Optimal.minimum 1 < Optimal.minimum 1 by nlinarith))] with k hk t q hq
  have hf : (1-ε)*(Optimal.minimum 1/particles (n k+M k)^(2/3:ℝ)) ≤
      Optimal.floor (n k+M k) 1 := by
    rw [←mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos (size_pos _) _),mul_comm (Optimal.floor _ _),←scale_square]
    exact hk.le
  apply le_trans _ (optimal_lower (hK k) _ hq)
  have hl := loss_nonnegative (n k) (M k)
  have hr := retained_positive (n k) (M k)
  unfold benchmark
  linear_combination ε*hl + retained (n k) (M k)*hf

theorem uniform_upper (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (hb : 0 < b) (V : (k : ℕ) → Config (M k) → ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop,
      let ρ := reduced (M k) (bad (K k) (M k) b + hidden (V k))
        (badTime b (Optimal.angle 1) (n k) (M k))
      particles (n k)/4 ≤ mean ρ (jx (n k+2)) ∧
      Witness ρ ((1+ε)*benchmark (n k) (M k)) := by
  have hC := Optimal.minimum_pos zero_lt_one
  have ha := Optimal.angle_pos zero_lt_one
  have ht := total_grows hn M
  have hP := (fullMean_limit (Optimal.angle 1)).comp ht
  have hp := (hP.pow 2).const_mul (1+ε)
  rw [one_pow,mul_one] at hp
  have hw := (fixed_window (Optimal.angle 1)).readout ha tendsto_const_nhds zero_lt_one
    (w:=fun _ => law 1) (Eventually.of_forall fun _ => signs _ zero_le_one le_rfl)
    (c:=0) (C:=(1+ε)*Optimal.minimum 1) hC (show Optimal.minimum 1 < _ by nlinarith)
  filter_upwards [ht.eventually hw,hP.eventually (eventually_gt_nhds
    (by norm_num : (1:ℝ)/2 < 1)),hp.eventually (eventually_gt_nhds
    (show (1:ℝ) < 1+ε by linarith))] with k hk hm hh
  have h₁ : 1/2 < fullMean (n k+M k) (Optimal.angle 1) := hm
  have h₂ := (by norm_num : (0:ℝ)<1/2).trans h₁
  dsimp only
  constructor
  · rw [bad_mean (hK k) hb]
    linarith only [mul_le_mul_of_nonneg_left h₁.le (size_pos (n k)).le]
  · rw [bad_clock (hK k) hb]
    apply (observe zero_le_one le_rfl h₂ hk.2.1).mono
    have hl := loss_nonnegative (n k) (M k)
    have hf : loss (n k) (M k)/fullMean (n k+M k) (Optimal.angle 1)^2 ≤
        (1+ε)*loss (n k) (M k) := by
      rw [div_le_iff₀ (by positivity),mul_comm _ (loss _ _),mul_assoc]
      exact le_mul_of_one_le_right hl hh.le
    unfold benchmark fullMean at *
    linear_combination hf

end Squeezing.Layer
