module

public import Squeezing.HomogeneousTransfer
public import Squeezing.GraphCostShape

@[expose] public section

/-!
# Arbitrarily late polarized spin squeezing

A separate observation time may be chosen at each system size after
any prescribed delay. The statement gives the measured magnetization
and the best cost over physical readouts at those times. It makes no
assumption about polarization at the intervening times.
-/

noncomputable section
namespace Squeezing.Homogeneous

open ChainOperators Conjecture Mixed MixedNoise GraphCost OAT CubicTime Filter GuardHilbert
open scoped Topology

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {χ : ℕ → ℝ} {c a : ℝ}

structure SharpReadout {n : ℕ → ℕ} (H : ∀ k, Op (n k+2)) (t q : ℕ → ℝ) (c : ℝ) : Prop where
  signal : Tendsto (fun k => 2/particles (n k) * expval (jx (n k+2))
    (Protection.schrodinger (H k) (t k) (plusX (n k+2)))) atTop (𝓝 1)
  scaled : Tendsto (fun k => particles (n k)^(2/3:ℝ) * q k) atTop (𝓝 c)
  attained : ∀ᶠ k in atTop,
    IsLeast {r | squeezeWitness (Protection.schrodinger (H k) (t k) (plusX (n k+2))) r} (q k)

theorem select (h : ∀ k, Twists (H k)) (χ L : ℕ → ℝ) :
    ∃ t : ℕ → ℝ, (∀ k, max (L k) 0 < t k) ∧
      ∀ k, magnetization (state (n k+2) 1 (χ k)) ≠ 0 →
        |cost (quench (H k) (t k))-cost (state (n k+2) 1 (χ k))| < 1/particles (n k) ∧
        |magnetization (quench (H k) (t k))-magnetization (state (n k+2) 1 (χ k))| <
          1/particles (n k) ∧
        squeezeWitness (Protection.schrodinger (H k) (t k) (plusX (n k+2)))
          (cost (quench (H k) (t k))) := by
  have hs (k : ℕ) : ∃ t, max (L k) 0 < t ∧
      (magnetization (state (n k+2) 1 (χ k)) ≠ 0 →
        |cost (quench (H k) t)-cost (state (n k+2) 1 (χ k))| < 1/particles (n k) ∧
        |magnetization (quench (H k) t)-magnetization (state (n k+2) 1 (χ k))| <
          1/particles (n k) ∧
        squeezeWitness (Protection.schrodinger (H k) t (plusX (n k+2)))
          (cost (quench (H k) t))) := by
    by_cases hm : magnetization (state (n k+2) 1 (χ k)) ≠ 0
    · obtain ⟨t,ht,hh⟩ := (h k).optimal hm (max (L k) 0) (one_div_pos.mpr (size_pos (n k)))
      exact ⟨t,ht,fun _ => hh⟩
    exact ⟨max (L k) 0+1,lt_add_one _,fun he => False.elim (hm he)⟩
  choose t ht he using hs
  exact ⟨t,ht,he⟩

theorem scaled_tolerance (m : ℕ) :
    particles m^(2/3:ℝ)*(1/particles m) = (scale m)⁻¹ := by
  have hs := scale_positive m
  rw [←scale_square,←scale_cube]
  field_simp

def Accurate {N : ℕ} (H : Op N) (t χ : ℝ) :=
  |cost (quench H t)-cost (state N 1 χ)| ≤ 1/(N:ℝ) ∧
  |magnetization (quench H t)-magnetization (state N 1 χ)| ≤ 1/(N:ℝ) ∧
  squeezeWitness (Protection.schrodinger H t (plusX N)) (cost (quench H t))

theorem approximate (hn : Tendsto n atTop atTop) {t : ℕ → ℝ}
    (hx : Tendsto (fun k => magnetization (state (n k+2) 1 (χ k))) atTop (𝓝 1))
    (hc : Tendsto (fun k => particles (n k)^(2/3:ℝ)*cost (state (n k+2) 1 (χ k)))
      atTop (𝓝 c)) (hu : ∀ᶠ k in atTop, Accurate (H k) (t k) (χ k)) :
    SharpReadout H t (fun k => cost (quench (H k) (t k))) c := by
  simp only [Accurate,show ∀ m, ((m+2:ℕ):ℝ) = particles m from
    fun m => by rw [particles]; push_cast; rfl] at hu
  have hm : Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 1) := by
    apply PairNoise.close_limit hx ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (particles_top hn))
    filter_upwards [hu] with k hk
    exact hk.2.1
  refine ⟨?_,?_,?_⟩
  · simp only [magnetization_eq,particles,Nat.cast_add,Nat.cast_ofNat] at hm ⊢
    exact hm
  · apply PairNoise.close_limit hc (inverse_limit.comp hn)
    filter_upwards [hu] with k hk
    rw [Function.comp_apply,←scaled_tolerance,←mul_sub,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (size_pos _) _)]
    exact mul_le_mul_of_nonneg_left hk.1 (Real.rpow_nonneg (size_pos _).le _)
  filter_upwards [hu] with k hk
  exact ⟨hk.2.2,fun _ hw => sharp hw⟩

theorem reproduce (hn : Tendsto n atTop atTop) (h : ∀ k, Twists (H k))
    (hx : Tendsto (fun k => magnetization (state (n k+2) 1 (χ k))) atTop (𝓝 1))
    (hc : Tendsto (fun k => particles (n k)^(2/3:ℝ)*cost (state (n k+2) 1 (χ k)))
      atTop (𝓝 c)) (L : ℕ → ℝ) :
    ∃ t q : ℕ → ℝ, (∀ k, max (L k) 0 < t k) ∧ SharpReadout H t q c := by
  obtain ⟨t,ht,he⟩ := select h χ L
  have hu := hx.eventually_const_lt zero_lt_one
  refine ⟨t,_,ht,approximate hn hx hc ?_⟩
  filter_upwards [hu] with k hk
  obtain ⟨ha,hb,hw⟩ := he k hk.ne'
  rw [Accurate,show ((n k+2:ℕ):ℝ) = particles (n k) by rw [particles]; push_cast; rfl]
  exact ⟨ha.le,hb.le,hw⟩

theorem transfer_ideal (m : ℕ) (s : ℝ) : Transfer (state (m+2) 1 (s/particles m)) s 0 := by
  have hr := GraphCost.transfer (n:=m) (ideal_symmetric _ 2) (ideal_charge _ 2)
    (ideal_reflection _ 2) (by norm_num : (2:ℝ) ≠ 0) (E:=0) (t:=s)
    (by simp [GraphCost.Action]) (by simp [GraphCost.Action])
  rw [ideal_quench,show 2*s/2 = s by ring,mul_zero,zero_div] at hr
  exact hr

theorem ideal_profile (hn : Tendsto n atTop atTop) (ha : a ≠ 0) :
    Tendsto (fun k => magnetization (state (n k+2) 1 (a*scale (n k)/particles (n k))))
      atTop (𝓝 1) ∧
    Tendsto (fun k => particles (n k)^(2/3:ℝ)*
      cost (state (n k+2) 1 (a*scale (n k)/particles (n k)))) atTop (𝓝 (shape a)) := by
  have hr : Sharp n (fun _ => 0) := by
    simp only [Sharp,zero_div]
    exact tendsto_const_nhds
  have hs : Sequence (n:=n) (fun k => state (n k+2) 1 (a*scale (n k)/particles (n k)))
      (fun k => a*scale (n k)) (fun _ => 0) :=
    ⟨hn,Eventually.of_forall fun k => transfer_ideal _ _,hr.critical.small hn⟩
  refine ⟨hs.polarized (cubic_early hn (cubic_fixed n a)),?_⟩
  simp only [←scale_square]
  exact (hs.cubic hr ha (cubic_fixed n a)).1

theorem profile (hn : Tendsto n atTop atTop) (h : ∀ k, Twists (H k)) (ha : a ≠ 0)
    (L : ℕ → ℝ) :
    ∃ t q : ℕ → ℝ, (∀ k, max (L k) 0 < t k) ∧ SharpReadout H t q (1/a^2+a^4/6) := by
  obtain ⟨hx,hc⟩ := ideal_profile hn ha
  exact reproduce hn h hx hc L

theorem optimum (hn : Tendsto n atTop atTop) (h : ∀ k, Twists (H k)) (L : ℕ → ℝ) :
    ∃ t q : ℕ → ℝ, (∀ k, max (L k) 0 < t k) ∧ SharpReadout H t q ((3:ℝ)^(2/3:ℝ)/2) := by
  rw [←value,←shape_optimum]
  exact profile hn h (Optimal.angle_pos zero_lt_one).ne' L

theorem spectral (hn : Tendsto n atTop atTop) (hs : ∀ k, (H k).toLinearMap.IsSymmetric)
    (hz : ∀ k, Commute (H k) (jz (n k+2)))
    (he : ∀ k (B : OrthonormalBasis (Fin (2^(n k+2))) ℂ (Space (n k+2)))
      (E q : Fin (2^(n k+2)) → ℝ), Joint (H k) B E q → RelativeSpans E (centeredSquare (n k+2) q))
    (L : ℕ → ℝ) :
    ∃ t q : ℕ → ℝ, (∀ k, max (L k) 0 < t k) ∧ SharpReadout H t q ((3:ℝ)^(2/3:ℝ)/2) :=
  optimum hn (fun k => twists_of_charge (hs k) (hz k) (he k)) L

end Squeezing.Homogeneous
