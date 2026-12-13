module

public import Squeezing.GraphCostCritical

@[expose] public section

/-!
# Physical time and the observation window

For a Hamiltonian with reference term aQ²/(2N), the coherent shear
parameter is s=at/2. The input is the spin-action comparison at every
nonnegative time, with one perturbation bound for the whole family.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

structure Family {n : ℕ → ℕ} (ρ : ∀ k, ℝ → Op (n k+2)) (a : ℝ) (R : ℕ → ℝ) (κ : ℝ := 0) : Prop where
  size : Tendsto n atTop atTop
  coupling : a ≠ 0
  finite : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t → Transfer (ρ k t) (a*t/2) (R k) κ
  strength : Small n R

def times (n : ℕ) (C : ℝ) := Set.Icc 0 (C*Real.sqrt (particles n))

def best {n : ℕ} (ρ : ℝ → Op (n+2)) (C : ℝ) :=
  sInf ((fun t => cost (ρ t)) '' times n C)

def clock (a : ℝ) := 2*Optimal.angle 1/|a|

theorem clock_eq (a : ℝ) : clock a = 2*(3:ℝ)^(1/6:ℝ)/|a| := by rw [clock,peak]

theorem clock_pos {a : ℝ} (ha : a ≠ 0) : 0 < clock a := by
  have := Optimal.angle_pos (show 0 < (1:ℝ) by norm_num)
  unfold clock
  positivity

variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {a C : ℝ} {R t T : ℕ → ℝ}

theorem uniform {P Q : ℕ → ℝ → Prop}
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ t : ℕ → ℝ, (∀ k, P (φ k) (t k)) →
      ∀ᶠ k in atTop, Q (φ k) (t k)) : ∀ᶠ k in atTop, ∀ x, P k x → Q k x := by
  by_contra! hf
  obtain ⟨φ,hφ,hp⟩ := frequently_iff_seq_forall.mp hf
  choose t ht hq using hp
  obtain ⟨k,hk⟩ := (h φ hφ t ht).exists
  exact hq k hk

theorem cubic_time (n : ℕ → ℕ) (a b : ℝ) :
    Tendsto (fun k => (a*(b*scale (n k))/2)/scale (n k)) atTop (𝓝 (a*b/2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards with k
  have := scale_positive (n k)
  field_simp

theorem time_bound (n : ℕ) (a : ℝ) {t C : ℝ} (ht : t ∈ times n C) :
    |a*t/2/Real.sqrt (particles n)| ≤ |a| * C/2 := by
  have hn := size_pos n
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),
    abs_mul,abs_of_nonneg ht.1]
  rw [div_le_iff₀ (by positivity)]
  linear_combination |a| / 2 * ht.2

theorem window_bound (a : ℝ) (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    ∀ᶠ k in atTop, |a*t k/2/Real.sqrt (particles (n k))| ≤ |a| * C/2 :=
  ht.mono fun _ hk => time_bound _ _ hk

theorem shear_early (a : ℝ)
    (ht : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Tendsto (fun k => a*t k/2/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  have hh := (ht.const_mul a).div_const 2
  rw [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards with k
  ring

theorem shear_top (ha : a ≠ 0) (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => (a*t k/2)^2) atTop atTop := by
  have hh := (ht.atTop_mul_atTop₀ ht).const_mul_atTop (sq_pos_of_ne_zero (div_ne_zero ha
    (by norm_num : (2:ℝ) ≠ 0)))
  apply hh.congr'
  filter_upwards with k
  ring

theorem time_mem (hn : Tendsto n atTop atTop) (hC : 0 < C) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ k in atTop, b*scale (n k) ∈ times (n k) C := by
  have hh := cubic_early hn (cubic_fixed n b)
  filter_upwards [hh.eventually_lt_const hC] with k hk
  have := size_pos (n k)
  have := scale_positive (n k)
  exact ⟨by positivity,(div_lt_iff₀ (by positivity) |>.mp hk).le⟩

namespace Family

variable {κ : ℝ} (h : Family ρ a R κ)
include h

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Family (n:=n ∘ φ) (fun k => ρ (φ k)) a (R ∘ φ) κ :=
  ⟨h.size.comp hφ,h.coupling,hφ.eventually h.finite,h.strength.comp hφ⟩

theorem sequence (ht : ∀ᶠ k in atTop, 0 ≤ t k) :
    Sequence (n:=n) (fun k => ρ k (t k)) (fun k => a*t k/2) R κ :=
  ⟨h.size,(h.finite.and ht).mono fun _ hk => hk.1 _ hk.2,h.strength⟩

theorem sample (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    Sequence (n:=n) (fun k => ρ k (t k)) (fun k => a*t k/2) R κ :=
  h.sequence (ht.mono fun _ hk => hk.1)

theorem signal (C : ℝ) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, magnetization (ρ k t) ≠ 0 := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  exact ((h.comp hφ).sample hx).signal_bounded (window_bound a hx)

theorem contrast (hT : Tendsto (fun k => T k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 (T k), |magnetization (ρ k t)-1| < ε := by
  apply uniform
  intro φ hφ t ht
  have hx : Tendsto (fun k => t k/Real.sqrt (particles ((n ∘ φ) k))) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => div_nonneg (ht k).1 (Real.sqrt_nonneg _))
      (fun k => div_le_div_of_nonneg_right (ht k).2 (Real.sqrt_nonneg _)) (hT.comp hφ)
  have hp := ((h.comp hφ).sequence (t:=t) (Eventually.of_forall fun k => (ht k).1)).polarized
    (shear_early a hx)
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hp ε hε

theorem action_rate :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, Witness (ρ k (scale (n k))) (D*estimate (n k) (R k)) ∧
      cost (ρ k (scale (n k))) ≤ D*estimate (n k) (R k) := by
  have hu := cubic_time n a 1
  simp only [one_mul,mul_one] at hu
  exact (h.sequence (t:=fun k => scale (n k)) (Eventually.of_forall fun _ =>
    (scale_positive _).le)).upper (div_ne_zero h.coupling (by norm_num)) hu

theorem law (hR : Sharp n R) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Vanishing (fun k => ρ k (t k)) ∧
    Tendsto (fun k => cost (ρ k (t k))/target (n k) (a*t k/2) 0) atTop (𝓝 1) ∧
    Tendsto (fun k => trialCost (ρ k (t k))/target (n k) (a*t k/2) 0) atTop (𝓝 1) :=
  (h.sequence (ht.eventually (eventually_ge_atTop 0))).law (shear_early a he)
    (shear_top h.coupling ht) hR

end Family
end Squeezing.GraphCost
