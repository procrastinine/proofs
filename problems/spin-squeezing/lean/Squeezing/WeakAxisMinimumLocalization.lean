module

public import Squeezing.WeakAxisMinimumLate
public import Squeezing.WeakAxisMinimumCollapse
public import Squeezing.WeakAxisMinimumCurve

@[expose] public section

/-!
# Locating low costs on the full time window

The Wineland parameter uses the mean spin in its denominator. Only
nonzero signals are admissible. Any near-optimal cost must occur after
the initial uncertainty bound becomes ineffective and before the
contrast decays.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {m : ℕ} {G : Op (m+2)} {α τ : ℝ}

def admissible (G : Op (m+2)) (α τ : ℝ) : Prop :=
  0 ≤ τ ∧ α*τ/2 ≤ horizon m ∧ magnetization (quench G τ) ≠ 0

def optimum (G : Op (m+2)) (α : ℝ) :=
  sInf ((fun u => cost (quench G u)) '' {u | admissible G α u})

def Minimizer (G : Op (m+2)) (α τ : ℝ) : Prop :=
  admissible G α τ ∧ ∀ u, admissible G α u → cost (quench G τ) ≤ cost (quench G u)

theorem Minimizer.eq (h : Minimizer G α τ) : cost (quench G τ) = optimum G α := by
  unfold optimum
  apply le_antisymm
  · apply le_csInf ⟨_,Set.mem_image_of_mem _ h.1⟩
    rintro _ ⟨u,hu,rfl⟩
    exact h.2 _ hu
  · refine csInf_le ⟨cost (quench G τ),?_⟩ (Set.mem_image_of_mem _ h.1)
    rintro _ ⟨u,hu,rfl⟩
    exact h.2 _ hu

theorem value_lt_two : Optimal.minimum 1 < 2 :=
  (shape_min (one_ne_zero : (1:ℝ) ≠ 0)).trans_lt (by norm_num [GraphCost.shape])

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem locate_lower (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k))
    (hc : ∀ᶠ k in atTop, scale (n k)^2 * cost (quench (H k) (t k)) ≤ 2) :
    ∀ᶠ k in atTop, 1/8*scale (n k) ≤ a k*t k/2 := by
  filter_upwards [p.readout,p.coupling,hs,hc,(scale_top p.size).eventually
    (eventually_ge_atTop 64),p.error.eventually_le_const zero_lt_one] with k hr ha hu hv hn he
  by_contra! h
  have hx := (hr _ hu.1).early hu.2.2 hn he (div_nonneg (mul_nonneg ha.le hu.1)
    (by norm_num)) h.le
  exact (show (2:ℝ) < 4 by norm_num).not_ge (hx.trans hv)

theorem bounded_shear {q : ℝ} (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k))
    (hc : ∀ᶠ k in atTop, cost (quench (H k) (t k)) ≤ q) :
    ∃ M : ℝ, ∀ᶠ k in atTop, |(a k*t k/2)/Real.sqrt (particles (n k))| ≤ M := by
  suffices ∃ M : ℝ, ∀ᶠ k in atTop, (a k*t k/2)/Real.sqrt (particles (n k)) ≤ M by
    obtain ⟨M,hM⟩ := this
    refine ⟨M,?_⟩
    filter_upwards [hs,p.coupling,hM] with k hk ha hm
    have := hk.1
    rwa [abs_of_nonneg (by positivity : 0 ≤ a k*t k/2/Real.sqrt (particles (n k)))]
  by_contra! hf
  have hu (i : ℕ) : ∃ k, i ≤ k ∧ (i:ℝ) < (a k*t k/2)/Real.sqrt (particles (n k)) :=
    frequently_atTop.mp (hf i) i
  choose φ hφ h using hu
  have hp : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hz := tendsto_atTop_mono (fun i => (h i).le) tendsto_natCast_atTop_atTop
  have hm := ((p.comp hp).post_collapse (t:=t ∘ φ) hz
    (hp.eventually (hs.mono fun _ hk => hk.2.1)) (hp.eventually (hs.mono fun _ hk => hk.2.2))).2.2
  obtain ⟨k,hk,hv⟩ := ((hp.eventually hc).and (hm.eventually (eventually_gt_atTop q))).exists
  exact hv.not_ge hk

theorem locate_upper (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k))
    (hc : ∀ᶠ k in atTop, scale (n k)^2 * cost (quench (H k) (t k)) ≤ 2) :
    ∃ M : ℝ, ∀ᶠ k in atTop, |(a k*t k/2)/Real.sqrt (particles (n k))| ≤ M := by
  apply p.bounded_shear (q:=2) hs
  filter_upwards [hc,(scales_top p.size).eventually (eventually_ge_atTop 1)] with k hk hn
  by_contra! hf
  exact hf.not_ge ((le_mul_of_one_le_left ((by norm_num : (0:ℝ) ≤ 2).trans hf.le) hn).trans hk)

theorem locate (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k))
    (hc : ∀ᶠ k in atTop, scale (n k)^2 * cost (quench (H k) (t k)) ≤ 2) :
    Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := p.locate_upper hs hc
  have h := p.sequence (t:=t) (by norm_num : (0:ℝ) < 1/8) (hs.mono fun _ hk => hk.1)
    (p.locate_lower hs hc)
  exact h.before_collapse hM (h.bounded_gain hM hc)


theorem uniform_containment :
    ∀ᶠ k in atTop, ∀ τ, admissible (H k) (a k) τ ∧
      scale (n k)^2 * cost (quench (H k) τ) ≤ 2 →
      a k*τ/2 ≤ Real.sqrt (particles (n k)) := by
  apply GraphCost.uniform
  intro φ hφ u hu
  have ht := (p.comp hφ).locate (t:=u) (Eventually.of_forall fun k => (hu k).1)
    (Eventually.of_forall fun k => (hu k).2)
  filter_upwards [ht.eventually_le_const zero_lt_one] with k hk
  exact (div_le_one (Real.sqrt_pos.mpr (size_pos _))).mp hk

theorem uniform_lower {q : ℝ} (hq : q < Optimal.minimum 1) :
    ∀ᶠ k in atTop, ∀ τ, admissible (H k) (a k) τ →
      q ≤ scale (n k)^2 * cost (quench (H k) τ) := by
  apply GraphCost.uniform
  intro φ hφ u hu
  by_contra! hf
  obtain ⟨ψ,hψ,hy⟩ := frequently_iff_seq_forall.mp hf
  have hp := p.comp (hφ.comp hψ)
  have hs : ∀ᶠ k in atTop, admissible (H (φ (ψ k))) (a (φ (ψ k))) (u (ψ k)) :=
    Eventually.of_forall fun k => hu (ψ k)
  have hc : ∀ᶠ k in atTop, scale (n (φ (ψ k)))^2 * cost (quench (H (φ (ψ k))) (u (ψ k))) ≤ 2 :=
    Eventually.of_forall fun k => ((hy k).trans (hq.trans value_lt_two)).le
  have hl := hp.locate_lower (t:=u ∘ ψ) hs hc
  obtain ⟨_,hb⟩ := hp.locate_upper (t:=u ∘ ψ) hs hc
  have hh := hp.sequence (t:=u ∘ ψ) (by norm_num : (0:ℝ) < 1/8)
    (hs.mono fun _ hk => hk.1) hl
  obtain ⟨k,hk⟩ := (hh.sharp_lower hb (sharp_slope _ _ hp.error) hq).exists
  exact (hy k).not_ge hk

theorem optimizer (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k))
    (hc : Tendsto (fun k => scale (n k)^2 * cost (quench (H k) (t k))) atTop
      (𝓝 (Optimal.minimum 1))) :
    Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 (Optimal.angle 1)) := by
  have hu := hc.eventually_le_const value_lt_two
  obtain ⟨_,hb⟩ := p.locate_upper hs hu
  have h := p.sequence (t:=t) (by norm_num : (0:ℝ) < 1/8) (hs.mono fun _ hk => hk.1)
    (p.locate_lower hs hu)
  apply (h.optimizer hb (sharp_slope _ _ p.error) hc).congr'
  filter_upwards [hs,p.coupling] with k hk ha
  exact congrArg (· / scale (n k))
    (abs_of_nonneg (div_nonneg (mul_nonneg ha.le hk.1) (by norm_num : (0:ℝ) ≤ 2)))

end Protocol

end Minimum
end Squeezing.WeakAxis
