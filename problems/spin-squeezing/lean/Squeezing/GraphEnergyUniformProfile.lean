module

public import Squeezing.GraphEnergyUniformFour

@[expose] public section

/-!
# Discounting the thermal coupling by a uniform stiffness
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ : ℝ}

theorem flat_stiff (N : ℕ) (κ : ℝ) : Stiff (κ • uniform N) κ κ := by
  apply stiff_of_bound
  intro x
  rw [quad_scale,centeredMass]
  exact le_of_eq (by ring)

theorem discounted_stiff (h : Regular P 0) (hg : Gap P c) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a+κ ≤ u) (hk : 0 < κ) (ht : |t| ≤ width u c) :
    Stiff (a • uniform N + profile P a t + κ • uniform N) u (6*width u c) := by
  have hh := (((regular_centered h hn).square (by norm_num)).scale t).stiff hn
  have he := ((stiff_scaled hg hn ha (show a ≤ u-κ by linarith only [hu])).add hh).add
    (flat_stiff N κ)
  rw [add_zero,sub_add_cancel] at he
  rw [profile_eq]
  apply he.weaken hn
  have hp : width u c ≤ u*min c 1/16 := min_le_right _ _
  linarith only [ht,hp,abs_nonneg t,mul_le_mul_of_nonneg_left (min_le_right c 1) hk.le]

theorem discounted_size (h : Regular P 0) (hn : 0 < N) (ha : 0 ≤ a) (hu : a ≤ u)
    (ht : |t| ≤ width u c) (hr : 1+frob P ≤ r) :
    SizeBound (profile P a t) (sizeFactor u * r) := by
  obtain ⟨hx,hy⟩ := regular_size h hn
  refine ((hx.scaled a).add (hy.scaled t)).mono ?_
  have h₁ := ht.trans (width_le u c)
  have h₂ := pow_le_one₀ (abs_nonneg t) h₁ (n:=2)
  rw [sq_abs] at h₂
  rw [abs_of_nonneg ha]
  have hu' := ha.trans hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by unfold sizeFactor; positivity))
  rw [←add_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by have := frob_nonneg P; positivity)
  unfold sizeFactor
  linarith only [h₁,h₂,hu,pow_le_pow_left₀ ha hu 2]

theorem discounted_mixed (h : Regular P 0) (hn : 0 < N) (hu : 0 < u)
    (hz : |z₀| ≤ width u c) (hr : 1+frob P ≤ r) :
    SizeBound (z₀ • (P-uniform N)) (sizeFactor u * r) := by
  refine ((regular_size h hn).1.scaled z₀).mono ?_
  have hl := hz.trans (width_le u c)
  have ht := pow_le_one₀ (abs_nonneg z₀) hl (n:=2)
  rw [sq_abs] at ht
  exact mul_le_mul (by unfold sizeFactor; linarith only [hl,ht,hu,sq_nonneg u])
    hr (by have := frob_nonneg P; positivity) (by unfold sizeFactor; positivity)

theorem discounted_sources (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ a) (ha : a+κ ≤ u) (hs : Support u u q)
    (hA : A = X ∨ A = Y) (ht : |t| ≤ width u c) (hz : |z₀| ≤ width u c)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hr : 1+frob P ≤ r) (hl : -Real.log κ ≤ r) :
    Capped (MeanField.coupling P a v + (t:ℂ) • fields P + (z₀:ℂ) • cross A Z (P-uniform N))
      (N*q + multiplier u (width u c)*r) := by
  have ha' := hv.trans hj
  have ha₀ : a ≤ u := by linarith only [hk,ha]
  have hv₀ := hj.trans ha₀
  have hx := profile_centered h hn ha' ha₀ ht
  have hy := profile_centered h hn hv hv₀ ht
  have tx := discounted_stiff h hg hn ha' ha hk ht
  have ty := discounted_stiff h hg hn hv (by linarith only [ha,hj]) hk ht
  obtain ⟨hw,_,hp,hm⟩ := mixed_profile h hn hu hz
  have hb := width_pos hu hc
  have hh := four_uniform hn hA hs hx hx hy hw
    (by unfold rowBound; linarith only [hu])
    (by rw [abs_of_nonneg ha',abs_of_nonneg hv,rowBound]; linarith only [hj,ha₀])
    tx tx ty (by positivity) hp hm hb (width_le _ _) hk hk' (by linarith)
  rw [profile_interaction,cross_scale] at hh
  have sx := discounted_size h hn ha' ha₀ ht hr
  have sy := discounted_size h hn hv hv₀ ht hr
  have sw := discounted_mixed h hn hu hz hr
  have hr' := (le_add_of_nonneg_right (frob_nonneg _)).trans hr
  exact fun σ d => (hh σ d).trans
    (add_le_add (le_refl _) (full_remainder_le hu hr' hl sx sx sy sw _))

end Squeezing.GraphEnergy.Sharp
