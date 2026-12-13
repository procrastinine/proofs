module

public import Squeezing.GraphEnergyUniformProfile
public import Squeezing.GraphEnergyGaussianPressure

@[expose] public section

/-!
# Pressure with two soft directions

The uniform couplings are allowed to increase up to the scalar
support parameter less a separate margin on each axis. The two
transverse margins together cost one logarithm, the axial margin half
a logarithm. All other errors are independent of the volume at bounded
Frobenius norm and fixed exchange gap.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ τ s e : ℝ}

theorem tilted_stiff (h : Regular P 0) (hg : Gap P c) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a+s+κ ≤ u) (hk : 0 < κ) (hs : 0 ≤ s)
    (ht : |t| ≤ width u c) :
    Stiff ((a+s) • uniform N + profile P a t + κ • uniform N) u (6*width u c) := by
  have hh := discounted_stiff h hg hn ha
    (show a+(s+κ) ≤ u by rwa [←add_assoc]) (by positivity) ht
  rw [add_smul] at hh ⊢
  rwa [add_right_comm _ (s • uniform N),add_assoc _ (s • uniform N)]

theorem shifted_profile (P : Mat N) (u v b e t : ℝ) :
    V ((u+b) • uniform N + profile P u t) ((u+b) • uniform N + profile P u t)
        ((v+b+e) • uniform N + profile P v t) =
      MeanField.coupling P u v + (b:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) +
        (e:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2) + (t:ℂ) • fields P := by
  have he (a w : ℝ) : w • uniform N + profile P a t =
      (w • uniform N + profile P a 0) + t • (P-uniform N)^2 := by
    rw [profile,profile,zero_smul,add_zero,add_assoc]
  rw [he,he,V_add,Gaussian.shifted_effect,fields,V_scale]

theorem directional_remainder (hu : 0 < u) (hr : 1 ≤ r)
    (hx : SizeBound x (sizeFactor u * r)) (hy : SizeBound y (sizeFactor u * r))
    (hz : SizeBound z (sizeFactor u * r)) (hw : SizeBound W (sizeFactor u * r))
    (b : ℝ) : directionalRemainder x y z W (rowBound u) b ≤ multiplier u b * r := by
  have hh := full_remainder_le (κ:=1) hu hr (by rw [Real.log_one]; linarith) hx hy hz hw b
  simpa only [fullRemainder,fullOverhead,directionalRemainder,directionalCost,Real.log_one,
    neg_zero,zero_add] using hh

theorem axial_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (ha : 0 ≤ a) (hv : 0 ≤ v) (hx : a+s+κ ≤ u) (hy : v+s+e+τ ≤ u)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hk : 0 < κ) (hk' : κ ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hq : Support w u q) (hA : A = X ∨ A = Y) (ht : |t| ≤ width u c)
    (hz : |z₀| ≤ width u c) :
    Capped (MeanField.coupling P a v + (s:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) +
        (e:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2) + (t:ℂ) • fields P +
        (z₀:ℂ) • cross A Z (P-uniform N))
      (N*q + multiplier u (width u c)*(1+frob P) - Real.log κ - Real.log τ/2) := by
  have ha' : a ≤ u := by linarith only [hs,hk,hx]
  have hv' : v ≤ u := by linarith only [hs,he,hτ,hy]
  have px := profile_centered h hn ha ha' ht
  have pz := profile_centered h hn hv hv' ht
  have tx := tilted_stiff h hg hn ha hx hk hs ht
  have tz := tilted_stiff h hg hn hv (s:=s+e)
    (by rwa [←add_assoc v]) hτ (add_nonneg hs he) ht
  rw [←add_assoc v s e] at tz
  obtain ⟨hw,_,hp,hm⟩ := mixed_profile h hn hu hz
  have hb := width_pos hu hc
  have hh := four_directional hn hA hq px px pz hw
    (by unfold rowBound; linarith only [hu])
    (by rw [abs_of_nonneg (add_nonneg ha hs),abs_of_nonneg (add_nonneg (add_nonneg hv hs) he),
          rowBound]; linarith only [hx,hy,hk,hτ])
    tx tx tz (by positivity) hp hm hb (width_le _ _) hk hk' hτ hτ' (by linarith)
  rw [shifted_profile,cross_scale] at hh
  have sx := discounted_size h hn ha ha' ht le_rfl
  have sy := discounted_size h hn hv hv' ht le_rfl
  have sw := discounted_mixed h hn hu hz le_rfl
  have hr := directional_remainder hu (le_add_of_nonneg_right (frob_nonneg _)) sx sx sy sw
    (width u c)
  intro σ d
  linarith only [hh σ d,hr]

end Squeezing.GraphEnergy.Sharp
