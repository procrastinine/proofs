module

public import Squeezing.GraphEnergySharpRates
public import Squeezing.GraphEnergyMeanDiffuse

@[expose] public section

/-!
# Pressure with two independent source coefficients

One source multiplies the sum of the squared centered spin fields, while
the other source mixes two spin axes on the centered profile. Both leave
the uniform mode unchanged and can be varied at the same time.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {A : Single} {P : Mat N} {a b c u v q t z : ℝ}

def profile (P : Mat N) (a t : ℝ) := a • (P-uniform N) + t • (P-uniform N)^2

def fields (P : Mat N) := V ((P-uniform N)^2) ((P-uniform N)^2) ((P-uniform N)^2)

theorem profile_eq (P : Mat N) (a t : ℝ) :
    a • uniform N + profile P a t = a • P + t • (P-uniform N)^2 := by
  rw [profile,smul_sub]
  abel

theorem profile_interaction (P : Mat N) (u v t : ℝ) :
    V (u • uniform N + profile P u t) (u • uniform N + profile P u t)
      (v • uniform N + profile P v t) =
        MeanField.coupling P u v + (t:ℂ) • fields P := by
  rw [profile_eq,profile_eq,V_add,MeanField.coupling,fields,V_scale]

theorem profile_centered (h : Regular P 0) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a ≤ u) (ht : |t| ≤ width u c) :
    Centered (profile P a t) (rowBound u) := by
  have hc := regular_centered h hn
  refine ((hc.scale a).add ((hc.square (by norm_num)).scale t)).mono ?_
  rw [abs_of_nonneg ha,rowBound]
  linarith only [ha,hu,ht,width_le u c]

theorem profile_stiff (h : Regular P 0) (hg : Gap P c) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a ≤ u) (ht : |t| ≤ width u c) :
    Stiff (a • uniform N + profile P a t) u (6*width u c) := by
  have hh := (((regular_centered h hn).square (by norm_num)).scale t).stiff hn
  have he := (stiff_scaled hg hn ha hu).add hh
  rw [add_zero] at he
  rw [profile_eq]
  apply he.weaken hn
  have hp : width u c ≤ u*min c 1/16 := min_le_right _ _
  linarith only [ht,hp,abs_nonneg t]

theorem profile_size (h : Regular P 0) (hn : 0 < N) (ha : 0 ≤ a) (hu : a ≤ u)
    (ht : |t| ≤ width u c) :
    SizeBound (profile P a t) (sizeFactor u * rate P) := by
  obtain ⟨hx,hy⟩ := regular_size h hn
  refine ((hx.scaled a).add (hy.scaled t)).mono ?_
  have h₁ := ht.trans (width_le u c)
  have h₂ := pow_le_one₀ (abs_nonneg t) h₁ (n:=2)
  rw [sq_abs] at h₂
  rw [abs_of_nonneg ha]
  have hu' := ha.trans hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_bounds hn P).1
    (by unfold sizeFactor; positivity))
  rw [←add_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by have := frob_nonneg P; positivity)
  unfold sizeFactor
  linarith only [h₁,h₂,hu,pow_le_pow_left₀ ha hu 2]

theorem mixed_profile (h : Regular P 0) (hn : 0 < N) (hu : 0 < u) (hz : |z| ≤ width u c) :
    Centered (z • (P-uniform N)) (rowBound u) ∧
    SizeBound (z • (P-uniform N)) (sizeFactor u * rate P) ∧
    Stiff (z • (P-uniform N)) 0 (-(2*width u c)) ∧
    Stiff (-(z • (P-uniform N))) 0 (-(2*width u c)) := by
  have hh := ((regular_centered h hn).scale z).mono
    (show |z| * 2 ≤ 2*width u c by linarith only [hz])
  refine ⟨hh.mono ?_,((regular_size h hn).1.scaled z).mono ?_,hh.stiff hn,hh.neg.stiff hn⟩
  · rw [rowBound]
    linarith only [width_le u c,hu]
  have hl := hz.trans (width_le u c)
  have ht := pow_le_one₀ (abs_nonneg z) hl (n:=2)
  rw [sq_abs] at ht
  exact mul_le_mul (by unfold sizeFactor; linarith only [hl,ht,hu,sq_nonneg u])
    (rate_bounds hn P).1 (by have := frob_nonneg P; positivity) (by unfold sizeFactor; positivity)

theorem two_sources (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u) (hs : Support u u q)
    (ha : A = X ∨ A = Y) (ht : |t| ≤ width u c) (hz : |z| ≤ width u c) :
    Capped (MeanField.coupling P u v + (t:ℂ) • fields P + (z:ℂ) • cross A Z (P-uniform N))
      (N*q + multiplier u (width u c)*rate P) := by
  have hx := profile_centered h hn hu.le le_rfl ht
  have hy := profile_centered h hn hv hj ht
  have tx := profile_stiff h hg hn hu.le le_rfl ht
  have ty := profile_stiff h hg hn hv hj ht
  obtain ⟨hw,sw,hp,hm⟩ := mixed_profile h hn hu hz
  have hb := width_pos hu hc
  have hh := four_capped hn ha hs hx hx hy hw
    (by unfold rowBound; linarith only [hu])
    (by rw [abs_of_pos hu,abs_of_nonneg hv,rowBound]; linarith only [hj])
    tx tx ty (by positivity) hp hm hb (width_le _ _) (by linarith)
  rw [profile_interaction,cross_scale] at hh
  have sx := profile_size h hn hu.le le_rfl ht
  have sy := profile_size h hn hv hj ht
  exact fun σ d => (hh σ d).trans
    (add_le_add (le_refl _) (remainder_le hn hu sx sx sy sw _))

end Squeezing.GraphEnergy.Sharp
