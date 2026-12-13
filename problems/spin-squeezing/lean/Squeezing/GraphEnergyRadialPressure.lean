module

public import Squeezing.GraphEnergyRadialSquare
public import Squeezing.GraphEnergyGaussianPressure

@[expose] public section

/-!
# Independent sources for the centered planar and axial energies
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs Sharp Layer.Thermal
variable {P : Mat N} {u v c a s t m : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

def perturb (P : Mat N) (a t : ℝ) := a • (P-uniform N) + t • (P-uniform N)

theorem perturb_eq (P : Mat N) (a t : ℝ) :
    a • uniform N + perturb P a t = a • P + t • (P-uniform N) := by
  rw [perturb,smul_sub]
  abel

theorem perturb_centered (h : Regular P 0) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a ≤ u) (ht : |t| ≤ width u c) :
    Centered (perturb P a t) (rowBound u) := by
  have hc := regular_centered h hn
  refine ((hc.scale a).add (hc.scale t)).mono ?_
  rw [abs_of_nonneg ha,rowBound]
  linarith only [ha,hu,ht,width_le u c]

theorem perturb_stiff (h : Regular P 0) (hg : Gap P c) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a ≤ u) (ht : |t| ≤ width u c) :
    Stiff (a • uniform N + perturb P a t) u (6*width u c) := by
  have hh := ((regular_centered h hn).scale t).stiff hn
  have he := (stiff_scaled hg hn ha hu).add hh
  rw [add_zero] at he
  rw [perturb_eq]
  apply he.weaken hn
  have hp : width u c ≤ u*min c 1/16 := min_le_right _ _
  linarith only [ht,hp,abs_nonneg t]

theorem perturb_size (h : Regular P 0) (hn : 0 < N) (ha : 0 ≤ a) (hu : a ≤ u)
    (ht : |t| ≤ width u c) :
    SizeBound (perturb P a t) (sizeFactor u * rate P) := by
  have hx := (regular_size h hn).1
  refine ((hx.scaled a).add (hx.scaled t)).mono ?_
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

def price (u c : ℝ) := multiplier u (width u c)

theorem three_cap {r : ℝ} (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u) (hm : Phase u m)
    (hr : |r| ≤ width u c) (hs : |s| ≤ width u c) (ht : |t| ≤ width u c) :
    Capped (coupling P u v + V (r • (P-uniform N)) (s • (P-uniform N)) (t • (P-uniform N)))
      (N*pressure u m + price u c*rate P) := by
  have hr' := perturb_centered h hn hu.le le_rfl hr
  have hx := perturb_centered h hn hu.le le_rfl hs
  have hy := perturb_centered h hn hv hj ht
  have tr := perturb_stiff h hg hn hu.le le_rfl hr
  have tx := perturb_stiff h hg hn hu.le le_rfl hs
  have ty := perturb_stiff h hg hn hv hj ht
  have hb := width_pos hu hc
  obtain ⟨hw,sw,hp,hn'⟩ := mixed_profile h hn hu (show |(0:ℝ)| ≤ width u c by rw [abs_zero]; exact hb.le)
  have hh := four_capped hn (Or.inl rfl : X = X ∨ X = Y) hm.supports hr' hx hy hw
    (by unfold rowBound; linarith only [hu])
    (by rw [abs_of_pos hu,abs_of_nonneg hv,rowBound]; linarith only [hj])
    tr tx ty (by positivity) hp hn' hb (width_le _ _) (by linarith)
  rw [perturb_eq,perturb_eq,perturb_eq,V_add,cross_scale,Complex.ofReal_zero,zero_scale_op,add_zero] at hh
  have sr := perturb_size h hn hu.le le_rfl hr
  have sx := perturb_size h hn hu.le le_rfl hs
  have sy := perturb_size h hn hv hj ht
  exact fun σ d => (hh σ d).trans
    (add_le_add (le_refl _) (remainder_le hn hu sr sx sy sw _))

theorem centered_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u) (hm : Phase u m)
    (hs : |s| ≤ width u c) (ht : |t| ≤ width u c) :
    Capped (coupling P u v + coupling (P-uniform N) s t)
      (N*pressure u m + price u c*rate P) :=
  three_cap h hg hn hc hu hv hj hm hs hs ht

theorem field_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u) (hm : Phase u m) :
    Capped (coupling P u v + (width u c:ℂ) • Sharp.fields P)
      (N*pressure u m + price u c*rate P) := by
  have hw := width_pos hu hc
  have hh := two_sources h hg hn hc hu hv hj hm.supports (Or.inl rfl : X = X ∨ X = Y)
    (show |width u c| ≤ width u c by rw [abs_of_pos hw])
    (show |(0:ℝ)| ≤ width u c by rw [abs_zero]; exact hw.le)
  rwa [Complex.ofReal_zero,zero_scale_op,add_zero] at hh

theorem charge_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u) (hm : Phase u m) :
    Capped (coupling P u v + ((u-v:ℝ):ℂ) • component Z (uniform N))
      (N*pressure u m + price u c*rate P) := by
  have hw := width_pos hu hc
  have hh := Gaussian.shifted_cap h hg hn hc hu hv (show v+(u-v) ≤ u by linarith)
    (show Support u (u+0) (pressure u m) by rw [add_zero]; exact hm.supports)
    (show |(0:ℝ)| ≤ width u c by rw [abs_zero]; exact hw.le) (sub_nonneg.mpr hj)
  rwa [Complex.ofReal_zero,zero_scale_op,add_zero,z_halfSpin,←component_uniform] at hh


end Squeezing.GraphEnergy.Radial
