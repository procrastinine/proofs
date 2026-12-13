module

public import Squeezing.ProductEnergyDominance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A scalar variational formula along a mixture

On each pair of levels the derivative of a log likelihood can be
written as the minimum of a quadratic function. Taking a common
test on several pairs will give a comparison under measurement.
-/

noncomputable section
namespace Squeezing.DiagonalPressure
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity GibbsSymmetry
open scoped InnerProductSpace
variable {N : ℕ} {ρ σ A B D : Op N} {p q x s : ℝ}


def mix (p q s : ℝ) := p+s*(q-p)

theorem mix_pos (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < mix p q s := by
  unfold mix
  rcases hs with ⟨hs,hs'⟩
  rcases lt_or_eq_of_le hs with h|h
  · have h₁ := mul_nonneg (sub_nonneg.mpr hs') hp.le
    linarith only [h₁,mul_pos h hq]
  subst s
  simpa only [zero_mul,add_zero]

def slope (p q x s : ℝ) := p*x^2*((q-p)/mix p q s)
def target (p q x s : ℝ) := p*x/mix p q s

theorem slope_eq {y : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    (q-p)*y^2 + p*(x-y)^2/s - slope p q x s =
      (mix p q s*y-p*x)^2 / (s*mix p q s) := by
  have hs' := hs.1
  have hm := mix_pos hp hq ⟨hs'.le,hs.2⟩
  unfold slope
  field_simp
  unfold mix
  ring

theorem slope_upper (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (X Y : ℂ) : slope p q ‖X‖ s ≤ (q-p)*‖Y‖^2 + p*‖X-Y‖^2/s := by
  have hs' := hs.1
  have hm := mix_pos hp hq ⟨hs'.le,hs.2⟩
  refine le_trans (b := (q-p)*‖Y‖^2 + p*(‖X‖-‖Y‖)^2/s) ?_ ?_
  · rw [←sub_nonneg,slope_eq hp hq hs]
    positivity
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le X Y) 2
  rw [sq_abs] at h
  gcongr

theorem slope_target (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Ioc (0:ℝ) 1) (x : ℝ) :
    slope p q x s = (q-p)*(target p q x s)^2 + p*(x-target p q x s)^2/s := by
  have hm := mix_pos hp hq ⟨hs.1.le,hs.2⟩
  symm
  rw [←sub_eq_zero,slope_eq hp hq hs,target,mul_div_cancel₀ _ hm.ne',
    sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_div]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def path (p q x : ι → ℝ) (s : ℝ) :=
  ∑ i, p i*(x i)^2*(Real.log (mix (p i) (q i) s)-Real.log (p i))

theorem path_deriv (p q x : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (path p q x) (∑ i, slope (p i) (q i) (x i) s) s := by
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun t => p i*(x i)^2*(Real.log (mix (p i) (q i) t)-Real.log (p i)))
        (slope (p i) (q i) (x i) s) s := by
    intro i _
    have hd : HasDerivAt (mix (p i) (q i)) (q i-p i) s := by
      simpa only [one_mul,id_eq,mix] using!
        (((hasDerivAt_id' s).mul_const (q i-p i)).const_add (p i))
    exact ((hd.log (mix_pos (hp i) (hq i) hs).ne').sub_const _).const_mul _
  simpa only [path,Finset.sum_fn] using! HasDerivAt.sum h

theorem comparison (p q x : ι → ℝ) (u v y : κ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (h : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∑ i, slope (p i) (q i) (x i) s ≤
      ∑ i, slope (u i) (v i) (y i) s) :
    ∑ i, p i*(x i)^2*(Real.log (q i)-Real.log (p i)) ≤
      ∑ i, u i*(y i)^2*(Real.log (v i)-Real.log (u i)) := by
  have hd := fun t (ht : t ∈ Set.Icc (0:ℝ) 1) =>
    (path_deriv u v y hu hv ht).sub (path_deriv p q x hp hq ht)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (f:=fun t => path u v y t - path p q x t)
    (f':=fun t => (∑ i, slope (u i) (v i) (y i) t) - ∑ i, slope (p i) (q i) (x i) t)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (h t (by
      rw [interior_Icc] at ht
      exact ⟨ht.1,ht.2.le⟩)))
  have ht := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simpa [path,mix,sub_nonneg] using ht

end Squeezing.DiagonalPressure
