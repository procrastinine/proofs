module

public import Squeezing.GraphEnergyRadialReplacement
public import Squeezing.GraphEnergyGaussianRadial

@[expose] public section

/-!
# Bounded radial tests and their increments under one axial transition
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

/-- Differentiability is only required in the energy coordinate. -/
structure Test (f d : ℝ → ℝ → ℝ) (L : ℝ) : Prop where
  val : ∀ x z, |f x z| ≤ L
  grad : ∀ x z, |d x z| ≤ L
  diff : ∀ x z, HasDerivAt (fun t => f t z) (d x z) x
  lip : ∀ x y z, |d y z - d x z| ≤ L*|y-x|

namespace Test

theorem nonneg (h : Test f d L) : 0 ≤ L := (abs_nonneg _).trans (h.val 0 0)

theorem of_second {e : ℝ → ℝ → ℝ}
    (hv : ∀ x z, |f x z| ≤ L) (hg : ∀ x z, |d x z| ≤ L)
    (hc : ∀ x z, |e x z| ≤ L)
    (hd : ∀ x z, HasDerivAt (fun t => f t z) (d x z) x)
    (he : ∀ x z, HasDerivAt (fun t => d t z) (e x z) x) : Test f d L := by
  refine ⟨hv,hg,hd,fun x y z => ?_⟩
  have hh {r s : ℝ} (h : r ≤ s) : |d s z - d r z| ≤ L*|s-r| := by
    rcases h.eq_or_lt with rfl|h
    · simp
    obtain ⟨t,_,hh⟩ := secant (fun t => he t z) h
    rw [hh,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hc t z) (abs_nonneg _)
  rcases le_total x y with h|h
  · exact hh h
  rw [abs_sub_comm,abs_sub_comm y]
  exact hh h

theorem interval (h : Test f d L) {x y a : ℝ} (z : ℝ) (ha : a ∈ Set.Icc x y) :
    |f y z - f x z - (y-x)*d a z| ≤ L*(y-x)^2 := by
  rcases (ha.1.trans ha.2).eq_or_lt with rfl|hxy
  · simp
  obtain ⟨t,ht,hh⟩ := secant (fun t => h.diff t z) hxy
  rw [hh,←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy.le)]
  have hh : |t-a| ≤ y-x := abs_le.mpr
    ⟨by linarith only [ht.1,ha.2],by linarith only [ht.2,ha.1]⟩
  exact (mul_le_mul_of_nonneg_left ((h.lip a t z).trans
    (mul_le_mul_of_nonneg_left hh h.nonneg)) (sub_nonneg.mpr hxy.le)).trans_eq (by ring)

theorem taylor (h : Test f d L) (x y z : ℝ) :
    |f y z - f x z - (y-x)*d x z| ≤ L*(y-x)^2 := by
  rcases le_total x y with hxy|hxy
  · exact h.interval z ⟨le_rfl,hxy⟩
  rw [show f y z - f x z - (y-x)*d x z = -(f x z - f y z - (x-y)*d x z) by ring,
    abs_neg,sub_sq_comm]
  exact h.interval z ⟨hxy,le_rfl⟩

end Test

def yCoord (N : ℕ) (u m e : ℝ) := (e/(u*N)-m^2) / step N

def sample (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (f : ℝ → ℝ → ℝ) (i : ι) :=
  f (yCoord N u m (g i)) (q i * step N)

omit [Fintype ι] in
theorem coord_gap (hn : 0 < N) (hu : 0 < u) (g : ι → ℝ) (m : ℝ) (i j : ι) :
    yCoord N u m (g j) - yCoord N u m (g i) = step N/u * gap g i j := by
  have hs := step_pos hn
  rw [yCoord,yCoord,gap]
  field_simp
  linear_combination (g i-g j) * (step_normal hn)

theorem sample_taylor (h : Test f d L) (hn : 0 < N) (hu : 0 < u)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i) {i j : ι} (hr : transition b g i j ≠ 0)
    (m : ℝ) :
    |sample N u m g q f j - sample N u m g q f i -
        step N/u * gap g i j * sample N u m g q d i| ≤ L*(step N/u * gap g i j)^2 ∧
    |sample N u m g q d i - sample N u m g q d j| ≤ L*(step N/u) * |gap g i j| := by
  simp only [sample,conserving hq hr]
  constructor
  · rw [←coord_gap hn hu g m]
    exact h.taylor _ _ _
  · have hh := h.lip (yCoord N u m (g i)) (yCoord N u m (g j)) (q i*step N)
    rw [coord_gap hn hu,abs_mul,abs_of_pos (div_pos (step_pos hn) hu),←mul_assoc] at hh
    rw [abs_sub_comm]
    exact hh


end Squeezing.GraphEnergy.Radial
