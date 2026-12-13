module

public import Quench.Massive.Cauchy
public import Quench.Massive.Elliptic

/-!
# Quadratic cancellation of the motion of a dressed rapidity grid
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

variable {P D : ℂ → ℂ} {M e d : ℝ} {t : Fin n → ℂ}

theorem Strip.real_slope (hf : Strip P b M) (hb : 0 < b) :
    Continuous fun x : ℝ => deriv P x := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hf.analytic (z := x) (by simpa)).deriv.continuousAt.comp
    (f := Complex.ofReal) (by fun_prop)

theorem Strip.parts (hf : Strip P d M) (hg : Strip D b e) (hd : 0 < d) (hb : 0 < b) :
    mean (fun z => P z * deriv D z) = -mean (fun z => deriv P z * D z) := by
  have hp : P 1 = P 0 := by simpa using hf.periodic 0 (by simpa using hd.le)
  have hu : D 1 = D 0 := by simpa using hg.periodic 0 (by simpa using hb.le)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x => P x) (v := fun x => D x)
    (fun x _ => (hf.diff x (by simpa using hd.le)).hasDerivAt.comp_ofReal)
    (fun x _ => (hg.diff x (by simpa using hb.le)).hasDerivAt.comp_ofReal)
    ((hf.real_slope hd).intervalIntegrable _ _) ((hg.real_slope hb).intervalIntegrable _ _)
  simpa [hp,hu,mean] using h

/-- At each displaced point the error in replacing the linear term by its
value on the unperturbed grid is quadratic in the strip bound for `D`. -/
theorem one_displacement (hp : Strip P d M) (hd : Strip D b e) (hab : a < b) (hbd : b < d)
    {y : ℂ} (hy : |y.im| ≤ a) (hz : |z.im| ≤ a) (he : z + D z = y) :
    ‖P z - P y + deriv P y * D y‖ ≤ 2*(M/(d-b)/(b-a))*e^2 := by
  have hm := hp.nonneg ((abs_nonneg _).trans (hy.trans (hab.trans hbd).le))
  have hn := hd.nonneg ((abs_nonneg _).trans (hy.trans hab.le))
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbd
  have hs : z-y = -D z := by linear_combination he
  have hdist : ‖z-y‖ ≤ e := by rw [hs,norm_neg]; exact hd.bound z (hz.trans hab.le)
  have heq : P z - P y + deriv P y * D y =
      (P z - P y - deriv P y*(z-y)) + deriv P y*(D y-D z) := by rw [hs]; ring
  rw [heq]
  apply (norm_add_le ..).trans
  have hq := (hp.quadratic hab hbd hz hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity))
  have hu := hd.change hab hy hz
  rw [norm_sub_rev z y] at hdist
  rw [norm_mul]
  apply (add_le_add hq (mul_le_mul ((hp.slope hbd).bound y (hy.trans hab.le))
    (hu.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

/-- The sum minus the dressed integral, in the fixed integrated-density coordinate. -/
def dressedGrid (n : ℕ) (P D : ℂ → ℂ) (t : Fin n → ℂ) :=
  ∑ i, P (t i) - (n:ℂ) * (mean P + mean (fun z => P z * deriv D z))

def motionCost (n : ℕ) (c : ℂ) (a b d M e : ℝ) :=
  (n:ℝ) * (2*(M/(d-b)/(b-a))*e^2) + n * (4*(M/(d-b)*e)*(decay b^n*widthFactor c))

/-- The first variation of the dressed sum is a quadrature error. The estimate
uses only the original coordinate on the real period and the displaced nodes. -/
theorem displacement (hp : Strip P d M) (hd : Strip D b e) (hab : a < b) (hbd : b < d)
    (hn : 0 < n) (hq : decay a^n * widthFactor c < 1)
    (hs : decay b^n * widthFactor c ≤ 1/2)
    (ht : ∀ i, |(t i).im| ≤ a) (he : ∀ i, t i + D (t i) = node n c i) :
    ‖dressedGrid n P D t - (n:ℂ) * (average n c P - mean P)‖ ≤ motionCost n c a b d M e := by
  let f (y : ℂ) := deriv P y * D y
  have hf : Strip f b (M/(d-b)*e) := (hp.slope hbd).mul hd
  have h₁ := norm_sum_le_of_le univ
    (fun i _ => one_displacement hp hd hab hbd (node_lt hn hq i).le (ht i) (he i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hf.error_le hn hs) (norm_nonneg (n:ℂ))
  rw [← norm_mul,Complex.norm_natCast] at h₂
  have hb := ((abs_nonneg _).trans (ht ⟨0,hn⟩)).trans_lt hab
  have hh : dressedGrid n P D t - (n:ℂ)*(average n c P - mean P) =
      (∑ i, (P (t i)-P (node n c i)+deriv P (node n c i)*D (node n c i))) -
      (n:ℂ)*(average n c f - mean f) := by
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [dressedGrid,hp.parts hd (hb.trans hbd) hb,average,average,sum_add_distrib,sum_sub_distrib]
    unfold f
    field_simp
    ring
  rw [hh]
  exact (norm_sub_le ..).trans (add_le_add h₁ h₂)

/-- The sharp Fourier coefficient survives every sufficiently small analytic grid motion.
If `e` is of order `(decay b)^n` the added cost is of order `n * (decay b)^(2*n)`. -/
theorem dressed_error {A B : ℝ} (hB : 0 < B) (hA : B < A)
    (hp : Strip (elliptic A B) d M) (hd : Strip D b e) (hab : a < b) (hbd : b < d)
    (hn : 0 < n) (hq : decay a^n * widthFactor c < 1)
    (hs : decay b^n * widthFactor c ≤ 1/2) (hr : ratio A B^n * widthFactor c < 1)
    (ht : ∀ i, |(t i).im| ≤ a) (he : ∀ i, t i + D (t i) = node n c i) :
    ‖dressedGrid n (elliptic A B) D t -
      ↑(scale (ratio A B) n * leading A B n) * Complex.cos (π*c)‖ ≤
      motionCost n c a b d M e + remainderCost A B n c := by
  have h := displacement hp hd hab hbd hn hq hs ht he
  rw [elliptic_mean hB hA] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h (grid_error hB hA hn hr))

theorem elliptic_strip {A B : ℝ} (hB : 0 < B) (hA : B < A) (h : ratio A B < decay d) :
    ∃ M : ℝ, 0 < M ∧ Strip (elliptic A B) d M :=
  strip_exists (elliptic_periodic A B) fun _ => elliptic_diff hB hA h

end Quench.Bethe.Massive
end
