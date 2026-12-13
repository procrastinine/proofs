module

public import Quench.Three.Spin.Heights
public import Quench.Three.Spin.Rotatable

/-!
# Two complex transfer lengths and an angular shift
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Complex

theorem norm_term {v : Weights} (hv : ∀ p, 0 ≤ v p) (s t θ : ℂ) (p : Label × Label) :
    ‖(v p:ℂ) * kernel s t θ p‖ =
      v p * Real.exp (-s.re*energy p.1-t.re*energy p.2 -
        θ.im*((p.1.spin:ℝ)-p.2.spin)) := by
  rw [norm_mul,norm_real,Real.norm_of_nonneg (hv _),kernel,norm_exp]
  simp only [add_re,sub_re,mul_re,neg_re,ofReal_re,ofReal_im,intCast_re,
    sub_im,intCast_im,I_re,I_im,neg_mul,mul_zero,sub_zero]
  ring_nf

theorem norm_term_bound {v : Weights} (hv : ∀ p, 0 ≤ v p) {s t θ : ℂ}
    (hs : a + |θ.im| ≤ s.re) (ht : a + |θ.im| ≤ t.re) (p : Label × Label) :
    ‖(v p:ℂ)*kernel s t θ p‖ ≤ damping v a p := by
  rw [norm_term hv,damping]
  apply mul_le_mul_of_nonneg_left _ (hv p)
  rw [Real.exp_le_exp]
  have h₀ : |(p.1.spin:ℝ)-p.2.spin| ≤ energy p.1 + energy p.2 :=
    (abs_sub _ _).trans (add_le_add (cone _) (cone _))
  have h₁ := (neg_le_abs (θ.im*((p.1.spin:ℝ)-p.2.spin))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)))
  linarith [mul_le_mul_of_nonneg_right hs (energy_nonneg p.1),
    mul_le_mul_of_nonneg_right ht (energy_nonneg p.2)]

namespace DampedTable

variable {v : Weights} (h : DampedTable v)
include h

theorem kernel_sum {s t θ : ℂ} (hs : |θ.im| < s.re) (ht : |θ.im| < t.re) :
    Summable (fun p => (v p:ℂ)*kernel s t θ p) := by
  obtain ⟨d,hd,hδ⟩ := exists_between (sub_pos.mpr (lt_min hs ht))
  have he := lt_min_iff.mp (lt_sub_iff_add_lt.mp hδ)
  exact (h.summable _ hd).of_norm_bounded (norm_term_bound (h.nonneg) he.1.le he.2.le)

theorem analytic {s t θ : ℂ → ℂ}
    (hs : Differentiable ℂ s) (ht : Differentiable ℂ t) (hθ : Differentiable ℂ θ)
    (hs' : |(θ z).im| < (s z).re) (ht' : |(θ z).im| < (t z).re) :
    AnalyticAt ℂ (fun y => series (v) (s y) (t y) (θ y)) z := by
  obtain ⟨d,hd,hδ⟩ := exists_between (sub_pos.mpr (lt_min hs' ht'))
  let U := {y : ℂ | d + |(θ y).im| < (s y).re} ∩ {y : ℂ | d + |(θ y).im| < (t y).re}
  have ho : IsOpen U :=
    (isOpen_lt (continuous_const.add (continuous_im.comp hθ.continuous).abs)
      (continuous_re.comp hs.continuous)).inter
        (isOpen_lt (continuous_const.add (continuous_im.comp hθ.continuous).abs)
          (continuous_re.comp ht.continuous))
  have hz : z ∈ U := lt_min_iff.mp (lt_sub_iff_add_lt.mp hδ)
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun p y => (v p:ℂ)*kernel (s y) (t y) (θ y) p) (U := U)
    (h.summable _ hd) ?_ ho
    (fun _ _ hy => norm_term_bound (h.nonneg) hy.1.le hy.2.le _)
    ).analyticAt (ho.mem_nhds hz)
  intro p y _
  apply DifferentiableAt.differentiableWithinAt
  apply Differentiable.differentiableAt
  unfold kernel
  fun_prop

end DampedTable

namespace Control

variable (h : Control w u)
include h

theorem summable (j : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (damping (w j) a) :=
  (h.rotatable.rotated j).summable a ha

theorem kernel_sum (j : ℕ) {s t θ : ℂ} (hs : |θ.im| < s.re) (ht : |θ.im| < t.re) :
    Summable (fun p => (w j p:ℂ)*kernel s t θ p) :=
  (h.rotatable.rotated j).kernel_sum hs ht

theorem analytic (j : ℕ) {s t θ : ℂ → ℂ}
    (hs : Differentiable ℂ s) (ht : Differentiable ℂ t) (hθ : Differentiable ℂ θ)
    (hs' : |(θ z).im| < (s z).re) (ht' : |(θ z).im| < (t z).re) :
    AnalyticAt ℂ (fun y => series (w j) (s y) (t y) (θ y)) z :=
  (h.rotatable.rotated j).analytic hs ht hθ hs' ht'

end Control

end Quench.Potts.Three.Magnetic
end
