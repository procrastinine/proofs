module

public import Mbl.Barrier.RoundBasis

/-!
# The field test is stable under a small change of Hamiltonian

A unit vector near a level of the second Hamiltonian is a quasimode
of the first one. We use this both to inherit the field test and to
identify corresponding signs in two different bases.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

variable {K V : Matrix ι ι ℂ} {F : ι → ℝ}

omit [DecidableEq ι] in
lemma size_add (x y : ι → ℂ) : size (x+y) ≤ size x + size y := by
  rw [size, size, size, WithLp.toLp_add]
  exact norm_add_le _ _

lemma perturb_unit (H K : Matrix ι ι ℂ) (hx : size x = 1) (e : ℝ) :
    size (H *ᵥ x - (e : ℂ) • x) ≤ ‖H-K‖ + size (K *ᵥ x - (e : ℂ) • x) := by
  rw [show H *ᵥ x - (e:ℂ) • x = (H-K) *ᵥ x + (K *ᵥ x - (e:ℂ) • x) by
    rw [sub_mulVec]; abel]
  exact (size_add _ _).trans (add_le_add ((size_mulVec _ _).trans_eq
    (by rw [hx, mul_one])) le_rfl)

theorem inherited_test {z : ℝ} (hv : ¬ QuasiVisible H T w z) (hd : ‖H-K‖ ≤ w/2) :
    ¬ QuasiVisible K T (w/2) z := by
  rintro ⟨e,x,y,hx,hy,h₁,h₂,h₃⟩
  exact hv ⟨e,x,y,hx,hy,(perturb_unit H K hx e).trans (by linarith),
    (perturb_unit H K hy e).trans (by linarith),h₃⟩

lemma measured_close (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (hv : ¬ QuasiVisible H T w (1/4)) (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4)
    (hs : ‖H * Q - Q * H‖ / w ≤ 1/4) (i : ι) :
    |(elem (U.col i) T (U.col i)).re - mark U T i| ≤ 1/2 :=
  expectation_of_round (size_unit (col_unit hU i)) hc
    ((eigenvector_round hw hv hq hc (size_unit (col_unit hU i)) (col_eigen hU hE i)).trans hs)

theorem marked_agree (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hF : coords V K = realDiag F)
    (hw : 0 < w) (hv : ¬ QuasiVisible H T w (1/4)) (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4)
    (hs : ‖H * Q - Q * H‖ / w ≤ 1/4) (hd : ‖H-K‖ ≤ w/2) (hk : Commute K Q)
    (i j : ι) (hij : |E i - F j| < w/2) : mark U T i = mark V T j := by
  have h₁ := measured_close hU hE hw hv hq hc hs i
  have h₂ := measured_close hV hF (half_pos hw) (inherited_test hv hd) hq hc
    (by rw [hk.eq, sub_self, norm_zero, zero_div]; norm_num) j
  refine equal_if_close h₁ h₂ ?_
  have hj := size_unit (col_unit hV j)
  have he : size (K *ᵥ V.col j - (E i:ℂ) • V.col j) ≤ w/2 := by
    rw [col_eigen hV hF, ← sub_smul, size_smul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, hj, mul_one]
    exact hij.le
  have hr : size (H *ᵥ V.col j - (E i:ℂ) • V.col j) ≤ w * size (V.col j) := by
    rw [hj, mul_one]
    exact (perturb_unit H K hj _).trans (by linarith)
  have h := quasi_ratio hv (E i) (U.col i) (V.col j) (size_unit (col_unit hU i))
    (by intro h; rw [h, size_zero] at hj; norm_num at hj)
    (by rw [col_eigen hU hE, sub_self, size_zero]; exact hw.le) hr
  rwa [hj, one_pow, div_one] at h

end Mbl.Barrier
