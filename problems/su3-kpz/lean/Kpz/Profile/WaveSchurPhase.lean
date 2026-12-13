module

public import Kpz.Profile.WaveSchurEnvelope

/-!
# The cubic exponent at the discrete turning point
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


lemma sinh_cubic {x : ℝ} (hx : 0 ≤ x) : x+x^3/6 ≤ sinh x := by
  let f := fun u => sinh u - (u+u^3/6)
  have hd (u : ℝ) : HasDerivAt f (cosh u - (1+u^2/2)) u := by
    refine ((hasDerivAt_sinh u).sub ((hasDerivAt_id' u).add
      ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) ?_
    intro u hu
    have hp : 0 ≤ u/2 := div_nonneg (show 0 ≤ u from interior_subset hu) (by norm_num)
    have he := cosh_two_mul (u/2)
    rw [cosh_sq,two_mul,add_halves] at he
    have hs := pow_le_pow_left₀ hp (self_le_sinh_iff.mpr hp) 2
    linarith only [he,hs]
  have ht := hm (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_rfl) hx hx
  simpa [f] using ht

def tilt (t : ℝ) := 2*t/A.h

/-- For a fixed compact range of offsets we choose a mesh fine enough
for the decay rate to exceed the maximal tilt. -/
structure TiltBound (t K : ℝ) : Prop where
  nonneg : 0 ≤ t
  upper : A.tilt t ≤ K
  fine : (K+1)*A.h ≤ 1/2

lemma tilt_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ A.tilt t :=
  div_nonneg (by linarith only [h]) A.pos.le

theorem sharp {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    A.X i t ≤ exp (A.s i*A.tilt t/2 - (A.tilt t)^3/6) := by
  apply (A.envelope ht i).trans
  rw [exp_le_exp]
  have hh := A.pos
  have he : A.s i * A.tilt t / 2 = (i:ℝ)*t-A.L*(2*t) := by
    rw [s,tilt]; field_simp
  have hv : (A.tilt t)^3 = A.L*(2*t)^3 := by
    rw [tilt,div_pow,div_eq_iff (by positivity)]
    linear_combination -(2*t)^3 * A.balance
  rw [he,hv]
  linarith only [mul_le_mul_of_nonneg_left (sinh_cubic (by positivity : 0 ≤ 2*t)) A.length_pos.le]

lemma coordinate_bound {t K : ℝ} (ht : A.TiltBound t K) {i : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (hi : A.s i ≤ R) : A.X i t ≤ exp (K*R/2) := by
  have h₀ := A.tilt_nonneg ht.nonneg
  refine (A.sharp ht.nonneg i).trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul hi ht.upper h₀ hr,pow_nonneg h₀ 3]

end Mesh

end Kpz.Profile.Schur
