module

public import Squeezing.WardGibbsRoot
public import Squeezing.SpectrumLocalSpeed

@[expose] public section

/-!
# A commutator with the Gibbs square root

The logarithmic mean of two positive numbers is at most their arithmetic
mean. Applying this to the square roots of two Gibbs weights yields the
coefficient β/4 in the thermal double commutator bound. The observable
may be non-Hermitian.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  QuarticThermal.Distance Velocity RotationSpectrum
open scoped InnerProductSpace

private theorem log_mean {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2*(x-y) ≤ (x+y)*(Real.log x - Real.log y) := by
  let f := fun t : ℝ => (t+y)*(Real.log t-Real.log y)-2*(t-y)
  let g := fun t : ℝ => Real.log t-Real.log y-1+y/t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hh := (((hasDerivAt_id' t).add_const y).mul
      ((Real.hasDerivAt_log ht.ne').sub_const (Real.log y))).sub
        (((hasDerivAt_id' t).sub_const y).const_mul 2)
    convert! hh using 1
    unfold g
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici y)
    · exact fun t ht => (hd t (hy.trans_le ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (hy.trans_le (interior_subset ht))).hasDerivWithinAt
    intro t ht
    have hp : 0 < t := hy.trans_le (interior_subset ht)
    have hh := Real.log_le_sub_one_of_pos (div_pos hy hp)
    rw [Real.log_div hy.ne' hp.ne'] at hh
    unfold g
    linarith only [hh]
  have ht := hm Set.self_mem_Ici hxy hxy
  unfold f at ht
  linarith only [ht]

theorem root_entropy {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    4*(Real.sqrt p-Real.sqrt q)^2 ≤ (p-q)*(Real.log p-Real.log q) := by
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
      4*(Real.sqrt a-Real.sqrt b)^2 ≤ (a-b)*(Real.log a-Real.log b) := by
    have hs := Real.sqrt_le_sqrt hab
    have ht := log_mean (Real.sqrt_pos.mpr hb) hs
    rw [Real.log_sqrt ha.le,Real.log_sqrt hb.le] at ht
    have hh := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs)
    rw [←mul_assoc _ (Real.sqrt a+Real.sqrt b),mul_comm _ (Real.sqrt a+Real.sqrt b),
      ←sq_sub_sq,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hh
    linarith only [hh]
  rcases le_total q p with hh|hh
  · exact aux hp hq hh
  linarith only [aux hq hp hh]

variable {N k : ℕ} {H A : Op N} {β C K T V : ℝ}

/-- The double commutator is the same sum rule for arbitrary observables
as for an operator of charge one. Only an energy basis is needed here. -/
theorem root_moment (h : H.toLinearMap.IsSymmetric) :
    hs (comm A (gibbsRoot H β)) ^ 2 ≤
      β/4*gibbs H (comm (star A) (comm H A)) β := by
  let m : Magnet N := ⟨H,H,0,h,h,Commute.refl _,by simp⟩
  let b := m.frame
  let _ := b.inhabited
  change hs (comm A (gibbsRoot m.H β)) ^ 2 ≤ β/4*gibbs m.H (m.curvature A) β
  rw [hs_entries b.B,b.sum_rule,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : inner ℂ (b.B j) (comm A (gibbsRoot m.H β) (b.B i)) =
      ((Real.sqrt (b.prob β i)-Real.sqrt (b.prob β j):ℝ):ℂ) * b.entry A i j := by
    change inner ℂ (b.B j) (A (gibbsRoot m.H β (b.B i)) -
      gibbsRoot m.H β (A (b.B i))) = _
    have hs : inner ℂ (gibbsRoot m.H β (b.B j)) (A (b.B i)) =
        inner ℂ (b.B j) (gibbsRoot m.H β (A (b.B i))) := root_symmetric m.hH _ _
    rw [inner_sub_right,←hs,root_level b.hE,root_level b.hE,map_smul,inner_smul_right,
      inner_smul_left,Complex.conj_ofReal,Complex.ofReal_sub,sub_mul]
    rfl
  have ht := root_entropy (b.prob_pos β i) (b.prob_pos β j)
  have hh (l) : Real.log (b.prob β l) = -β*b.E l - Real.log (partition b.E β) :=
    log_law b.E β l
  rw [hh,hh] at ht
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖b.entry A i j‖)]

theorem root_bound (h : H.toLinearMap.IsSymmetric) (hβ : 0 ≤ β) :
    hs (comm A (gibbsRoot H β)) ^ 2 ≤ β/4 * ‖comm (star A) (comm H A)‖ := by
  let m : Magnet N := ⟨H,H,0,h,h,Commute.refl _,by simp⟩
  exact (root_moment h).trans (mul_le_mul_of_nonneg_left (m.frame.upper _ β) (by positivity))

theorem Average.root (a : Average A k C V) (b : Average (star A) k C V)
    (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K T) (hβ : 0 ≤ β) :
    hs (comm A (gibbsRoot H β)) ^ 2 ≤ β/4 * (2*(2*k:ℕ)*C*(4*k*K*C)/V) :=
  (root_bound h hβ).trans (mul_le_mul_of_nonneg_left (b.small (a.deriv e)) (by positivity))

end Squeezing.Ward
