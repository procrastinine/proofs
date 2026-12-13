module

public import Squeezing.VelocityEnergy
public import Squeezing.SpectrumBracket

@[expose] public section

/-!
# A Gaussian generating function for local velocities

The Gibbs comparison with a rotation of angle −4x/β bounds six
times the log moment generating function at x by its value at 2x
plus a quadratic term. Iterating towards smaller arguments from
the operator-norm bound avoids a differentiability assumption on the
supremum of the quadratic ratios.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N k : ℕ} {H B D : Op N} {β R K L x C M : ℝ}
  {ι : Type*} [Fintype ι] [Nonempty ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def scale (β K L : ℝ) := 1+8*K/β+L
def error (β K L : ℝ) := β*(2*K^2*(4/β)^2+L^2/2)

theorem dyadic_step (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (hd : D = Complex.I • comm H B) (w : Nested B H R K) (z : Nested D H R L)
    (hr : 0 < R) (hk : 0 ≤ K) (hl : 0 ≤ L) (hβ : 0 < β)
    (hx : scale β K L * |x| ≤ R) :
    6*Real.log (mgf H D β x) ≤ Real.log (mgf H D β (2*x)) + error β K L*x^2 := by
  have hD : D.toLinearMap.IsSymmetric := hd.symm ▸ hermitian h s
  let t := (4/β)*x
  have ht : 2*K*|t| ≤ R := by
    unfold t
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4/β)]
    rw [show 2*K*(4/β*|x|) = 8*K/β*|x| by ring]
    unfold scale at hx
    linarith only [hx,abs_nonneg x,mul_nonneg hl (abs_nonneg x)]
  have hx' : L*|x| ≤ R := by
    unfold scale at hx
    linarith only [hx,show 0 ≤ (1+8*K/β)*|x| by positivity]
  have ht' := row_transport he s hD β t x
  have hp := mgf_pos he hD β x
  rw [div_le_iff₀ hp] at ht'
  have hb := mul_le_mul_of_nonneg_left (drop_bound he h s hd w z hr hk hl ht hx' β) hβ.le
  have hv : β*t=4*x := by unfold t; field_simp
  have hc : β*(2*K^2*t^2+L^2*x^2/2) = error β K L*x^2 := by
    unfold t error
    ring
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [mul_sub,←mul_assoc β t,hv,←mul_assoc β (2*K^2*t^2+L^2*x^2/2),hc] at hb
  linarith only [ht',hb,tangent_mean he hD β x]

/-- Descent from the first power of two that reaches the region
controlled by the linear cap. -/
theorem descend (g : ℝ → ℝ) {A P : ℝ}
    (ha : 0 < A) (hc : 0 ≤ C) (hp : 0 ≤ P) (h₀ : g 0=0)
    (large : ∀ y, g y ≤ |y| *(C*R))
    (step : ∀ y, A*|y| ≤ R → 6*g y ≤ g (2*y) + P*y^2) (x : ℝ) :
    g x ≤ (1+C*A+P)*x^2 := by
  by_cases hx : x=0
  · simp [hx,h₀]
  have h := mul_pos ha (abs_pos.mpr hx)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/(A*|x|)) (by norm_num : (1:ℝ)<2)
  have hm := ((div_lt_iff₀ h).mp hn).le
  clear hn h hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_mul] at hm
    have he := mul_le_mul_of_nonneg_left hm (mul_nonneg hc (abs_nonneg x))
    rw [show C*|x| *(A*|x|) = C*A*x^2 by rw [←mul_assoc,mul_right_comm C, mul_assoc,
      ←sq,sq_abs]] at he
    linarith only [large x,he,mul_nonneg hp (sq_nonneg x),sq_nonneg x]
  | succ n ih =>
    have hy : R ≤ (2:ℝ)^n*(A*|2*x|) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [pow_succ] at hm
      linarith only [hm]
    rcases le_total (A*|x|) R with hs|hs
    · linarith only [step x hs,ih (2*x) hy,sq_nonneg x,mul_nonneg hp (sq_nonneg x),
        mul_nonneg (mul_nonneg hc ha.le) (sq_nonneg x)]
    have he := mul_le_mul_of_nonneg_left hs (mul_nonneg hc (abs_nonneg x))
    rw [show C*|x| *(A*|x|) = C*A*x^2 by rw [←mul_assoc,mul_right_comm C, mul_assoc,
      ←sq,sq_abs]] at he
    linarith only [large x,he,mul_nonneg hp (sq_nonneg x),sq_nonneg x]

def gaussianCost (β K L M : ℝ) := 1+M*scale β K L+error β K L

theorem gaussianCost_pos (hβ : 0 < β) (hk : 0 ≤ K) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    0 < gaussianCost β K L M := by
  unfold gaussianCost scale error
  positivity

theorem gaussian_of_nested (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (hd : D = Complex.I • comm H B) (w : Nested B H R K) (z : Nested D H R L)
    (hr : 0 < R) (hk : 0 ≤ K) (hl : 0 ≤ L) (hβ : 0 < β)
    (hm : 0 ≤ M) (hn : ‖D‖ ≤ M*R) (x : ℝ) :
    mgf H D β x ≤ Real.exp (gaussianCost β K L M * x^2) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  have hD : D.toLinearMap.IsSymmetric := hd.symm ▸ hermitian h s
  apply (Real.log_le_iff_le_exp (mgf_pos he hD β x)).mp
  refine descend (fun y => Real.log (mgf H D β y)) (A:=scale β K L) (P:=error β K L)
    (R:=R) (by unfold scale; positivity) hm (by unfold error; positivity) ?_ ?_
    (fun _ hy => dyadic_step he h s hd w z hr hk hl hβ hy) x
  · rw [mgf_zero he,Real.log_one]
  exact fun y => (cap he hD β y).trans (mul_le_mul_of_nonneg_left hn (abs_nonneg y))

def cost (k : ℕ) (K C β : ℝ) :=
  gaussianCost β (radiusCost k C K) (radiusCost (2*k) (4*k*K*C) K) (4*k*K*C)

theorem cost_pos (k : ℕ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hβ : 0 < β) :
    0 < cost k K C β :=
  gaussianCost_pos hβ (radiusCost_nonneg _ hC hK)
    (radiusCost_nonneg _ (by positivity) hK) (by positivity)

/-- The same constant works at all system sizes and measured volumes.
Only the temperature, support size and weighted local budgets enter it. -/
theorem gaussian (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β) (x : ℝ) :
    mgf H (Complex.I • comm H B) β x ≤ Real.exp (cost k K C β*x^2) := by
  have v := f.velocity a hr
  have hK := a.positive
  have hC := f.positive hr
  exact gaussian_of_nested h s rfl (nested f a le_rfl hr) (nested v a (by omega) hr)
    hr (radiusCost_nonneg _ hC hK) (radiusCost_nonneg _ (v.positive hr) hK)
    hβ (v.positive hr) v.norm x

end Squeezing.Velocity
