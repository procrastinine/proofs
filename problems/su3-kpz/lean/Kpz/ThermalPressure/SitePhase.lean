import Kpz.ThermalPressure.SiteLaw
import Kpz.ThermalPressure.JointRowHat

/-!
# The two-point function as the second difference of the phase

A sequence of vectors is given, on which one of the rows acts as the
translation by one step, and the sum over a cell is the vector of the
spectral law. The matrix element of the time evolution between two vectors of
the sequence is then the second difference of the phase in the distance.
-/

noncomputable section

open MeasureTheory Filter Kpz.ThermalTransport Kpz.Profile.Cut Kpz.Profile
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalPressure.Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- A sequence of vectors translated by the row `j`, whose translate by a cell of `m` steps is
the translate in space. -/
structure Sites (E : Equilibrium H) (R : ι → H →L[ℂ] H) (j : ι) (m : ℕ) (f : ℤ → H) : Prop where
  row : ∀ x, R j (f x) = f (x-1)
  cell : ∀ x, E.T (-1) (f x) = f (x-m)
  core : ∀ x, f x ∈ E.core

namespace Sites
variable {j : ι} {m : ℕ} {f : ℤ → H}

/-- The difference of the charge of a cell and its translate by one site. -/
lemma relation (h : Sites E R j m f) :
    (∑ a : Fin m, f (a.val:ℤ)) - R j (∑ a : Fin m, f (a.val:ℤ)) =
      f ((m:ℤ)-1) - E.T (-1) (f ((m:ℤ)-1)) := by
  rw [map_sum,h.cell,show (m:ℤ)-1-m = -1 by ring]
  simp only [h.row]
  rw [← Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun a => f (a:ℤ) - f ((a:ℤ)-1)) m]
  have h₃ (k : ℕ) : ∑ a ∈ Finset.range k, (f (a:ℤ) - f ((a:ℤ)-1)) = f ((k:ℤ)-1) - f (-1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; push_cast; rw [add_sub_cancel_right]; abel
  exact h₃ m

lemma row_star (A : Model E R ρ) : star (A.row j) * A.row j = 1 := by
  apply A.faithful
  rw [map_mul,map_star,A.action,map_one]
  exact (Unitary.mem_iff.mp (A.unit j)).1

lemma row_adjoint (h : Sites E R j m f) (A : Model E R ρ) (x : ℤ) :
    ρ (star (A.row j)) (f x) = f (x+1) := by
  have h₄ := h.row (x+1)
  rw [add_sub_cancel_right,← A.action] at h₄
  rw [← h₄]
  change (ρ (star (A.row j)) * ρ (A.row j)) _ = _
  rw [← map_mul,row_star,map_one]
  rfl

/-- The powers of the row translate the sequence. -/
lemma power (h : Sites E R j m f) (A : Model E R ρ) (y : ℤ) :
    ∃ P : C(X,ℂ), (∀ w, P w = Complex.exp ((-(y*A.rowArg j w):ℝ)*Complex.I)) ∧
      ∀ x, ρ P (f x) = f (x+y) := by
  have hn (w) : ‖A.row j w‖ = 1 := by
    have h₁ := congrArg (fun g : C(X,ℂ) => g w) (row_star A (j := j))
    change conj (A.row j w)*A.row j w = 1 at h₁
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h₁
    have h₂ : ‖A.row j w‖^2 = 1 := by exact_mod_cast h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h₂
  have he (w) : A.row j w = Complex.exp ((A.rowArg j w:ℝ)*Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (A.row j w),hn w]
    rw [Complex.ofReal_one,one_mul]
    rfl
  rcases Int.eq_nat_or_neg y with ⟨k,rfl|rfl⟩
  · refine ⟨star (A.row j)^k,fun w => ?_,fun x => ?_⟩
    · change conj (A.row j w)^k = _
      rw [he,← Complex.exp_conj,← Complex.exp_nat_mul]
      congr 1
      rw [map_mul,Complex.conj_I,Complex.conj_ofReal]
      push_cast; ring
    · induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,map_mul]
        change ρ (star (A.row j)^k) (ρ (star (A.row j)) _) = _
        rw [h.row_adjoint,ih]
        congr 1; push_cast; ring
  · refine ⟨A.row j^k,fun w => ?_,fun x => ?_⟩
    · change A.row j w^k = _
      rw [he,← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    · induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,map_mul]
        change ρ (A.row j^k) (ρ (A.row j) _) = _
        rw [A.action,h.row,ih]
        congr 1; push_cast; ring

/-- The matrix elements depend only on the distance. -/
lemma translate (h : Sites E R j m f) (A : Model E R ρ) (t : ℝ) (x y : ℤ) :
    ⟪f x,E.U t (f (x+y))⟫_ℂ = ⟪f 0,E.U t (f y)⟫_ℂ := by
  have h₁ (x : ℤ) : ⟪f (x-1),E.U t (f (x-1+y))⟫_ℂ = ⟪f x,E.U t (f (x+y))⟫_ℂ := by
    have h₂ : E.U t (R j (f (x+y))) = R j (E.U t (f (x+y))) := by
      rw [← A.evolution,← A.action]
      change (ρ (A.time t) * ρ (A.row j)) _ = (ρ (A.row j) * ρ (A.time t)) _
      rw [← map_mul,← map_mul,mul_comm]
    rw [show x-1+y = x+y-1 by ring,← h.row,← h.row,h₂,
      ← ContinuousLinearMap.adjoint_inner_right]
    have h₃ := (Unitary.mem_iff.mp (A.unit j)).1
    rw [ContinuousLinearMap.star_eq_adjoint] at h₃
    exact congrArg (fun v => ⟪f x,v⟫_ℂ)
      (congrArg (fun B : H →L[ℂ] H => B (E.U t (f (x+y)))) h₃)
  induction x using Int.induction_on with
  | zero => rw [zero_add]
  | succ k ih => rw [← h₁ ((k:ℤ)+1),add_sub_cancel_right]; exact ih
  | pred k ih => rw [h₁]; exact ih

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {e : H}

/-- The phase at an integer distance and at a time, for the spectral law of `e`. -/
def phase (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (δ : X → ℂ) (k ω : X → ℝ) (t : ℝ) (x : ℤ) : ℝ :=
  ∫ w, (1 - Real.cos (t*ω w + x*k w))/‖δ w‖^2 ∂cyclicLaw ρ e

/-- **The two-point function is the second difference of the phase.** -/
theorem difference (h : Sites E R j m f) (A : Model E R ρ) (he : e = ∑ a : Fin m, f (a.val:ℤ))
    {k ω : X → ℝ} (hk : ∀ w, k w = -A.rowArg j w)
    (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x)
    (hi : ∀ (t : ℝ) (x : ℤ), Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖A.delta w‖^2)
      (cyclicLaw ρ e)) (t : ℝ) (x : ℤ) :
    phase ρ e A.delta k ω t (x+1) + phase ρ e A.delta k ω t (x-1) - 2*phase ρ e A.delta k ω t x =
      (⟪f 0,E.U t (f x)⟫_ℂ).re := by
  obtain ⟨P,hP,hρ⟩ := h.power A x
  have hcore : e ∈ E.core := by rw [he]; exact E.core.sum_mem fun a _ => h.core _
  have hrow (w) : ‖1 - A.row j w‖^2 = 2*(1 - Real.cos (k w)) := by
    have h₁ := A.fourier_rowArg j 1 w
    rw [zpow_one,fourier_coe_apply] at h₁
    have h₂ : A.row j w = Complex.exp ((A.rowArg j w:ℝ)*Complex.I) := by
      rw [← h₁]; congr 1; push_cast; field_simp
    rw [h₂,hk,Real.cos_neg,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (A.rowArg j w)]
  have hint : Integrable (fun w => ‖1 - A.row j w‖^2/‖A.delta w‖^2) (cyclicLaw ρ e) := by
    refine ((hi 0 1).const_mul 2).congr (ae_of_all _ fun w => ?_)
    simp only
    rw [hrow,zero_mul,zero_add,Int.cast_one,one_mul]; ring
  have hnorm (w) : ‖(A.time t * P) w‖ ≤ 1 := by
    change ‖A.time t w * P w‖ ≤ 1
    have h₁ : star (A.time t) * A.time t = 1 := by
      apply A.faithful
      rw [map_mul,map_star,A.evolution,map_one]
      exact (Unitary.mem_iff.mp (time_unitary E t)).1
    have h₂ := congrArg (fun g : C(X,ℂ) => g w) h₁
    change conj (A.time t w)*A.time t w = 1 at h₂
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h₂
    have h₃ : ‖A.time t w‖^2 = 1 := by exact_mod_cast h₂
    have h₄ : ‖P w‖ = 1 := by rw [hP]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul,h₄,mul_one]
    nlinarith [norm_nonneg (A.time t w)]
  have hs := site_law A j (e := e) (e' := f ((m:ℤ)-1)) (by rw [he]; exact h.relation)
    (A.momentum_null_core hcore) (A.momentum_null_core (h.core _)) hint (A.time t * P) hnorm
  have hv : ρ (A.time t * P) (f ((m:ℤ)-1)) = E.U t (f ((m:ℤ)-1+x)) := by
    rw [map_mul]
    change ρ (A.time t) (ρ P _) = _
    rw [hρ,A.evolution]
  rw [hv,h.translate A] at hs
  rw [← hs]
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  have hci : Integrable (fun w => (A.time t * P) w *
      ((‖1 - A.row j w‖^2/‖A.delta w‖^2:ℝ):ℂ)) (cyclicLaw ρ e) := by
    refine hint.mono' ((A.time t * P).continuous.measurable.mul (Complex.measurable_ofReal.comp
      (((measurable_const.sub (A.row j).continuous.measurable).norm.pow_const 2).div
        (A.delta_measurable.norm.pow_const 2)))).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hnorm w)
  have hre := integral_re hci
  change _ = (∫ w, _ ∂_ : ℂ).re
  refine Eq.trans ?_ hre
  unfold phase
  rw [← integral_const_mul,← integral_add' (hi _ _) (hi _ _),
    ← integral_sub' ((hi _ _).add (hi _ _)) ((hi _ _).const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [hω t] with w hw
  simp only [Pi.add_apply,Pi.sub_apply]
  have h₁ : (A.time t * P) w = Complex.exp ((t*ω w + x*k w:ℝ)*Complex.I) := by
    change A.time t w * P w = _
    rw [← hw,hP,← Complex.exp_add,hk]
    congr 1; push_cast; ring
  rw [h₁,hrow]
  change _ = (Complex.exp ((t*ω w + x*k w:ℝ)*Complex.I) *
    ((2*(1 - Real.cos (k w))/‖A.delta w‖^2:ℝ):ℂ)).re
  rw [Complex.re_mul_ofReal,Complex.exp_ofReal_mul_I_re]
  push_cast
  rw [show t*ω w + ((x:ℝ)+1)*k w = (t*ω w + x*k w) + k w by ring,
    show t*ω w + ((x:ℝ)-1)*k w = (t*ω w + x*k w) - k w by ring,Real.cos_add,Real.cos_sub]
  ring

end Sites
end Kpz.ThermalPressure.Joint
