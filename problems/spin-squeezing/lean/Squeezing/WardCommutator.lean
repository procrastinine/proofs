module

public import Squeezing.Ward

@[expose] public section

/-!
# How much energy can an observable add?

For a positive Hamiltonian B the energy of Xv is controlled by the energy
of v and the double commutator with X. No eigenstate or spectral support
condition on v is needed. The argument applies the double commutator
successively to powers of a self-adjoint contraction.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity
open scoped InnerProductSpace

/-- An increment greater than d would force every subsequent increment
to be at least as large, contradicting boundedness. -/
theorem bounded_growth (s : ℕ → ℝ) {d M : ℝ} (hd : 0 ≤ d)
    (hs : ∀ n, 0 ≤ s n) (hM : ∀ n, s n ≤ M)
    (step : ∀ n, s (n+1)^2 ≤ d^2 + s n*s (n+2)) : s 1 ≤ s 0 + d := by
  by_contra! h
  let t := s 1 - s 0
  have hdt : d < t := by dsimp only [t]; linarith
  have ht : 0 < t := hd.trans_lt hdt
  have hinc (n : ℕ) : t ≤ s (n+1) - s n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hd' : d^2 < (s (n+1) - s n)^2 :=
        pow_lt_pow_left₀ (hdt.trans_le ih) hd (by decide)
      have hm : 0 < s n * (s (n+2) - s (n+1) - (s (n+1) - s n)) := by
        linarith only [hd', step n]
      have hp := pos_of_mul_pos_right hm (hs n)
      linarith
  have hlin (n : ℕ) : (n : ℝ) * t ≤ s n := by
    induction n with
    | zero => simpa using! hs 0
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [hinc n]
  obtain ⟨n, hn⟩ := exists_nat_gt (M / t)
  exact (not_lt.mpr ((hlin n).trans (hM n))) ((div_lt_iff₀ ht).mp hn)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem form_bound (B : V →L[ℂ] V) (v : V) :
    expval B v ≤ ‖B‖ * ‖v‖^2 := calc
  _ ≤ ‖inner ℂ v (B v)‖ := Complex.re_le_norm _
  _ ≤ ‖v‖ * ‖B v‖ := norm_inner_le_norm _ _
  _ ≤ ‖v‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
  _ = _ := by ring

/-- Real Cauchy-Schwarz for the quadratic form of a positive operator. -/
theorem form_cauchy {B : V →L[ℂ] V} (hs : B.toLinearMap.IsSymmetric)
    (hb : ∀ v, 0 ≤ expval B v) (v w : V) :
    (inner ℂ w (B v)).re ≤ Real.sqrt (expval B w) * Real.sqrt (expval B v) := by
  have hd : discrim (expval B w) (2*(inner ℂ w (B v)).re) (expval B v) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hh := hb (trial v w t)
    rw [trial_form hs] at hh
    linarith
  unfold discrim at hd
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt (hb _), Real.sq_sqrt (hb _)]
  linarith

/-- This form of the sum rule retains the mixed term when the state is
not an energy eigenvector. -/
theorem energy_identity {B X : V →L[ℂ] V} (hs : B.toLinearMap.IsSymmetric)
    (hx : X.toLinearMap.IsSymmetric) (v : V) :
    expval B (X v) = expval (comm X (comm B X)) v / 2 +
      (inner ℂ (X (X v)) (B v)).re := by
  have hX (u w : V) : inner ℂ (X u) w = inner ℂ u (X w) := hx u w
  have hB (u w : V) : inner ℂ (B u) w = inner ℂ u (B w) := hs u w
  have hr : (inner ℂ (B v) (X (X v))).re = (inner ℂ (X (X v)) (B v)).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  change (inner ℂ (X v) (B (X v))).re = (inner ℂ v
    (X (B (X v) - X (B v)) - (B (X (X v)) - X (B (X v))))).re / 2 + _
  rw [map_sub, inner_sub_right, inner_sub_right, inner_sub_right,
    ← hX v (B (X v)), ← hX v (X (B v)), ← hX (X v) (B v), ←hB v (X (X v))]
  simp only [Complex.sub_re, hr]
  ring

/-- Apply X to any state with controlled *mean* energy. The increase of
the square root of its energy is bounded by the square root of half the
double commutator norm for a self-adjoint contraction. -/
theorem filter_contraction {B X : V →L[ℂ] V} (hs : B.toLinearMap.IsSymmetric)
    (hb : ∀ v, 0 ≤ expval B v) (hx : X.toLinearMap.IsSymmetric)
    (hX : ‖X‖ ≤ 1) (v : V) :
    Real.sqrt (expval B (X v)) ≤ Real.sqrt (expval B v) +
      Real.sqrt (‖comm X (comm B X)‖/2 * ‖v‖^2) := by
  let w (n : ℕ) := (X^n) v
  let s (n : ℕ) := Real.sqrt (expval B (w n))
  have h0 : w 0 = v := by simp [w]
  have hw (n : ℕ) : w (n+1) = X (w n) := by
    unfold w
    rw [pow_succ']
    rfl
  have hw' (n : ℕ) : ‖w n‖ ≤ ‖v‖ := by
    induction n with
    | zero => exact le_of_eq (congrArg norm h0)
    | succ n ih =>
      rw [hw]
      exact ((X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hX)).trans ih
  have hs' (n : ℕ) : s n ≤ Real.sqrt (‖B‖*‖v‖^2) :=
    Real.sqrt_le_sqrt ((form_bound B (w n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw' n) 2)
        (norm_nonneg _)))
  let d := Real.sqrt (‖comm X (comm B X)‖/2 * ‖v‖^2)
  have step (n : ℕ) : s (n+1)^2 ≤ d^2 + s n*s (n+2) := by
    dsimp only [s, d]
    rw [Real.sq_sqrt (hb _), Real.sq_sqrt (by positivity), hw, hw, hw,
      energy_identity hs hx]
    have hC := (form_bound (comm X (comm B X)) (w n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw' n) 2)
        (norm_nonneg _))
    have hD := form_cauchy hs hb (w n) (X (X (w n)))
    linarith only [hC, hD]
  have hfinal := bounded_growth s (Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) hs' step
  simpa only [s, d, show w 1 = X v from (hw 0).trans (congrArg X h0), h0] using! hfinal

theorem scaled_commutator (B X : V →L[ℂ] V) (c : ℂ) :
    comm (c • X) (comm B (c • X)) = c^2 • comm X (comm B X) := by
  apply ContinuousLinearMap.ext
  intro v
  change c • X (B (c • X v) - c • X (B v)) -
    (B (c • X (c • X v)) - c • X (B (c • X v))) =
    c^2 • (X (B (X v) - X (B v)) - (B (X (X v)) - X (B (X v))))
  simp only [map_smul, map_sub, smul_sub, smul_smul, sq]

theorem scaled_form (B : V →L[ℂ] V) (c : ℝ) (v : V) :
    expval B ((c : ℂ) • v) = c^2 * expval B v := by
  simp only [expval, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  ring

/-- Homogeneous version of the energy bound. Both the energy edge and
the norm bound on X may depend on the system size. -/
theorem filter_bound {B X : V →L[ℂ] V} (hs : B.toLinearMap.IsSymmetric)
    (hb : ∀ v, 0 ≤ expval B v) (hx : X.toLinearMap.IsSymmetric)
    {L : ℝ} (hL : 0 < L) (hX : ‖X‖ ≤ L) (v : V) :
    Real.sqrt (expval B (X v)) ≤ L * Real.sqrt (expval B v) +
      Real.sqrt (‖comm X (comm B X)‖/2 * ‖v‖^2) := by
  let c := 1/L
  have hc : 0 < c := by unfold c; positivity
  have hcs : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hcL : c*L = 1 := one_div_mul_cancel hL.ne'
  have hy : ((c:ℂ) • X).toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.smul (Complex.conj_ofReal c) hx
  have hY : ‖(c:ℂ) • X‖ ≤ 1 := by
    rw [norm_smul, hcs]
    exact (mul_le_mul_of_nonneg_left hX hc.le).trans hcL.le
  have ht := filter_contraction hs hb hy hY v
  rw [smul_apply, scaled_form, scaled_commutator, norm_smul, norm_pow, hcs,
    mul_div_assoc, mul_assoc _ (‖comm X (comm B X)‖/2) _, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le] at ht
  apply (mul_le_mul_iff_of_pos_left hc).mp
  rw [mul_add, ←mul_assoc, hcL, one_mul]
  exact ht

/-- Shift the zero of energy to the chosen lower spectral edge. -/
def above (H : V →L[ℂ] V) (E : ℝ) : V →L[ℂ] V := H - (E : ℂ) • (1 : V →L[ℂ] V)

theorem above_symmetric {H : V →L[ℂ] V} (hs : H.toLinearMap.IsSymmetric) (E : ℝ) :
    (above H E).toLinearMap.IsSymmetric := by
  refine hs.sub ?_
  exact LinearMap.IsSymmetric.smul (Complex.conj_ofReal E)
    (show (1 : V →L[ℂ] V).toLinearMap.IsSymmetric from fun _ _ => rfl)

theorem above_form (H : V →L[ℂ] V) (E : ℝ) (v : V) :
    expval (above H E) v = expval H v - E * ‖v‖^2 := by
  change (inner ℂ v (H v - (E : ℂ) • v)).re = _
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, norm_square]
  rfl

theorem above_comm (H X : V →L[ℂ] V) (E : ℝ) : comm (above H E) X = comm H X := by
  apply ContinuousLinearMap.ext
  intro v
  change H (X v) - (E : ℂ) • X v - X (H v - (E : ℂ) • v) = H (X v) - X (H v)
  rw [map_sub, map_smul]
  abel

theorem filter_energy {H X : V →L[ℂ] V} {E L : ℝ} (hs : H.toLinearMap.IsSymmetric)
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (hx : X.toLinearMap.IsSymmetric)
    (hL : 0 < L) (hX : ‖X‖ ≤ L) (v : V) :
    Real.sqrt (expval H (X v) - E * ‖X v‖^2) ≤ L * Real.sqrt (expval H v - E * ‖v‖^2) +
      Real.sqrt (‖comm X (comm H X)‖/2 * ‖v‖^2) := by
  have hp (w : V) : 0 ≤ expval (above H E) w := by rw [above_form]; exact sub_nonneg.mpr (hE w)
  have h := filter_bound (above_symmetric hs E) hp hx hL hX v
  rwa [above_form, above_form, above_comm] at h

theorem filter_energy_sq {H X : V →L[ℂ] V} {E L : ℝ} (hs : H.toLinearMap.IsSymmetric)
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (hx : X.toLinearMap.IsSymmetric)
    (hL : 0 < L) (hX : ‖X‖ ≤ L) (v : V) :
    expval H (X v) - E * ‖X v‖^2 ≤ 2*L^2*(expval H v - E * ‖v‖^2) +
      ‖comm X (comm H X)‖ * ‖v‖^2 := by
  have h := filter_energy hs hE hx hL hX v
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (sub_nonneg.mpr (hE _))] at ht
  let a := L * Real.sqrt (expval H v - E*‖v‖^2)
  let b := Real.sqrt (‖comm X (comm H X)‖ / 2 * ‖v‖^2)
  have hp : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]
  apply ht.trans
  apply hp.trans
  dsimp only [a,b]
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hE _)), Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end Squeezing.Ward
