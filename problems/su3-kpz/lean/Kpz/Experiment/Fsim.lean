import Kpz.Experiment.CountingTwistBase

/-!
# The gate `fSim(θ,2θ)` (prop:fsim)

`fsim θ φ` is the two-qubit unitary of prop:fsim: it is `1` on `|00⟩`, `cos θ - i sin θ σˣ` on the
span of `|01⟩, |10⟩` and `e^{-iφ}` on `|11⟩`.  `fsim_eq` is the displayed identity of the
proposition, `fSim(θ,2θ) = (r_θ ⊗ r_θ) e^{-iθP}` with `r_θ = diag(e^{iθ/2}, e^{-iθ/2})` and `P` the
swap.
-/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax

section Swap
variable {d r : ℕ} [NeZero d]

/-- Matrix entries of the swap of two different sites in the product basis. -/
theorem Psw_apply {y y' : Fin r} (hyy : y ≠ y') (w w' : Cfg d r) :
    Psw y y' w w' = if w' = w ∘ Equiv.swap y y' then 1 else 0 := by
  have hupd : w ∘ Equiv.swap y y' = Function.update (Function.update w y (w y')) y' (w y) := by
    funext i
    by_cases h₁ : i = y'
    · subst h₁; simp
    · by_cases h₂ : i = y
      · subst h₂; simp [Function.update_of_ne hyy]
      · simp [Function.update_of_ne h₁, Function.update_of_ne h₂, Equiv.swap_apply_of_ne_of_ne h₂ h₁]
  unfold Psw Kpz.Lax.swap
  simp only [siteMU_E, Matrix.sum_apply, loc_mul_apply, eu_apply]
  have hterm (p q : Fin d) : (∑ a, (if p = w y ∧ q = a then (1:ℂ) else 0) *
      loc y' (eu q p) (Function.update w y a) w') =
      if p = w y then loc y' (eu q p) (Function.update w y q) w' else 0 := by
    by_cases hp : p = w y
    · simp [hp]
    · simp [hp]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (w y) (fun p _ hp => by simp [hp]) (by simp)]
  simp only [if_true, loc_apply, eu_apply, Function.update_of_ne hyy.symm]
  rw [hupd]
  by_cases h : w' = Function.update (Function.update w y (w y')) y' (w y)
  · rw [if_pos h, Finset.sum_eq_single (w y')]
    · have h' : w' y' = w y := by rw [h]; simp
      rw [if_pos (by rw [h']; exact h), if_pos ⟨rfl, h'.symm⟩]
    · intro q _ hq
      split_ifs with h₁ h₂
      · exact absurd h₂.1 hq
      · rfl
      · rfl
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro q _
    split_ifs with h₁ h₂
    · exfalso; apply h; rw [h₁, h₂.1, ← h₂.2]
    · rfl
    · rfl

end Swap

/-- A matrix with square `-1` exponentiates to a rotation. -/
theorem exp_smul_of_sq_eq_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A * A = -1) (θ : ℝ) :
    exp (θ • A) = (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (Real.sin θ : ℂ) • A := by
  let f : ℝ → Matrix ι ι ℂ := fun s => (Real.cos s : ℂ) • (1 : Matrix ι ι ℂ) + (Real.sin s : ℂ) • A
  have hf (s : ℝ) : HasDerivAt f (A * f s) s := by
    have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin s : ℂ)) s := by
      simpa using (Real.hasDerivAt_cos s).ofReal_comp
    have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos s : ℂ) s := by
      simpa using (Real.hasDerivAt_sin s).ofReal_comp
    have h := (hc.smul_const (1 : Matrix ι ι ℂ)).add (hs.smul_const A)
    apply h.congr_deriv
    simp only [f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hA]
    module
  have hg (s : ℝ) : HasDerivAt (fun u : ℝ => exp ((-u) • A) * f u) 0 s := by
    have he : HasDerivAt (fun u : ℝ => exp ((-u) • A)) (-(exp ((-s) • A) * A)) s := by
      have h : HasDerivAt (fun u : ℝ => exp (u • A)) (exp ((-s) • A) * A) (-s) :=
        hasDerivAt_exp_smul_const A (-s)
      apply (h.scomp s (hasDerivAt_neg' s)).congr_deriv; exact neg_one_smul ℝ _
    apply (he.mul (hf s)).congr_deriv
    simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) θ 0
  simp only [f, neg_zero, zero_smul, NormedSpace.exp_zero, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, one_smul, add_zero, Matrix.one_mul] at hconst
  have hinv : exp (θ • A) * exp ((-θ) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left θ).smul_right (-θ)), ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc exp (θ • A) = exp (θ • A) * (exp ((-θ) • A) * f θ) := by rw [hconst, Matrix.mul_one]
    _ = f θ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- The two-qubit gate `fSim(θ,φ)` in the product basis `|00⟩, |01⟩, |10⟩, |11⟩` (prop:fsim). -/
def fsim (θ φ : ℝ) : Matrix (Cfg 2 2) (Cfg 2 2) ℂ := fun w w' =>
  if w' = w then
    (if w 0 = w 1 then (if w 0 = 0 then 1 else Complex.exp (-(φ * Complex.I))) else (Real.cos θ : ℂ))
  else if w' = w ∘ Equiv.swap 0 1 then -(Complex.I * Real.sin θ) else 0

/-- The one-qubit phase `r_θ = diag(e^{iθ/2}, e^{-iθ/2})` (prop:fsim). -/
def phaseGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun a => if a = 0 then Complex.exp (θ / 2 * Complex.I) else Complex.exp (-(θ / 2 * Complex.I))

lemma loc_diagonal {d r : ℕ} [NeZero d] (j : Fin r) (f : Fin d → ℂ) :
    loc j (diagonal f) = diagonal fun w : Cfg d r => f (w j) := by
  ext w w'
  rw [loc_apply, diagonal_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h₁ h₂
    · exfalso; apply h; rw [h₁, ← h₂]; simp
    · rfl
    · rfl

/-- **prop:fsim, displayed identity**: `fSim(θ,2θ) = (r_θ ⊗ r_θ) e^{-iθP}`. -/
theorem fsim_eq (θ : ℝ) :
    fsim θ (2 * θ) = loc (0 : Fin 2) (phaseGate θ) * loc (1 : Fin 2) (phaseGate θ) *
      exp (θ • ((-Complex.I) • Psw (d := 2) (0 : Fin 2) 1)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsq : ((-Complex.I) • Psw (d := 2) (0 : Fin 2) 1) * ((-Complex.I) • Psw (0 : Fin 2) 1) = -1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, show Psw (d := 2) (0 : Fin 2) 1 * Psw 0 1 = 1 from
      swap_mul_swap (siteMU_commutes h01), smul_smul]
    simp
  rw [exp_smul_of_sq_eq_neg_one hsq, phaseGate, loc_diagonal, loc_diagonal, Matrix.diagonal_mul_diagonal]
  ext w w'
  rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Psw_apply h01, Matrix.one_apply, fsim]
  set ph : Cfg 2 2 → ℂ := fun w =>
    (if w 0 = 0 then Complex.exp (θ / 2 * Complex.I) else Complex.exp (-(θ / 2 * Complex.I))) *
      (if w 1 = 0 then Complex.exp (θ / 2 * Complex.I) else Complex.exp (-(θ / 2 * Complex.I))) with hph
  change _ = ph w * _
  have h2 (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hprod (v : Cfg 2 2) (he : v 0 ≠ v 1) : ph v = 1 := by
    rcases h2 (v 0) with h0 | h0 <;> rcases h2 (v 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) he
    · simp [hph, h0, h1, ← Complex.exp_add]
    · simp [hph, h0, h1, ← Complex.exp_add]
    · exact absurd (h0.trans h1.symm) he
  have hsw : w ∘ Equiv.swap (0 : Fin 2) 1 = w ↔ w 0 = w 1 := by
    constructor
    · intro h; have := congrFun h 0; simpa using this.symm
    · intro h; funext i; fin_cases i <;> simp [h]
  have hE : Complex.exp (-(θ * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [show -(θ * Complex.I) = ((-θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rcases eq_or_ne w' w with hd | hd
  · subst hd
    simp only [↓reduceIte]
    by_cases he : w' 0 = w' 1
    · rw [if_pos he, if_pos (hsw.mpr he).symm]
      by_cases h0 : w' 0 = 0
      · have h1 : w' 1 = 0 := he ▸ h0
        have hp : ph w' = Complex.exp (θ * Complex.I) := by
          simp only [hph, h0, h1, ↓reduceIte, ← Complex.exp_add]; congr 1; ring
        rw [if_pos h0, hp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        simp only [smul_eq_mul, mul_one]
        have hcs := Complex.cos_sq_add_sin_sq (θ : ℂ)
        linear_combination (-1 : ℂ) * hcs + (Complex.sin θ) ^ 2 * Complex.I_sq
      · have h1 : ¬ w' 1 = 0 := he ▸ h0
        have hp : ph w' = Complex.exp (-(θ * Complex.I)) := by
          simp only [hph, h0, h1, ↓reduceIte, ← Complex.exp_add]; congr 1; ring
        have e₂ : Complex.exp (-((2 * θ : ℝ) * Complex.I)) =
            Complex.exp (-(θ * Complex.I)) * Complex.exp (-(θ * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [if_neg h0, hp, e₂, hE, Complex.ofReal_cos, Complex.ofReal_sin]
        simp only [smul_eq_mul, mul_one]
        ring
    · rw [if_neg he, if_neg (fun h => he (hsw.mp h.symm)), hprod w' he]
      simp
  · rw [if_neg hd, if_neg hd.symm]
    by_cases hs : w' = w ∘ Equiv.swap (0 : Fin 2) 1
    · have he : w 0 ≠ w 1 := fun h => hd (hs.trans (hsw.mpr h))
      simp only [if_pos hs]
      rw [hprod w he]
      simp [mul_comm]
    · simp only [if_neg hs]; simp

end Kpz.Experiment
