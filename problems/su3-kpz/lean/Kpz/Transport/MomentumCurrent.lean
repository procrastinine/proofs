import Kpz.Transport.MomentumDichotomy

/-! Two-sided current spectral mass above the three-halves frequency scale. -/
noncomputable section
open Matrix Real MeasureTheory Set
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d]

/-- The upper cutoff in logarithmic time or inverse frequency. -/
def Window (d : ℕ) (C k L : ℝ) : Prop :=
  4 * ((d : ℝ)+1) * Real.sqrt (2 * Dk k) * (C * exp (L/3+C*Phi L)) < 1

/-- The cubic form of the cutoff, with the momentum power explicit. -/
theorem window_iff (d : ℕ) {C k L : ℝ} (hC : 0 ≤ C) :
    Window d C k L ↔ (4*((d:ℝ)+1)*Real.sqrt 2 * C)^3 * (Dk k)^((3:ℝ)/2) *
      Real.exp (3*C*Phi L) < Real.exp (-L) := by
  let w := 4*((d:ℝ)+1)*Real.sqrt (2*Dk k)*(C*exp (L/3+C*Phi L))
  have hw : 0 ≤ w := by dsimp [w]; positivity [Dk_nonneg k]
  have hc : w^3 = (4*((d:ℝ)+1)*Real.sqrt 2*C)^3*(Dk k)^((3:ℝ)/2)*
      Real.exp (3*C*Phi L)*Real.exp L := by
    have hp : (Dk k)^((3:ℝ)/2) = (Real.sqrt (Dk k))^3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Dk_nonneg k)]
      norm_num
    dsimp [w]; rw [hp, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_assoc _ (exp _) (exp _), show exp (3*C*Phi L)*exp L = exp (3*(L/3+C*Phi L)) by rw [← Real.exp_add]; congr 1 <;> ring]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul]; ring
  change w < 1 ↔ _
  rw [← pow_lt_pow_iff_left₀ hw zero_le_one (n := 3) (by decide), one_pow, hc,
      ← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]

theorem window_mono {d : ℕ} {C k L L' : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L') (hLL : L' ≤ L)
    (h : Window d C k L) : Window d C k L' := by
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.exp_le_exp.mpr (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
    (Phi_mono hL hLL) hC))

private lemma coeff_mono {A C x y : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C) (hy : 0 ≤ y) :
    A*exp (x+A*y) ≤ C*exp (x+C*y) :=
  mul_le_mul hAC (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hAC hy]))
    (Real.exp_pos _).le (hA.trans hAC)

/-- Enlarging the cutoff constant shrinks the permitted time window. -/
theorem window_antitone {d : ℕ} {A C k L : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C)
    (h : Window d C k L) : Window d A k L :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (coeff_mono hA hAC (Phi_nonneg L))
    (by positivity)) h

/-- The uniform two-sided current bound at frequency `h = exp (-L)`. -/
theorem momentum_current_two_sided (hd : 2 ≤ d) :
    ∃ a C : ℝ, 0 < a ∧ 1 ≤ C ∧ a ≤ C ∧
      ∀ (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
        ∀ k L : ℝ, 1 ≤ L → Window d C k L →
        a * exp (-(2/3)*L-2*C*Phi L) ≤ psi (Ik q k) (exp (-L)) ∧
        psi (Ik q k) (exp (-L)) ≤ C * exp (-(2/3)*L+C*Phi L) := by
  obtain ⟨c, _, hX⟩ := exists_concrete_chain hd
  obtain ⟨A, hA, htail⟩ := Rbar_tail c
  obtain ⟨B, hB, hend⟩ := endpoint_exp c
  let C := max 1 (max A B)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let a := min 1 (min (2*csharp d) ((csharp d/C)^2))
  have hsharp := csharp_pos d
  have ha : 0 < a := by dsimp [a]; positivity
  have haC : a ≤ C := (min_le_left _ _).trans hC
  refine ⟨a,C,ha,hC,haC,?_⟩
  intro q hqH hq0 hq k L hL hwin
  obtain ⟨X, hI, _, _⟩ := hX q hqH hq0 hq
  have h₁ := htail _ X k L hL
  have h₂ := hend _ X k L hL
  rw [hI] at h₁ h₂
  have hPhi := Phi_nonneg L
  have hR : rbar (Ik q k) (exp (-L)) ≤ C*exp (L/3+C*Phi L) :=
    h₁.trans (coeff_mono hA hAC hPhi)
  refine ⟨?_, h₂.trans (coeff_mono hB hBC hPhi)⟩
  let U := C*exp (L/3+C*Phi L)
  have hU : 1 ≤ U := by
    have hex : 1 ≤ exp (L/3+C*Phi L) := Real.one_le_exp (by nlinarith [mul_nonneg hCp.le hPhi])
    simpa using mul_le_mul hC hex zero_le_one hCp.le
  have hD : Dk k ≤ 1/2 := by
    by_contra! ht
    have hs : 1 ≤ Real.sqrt (2*Dk k) := by
      rw [Real.le_sqrt (by norm_num) (mul_nonneg (by norm_num) (Dk_nonneg k))]; linarith
    change 4*((d:ℝ)+1)*Real.sqrt (2*Dk k)*U < 1 at hwin
    have hfac : 1 ≤ 4*((d:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    have hp : 1 ≤ 4*((d:ℝ)+1)*Real.sqrt (2*Dk k) := by
      simpa using mul_le_mul hfac hs zero_le_one (by linarith : 0 ≤ 4*((d:ℝ)+1))
    linarith [show 1 ≤ 4*((d:ℝ)+1)*Real.sqrt (2*Dk k)*U from
      (by simpa using mul_le_mul hp hU zero_le_one (by linarith : 0 ≤ 4*((d:ℝ)+1)*Real.sqrt (2*Dk k)))]
  by_cases hψ : psi (Ik q k) (exp (-L)) ≤ 2*csharp d
  · rcases momentum_dichotomy hd hqH hq0 hq (exp_pos _) hD hψ with h | h
    · exact False.elim (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left hR (by positivity))) hwin)
    · have hu : 0 < U := zero_lt_one.trans_le hU
      have hb : csharp d / U ≤ Real.sqrt (psi (Ik q k) (exp (-L))) :=
        (div_le_iff₀ hu).mpr (h.trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)))
      have hs := pow_le_pow_left₀ (div_nonneg hsharp.le hu.le) hb 2
      rw [Real.sq_sqrt (show 0 ≤ psi (Ik q k) (exp (-L)) from ENNReal.toReal_nonneg)] at hs
      apply le_trans _ hs
      have ha' : a ≤ (csharp d/C)^2 := (min_le_right _ _).trans (min_le_right _ _)
      apply le_trans (mul_le_mul_of_nonneg_right ha' (exp_pos _).le)
      apply le_of_eq
      dsimp [U]
      rw [div_mul_eq_div_div, div_pow (csharp d / C), ← Real.exp_nat_mul,
        div_eq_mul_inv ((csharp d / C)^2), ← Real.exp_neg]
      congr 2 <;> push_cast <;> ring
  · have ha' : a ≤ 2*csharp d := (min_le_right _ _).trans (min_le_left _ _)
    have he : exp (-(2/3)*L-2*C*Phi L) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hCp.le hPhi])
    exact ((mul_le_mul_of_nonneg_left he ha.le).trans_eq (mul_one a)).trans
      (ha'.trans (le_of_not_ge hψ))

end Kpz.Transport
