import Kpz.CurrentBound.Covariance
import Kpz.CurrentBound.SiteTrace
import Kpz.Lax.TwoSite

/-! # Local identities, SU(d) covariance, and the norm of the bond current -/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### Swaps and partial traces in a unit system -/

section Abstract

variable {A : Type*} [Ring A] [Algebra ℂ A] {d : ℕ} {U V : MU A (Fin d)}

lemma swap_comm' (hUV : U.Commutes V) : Lax.swap U V = Lax.swap V U := by
  unfold Lax.swap
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  exact hUV q p p q

lemma E_mul_swap (hUV : U.Commutes V) (a b : Fin d) :
    U.E a b * Lax.swap U V = ∑ c, U.E a c * V.E c b := by
  conv_lhs => rw [← mul_one (U.E a b), ← V.sum_E, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _
  exact EE_swap hUV a b c c

/-- `τ_U((Σ o_ab e^U_ab) P_{UV}) = d^{-1} Σ o_ab e^V_ab`. -/
lemma ptr_blk_swap [NeZero d] (hUV : U.Commutes V) (o : Matrix (Fin d) (Fin d) ℂ) :
    U.ptr ((∑ a, ∑ b, o a b • U.E a b) * Lax.swap U V) = ((d : ℂ))⁻¹ • ∑ a, ∑ b, o a b • V.E a b := by
  have h1 : ∀ a b, U.ptr (U.E a b * Lax.swap U V) = ((d : ℂ))⁻¹ • V.E a b := by
    intro a b
    rw [E_mul_swap hUV, U.ptr_sum]
    have : ∀ c, U.ptr (U.E a c * V.E c b) = U.ptr (U.E a c) * V.E c b :=
      fun c => U.ptr_mul_right (fun a' b' => (hUV a' b' c b).symm) _
    simp_rw [this, U.ptr_E, Fintype.card_fin, ite_mul, zero_mul, smul_mul_assoc, one_mul]
    rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_mul, U.ptr_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul, U.ptr_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_mul_assoc, U.ptr_smul, h1, smul_comm]

end Abstract

/-! ### The bond current on `Alg_I` -/

section Alg

variable {d r : ℕ} [NeZero d]

/-- The swap `P_{yy'}`. -/
def Psw (y y' : Fin r) : Matrix (Cfg d r) (Cfg d r) ℂ := Lax.swap (siteMU y) (siteMU y')

/-- The bond current `j = i(q_y - q_{y'}) P_{yy'}` (eq:current). -/
def jcur (q : Matrix (Fin d) (Fin d) ℂ) (y y' : Fin r) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  Complex.I • ((loc y q - loc y' q) * Psw y y')

/-- `χ = d^{-1} Tr q²`. -/
def chi (q : Matrix (Fin d) (Fin d) ℂ) : ℝ := (trace (q * q)).re / d

/-- `S^y x = j_y/√χ`. -/
def xcur (q : Matrix (Fin d) (Fin d) ℂ) (y y' : Fin r) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ((Real.sqrt (chi q) : ℝ) : ℂ)⁻¹ • jcur q y y'

lemma loc_mul_Psw {y y' : Fin r} (_hyy : y ≠ y') (q : Matrix (Fin d) (Fin d) ℂ) :
    loc y q * Psw y y' = Psw y y' * loc y' q := by
  unfold Psw
  rw [loc_eq_sum, loc_eq_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_mul_assoc, mul_smul_comm, swap_E2]

lemma loc'_mul_Psw {y y' : Fin r} (hyy : y ≠ y') (q : Matrix (Fin d) (Fin d) ℂ) :
    loc y' q * Psw y y' = Psw y y' * loc y q := by
  unfold Psw
  rw [loc_eq_sum, loc_eq_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_mul_assoc, mul_smul_comm, swap_E1 (siteMU_commutes hyy)]

lemma Psw_conjTranspose {y y' : Fin r} (hyy : y ≠ y') : (Psw (d := d) y y')ᴴ = Psw y y' := by
  unfold Psw Lax.swap
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum, conjTranspose_mul, siteMU_E, conjTranspose_loc, conjTranspose_eu]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  exact loc_comm (Ne.symm hyy) _ _

/-- The partial traces of `j` at both sites vanish (lem:charge-current(iii)). -/
lemma ptr_jcur_left {y y' : Fin r} (hyy : y ≠ y') (q : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU y).ptr (jcur q y y') = 0 := by
  unfold jcur
  rw [MU.ptr_smul, sub_mul, MU.ptr_sub]
  have h1 : (siteMU y).ptr (loc y q * Psw y y') = ((d : ℂ))⁻¹ • loc y' q := by
    unfold Psw
    rw [loc_eq_sum, ptr_blk_swap (siteMU_commutes hyy), ← loc_eq_sum]
  have h2 : (siteMU y).ptr (loc y' q * Psw y y') = ((d : ℂ))⁻¹ • loc y' q := by
    rw [(siteMU y).ptr_mul_left (comm_loc_of_ne (Ne.symm hyy) q)]
    unfold Psw
    rw [ptr_swap (siteMU_commutes hyy), mul_smul_comm, mul_one]
  rw [h1, h2, sub_self, smul_zero]

lemma ptr_jcur_right {y y' : Fin r} (hyy : y ≠ y') (q : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU y').ptr (jcur q y y') = 0 := by
  unfold jcur
  rw [MU.ptr_smul, sub_mul, MU.ptr_sub]
  have h1 : (siteMU y').ptr (loc y' q * Psw y y') = ((d : ℂ))⁻¹ • loc y q := by
    unfold Psw
    rw [swap_comm' (siteMU_commutes hyy), loc_eq_sum,
      ptr_blk_swap (siteMU_commutes (Ne.symm hyy)), ← loc_eq_sum]
  have h2 : (siteMU y').ptr (loc y q * Psw y y') = ((d : ℂ))⁻¹ • loc y q := by
    rw [(siteMU y').ptr_mul_left (comm_loc_of_ne hyy q)]
    unfold Psw
    rw [swap_comm' (siteMU_commutes hyy), ptr_swap (siteMU_commutes (Ne.symm hyy)),
      mul_smul_comm, mul_one]
  rw [h1, h2, sub_self, smul_zero]

lemma comm_jcur {k y y' : Fin r} (hky : k ≠ y) (hky' : k ≠ y') (q : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU k).Comm (jcur q y y') := by
  unfold jcur Psw Lax.swap
  refine MU.comm_smul _ _ (MU.comm_mul _ (MU.comm_sub _ (comm_loc_of_ne (Ne.symm hky) q)
    (comm_loc_of_ne (Ne.symm hky') q)) (MU.comm_sum _ _ fun p _ => MU.comm_sum _ _ fun q' _ => ?_))
  rw [siteMU_E, siteMU_E]
  exact MU.comm_mul _ (comm_loc_of_ne (Ne.symm hky) _) (comm_loc_of_ne (Ne.symm hky') _)

/-! ### Equivariance -/

lemma conj_tp_loc {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) (j : Fin r)
    (o : Matrix (Fin d) (Fin d) ℂ) : tp g * loc j o * tp gᴴ = loc j (g * o * gᴴ) := by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  rw [tp_loc hg' j o, Matrix.mul_assoc, tp_mul, hg, tp_one, Matrix.mul_one]

lemma conj_tp_Psw {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) (y y' : Fin r) :
    tp g * Psw y y' * tp gᴴ = Psw y y' := by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  have e : ∀ a b, tp g * ((siteMU y).E a b * (siteMU y').E b a) * tp gᴴ
      = (tp g * (siteMU y).E a b * tp gᴴ) * (tp g * (siteMU y').E b a * tp gᴴ) := by
    intro a b
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (tp gᴴ) (tp g), tp_mul, hg', tp_one, Matrix.one_mul]
  have hP : ∀ (j : Fin r) (a b : Fin d), tp g * (siteMU j).E a b * tp gᴴ
      = ∑ a', ∑ b', (g a' a * star (g b' b)) • (siteMU j).E a' b' := by
    intro j a b
    rw [siteMU_E, conj_tp_loc hg, eu, conj_single]
    simp only [loc_sum, loc_smul, siteMU_E, eu]
  unfold Psw Lax.swap
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, e]
  exact inv_sum g hg _ _ _ _ (hP y) (hP y')

lemma conj_tp_jcur {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) (q : Matrix (Fin d) (Fin d) ℂ)
    (y y' : Fin r) : tp g * jcur q y y' * tp gᴴ = jcur (g * q * gᴴ) y y' := by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  unfold jcur
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have key : tp g * ((loc y q - loc y' q) * Psw y y') * tp gᴴ
      = (tp g * loc y q * tp gᴴ - tp g * loc y' q * tp gᴴ) * (tp g * Psw y y' * tp gᴴ) := by
    have hu : tp gᴴ * tp g = (1 : Matrix (Cfg d r) (Cfg d r) ℂ) := by rw [tp_mul, hg', tp_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (tp gᴴ) (tp g), hu, Matrix.one_mul]
  rw [key, conj_tp_loc hg, conj_tp_loc hg, conj_tp_Psw hg]

end Alg

variable {d : ℕ} [NeZero d]

/-! ### `nrm x = √2` -/

section Norm

variable {r : ℕ}

lemma trace_loc (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    trace (loc j o) = (d : ℂ)⁻¹ * trace o * (d : ℂ) ^ r := by
  rw [← (siteMU j).trace_ptr, ptr_loc_self, trace_smul, trace_one, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  push_cast; ring

lemma trace_loc_loc {y y' : Fin r} (hyy : y ≠ y') (o o' : Matrix (Fin d) (Fin d) ℂ) :
    trace (loc y o * loc y' o') = (d : ℂ)⁻¹ * trace o * ((d : ℂ)⁻¹ * trace o' * (d : ℂ) ^ r) := by
  rw [← (siteMU y).trace_ptr, (siteMU y).ptr_mul_right (comm_loc_of_ne (Ne.symm hyy) o'),
    ptr_loc_self, smul_mul_assoc, Matrix.one_mul, trace_smul, trace_loc, smul_eq_mul]

lemma jcur_sq {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) {y y' : Fin r} (hyy : y ≠ y') :
    (jcur q y y')ᴴ * jcur q y y' = (loc y q - loc y' q) * (loc y q - loc y' q) := by
  have hP2 : Psw (d := d) y y' * Psw y y' = 1 := swap_mul_swap (siteMU_commutes hyy)
  have hPA : Psw y y' * (loc y q - loc y' q) = -((loc y q - loc y' q) * Psw y y') := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← loc_mul_Psw hyy, ← loc'_mul_Psw hyy]; abel
  unfold jcur
  rw [conjTranspose_smul, conjTranspose_mul, Psw_conjTranspose hyy, conjTranspose_sub,
    conjTranspose_loc, conjTranspose_loc, hqH, smul_mul_smul_comm]
  have hI : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul, hPA, neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Psw y y') _ (Psw y y'),
    hPA, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, hP2, Matrix.mul_one]

lemma hn_jcur_sq {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hqt : trace q = 0) {y y' : Fin r}
    (hyy : y ≠ y') : hn (jcur q y y') ^ 2 = 2 * chi q * (d : ℝ) ^ r := by
  rw [hn_sq, jcur_sq hqH hyy]
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, loc_mul_loc]
  rw [trace_loc_loc hyy, trace_loc_loc (Ne.symm hyy), trace_loc, trace_loc, hqt]
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have e : (d : ℂ)⁻¹ * trace (q * q) * (d : ℂ) ^ r
      = ((((d : ℝ))⁻¹ * (d : ℝ) ^ r : ℝ) : ℂ) * trace (q * q) := by push_cast; ring
  simp only [mul_zero, zero_mul, sub_zero, e, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re]
  unfold chi
  field_simp <;> ring

lemma chi_pos {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) : 0 < chi q := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 : 0 < hn q := by
    rcases (hn_nonneg q).lt_or_eq with h | h
    · exact h
    · exfalso; apply hq0
      have : hsEquiv q = 0 := norm_eq_zero.mp h.symm
      exact hsEquiv.injective (by rw [this, map_zero])
  have h2 := hn_sq q
  rw [hqH] at h2
  unfold chi
  rw [← h2]
  positivity

lemma hn_xcur {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    {y y' : Fin r} (hyy : y ≠ y') :
    hn (xcur q y y') = Real.sqrt 2 * Real.sqrt ((d : ℝ) ^ r) := by
  have hχ := chi_pos hqH hq0
  unfold xcur
  rw [show (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ = (((Real.sqrt (chi q))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    hn_real_smul _ (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [← Real.sqrt_sq (hn_nonneg (jcur q y y')), hn_jcur_sq hqH hqt hyy, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity)]
  field_simp <;> ring

/-- lem:charge-current(ii): `nrm x = √2`. -/
theorem nrmA_xcur {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    {y y' : Fin r} (hyy : y ≠ y') : nrmA (xcur q y y') = Real.sqrt 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [nrmA_eq, hn_xcur hqH hq0 hqt hyy, mul_div_assoc, div_self (by positivity), mul_one]

end Norm

end Kpz.CurrentBound
