import Kpz.Graded.Gate

/-!
# The one-site channel of the graded row

Let `E(A) = τ_V(R^* A R)` be the channel of the gate `R = (u + iZ) S/√W` and let `Q = Σ q_{ab} e_{ab}` be the charge
of the register for a matrix `q` that does not mix the parities. The site trace of `Z` depends only on the number of
odd particles, so the part of `E` which is linear in `u` vanishes on the matrices that commute with this number. On
them `E` is self-adjoint for the trace inner product.

* `gate_comm`: the gate conserves the total charge `Q + q`.
* `channel_eq`: `E(A) = (u² A + τ_V(Z A Z))/W` for every `A` that commutes with the number of odd particles, and the
  same formula is valid for `τ_V(R A R^*)`.
* `charge_pairing`, `current_pairing`: for such `A` and a traceless `q` the overlaps of the row with the charge and
  the current are `τ((Q - E(Q)) A)` and `(2u/W) τ((Q - E(Q)) A)`.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax
open scoped ComplexConjugate

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

/-! ### Charges -/

/-- The matrix does not mix the parities. -/
def Block (x : Matrix (Fin d) (Fin d) ℂ) : Prop := ∀ a b, x a b ≠ 0 → (odd a ↔ odd b)

/-- The charge `Q = Σ q_{ab} e_{ab}` of the register. -/
def total (x : Matrix (Fin d) (Fin d) ℂ) : Matrix (Sec odd s) (Sec odd s) ℂ := ∑ a, ∑ b, x a b • (reg odd s).e a b

variable {odd}

lemma sg_block {x : Matrix (Fin d) (Fin d) ℂ} (hx : Block odd x) (a b c : Fin d) :
    x a b * sg odd a c = x a b * sg odd b c := by
  by_cases h : x a b = 0
  · rw [h, zero_mul, zero_mul]
  · unfold sg; simp only [hx a b h]

/-- `[e_{ab}, Q] = Σ_y q_{by} e_{ay} - Σ_x q_{xa} e_{xb}`. -/
lemma e_total {x : Matrix (Fin d) (Fin d) ℂ} (hx : Block odd x) (a b : Fin d) :
    (reg odd s).e a b * total odd s x = total odd s x * (reg odd s).e a b + ∑ y, x b y • (reg odd s).e a y
      - ∑ y, x y a • (reg odd s).e y b := by
  have h : ∀ p r, x p r • ((reg odd s).e a b * (reg odd s).e p r) = x p r • ((reg odd s).e p r * (reg odd s).e a b)
      - x p r • (if r = a then (reg odd s).e p b else 0) + x p r • (if b = p then (reg odd s).e a r else 0) := fun p r => by
    have h1 : x p r * (sg odd a p * sg odd a r * sg odd b p * sg odd b r) = x p r := by
      have h2 := sg_block hx p r a
      have h3 := sg_block hx p r b
      rw [sg_comm odd a p, sg_comm odd a r, sg_comm odd b p, sg_comm odd b r]
      linear_combination (sg odd r a * sg odd p b * sg odd r b) * h2 + (sg odd r a * sg odd r a * sg odd r b) * h3 +
        x p r * (sg odd r a * sg odd r a) * sg_sq odd r b + x p r * sg_sq odd r a
    rw [(reg odd s).e_comm a b p r, smul_add, smul_smul, h1, smul_sub]
  unfold total
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, h, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ p, ∑ r, x p r • (if r = a then (reg odd s).e p b else 0) = ∑ y, x y a • (reg odd s).e y b :=
    sum_congr rfl fun p _ => by
      rw [sum_eq_single a (fun r _ hr => by rw [ite_eq_right hr, smul_zero]) (by simp), ite_eq_left rfl]
  have e2 : ∑ p, ∑ r, x p r • (if b = p then (reg odd s).e a r else 0) = ∑ y, x b y • (reg odd s).e a y := by
    rw [sum_eq_single b (fun p _ hp => sum_eq_zero fun r _ => by rw [ite_eq_right (Ne.symm hp), smul_zero]) (by simp)]
    simp only [ite_true]
  rw [e1, e2]
  abel

/-- `[Q_x, Q_y] = Q_{[x,y]}`. -/
lemma total_comm {x y : Matrix (Fin d) (Fin d) ℂ} (hy : Block odd y) :
    total odd s x * total odd s y - total odd s y * total odd s x = total odd s (x * y - y * x) := by
  have h : total odd s x * total odd s y = total odd s y * total odd s x +
      ∑ a, ∑ b, x a b • ∑ c, y b c • (reg odd s).e a c - ∑ a, ∑ b, x a b • ∑ c, y c a • (reg odd s).e c b := by
    conv_lhs => rw [show total odd s x = ∑ a, ∑ b, x a b • (reg odd s).e a b from rfl]
    conv_rhs => rw [show total odd s x = ∑ a, ∑ b, x a b • (reg odd s).e a b from rfl]
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, e_total s hy, smul_sub, smul_add, sum_add_distrib,
      sum_sub_distrib]
  have e1 : ∑ a, ∑ b, x a b • ∑ c, y b c • (reg odd s).e a c = total odd s (x * y) := by
    unfold total
    refine sum_congr rfl fun a _ => ?_
    simp only [smul_sum, Matrix.mul_apply, sum_smul, smul_smul]
    exact sum_comm
  have e2 : ∑ a, ∑ b, x a b • ∑ c, y c a • (reg odd s).e c b = total odd s (y * x) := by
    unfold total
    simp only [smul_sum, Matrix.mul_apply, sum_smul, smul_smul]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [mul_comm]
  have e3 : total odd s (x * y - y * x) = total odd s (x * y) - total odd s (y * x) := by
    unfold total
    simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib]
  rw [h, e1, e2, e3]
  abel

lemma total_star (x : Matrix (Fin d) (Fin d) ℂ) : (total odd s x)ᴴ = total odd s xᴴ := by
  unfold total
  simp only [conjTranspose_sum, conjTranspose_smul, reg_star, conjTranspose_apply]
  exact sum_comm

/-! ### Conservation of the total charge -/

/-- The charge of the register and the site. -/
def both (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) (x : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ := auxHom (Sec odd s) (Fin d) (total odd s x) + siteHom (Sec odd s) (Fin d) x

lemma ent_mul_aux (X : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ) (A : Matrix (Sec odd s) (Sec odd s) ℂ)
    (b a : Fin d) : ent (X * auxHom (Sec odd s) (Fin d) A) b a = ent X b a * A := by
  rw [ent_mul, sum_eq_single a (fun c _ hc => by rw [ent_aux, ite_eq_right hc, mul_zero]) (by simp), ent_aux,
    ite_eq_left rfl]

lemma ent_aux_mul (X : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ) (A : Matrix (Sec odd s) (Sec odd s) ℂ)
    (b a : Fin d) : ent (auxHom (Sec odd s) (Fin d) A * X) b a = A * ent X b a := by
  rw [ent_mul, sum_eq_single b (fun c _ hc => by rw [ent_aux, ite_eq_right (Ne.symm hc), zero_mul]) (by simp), ent_aux,
    ite_eq_left rfl]

lemma ent_mul_both (X : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ) (x : Matrix (Fin d) (Fin d) ℂ) (b a : Fin d) :
    ent (X * both odd s x) b a = ent X b a * total odd s x + ∑ c, x c a • ent X b c := by
  rw [both, mul_add, ent_add, ent_mul_aux, ent_mul]
  congr 1
  exact sum_congr rfl fun c _ => by rw [ent_site, mul_smul_comm, mul_one]

lemma ent_both_mul (X : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ) (x : Matrix (Fin d) (Fin d) ℂ) (b a : Fin d) :
    ent (both odd s x * X) b a = total odd s x * ent X b a + ∑ c, x b c • ent X c a := by
  rw [both, add_mul, ent_add, ent_aux_mul, ent_mul]
  congr 1
  exact sum_congr rfl fun c _ => by rw [ent_site, smul_mul_assoc, one_mul]

variable {x : Matrix (Fin d) (Fin d) ℂ} (hx : Block odd x)

include hx

lemma exchM_comm : Commute (exchM odd s) (both odd s x) := by
  refine ext_ent fun b a => ?_
  rw [ent_mul_both, ent_both_mul]
  simp only [ent_exchM, smul_mul_assoc, mul_smul_comm, e_total s hx, smul_sub, smul_add, smul_sum, smul_smul]
  have e1 : ∑ y, (sg odd a b * x b y) • (reg odd s).e a y = ∑ y, (x b y * sg odd a y) • (reg odd s).e a y :=
    sum_congr rfl fun y _ => by
      rw [mul_comm, sg_comm odd a b, sg_block hx b y a, sg_comm odd y a]
  have e2 : ∑ y, (sg odd a b * x y a) • (reg odd s).e y b = ∑ y, (x y a * sg odd y b) • (reg odd s).e y b :=
    sum_congr rfl fun y _ => by rw [mul_comm, sg_block hx y a b]
  rw [e1, e2]
  abel

lemma par_total (a : Fin d) : (reg odd s).par a * total odd s x = total odd s x * (reg odd s).par a := by
  unfold total
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  rw [(reg odd s).par_e, smul_smul, ← mul_assoc, sg_comm odd a p, sg_block hx p r a, sg_comm odd r a, mul_assoc, sg_sq,
    mul_one]

lemma signM_comm : Commute (signM odd s) (both odd s x) := by
  refine ext_ent fun b a => ?_
  rw [ent_mul_both, ent_both_mul]
  simp only [ent_signM, Rep.twist, ite_mul, zero_mul, mul_ite, mul_zero, smul_ite, smul_zero, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true]
  have h1 : x b a • (reg odd s).par b = x b a • (reg odd s).par a := by
    by_cases h : x b a = 0
    · rw [h, zero_smul, zero_smul]
    · rw [reg_par, reg_par]; simp only [hx b a h]
  rw [h1, par_total s hx]

lemma centred_comm : Commute (centred odd s) (both odd s x) :=
  (exchM_comm s hx).sub_left ((Commute.one_left _).smul_left _)

/-- **The gate conserves the total charge.** -/
theorem gate_comm (u : ℝ) : Commute (gate odd s u).R (both odd s x) :=
  ((((Commute.one_left _).smul_left _).add_left ((centred_comm s hx).smul_left _)).mul_left (signM_comm s hx)).smul_left _

omit hx

/-! ### The number of odd particles -/

/-- The projection onto the odd colours. -/
def oddP (odd : Fin d → Prop) [DecidablePred odd] : Matrix (Fin d) (Fin d) ℂ := diagonal fun a => if odd a then 1 else 0

lemma block_oddP : Block odd (oddP odd) := fun a b h => by
  by_cases hab : a = b
  · rw [hab]
  · exact absurd (diagonal_apply_ne _ hab) h

lemma total_diagonal (f : Fin d → ℂ) : total odd s (diagonal f) = ∑ a, f a • (reg odd s).e a a := by
  unfold total
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_smul]) (by simp), diagonal_apply_eq]

lemma total_oddP : total odd s (oddP odd) = diagonal fun x => (x.1.2.card : ℂ) := by
  rw [oddP, total_diagonal]
  ext x y
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [Matrix.smul_apply, reg_e_self, diagonal_apply, cnt]
  split_ifs with h
  · have h1 : ∀ a, (if odd a then (1 : ℂ) else 0) • (((if odd a then (if a ∈ x.1.2 then 1 else 0) else x.1.1 a) : ℕ) : ℂ) =
        if a ∈ x.1.2 then 1 else 0 := fun a => by
      by_cases ha : odd a
      · simp only [ha, ite_true, one_smul]; split_ifs <;> simp
      · rw [ite_eq_right ha, zero_smul, ite_eq_right (fun h => ha (x.2.2.1 a h))]
    rw [sum_congr rfl fun a _ => h1 a, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  · simp

include hx in
/-- The charges commute with the number of odd particles. -/
lemma total_oddP_comm : Commute (total odd s (oddP odd)) (total odd s x) := by
  show _ * _ = _ * _
  rw [← sub_eq_zero, total_comm s hx]
  have h : oddP odd * x - x * oddP odd = 0 := by
    ext a b
    rw [Matrix.sub_apply, oddP, diagonal_mul, mul_diagonal, Matrix.zero_apply]
    by_cases h : x a b = 0
    · rw [h]; ring
    · simp only [hx a b h]; ring
  rw [h]
  simp [total]

/-- A matrix that commutes with the number of odd particles commutes with the parity. -/
lemma comm_par {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : Commute (total odd s (oddP odd)) A) (a : Fin d) :
    (reg odd s).par a * A = A * (reg odd s).par a := by
  have h := hA.eq
  rw [total_oddP] at h
  rw [reg_par]
  ext x y
  have h1 := congrFun (congrFun h x) y
  rw [diagonal_mul, mul_diagonal] at h1 ⊢
  by_cases h2 : A x y = 0
  · rw [h2, mul_zero, zero_mul]
  · have h3 : (x.1.2.card : ℂ) = y.1.2.card := by
      rw [mul_comm] at h1; exact mul_left_cancel₀ h2 h1
    have h4 : x.1.2.card = y.1.2.card := by exact_mod_cast h3
    rw [h4, mul_comm]

lemma ent_signM_mul (Y : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ) (b a : Fin d) :
    ent (signM odd s * Y) b a = (reg odd s).par b * ent Y b a := by
  rw [ent_mul]
  simp only [ent_signM, Rep.twist, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- The site trace is not changed by the parity factor. -/
lemma ptrS_sign {Y : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ} (hY : Commute (both odd s (oddP odd)) Y) :
    ptrS (signM odd s * Y * signM odd s) = ptrS Y := by
  rw [ptrS_eq_sum, ptrS_eq_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  have h2 : Commute (total odd s (oddP odd)) (ent Y a a) := by
    have h := congrArg (fun X => ent X a a) hY.eq
    simp only [ent_both_mul, ent_mul_both] at h
    have e1 : ∑ c, oddP odd a c • ent Y c a = oddP odd a a • ent Y a a :=
      sum_eq_single a (fun c _ hc => by rw [oddP, diagonal_apply_ne _ (Ne.symm hc), zero_smul]) (by simp)
    have e2 : ∑ c, oddP odd c a • ent Y a c = oddP odd a a • ent Y a a :=
      sum_eq_single a (fun c _ hc => by rw [oddP, diagonal_apply_ne _ hc, zero_smul]) (by simp)
    rw [e1, e2] at h
    exact add_right_cancel h
  rw [ent_mul_signM, ent_signM_mul, comm_par s h2, mul_assoc, (reg odd s).par_sq, mul_one]

/-- The site trace of `B` is a function of the number of odd particles. -/
lemma sum_exchM : ∑ a, ent (exchM odd s) a a = (s : ℂ) • 1 - (2 : ℂ) • total odd s (oddP odd) := by
  have h1 : ∀ a, ent (exchM odd s) a a = (reg odd s).e a a - (2 : ℂ) • ((if odd a then (1 : ℂ) else 0) • (reg odd s).e a a) :=
    fun a => by
      rw [ent_exchM, sg]
      by_cases h : odd a
      · simp only [h, and_self, ite_true]; module
      · simp [h]
  rw [sum_congr rfl fun a _ => h1 a, sum_sub_distrib, reg_sum, ← smul_sum, oddP, total_diagonal]

variable {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : Commute (total odd s (oddP odd)) A)

include hA

lemma ptrS_centred_comm : Commute (ptrS (centred odd s)) A := by
  rw [ptrS_eq_sum]
  have h : ∑ a, ent (centred odd s) a a = (s : ℂ) • 1 - (2 : ℂ) • total odd s (oddP odd) - ∑ _a : Fin d, ((s - 1 : ℂ) / 2) • 1 := by
    rw [← sum_exchM, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [centred, ent_sub, ent_smul, ent_one, ite_eq_left rfl]
  rw [h]
  refine Commute.smul_left (Commute.sub_left (Commute.sub_left ((Commute.one_left _).smul_left _) (hA.smul_left _)) ?_) _
  exact Commute.sum_left _ _ _ fun a _ => (Commute.one_left _).smul_left _

lemma aux_both : Commute (both odd s (oddP odd)) (auxHom (Sec odd s) (Fin d) A) := by
  refine Commute.add_left ?_ (aux_site_comm _ _).symm
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, hA.eq]

lemma signM_aux : signM odd s * auxHom (Sec odd s) (Fin d) A = auxHom (Sec odd s) (Fin d) A * signM odd s := by
  refine ext_ent fun b a => ?_
  rw [ent_mul_signM, ent_signM_mul, ent_aux]
  split_ifs with h
  · rw [h, comm_par s hA]
  · rw [mul_zero, zero_mul]

lemma aux_centred_trace : ptrS (auxHom (Sec odd s) (Fin d) A * centred odd s) =
    ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A) := by
  rw [aux_mul_ptrS, ptrS_mul_aux, (ptrS_centred_comm s hA).eq]

/-- The channel of the gate: the part which is linear in `u` vanishes. -/
lemma ptrS_lax [NeZero d] (u : ℝ) : ptrS ((lax odd s u)ᴴ * auxHom (Sec odd s) (Fin d) A * lax odd s u) =
    ((u : ℂ) ^ 2) • A + ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s) := by
  have h : (lax odd s u)ᴴ * auxHom (Sec odd s) (Fin d) A * lax odd s u =
      ((u : ℂ) ^ 2) • auxHom (Sec odd s) (Fin d) A +
        (Complex.I * u) • (auxHom (Sec odd s) (Fin d) A * centred odd s - centred odd s * auxHom (Sec odd s) (Fin d) A)
        + centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s := by
    rw [lax_star, lax]
    simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul, Complex.I_mul_I]
    module
  rw [h, ptrS_add, ptrS_add, ptrS_smul, ptrS_smul, ptrS_sub, aux_centred_trace s hA, sub_self, smul_zero, add_zero,
    ptrS_auxHom]

lemma ptrS_lax' [NeZero d] (u : ℝ) : ptrS (lax odd s u * auxHom (Sec odd s) (Fin d) A * (lax odd s u)ᴴ) =
    ((u : ℂ) ^ 2) • A + ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s) := by
  have h : lax odd s u * auxHom (Sec odd s) (Fin d) A * (lax odd s u)ᴴ =
      ((u : ℂ) ^ 2) • auxHom (Sec odd s) (Fin d) A -
        (Complex.I * u) • (auxHom (Sec odd s) (Fin d) A * centred odd s - centred odd s * auxHom (Sec odd s) (Fin d) A)
        + centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s := by
    rw [lax_star, lax]
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, Complex.I_mul_I]
    module
  rw [h, ptrS_add, ptrS_sub, ptrS_smul, ptrS_smul, ptrS_sub, aux_centred_trace s hA, sub_self, smul_zero, sub_zero,
    ptrS_auxHom]

/-- **The channel of the graded row** on the matrices which commute with the number of odd particles. -/
theorem channel_eq [NeZero d] (u : ℝ) : (gate odd s u).channel A = (((wt s u)⁻¹ : ℝ) : ℂ) • (((u : ℂ) ^ 2) • A +
    ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s)) := by
  have h1 : Commute (both odd s (oddP odd)) (lax odd s u) :=
    (((Commute.one_left _).smul_left _).add_left ((centred_comm s block_oddP).smul_left _)).symm
  have h2 : Commute (both odd s (oddP odd)) ((lax odd s u)ᴴ) := by
    rw [lax_star]
    exact (((Commute.one_left _).smul_left _).sub_left ((centred_comm s block_oddP).smul_left _)).symm
  unfold Gate.channel Gate.Phi
  rw [map_one, one_mul, mul_one, gate_star, gate_R, smul_mul_assoc, smul_mul_smul_comm, nc_sq, ptrS_smul, ← ptrS_lax s hA,
    ← ptrS_sign s ((h2.mul_right (aux_both s hA)).mul_right h1)]
  simp only [mul_assoc]

/-- The channel with the gate and its adjoint exchanged is the same. -/
theorem channel_adj [NeZero d] (u : ℝ) :
    ptrS ((gate odd s u).R * auxHom (Sec odd s) (Fin d) A * ((gate odd s u).R)ᴴ) = (gate odd s u).channel A := by
  have h : lax odd s u * signM odd s * auxHom (Sec odd s) (Fin d) A * (signM odd s * (lax odd s u)ᴴ) =
      lax odd s u * auxHom (Sec odd s) (Fin d) A * (lax odd s u)ᴴ := by
    rw [mul_assoc (lax odd s u) (signM odd s), signM_aux s hA, ← mul_assoc (lax odd s u), mul_assoc _ (signM odd s),
      ← mul_assoc (signM odd s), signM_sq, one_mul]
  rw [channel_eq s hA, ← ptrS_lax' s hA, gate_star, gate_R, smul_mul_assoc, smul_mul_smul_comm, nc_sq, ptrS_smul, h]

omit hA

/-! ### The overlaps -/

variable [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (hq : Block odd q)

include hq

/-- The site trace of the charge after the gate. -/
lemma ptrS_charge (h0 : trace q = 0) (u : ℝ) :
    ptrS ((gate odd s u).R * siteHom (Sec odd s) (Fin d) q * ((gate odd s u).R)ᴴ) =
      total odd s q - (gate odd s u).channel (total odd s q) := by
  have hQ := total_oddP_comm s hq
  have h1 : (gate odd s u).R * both odd s q * ((gate odd s u).R)ᴴ = both odd s q := by
    rw [(gate_comm s hq u).eq, mul_assoc, (gate odd s u).unit_right, mul_one]
  have h2 : (gate odd s u).R * siteHom (Sec odd s) (Fin d) q * ((gate odd s u).R)ᴴ = both odd s q -
      (gate odd s u).R * auxHom (Sec odd s) (Fin d) (total odd s q) * ((gate odd s u).R)ᴴ := by
    rw [eq_sub_iff_add_eq, ← add_mul, ← mul_add, add_comm (siteHom (Sec odd s) (Fin d) q), ← both, h1]
  rw [h2, ptrS_sub, channel_adj s hQ, both, ptrS_add, ptrS_auxHom, ptrS_siteHom, h0, mul_zero, zero_smul, add_zero]

include hA

variable [Nonempty (Sec odd s)]

/-- `τ_A τ_V((1 ⊗ q) R^* A R) = τ_A((Q - E(Q)) A)`. -/
lemma tauA_charge (h0 : trace q = 0) (u : ℝ) :
    Gate.tauA (ptrS (siteHom (Sec odd s) (Fin d) q * (((gate odd s u).R)ᴴ * auxHom (Sec odd s) (Fin d) A * (gate odd s u).R)))
      = Gate.tauA ((total odd s q - (gate odd s u).channel (total odd s q)) * A) := by
  rw [← ptrS_charge s hq h0, ← ptrS_mul_aux]
  unfold Gate.tauA
  rw [trace_ptrS, trace_ptrS]
  congr 2
  rw [← mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

/-- The overlap of the row with the charge. -/
theorem charge_pairing (hH : qᴴ = q) (h0 : trace q = 0) (u : ℝ) :
    ((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * (gate odd s u).Tb A 1) =
      Gate.tauA ((total odd s q - (gate odd s u).channel (total odd s q)) * A) := by
  rw [Gate.tauA_Phi_eq, hH, ← tauA_charge s hA hq h0]
  unfold Gate.Phi
  rw [map_one, mul_one]

/-- The overlap of the row with the current is a multiple of the overlap with the charge. -/
theorem current_pairing (hH : qᴴ = q) (h0 : trace q = 0) (u : ℝ) :
    ((d : ℂ) ^ 2)⁻¹ * trace (((bond odd).jcur2 q)ᴴ * (gate odd s u).Tb A 1) =
      ((2 * u / wt s u : ℝ) : ℂ) * Gate.tauA ((total odd s q - (gate odd s u).channel (total odd s q)) * A) := by
  obtain ⟨S, hS⟩ : ∃ S, S = signM odd s := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = centred odd s := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = auxHom (Sec odd s) (Fin d) A := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = siteHom (Sec odd s) (Fin d) q := ⟨_, rfl⟩
  have hSA : S * A₁ = A₁ * S := by rw [hS, hA₁]; exact signM_aux s hA
  have hSS : S * S = 1 := by rw [hS]; exact signM_sq odd s
  have hqA : A₁ * q₁ = q₁ * A₁ := by rw [hA₁, hq₁]; exact aux_site_comm _ _
  have hQ := total_oddP_comm s hq
  have hSq : S * q₁ = q₁ * S := by
    have h1 := (signM_comm s hq).eq
    rw [both, mul_add, add_mul, signM_aux s hQ, add_right_inj] at h1
    rw [hS, hq₁]; exact h1
  have e1 : (gateD odd s u)ᴴ * A₁ * (gate odd s u).R + ((gate odd s u).R)ᴴ * A₁ * gateD odd s u =
      (((wt s u)⁻¹ : ℝ) : ℂ) • (S * ((2 * u : ℂ) • A₁ + Complex.I • (A₁ * Z - Z * A₁)) * S) -
        ((2 * u / wt s u : ℝ) : ℂ) • (((gate odd s u).R)ᴴ * A₁ * (gate odd s u).R) := by
    have h1 : (gateD odd s u)ᴴ = nc s u • S - ((u * (wt s u)⁻¹ : ℝ) : ℂ) • ((gate odd s u).R)ᴴ := by
      rw [gateD, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, nc_star, signM_star, hS,
        show star ((u * (wt s u)⁻¹ : ℝ) : ℂ) = _ from Complex.conj_ofReal _]
    have h2 : S * A₁ * (gate odd s u).R = nc s u • (S * (A₁ * lax odd s u) * S) := by
      rw [gate_R, mul_smul_comm, hS]; simp only [mul_assoc]
    have h3 : ((gate odd s u).R)ᴴ * A₁ * S = nc s u • (S * ((lax odd s u)ᴴ * A₁) * S) := by
      rw [gate_star, smul_mul_assoc, smul_mul_assoc, hS]; simp only [mul_assoc]
    have h4 : A₁ * lax odd s u + (lax odd s u)ᴴ * A₁ = (2 * u : ℂ) • A₁ + Complex.I • (A₁ * Z - Z * A₁) := by
      rw [lax_star, lax, hZ, mul_add, sub_mul, mul_smul_one, smul_one_mul, mul_smul_comm, smul_mul_assoc]
      module
    have h5 : (gateD odd s u)ᴴ * A₁ * (gate odd s u).R + ((gate odd s u).R)ᴴ * A₁ * gateD odd s u =
        nc s u • (S * A₁ * (gate odd s u).R + ((gate odd s u).R)ᴴ * A₁ * S) -
          (2 * ((u * (wt s u)⁻¹ : ℝ) : ℂ)) • (((gate odd s u).R)ᴴ * A₁ * (gate odd s u).R) := by
      rw [h1, gateD, ← hS]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      module
    rw [h5, h2, h3, ← smul_add, ← add_mul, ← mul_add, h4, smul_smul, nc_sq]
    congr 2
    push_cast
    ring
  have e2 : trace (q₁ * (S * ((2 * u : ℂ) • A₁ + Complex.I • (A₁ * Z - Z * A₁)) * S)) = 0 := by
    have h1 : trace (q₁ * (S * ((2 * u : ℂ) • A₁ + Complex.I • (A₁ * Z - Z * A₁)) * S)) =
        trace (q₁ * ((2 * u : ℂ) • A₁ + Complex.I • (A₁ * Z - Z * A₁))) := by
      rw [← mul_assoc, ← mul_assoc, ← hSq, trace_mul_comm, ← mul_assoc, ← mul_assoc, hSS, one_mul]
    have h2 : trace (q₁ * (A₁ * Z - Z * A₁)) = 0 := by
      rw [mul_sub, trace_sub, ← mul_assoc, ← hqA, mul_assoc, trace_mul_comm A₁, mul_assoc, sub_self]
    have h3 : trace (q₁ * A₁) = 0 := by
      rw [← hqA, hA₁, hq₁, auxHom_apply, siteHom_apply, ← Matrix.mul_kronecker_mul, trace_kronecker, one_mul, h0, mul_zero]
    rw [h1, mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul, h2, h3, smul_zero, smul_zero,
      add_zero]
  rw [Gate.current_pairing (gate odd s u) (bond odd) (drift odd s u) hH, ← tauA_charge s hA hq h0, ← hA₁, ← hq₁, e1, mul_sub,
    ptrS_sub, mul_smul_comm, mul_smul_comm, ptrS_smul, ptrS_smul, Gate.tauA_sub, Gate.tauA_smul, Gate.tauA_smul]
  have e3 : Gate.tauA (ptrS (q₁ * (S * ((2 * u : ℂ) • A₁ + Complex.I • (A₁ * Z - Z * A₁)) * S))) = 0 := by
    unfold Gate.tauA
    rw [trace_ptrS, e2, mul_zero, mul_zero]
  rw [e3]
  push_cast
  ring

end Kpz.Graded
