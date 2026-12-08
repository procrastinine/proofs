import Kpz.Defs
import Kpz.Lax.AuxRep

/-!
# The Lax operator and the one-site formulas (sec:lax)

Throughout, `L : GlRel A d s` are the auxiliary generators and `U : MU A (Fin d)` the matrix
units of one site, acting trivially on each other (`CommU`). Then (eq:X, eq:R)

* `X = Σ_ab G_ab ⊗ e_ba = U.blk (fun x y => G_yx)`, `Z = X - (s-1)/2`, `W_0 = (s+1)²/4`;
* `R(u) = (u + iZ)/√W`, `W = u² + W_0` (`Kpz.Wu s u`).

Proved here: lem:lax-algebra (i) (`X² = (s-1)X + s`, `Z² = W_0`, `R(u)` unitary, `R^* = -R` at
`u = 0`) and (iii); lem:onesite (i), (ii), (iii).
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset Complex

namespace Kpz.Lax

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s) (U : MU A (Fin d))

/-- The auxiliary generators act trivially on the site of `U`. -/
def CommU : Prop := ∀ a b, U.Comm (L.g a b)

/-- `X = Σ_ab G_ab ⊗ e_ba` (eq:X). -/
def Xop : A := U.blk (fun x y => L.g y x)

/-- `Z = X - (s-1)/2` (eq:X). -/
def Zop : A := Xop L U - (((s : ℂ) - 1) / 2) • (1 : A)

/-- `W_0 = (s+1)²/4` (eq:X); `Kpz.Wu s u = u² + W_0` is `W` (eq:R). -/
def W0 (s : ℕ) : ℝ := ((s : ℝ) + 1) ^ 2 / 4

lemma Wu_eq (s : ℕ) (u : ℝ) : Kpz.Wu s u = u ^ 2 + W0 s := rfl

lemma W0_pos (s : ℕ) : 0 < W0 s := by unfold W0; positivity

lemma Wu_pos (s : ℕ) (u : ℝ) : 0 < Kpz.Wu s u := by
  rw [Wu_eq]; have := W0_pos s; positivity

/-- The Lax operator `R(u) = (u + iZ)/√W` (eq:R). -/
def Rop (u : ℝ) : A :=
  (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) • ((u : ℂ) • (1 : A) + Complex.I • Zop L U)

variable {L U}

lemma commF_gT (hc : CommU L U) : U.CommF (fun x y => L.g y x) := fun x y => hc y x

/-- lem:lax-algebra(i): `X² = (s-1)X + s`. -/
lemma X_mul_X (hc : CommU L U) :
    Xop L U * Xop L U = ((s : ℂ) - 1) • Xop L U + (s : ℂ) • (1 : A) := by
  unfold Xop
  rw [U.blk_mul (commF_gT hc)]
  have h : (fun x z => ∑ y, L.g y x * L.g z y)
      = ((s : ℂ) - 1) • (fun x y : Fin d => L.g y x)
        + (fun x y : Fin d => if x = y then (s : ℂ) • (1 : A) else 0) := by
    funext x z; simp only [Pi.add_apply, Pi.smul_apply]; exact L.sum_g_g x z
  rw [h, U.blk_add, U.blk_smul, U.blk_diag]

/-- `Z² = W_0` (lem:lax-algebra(i)). -/
lemma Z_mul_Z (hc : CommU L U) : Zop L U * Zop L U = ((W0 s : ℝ) : ℂ) • (1 : A) := by
  unfold Zop
  have hX := X_mul_X hc
  have : (Xop L U - (((s : ℂ) - 1) / 2) • (1 : A)) * (Xop L U - (((s : ℂ) - 1) / 2) • (1 : A))
      = Xop L U * Xop L U - ((s : ℂ) - 1) • Xop L U + ((((s : ℂ) - 1) / 2) ^ 2) • (1 : A) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    module
  rw [this, hX]
  unfold W0
  push_cast
  module

/-- `[Z, M] = [X, M]`. -/
lemma Z_comm (M : A) : Zop L U * M - M * Zop L U = Xop L U * M - M * Xop L U := by
  unfold Zop
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

/-- `Z N Z = W_0 N - ½ [Z,[Z,N]]` (proof of lem:onesite(i)). -/
lemma ZNZ (hc : CommU L U) (N : A) :
    Zop L U * N * Zop L U = ((W0 s : ℝ) : ℂ) • N
      - (2 : ℂ)⁻¹ • (Zop L U * (Zop L U * N - N * Zop L U) - (Zop L U * N - N * Zop L U) * Zop L U) := by
  have hZ := Z_mul_Z hc
  have e : Zop L U * (Zop L U * N - N * Zop L U) - (Zop L U * N - N * Zop L U) * Zop L U
      = (Zop L U * Zop L U) * N + N * (Zop L U * Zop L U) - (2 : ℂ) • (Zop L U * N * Zop L U) := by
    rw [two_smul]; noncomm_ring
  rw [e, hZ, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  module

/-- `[X, M] = blk [G_yx, M]` for `M` trivial on the site. -/
lemma X_comm_eq {M : A} (hM : U.Comm M) :
    Xop L U * M - M * Xop L U = U.blk (fun x y => L.g y x * M - M * L.g y x) := by
  unfold Xop
  rw [U.blk_mul_right hM, U.mul_blk, ← U.blk_sub]
  rfl

lemma comm_N (hc : CommU L U) {M : A} (hM : U.Comm M) (x y : Fin d) :
    U.Comm (L.g y x * M - M * L.g y x) :=
  U.comm_sub (U.comm_mul (hc y x) hM) (U.comm_mul hM (hc y x))

lemma commF_N (hc : CommU L U) {M : A} (hM : U.Comm M) :
    U.CommF (fun x y => L.g y x * M - M * L.g y x) := fun x y => comm_N hc hM x y

/-- `ptr [X,[X,M]] = (2/d) 𝒞 M` for `M` trivial on the site (proof of lem:onesite(i)). -/
lemma ptr_XXM [NeZero d] (hc : CommU L U) {M : A} (hM : U.Comm M) :
    U.ptr (Xop L U * (Xop L U * M - M * Xop L U) - (Xop L U * M - M * Xop L U) * Xop L U)
      = ((d : ℂ))⁻¹ • (2 : ℂ) • L.cas M := by
  rw [X_comm_eq hM]
  have h1 : Xop L U * U.blk (fun x y => L.g y x * M - M * L.g y x)
      = U.blk (fun x z => ∑ y, L.g y x * (L.g z y * M - M * L.g z y)) := by
    unfold Xop; rw [U.blk_mul (commF_N hc hM)]
  have h2 : U.blk (fun x y => L.g y x * M - M * L.g y x) * Xop L U
      = U.blk (fun x z => ∑ y, (L.g y x * M - M * L.g y x) * L.g z y) := by
    unfold Xop; rw [U.blk_mul (commF_gT hc)]
  rw [h1, h2, ← U.blk_sub]
  have hcF : U.CommF ((fun x z => ∑ y, L.g y x * (L.g z y * M - M * L.g z y)) -
      (fun x z => ∑ y, (L.g y x * M - M * L.g y x) * L.g z y)) := by
    intro x z
    simp only [Pi.sub_apply]
    apply U.comm_sub
    · exact U.comm_sum _ (fun y _ => U.comm_mul (hc y x) (comm_N hc hM y z))
    · exact U.comm_sum _ (fun y _ => U.comm_mul (comm_N hc hM x y) (hc z y))
  rw [U.ptr_blk hcF, Fintype.card_fin]
  congr 1
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  unfold GlRel.cas
  rw [smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]
  simp only [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- lem:onesite(i): `τ_site(R^*(M⊗1)R) = M - 𝒞M/(dW_0)` at `u = 0`, for `M` trivial on the site
(stated with `R^* = -R`, see `star_R0` below, as `-R (M ⊗ 1) R`). The more precise identity
`R^*(M⊗1)R = M ⊗ 1 - [X,[X,M⊗1]]/(2W_0)` is `R0_conj`. -/
lemma ZMZ_eq (hc : CommU L U) (M : A) :
    (((W0 s : ℝ) : ℂ))⁻¹ • (Zop L U * M * Zop L U) = M
      - ((2 : ℂ) * ((W0 s : ℝ) : ℂ))⁻¹ •
        (Xop L U * (Xop L U * M - M * Xop L U) - (Xop L U * M - M * Xop L U) * Xop L U) := by
  rw [ZNZ hc M, Z_comm M, Z_comm (Xop L U * M - M * Xop L U)]
  have hW : ((W0 s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (W0_pos s).ne'
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hW, one_smul, smul_smul]
  congr 2
  rw [mul_inv]; ring

lemma ptr_ZMZ [NeZero d] (hc : CommU L U) {M : A} (hM : U.Comm M) :
    U.ptr ((((W0 s : ℝ) : ℂ))⁻¹ • (Zop L U * M * Zop L U))
      = M - (((d : ℂ)) * ((W0 s : ℝ) : ℂ))⁻¹ • L.cas M := by
  rw [ZMZ_eq hc, U.ptr_sub, U.ptr_smul, ptr_XXM hc hM, U.ptr_of_comm hM]
  congr 1
  have hW : ((W0 s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (W0_pos s).ne'
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  rw [smul_smul, smul_smul]
  congr 1
  field_simp <;> ring

/-- `Q(Y)` acts trivially on the site. -/
lemma commU_Q (hc : CommU L U) (Y : Matrix (Fin d) (Fin d) ℂ) : U.Comm (L.Q Y) :=
  U.comm_sum _ (fun a _ => U.comm_sum _ (fun b _ => U.comm_smul _ (hc a b)))

/-- The site operator `1 ⊗ Y`. -/
def siteOp (U : MU A (Fin d)) (Y : Matrix (Fin d) (Fin d) ℂ) : A :=
  U.blk (fun x y => Y x y • (1 : A))

lemma commF_scalar (Y : Matrix (Fin d) (Fin d) ℂ) : U.CommF (fun x y => Y x y • (1 : A)) :=
  fun _ _ => U.comm_smul _ U.comm_one

/-- `[G_ab, Q(Y)] = Q([e_ab, Y])`-type formula used below. -/
lemma g_comm_Q (a b : Fin d) (Y : Matrix (Fin d) (Fin d) ℂ) :
    L.g a b * L.Q Y - L.Q Y * L.g a b = ∑ c, Y b c • L.g a c - ∑ c, Y c a • L.g c b := by
  unfold GlRel.Q
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have : ∀ c, L.g a b * ∑ e, Y c e • L.g c e - (∑ e, Y c e • L.g c e) * L.g a b
      = ∑ e, Y c e • ((if b = c then L.g a e else 0) - (if e = a then L.g c b else 0)) := by
    intro c
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, L.comm]
  simp_rw [this, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  · apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_eq_single a]
    · simp
    · intro e _ he; simp [he]
    · simp

/-- lem:lax-algebra(iii): `[X, Q(Y) ⊗ 1 + 1 ⊗ Y] = 0`. -/
lemma X_comm_Q_add_site (hc : CommU L U) (Y : Matrix (Fin d) (Fin d) ℂ) :
    Xop L U * (L.Q Y + siteOp U Y) = (L.Q Y + siteOp U Y) * Xop L U := by
  rw [← sub_eq_zero, mul_add, add_mul]
  have e : Xop L U * L.Q Y + Xop L U * siteOp U Y - (L.Q Y * Xop L U + siteOp U Y * Xop L U)
      = (Xop L U * L.Q Y - L.Q Y * Xop L U) + (Xop L U * siteOp U Y - siteOp U Y * Xop L U) := by
    abel
  rw [e, X_comm_eq (commU_Q hc Y)]
  unfold Xop siteOp
  rw [U.blk_mul (commF_scalar Y), U.blk_mul (commF_gT hc), ← U.blk_sub, ← U.blk_add]
  have : ((fun x y => L.g y x * L.Q Y - L.Q Y * L.g y x) +
      ((fun x z => ∑ y, L.g y x * (Y y z • (1 : A))) - fun x z => ∑ y, Y x y • (1 : A) * L.g z y))
      = fun _ _ => 0 := by
    funext x z
    simp only [Pi.add_apply, Pi.sub_apply, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    rw [g_comm_Q]
    abel
  rw [this]
  unfold MU.blk; simp

/-! ### Star structure: unitarity of `R(u)` -/

section Star

variable [StarRing A] [StarModule ℂ A]

/-- `G_ab^* = G_ba` (sec:lax). -/
def StarG (L : GlRel A d s) : Prop := ∀ a b, star (L.g a b) = L.g b a

/-- The site units are star-closed. -/
def StarU (U : MU A (Fin d)) : Prop := ∀ a b, star (U.E a b) = U.E b a

lemma star_comm {M : A} (hU : StarU U) (hM : U.Comm M) : U.Comm (star M) := by
  intro a b
  have h2 := congrArg star (hM b a)
  rw [StarMul.star_mul, StarMul.star_mul, hU] at h2
  exact h2.symm

lemma star_blk (hU : StarU U) {F : Fin d → Fin d → A} (hF : U.CommF F) :
    star (U.blk F) = U.blk (fun x y => star (F y x)) := by
  unfold MU.blk
  simp only [star_sum, StarMul.star_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [hU y x]
  exact (star_comm hU (hF y x) x y).symm

lemma star_X (hg : StarG L) (hU : StarU U) (hc : CommU L U) : star (Xop L U) = Xop L U := by
  unfold Xop
  rw [star_blk hU (commF_gT hc)]
  congr 1; funext x y; exact hg x y

lemma star_Z (hg : StarG L) (hU : StarU U) (hc : CommU L U) : star (Zop L U) = Zop L U := by
  unfold Zop
  rw [star_sub, star_X hg hU hc, star_smul, star_one]
  have : star (((s : ℂ) - 1) / 2) = ((s : ℂ) - 1) / 2 := by apply Complex.ext <;> simp
  rw [this]

lemma lin_mul_lin (a b a' b' : ℂ) (Z : A) :
    (a • (1 : A) + b • Z) * (a' • (1 : A) + b' • Z)
      = (a * a') • (1 : A) + (a * b' + b * a') • Z + (b * b') • (Z * Z) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
  module

lemma star_R (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ) :
    star (Rop L U u) = (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ)
      • ((u : ℂ) • (1 : A) + (-Complex.I) • Zop L U) := by
  unfold Rop
  rw [star_smul, star_add, star_smul, star_smul, star_one, star_Z hg hU hc]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]

lemma coef_W (u : ℝ) :
    (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ)
      * ((u : ℂ) * u + ((W0 s : ℝ) : ℂ)) = 1 := by
  have hW := Wu_pos s u
  have : ((u : ℂ) * u + ((W0 s : ℝ) : ℂ)) = ((Kpz.Wu s u : ℝ) : ℂ) := by
    rw [Wu_eq]; push_cast; ring
  rw [this, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_eq_one, ← mul_inv,
    Real.mul_self_sqrt hW.le, inv_mul_cancel₀ hW.ne']

/-- lem:lax-algebra(i): `R(u)` is unitary. -/
lemma star_R_mul_R (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ) :
    star (Rop L U u) * Rop L U u = 1 := by
  rw [star_R hg hU hc]
  unfold Rop
  rw [smul_mul_smul_comm, lin_mul_lin, Z_mul_Z hc]
  have h1 : (u : ℂ) * Complex.I + -Complex.I * u = 0 := by ring
  have h2 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h1, h2, zero_smul, add_zero, one_smul, ← add_smul, smul_smul, coef_W, one_smul]

lemma R_mul_star_R (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ) :
    Rop L U u * star (Rop L U u) = 1 := by
  rw [star_R hg hU hc]
  unfold Rop
  rw [smul_mul_smul_comm, lin_mul_lin, Z_mul_Z hc]
  have h1 : (u : ℂ) * -Complex.I + Complex.I * u = 0 := by ring
  have h2 : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [h1, h2, zero_smul, add_zero, one_smul, ← add_smul, smul_smul, coef_W, one_smul]

/-- At `u = 0`: `R = iZ/√W_0` and `R^* = -R` (lem:lax-algebra(i)). -/
lemma R0_eq : Rop L U 0 = (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop L U) := by
  unfold Rop
  rw [Wu_eq]
  simp

lemma star_R0 (hg : StarG L) (hU : StarU U) (hc : CommU L U) :
    star (Rop L U 0) = -Rop L U 0 := by
  rw [star_R hg hU hc, R0_eq]
  rw [Wu_eq]
  simp

/-- lem:onesite(i), precise form: `R^*(M⊗1)R = M⊗1 - [X,[X,M⊗1]]/(2W_0)` at `u = 0`. -/
lemma R0_conj (hg : StarG L) (hU : StarU U) (hc : CommU L U) (M : A) :
    star (Rop L U 0) * M * Rop L U 0 = M
      - ((2 : ℂ) * ((W0 s : ℝ) : ℂ))⁻¹ •
        (Xop L U * (Xop L U * M - M * Xop L U) - (Xop L U * M - M * Xop L U) * Xop L U) := by
  rw [← ZMZ_eq hc, star_R0 hg hU hc, R0_eq, smul_smul, neg_mul, neg_mul, smul_mul_assoc,
    smul_mul_smul_comm, ← neg_smul]
  congr 1
  have hW := W0_pos s
  have h3 : (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ)
      = (((W0 s : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt hW.le]
  calc _ = (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ)
        * -(Complex.I * Complex.I) := by ring
    _ = _ := by rw [h3, Complex.I_mul_I]; ring

/-- lem:onesite(i): `τ_site(R^*(M⊗1)R) = M - 𝒞M/(dW_0)` at `u = 0`. -/
lemma onesite_i [NeZero d] (hg : StarG L) (hU : StarU U) (hc : CommU L U) {M : A}
    (hM : U.Comm M) :
    U.ptr (star (Rop L U 0) * M * Rop L U 0)
      = M - (((d : ℂ)) * ((W0 s : ℝ) : ℂ))⁻¹ • L.cas M := by
  rw [R0_conj hg hU hc, ← ZMZ_eq hc]
  exact ptr_ZMZ hc hM

/-! ### General `u`: lem:onesite (ii), (iii) -/

lemma cW (u : ℝ) : (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ)
    = (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ := by
  have hW := Wu_pos s u
  rw [← Complex.ofReal_mul, ← Complex.ofReal_inv]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt hW.le]

lemma Wc_eq (u : ℝ) : ((Kpz.Wu s u : ℝ) : ℂ) = (u : ℂ) * u + ((W0 s : ℝ) : ℂ) := by
  rw [Wu_eq]; push_cast; ring

/-- `R(u)^* N R(u) = (u²N + iu[N,Z] + ZNZ)/W`. -/
lemma conj_R (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ) (N : A) :
    star (Rop L U u) * N * Rop L U u = (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ •
      (((u : ℂ) * u) • N + ((u : ℂ) * Complex.I) • (N * Zop L U - Zop L U * N)
        + Zop L U * N * Zop L U) := by
  rw [star_R hg hU hc, ← cW]
  unfold Rop
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_add,
    smul_smul, mul_assoc, smul_sub, mul_sub]
  match_scalars <;> (ring_nf; try (simp only [Complex.I_sq]; ring))

/-- `R(u) N R(u)^* = (u²N - iu[N,Z] + ZNZ)/W`. -/
lemma conj_R' (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ) (N : A) :
    Rop L U u * N * star (Rop L U u) = (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ •
      (((u : ℂ) * u) • N - ((u : ℂ) * Complex.I) • (N * Zop L U - Zop L U * N)
        + Zop L U * N * Zop L U) := by
  rw [star_R hg hU hc, ← cW]
  unfold Rop
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_add,
    smul_smul, mul_assoc, smul_sub, mul_sub]
  match_scalars <;> (ring_nf; try (simp only [Complex.I_sq]; ring))

end Star

lemma ptr_X [NeZero d] (hc : CommU L U) : U.ptr (Xop L U) = ((s : ℂ) / d) • (1 : A) := by
  unfold Xop
  rw [U.ptr_blk (commF_gT hc), Fintype.card_fin]
  simp only [L.tr, smul_smul, div_eq_inv_mul]

lemma ptr_Z [NeZero d] (hc : CommU L U) :
    U.ptr (Zop L U) = ((s : ℂ) / d - ((s : ℂ) - 1) / 2) • (1 : A) := by
  unfold Zop
  rw [U.ptr_sub, ptr_X hc, U.ptr_smul, U.ptr_of_comm U.comm_one, sub_smul]

lemma ptr_comm_Z [NeZero d] (hc : CommU L U) {M : A} (hM : U.Comm M) :
    U.ptr (M * Zop L U - Zop L U * M) = 0 := by
  rw [U.ptr_sub, U.ptr_mul_left hM, U.ptr_mul_right hM, ptr_Z hc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, sub_self]

lemma ptr_ZMZ' [NeZero d] (hc : CommU L U) {M : A} (hM : U.Comm M) :
    U.ptr (Zop L U * M * Zop L U) = ((W0 s : ℝ) : ℂ) • M - ((d : ℂ))⁻¹ • L.cas M := by
  have h := ptr_ZMZ hc hM
  rw [U.ptr_smul] at h
  have hW : ((W0 s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (W0_pos s).ne'
  calc U.ptr (Zop L U * M * Zop L U)
      = ((W0 s : ℝ) : ℂ) • ((((W0 s : ℝ) : ℂ))⁻¹ • U.ptr (Zop L U * M * Zop L U)) := by
        rw [smul_smul, mul_inv_cancel₀ hW, one_smul]
    _ = _ := by
        rw [h, smul_sub, smul_smul]
        congr 2
        rw [mul_inv, ← mul_assoc, mul_comm _ ((d : ℂ))⁻¹, mul_assoc, mul_inv_cancel₀ hW, mul_one]

lemma ptr_site [NeZero d] (Y : Matrix (Fin d) (Fin d) ℂ) :
    U.ptr (siteOp U Y) = (((d : ℂ))⁻¹ * trace Y) • (1 : A) := by
  unfold siteOp
  rw [U.ptr_blk (commF_scalar Y), Fintype.card_fin, ← Finset.sum_smul, smul_smul]
  rfl

lemma Z_comm_Q_add_site (hc : CommU L U) (Y : Matrix (Fin d) (Fin d) ℂ) :
    Zop L U * (L.Q Y + siteOp U Y) = (L.Q Y + siteOp U Y) * Zop L U := by
  unfold Zop
  rw [sub_mul, mul_sub, X_comm_Q_add_site hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

section Star

variable [StarRing A] [StarModule ℂ A]

/-- lem:onesite(ii): `τ_site(R(u)^*(Q(Y)⊗1)R(u)) = (1 - 1/W) Q(Y)` for traceless `Y`. -/
theorem onesite_ii [NeZero d] (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    U.ptr (star (Rop L U u) * L.Q Y * Rop L U u)
      = (1 - (((Kpz.Wu s u : ℝ) : ℂ))⁻¹) • L.Q Y := by
  have hQ := commU_Q hc Y
  rw [conj_R hg hU hc, U.ptr_smul, U.ptr_add, U.ptr_add, U.ptr_smul, U.ptr_smul, ptr_comm_Z hc hQ,
    ptr_ZMZ' hc hQ, L.cas_Q Y hY, U.ptr_of_comm hQ]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hW : ((Kpz.Wu s u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Wu_pos s u).ne'
  rw [smul_zero, add_zero, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [show (1 - (((Kpz.Wu s u : ℝ) : ℂ))⁻¹)
      = (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ * ((u : ℂ) * u + ((W0 s : ℝ) : ℂ) - 1) by
    rw [← Wc_eq, mul_sub, inv_mul_cancel₀ hW, mul_one]]
  module

lemma ptr_site_pieces [NeZero d] (hc : CommU L U) (Y : Matrix (Fin d) (Fin d) ℂ)
    (hY : trace Y = 0) :
    U.ptr (siteOp U Y) = 0 ∧ U.ptr (siteOp U Y * Zop L U - Zop L U * siteOp U Y) = 0 ∧
      U.ptr (Zop L U * siteOp U Y * Zop L U) = L.Q Y := by
  have hQ := commU_Q hc Y
  have h0 : U.ptr (siteOp U Y) = 0 := by rw [ptr_site, hY, mul_zero, zero_smul]
  have hZ := Z_comm_Q_add_site hc Y
  refine ⟨h0, ?_, ?_⟩
  · have : siteOp U Y * Zop L U - Zop L U * siteOp U Y
        = -(L.Q Y * Zop L U - Zop L U * L.Q Y) := by
      rw [mul_add, add_mul] at hZ
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, ← hZ, add_comm]
    rw [this, U.ptr_neg, ptr_comm_Z hc hQ, neg_zero]
  · have : Zop L U * siteOp U Y * Zop L U
        = ((W0 s : ℝ) : ℂ) • (L.Q Y + siteOp U Y) - Zop L U * L.Q Y * Zop L U := by
      rw [eq_sub_iff_add_eq, ← add_mul, ← mul_add, add_comm (siteOp U Y), hZ, mul_assoc,
        Z_mul_Z hc, mul_smul_comm, mul_one]
    rw [this, U.ptr_sub, U.ptr_smul, U.ptr_add, h0, add_zero, U.ptr_of_comm hQ, ptr_ZMZ' hc hQ,
      L.cas_Q Y hY, smul_smul]
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    rw [inv_mul_cancel₀ hd, one_smul, sub_sub_cancel]

/-- lem:onesite(iii): `τ_site(R(u)^*(1⊗Y)R(u)) = Q(Y)/W` for traceless `Y`. -/
theorem onesite_iii [NeZero d] (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    U.ptr (star (Rop L U u) * siteOp U Y * Rop L U u) = (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ • L.Q Y := by
  obtain ⟨h0, h1, h2⟩ := ptr_site_pieces hc Y hY
  rw [conj_R hg hU hc, U.ptr_smul, U.ptr_add, U.ptr_add, U.ptr_smul, U.ptr_smul, h0, h1, h2]
  simp

/-- lem:onesite(iii), second form: `τ_site(R(u)(1⊗Y)R(u)^*) = Q(Y)/W` for traceless `Y`. -/
theorem onesite_iii' [NeZero d] (hg : StarG L) (hU : StarU U) (hc : CommU L U) (u : ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    U.ptr (Rop L U u * siteOp U Y * star (Rop L U u)) = (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ • L.Q Y := by
  obtain ⟨h0, h1, h2⟩ := ptr_site_pieces hc Y hY
  rw [conj_R' hg hU hc, U.ptr_smul, U.ptr_add, U.ptr_sub, U.ptr_smul, U.ptr_smul, h0, h1, h2]
  simp

end Star

end Kpz.Lax
