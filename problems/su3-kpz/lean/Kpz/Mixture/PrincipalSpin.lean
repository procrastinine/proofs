import Kpz.Mixture.SpinHalfLaw

/-!
# The principal `SU(2)` structure of the transfer for `SU(d)`-invariant evolutions

Setting of thm:mixture: `W` is an operator on `(ℂ^d)^{⊗L}` commuting with `g^{⊗L}` for
every `g ∈ SU(d)` (`SUInvariant`), `A` is a set of sites and
`q = diag(q_1, …, q_d)` with `q_i = (d+1)/2 - i`; `prinZ A` is `Q_A = Σ_{x ∈ A} q_x` in the product
basis (with the colours counted from `0`, the eigenvalue of the colour `a` is `(d-1)/2 - a`).

The charge `q` is the generator `S^z` of the spin-`(d-1)/2` representation of `su(2)` on `ℂ^d`, with
raising operator `raise d`.  An `SU(d)`-invariant operator commutes with `Σ_x X_x` for every one-site
operator `X` (`commute_total`), in particular with the total raising and lowering operators, so the
ladder inequality `Kpz.Mixture.sector_weight_step` applies, and the reversal of the colours gives the
evenness.  Hence, for every `d`:

* `principal_mixture`: the two-measurement transfer `J` of `Q_A` is a mixture of the uniform laws
  on `{-j, …, j}`, `0 ≤ j ≤ (d-1)|A|`; equivalently `P(J = m)` is even and non-increasing in `|m|`
  (`ladderLaw_principal`).

For `d = 2` this is thm:mixture (ii).  For `d ≥ 3` it is weaker than the identity of
thm:mixture, which resolves the mixture further according to the highest weights; it is what
cor:small-transfer needs.
-/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace Kpz.Mixture

open Kpz.CurrentBound
open Kpz.Lax Kpz.Experiment

variable {d L : ℕ} [NeZero d]

/-- `W` commutes with `g^{⊗L}` for every `g ∈ SU(d)` (thm:mixture). -/
def SUInvariant (W : Matrix (Cfg d L) (Cfg d L) ℂ) : Prop :=
  ∀ g : Matrix (Fin d) (Fin d) ℂ, g * gᴴ = 1 → g.det = 1 → tp g * W = W * tp g

/-! ### From `SU(d)` to the Lie algebra -/

lemma tp_smul (c : ℂ) (g : Matrix (Fin d) (Fin d) ℂ) :
    (tp (c • g) : Matrix (Cfg d L) (Cfg d L) ℂ) = c ^ L • tp g := by
  ext w w'
  simp only [tp, tpv, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A complex number of modulus one has a `d`-th root of its inverse of modulus one. -/
lemma exists_phase (d : ℕ) [NeZero d] {z : ℂ} (hz : star z * z = 1) :
    ∃ c : ℂ, star c * c = 1 ∧ c ^ d * z = 1 := by
  have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz; exact zero_ne_one hz
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hnorm : ‖z‖ = 1 := by
    have h1 : Complex.normSq z = 1 := by
      have := Complex.normSq_eq_conj_mul_self (z := z)
      rw [Complex.star_def] at hz
      rw [hz] at this
      exact_mod_cast this
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg z]
  refine ⟨Complex.exp (-(Complex.log z) / d), ?_, ?_⟩
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, add_comm, Complex.add_conj]
    have hre : (-(Complex.log z) / (d : ℂ)).re = 0 := by
      rw [Complex.div_natCast_re, Complex.neg_re, Complex.log_re, hnorm, Real.log_one, neg_zero,
        zero_div]
    rw [hre]
    simp
  · rw [← Complex.exp_nat_mul, show (d : ℂ) * (-(Complex.log z) / d) = -(Complex.log z) by
      field_simp, Complex.exp_neg, Complex.exp_log hz0, inv_mul_cancel₀ hz0]

/-- An `SU(d)`-invariant operator commutes with `g^{⊗L}` for every unitary `g`. -/
lemma unitary_invariant {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) : tp g * W = W * tp g := by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  have hdet : star g.det * g.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hg', Matrix.det_one]
  obtain ⟨c, hc, hcd⟩ := exists_phase d hdet
  have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact zero_ne_one hc
  have h1 : (c • g) * (c • g)ᴴ = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hg, mul_comm, hc, one_smul]
  have h2 : (c • g).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hcd]
  have h := hW (c • g) h1 h2
  rw [tp_smul, Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective _ (pow_ne_zero L hc0) h

/-- An `SU(d)`-invariant operator commutes with `Σ_x q_x` for Hermitian `q`. -/
lemma commute_total_herm {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) :
    totalOp univ q * W = W * totalOp univ q := by
  have h1 : ∀ u : ℝ, exp (u • (Complex.I • totalOp univ q)) * W =
      W * exp (u • (Complex.I • totalOp univ q)) := by
    intro u
    have hu : chargeRotation q u * (chargeRotation q u)ᴴ = 1 := by
      rw [rotation_adjoint hq, rotation_inverse]
    have h := unitary_invariant hW hu
    rw [tp_rotation] at h
    unfold chargeRotation at h
    rw [← Complex.coe_smul u, smul_smul]
    exact h
  have h2 := commute_of_commute_exp h1
  rw [Matrix.smul_mul, Matrix.mul_smul] at h2
  exact smul_right_injective _ Complex.I_ne_zero h2

/-- An `SU(d)`-invariant operator commutes with `Σ_x X_x` for every one-site operator `X`. -/
theorem commute_total {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    (X : Matrix (Fin d) (Fin d) ℂ) : totalOp univ X * W = W * totalOp univ X := by
  have hA : (X + Xᴴ)ᴴ = X + Xᴴ := by
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hB : (Complex.I • (X - Xᴴ))ᴴ = Complex.I • (X - Xᴴ) := by
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hX : X = (1 / 2 : ℂ) • (X + Xᴴ) + (-Complex.I / 2) • (Complex.I • (X - Xᴴ)) := by
    rw [smul_smul, show -Complex.I / 2 * Complex.I = 1 / 2 by
      rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I]; ring]
    module
  have h1 := commute_total_herm hW hA
  have h2 := commute_total_herm hW hB
  rw [hX, totalOp_add, totalOp_smul, totalOp_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, h1, h2]

/-! ### The principal spin -/

/-- The eigenvalue `(d-1)/2 - a` of the principal charge on the colour `a` (counted from `0`). -/
def prinSpin (d : ℕ) (a : Fin d) : ℝ := ((d : ℝ) - 1) / 2 - a

/-- The charge `Q_A = Σ_{x ∈ A} q_x`, `q = diag((d-1)/2, (d-3)/2, …, -(d-1)/2)`, in the product
basis. -/
def prinZ (A : Finset (Fin L)) (σ : Cfg d L) : ℝ := ∑ i ∈ A, prinSpin d (σ i)

/-- The coefficient `√((a+1)(d-1-a))` of the raising operator. -/
def raiseCoef (d a : ℕ) : ℝ := Real.sqrt (((a : ℝ) + 1) * ((d : ℝ) - 1 - a))

omit [NeZero d] in
lemma raiseCoef_sq {a : ℕ} (ha : a < d) :
    raiseCoef d a * raiseCoef d a = ((a : ℝ) + 1) * ((d : ℝ) - 1 - a) := by
  have h : (a : ℝ) + 1 ≤ d := by exact_mod_cast ha
  exact Real.mul_self_sqrt (mul_nonneg (by positivity) (by linarith))

/-- The raising operator of the spin-`(d-1)/2` representation of `su(2)`. -/
def raise (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if b.val = a.val + 1 then ((raiseCoef d a.val : ℝ) : ℂ) else 0

omit [NeZero d] in
lemma raise_ne_zero {a b : Fin d} (h : raise d a b ≠ 0) : prinSpin d a = prinSpin d b + 1 := by
  unfold raise at h
  have hb : b.val = a.val + 1 := by
    by_contra hc
    exact h (if_neg hc)
  unfold prinSpin
  rw [hb]
  push_cast
  ring

lemma raise_mul_adjoint (a b : Fin d) :
    (raise d * (raise d)ᴴ) a b =
      if a = b then (((a.val : ℝ) + 1) * ((d : ℝ) - 1 - a.val) : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, raise]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases h : a.val + 1 < d
    · rw [Finset.sum_eq_single (⟨a.val + 1, h⟩ : Fin d)]
      · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, raiseCoef_sq a.isLt]
      · intro k _ hk
        have : k.val ≠ a.val + 1 := fun e => hk (Fin.ext e)
        rw [if_neg this, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      · have : (d : ℝ) - 1 - a.val = 0 := by
          have h1 : a.val + 1 = d := by have := a.isLt; omega
          have h2 : (d : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [h2]; ring
        rw [this, mul_zero, Complex.ofReal_zero]
      · intro k _
        have : k.val ≠ a.val + 1 := by have := k.isLt; omega
        rw [if_neg this, zero_mul]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k.val = a.val + 1
    · have h2 : k.val ≠ b.val + 1 := fun e => hab (Fin.ext (by omega))
      rw [if_neg h2, star_zero, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma raise_adjoint_mul (a b : Fin d) :
    ((raise d)ᴴ * raise d) a b =
      if a = b then ((a.val : ℝ) * ((d : ℝ) - a.val) : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, raise]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases h : 0 < a.val
    · have hk : a.val - 1 < d := by have := a.isLt; omega
      rw [Finset.sum_eq_single (⟨a.val - 1, hk⟩ : Fin d)]
      · have e : a.val = a.val - 1 + 1 := by omega
        simp only [if_pos e, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, raiseCoef_sq hk]
        congr 1
        have e' : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [e']; ring
      · intro k _ hk'
        have : a.val ≠ k.val + 1 := fun e => hk' (Fin.ext (by simp only; omega))
        rw [if_neg this, star_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      · have : (a.val : ℝ) = 0 := by exact_mod_cast (by omega : a.val = 0)
        rw [this, zero_mul, Complex.ofReal_zero]
      · intro k _
        have : a.val ≠ k.val + 1 := by omega
        rw [if_neg this, star_zero, zero_mul]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : a.val = k.val + 1
    · have h2 : b.val ≠ k.val + 1 := fun e => hab (Fin.ext (by omega))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

/-- `[S^+, S^-] = 2 S^z` for the principal spin. -/
lemma raise_commutator :
    raise d * (raise d)ᴴ - (raise d)ᴴ * raise d =
      diagonal fun a => (2 : ℂ) * (prinSpin d a : ℂ) := by
  ext a b
  rw [Matrix.sub_apply, raise_mul_adjoint, raise_adjoint_mul, diagonal_apply]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab, if_pos hab, ← Complex.ofReal_sub]
    unfold prinSpin
    push_cast
    ring
  · rw [if_neg hab, if_neg hab, if_neg hab]
    simp

lemma prin_commutator (A : Finset (Fin L)) :
    totalOp A (raise d) * (totalOp A (raise d))ᴴ - (totalOp A (raise d))ᴴ * totalOp A (raise d) =
      (2 : ℂ) • diagonal fun σ : Cfg d L => ((prinZ A σ : ℝ) : ℂ) := by
  rw [totalOp_conjTranspose, totalOp_commutator, raise_commutator, totalOp_diagonal]
  ext w w'
  simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul, prinZ]
  by_cases h : w = w'
  · rw [if_pos h, if_pos h, Complex.ofReal_sum, Finset.mul_sum]
  · rw [if_neg h, if_neg h, mul_zero]

lemma prinZ_sub_of_raise (A : Finset (Fin L)) {y z : Cfg d L} {i : Fin L}
    (hi : prinSpin d (y i) = prinSpin d (z i) + 1) (hj : ∀ j, j ≠ i → y j = z j) :
    prinZ A y = prinZ A z + if i ∈ A then 1 else 0 := by
  unfold prinZ
  rw [← Finset.sum_ite_eq' A i (fun _ => (1 : ℝ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · rw [h, if_pos rfl, hi]
  · rw [if_neg h, hj j h, add_zero]

lemma shifts_raise_of_subset {A S : Finset (Fin L)} (hS : S ⊆ A) :
    Shifts (prinZ (d := d) A) 1 (totalOp S (raise d)) := by
  intro y z h
  obtain ⟨i, hi, hne, hj⟩ := totalOp_ne_zero h
  rw [prinZ_sub_of_raise A (raise_ne_zero hne) hj, if_pos (hS hi)]

lemma shifts_raise_of_disjoint {A S : Finset (Fin L)} (hS : Disjoint S A) :
    Shifts (prinZ (d := d) A) 0 (totalOp S (raise d)) := by
  intro y z h
  obtain ⟨i, hi, hne, hj⟩ := totalOp_ne_zero h
  rw [prinZ_sub_of_raise A (raise_ne_zero hne) hj, if_neg (Finset.disjoint_left.1 hS hi)]

/-- **Ladder step for the principal charge**: for an `SU(d)`-invariant `W` and `m > -1`, the weight
of the transfer sector `m + 1` of `Q_A` is at most the weight of the sector `m`. -/
theorem secWeight_prin_step {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    (A : Finset (Fin L)) {m : ℝ} (hm : -1 < m) :
    secWeight (prinZ A) (m + 1) W ≤ secWeight (prinZ A) m W := by
  have hdisj : Disjoint Aᶜ A := disjoint_compl_left
  refine sector_weight_step (Sp := totalOp A (raise d)) (Tp := totalOp Aᶜ (raise d))
    (shifts_raise_of_subset (Finset.Subset.refl A)) (shifts_raise_of_disjoint hdisj)
    (prin_commutator A) (totalOp_commute hdisj _ _) ?_ ?_ ?_ hm
  · rw [totalOp_conjTranspose]
    exact totalOp_commute hdisj _ _
  · rw [totalOp_add_compl]
    exact commute_total hW _
  · rw [← conjTranspose_add, totalOp_add_compl, totalOp_conjTranspose]
    exact commute_total hW _

/-! ### The reversal of the colours -/

/-- The reversal `a ↦ d - 1 - a` of the colours on all sites. -/
def revCfg : Cfg d L ≃ Cfg d L := Equiv.arrowCongr (Equiv.refl _) Fin.revPerm

lemma revCfg_apply (σ : Cfg d L) (i : Fin L) : revCfg σ i = Fin.rev (σ i) := rfl

lemma revCfg_revCfg (σ : Cfg d L) : revCfg (revCfg σ) = σ := by
  funext i; simp [revCfg_apply]

lemma prinSpin_rev (a : Fin d) : prinSpin d (Fin.rev a) = -prinSpin d a := by
  unfold prinSpin
  rw [Fin.val_rev, Nat.cast_sub (by have := a.isLt; omega)]
  push_cast
  ring

lemma prinZ_rev (A : Finset (Fin L)) (σ : Cfg d L) : prinZ A (revCfg σ) = -prinZ A σ := by
  unfold prinZ
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [revCfg_apply, prinSpin_rev]

/-- The permutation matrix of the reversal of the colours. -/
def revMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := fun a b => if b = Fin.rev a then 1 else 0

lemma revMat_unitary : revMat d * (revMat d)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, revMat]
  rw [Finset.sum_eq_single (Fin.rev a)]
  · rw [if_pos rfl, one_mul]
    by_cases hab : a = b
    · rw [hab, if_pos rfl, if_pos rfl, star_one]
    · rw [if_neg (fun e => hab (Fin.rev_injective e)), if_neg hab, star_zero]
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tp_revMat (y z : Cfg d L) :
    (tp (revMat d) : Matrix (Cfg d L) (Cfg d L) ℂ) y z = if z = revCfg y then 1 else 0 := by
  unfold tp tpv
  simp only [revMat]
  rw [Fintype.prod_ite_zero]
  have e : (∀ i, z i = Fin.rev (y i)) ↔ z = revCfg y :=
    ⟨fun h => funext h, fun h i => by rw [h, revCfg_apply]⟩
  simp only [e, Finset.prod_const_one]

lemma rev_invariant {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W) (y x : Cfg d L) :
    W (revCfg y) (revCfg x) = W y x := by
  have key : ∀ y x : Cfg d L, W (revCfg y) x = W y (revCfg x) := by
    intro y x
    have h := congrFun (congrFun (unitary_invariant hW (revMat_unitary (d := d))) y) x
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [tp_revMat] at h
    rw [Finset.sum_eq_single (revCfg y) (fun z _ hz => by rw [if_neg hz, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
      Finset.sum_eq_single (revCfg x) (fun z _ hz => by
        rw [if_neg (fun h' => hz (by rw [h', revCfg_revCfg])), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos (revCfg_revCfg x).symm, one_mul, mul_one] at h
    exact h
  rw [key, revCfg_revCfg]

theorem secWeight_prin_neg {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    (A : Finset (Fin L)) (s : ℝ) : secWeight (prinZ A) (-s) W = secWeight (prinZ A) s W :=
  secWeight_neg revCfg (prinZ_rev A) (rev_invariant hW) s

/-! ### The mixture -/

/-- Minus the sum of the colours of the sites of `A`. -/
def colourCount (A : Finset (Fin L)) (σ : Cfg d L) : ℤ := -∑ i ∈ A, ((σ i).val : ℤ)

lemma prinZ_eq_colourCount (A : Finset (Fin L)) (σ : Cfg d L) :
    prinZ A σ = (colourCount A σ : ℝ) + ((d : ℝ) - 1) / 2 * A.card := by
  unfold prinZ colourCount prinSpin
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

lemma colourCount_mem (A : Finset (Fin L)) (σ : Cfg d L) :
    -(((d - 1) * A.card : ℕ) : ℤ) ≤ colourCount A σ ∧ colourCount A σ ≤ 0 := by
  unfold colourCount
  have h1 : ∑ i ∈ A, ((σ i).val : ℤ) ≤ ∑ _i ∈ A, ((d - 1 : ℕ) : ℤ) :=
    Finset.sum_le_sum fun i _ => by have := (σ i).isLt; omega
  have h2 : 0 ≤ ∑ i ∈ A, ((σ i).val : ℤ) := Finset.sum_nonneg fun i _ => by positivity
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  push_cast
  constructor
  · nlinarith
  · linarith

/-- The transfer of the principal charge `Q_A` under an `SU(d)`-invariant evolution has the ladder
property. -/
theorem ladderLaw_principal {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    (A : Finset (Fin L)) : LadderLaw W (prinZ A) ((d - 1) * A.card) where
  int := ⟨colourCount A, fun x y => by
      rw [prinZ_eq_colourCount, prinZ_eq_colourCount]; push_cast; ring,
    fun x y => by
      have hx := colourCount_mem A x
      have hy := colourCount_mem A y
      rw [Finset.mem_Icc]
      constructor <;> omega⟩
  even := secWeight_prin_neg hW A
  step := fun _ hm => secWeight_prin_step hW A hm

/-- **The principal `SU(2)` mixture.**  Let `W` be a unitary on `(ℂ^d)^{⊗L}` commuting with
`g^{⊗L}` for all `g ∈ SU(d)`, `A` a set of sites and `q = diag(q_1, …, q_d)`, `q_i = (d+1)/2 - i`.
The two-measurement transfer `J` of `Q_A = Σ_{x ∈ A} q_x` in the trace state is a mixture of the
uniform laws on `{-j, …, j}`, `0 ≤ j ≤ (d-1)|A|`. -/
theorem principal_mixture {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hWu : Wᴴ * W = 1)
    (hW : SUInvariant W) (A : Finset (Fin L)) :
    ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j ∈ range ((d - 1) * A.card + 1), w j = 1 ∧
      twoLaw W (prinZ A) =
        ∑ j ∈ range ((d - 1) * A.card + 1), ENNReal.ofReal (w j) • uniformInt j :=
  ⟨mixWeight W (prinZ A), (ladderLaw_principal hW A).mixWeight_nonneg,
    (ladderLaw_principal hW A).mixWeight_sum hWu, (ladderLaw_principal hW A).mixture⟩

end Kpz.Mixture
