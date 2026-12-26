import Kpz.Graded.Algebra
import Kpz.LaxFamily.Fock

/-!
# The graded symmetric space of `s` particles

A state is given by the occupation numbers `N_a` of the even colours and the set `J` of the occupied odd colours.
On functions of `(N, J)` the even colours have bosonic operators with the usual square roots and the odd ones the
Jordan–Wigner operators of `Kpz/LaxFamily/Fock.lean`; together they satisfy the relations `Osc` (`osc`).

The states with `s` particles form a finite set (`Sec odd s`). An operator that keeps the number of particles is
restricted to them as a matrix (`mat`), and products, sums and adjoints are compatible with this restriction. The
result is the auxiliary space of a row: `secRep odd s` satisfies the relations `Rep`, its operators satisfy
`(e_{ab})ᴴ = e_{ba}`, and the number of particles is `s`.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Graded

variable {d : ℕ}

/-- Occupation numbers of the bosons and the set of occupied fermion modes. -/
abbrev Occ (d : ℕ) := (Fin d → ℕ) × Finset (Fin d)

/-- The operators on functions of the occupation numbers. -/
abbrev Op (d : ℕ) := Module.End ℂ (Occ d → ℂ)

/-- One more boson of colour `a`. -/
def up (N : Fin d → ℕ) (a : Fin d) : Fin d → ℕ := Function.update N a (N a + 1)

/-- One boson of colour `a` less. -/
def down (N : Fin d → ℕ) (a : Fin d) : Fin d → ℕ := Function.update N a (N a - 1)

/-! ### Bosons -/

/-- The annihilation operator of a boson. -/
def bos (a : Fin d) : Op d where
  toFun ψ x := (√((x.1 a : ℝ) + 1) : ℂ) * ψ (up x.1 a, x.2)
  map_add' ψ φ := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The creation operator of a boson. -/
def bosd (a : Fin d) : Op d where
  toFun ψ x := (√(x.1 a : ℝ) : ℂ) * ψ (down x.1 a, x.2)
  map_add' ψ φ := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma bos_apply (a : Fin d) (ψ : Occ d → ℂ) (x : Occ d) :
    bos a ψ x = (√((x.1 a : ℝ) + 1) : ℂ) * ψ (up x.1 a, x.2) := rfl

lemma bosd_apply (a : Fin d) (ψ : Occ d → ℂ) (x : Occ d) :
    bosd a ψ x = (√(x.1 a : ℝ) : ℂ) * ψ (down x.1 a, x.2) := rfl

lemma up_self (N : Fin d → ℕ) (a : Fin d) : up N a a = N a + 1 := by unfold up; simp
lemma up_ne (N : Fin d → ℕ) {a b : Fin d} (h : b ≠ a) : up N a b = N b := by unfold up; simp [h]
lemma down_self (N : Fin d → ℕ) (a : Fin d) : down N a a = N a - 1 := by unfold down; simp
lemma down_ne (N : Fin d → ℕ) {a b : Fin d} (h : b ≠ a) : down N a b = N b := by unfold down; simp [h]

lemma up_comm (N : Fin d → ℕ) (a b : Fin d) : up (up N a) b = up (up N b) a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · unfold up
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]

lemma down_comm (N : Fin d → ℕ) (a b : Fin d) : down (down N a) b = down (down N b) a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · unfold down
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]

lemma up_down_comm (N : Fin d → ℕ) {a b : Fin d} (h : a ≠ b) : down (up N a) b = up (down N b) a := by
  unfold up down
  rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]

lemma down_up (N : Fin d → ℕ) (a : Fin d) : down (up N a) a = N := by
  unfold up down; simp

lemma up_down (N : Fin d → ℕ) {a : Fin d} (h : N a ≠ 0) : up (down N a) a = N := by
  unfold up down
  simp only [Function.update_self, Function.update_idem]
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h), Function.update_eq_self]

lemma bos_bos (a b : Fin d) : bos a * bos b = (bos b * bos a : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, bos_apply]
  rw [up_comm]
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [up_ne _ (Ne.symm h), up_ne _ h]; ring

lemma bosd_bosd (a b : Fin d) : bosd a * bosd b = (bosd b * bosd a : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, bosd_apply]
  rw [down_comm]
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [down_ne _ (Ne.symm h), down_ne _ h]; ring

lemma bos_bosd (a b : Fin d) : bos a * bosd b = (if a = b then 1 else 0 : Op d) + bosd b * bos a := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, bos_apply, bosd_apply]
  rcases eq_or_ne a b with rfl | h
  · rw [ite_eq_left rfl, up_self, down_up, down_self, Module.End.one_apply]
    push_cast
    have h1 : ((√((x.1 a : ℝ) + 1) : ℝ) : ℂ) * ((√((x.1 a : ℝ) + 1) : ℝ) : ℂ) = (x.1 a : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    rw [← mul_assoc, h1]
    rcases eq_or_ne (x.1 a) 0 with h0 | h0
    · rw [h0]; simp
    · rw [up_down _ h0]
      have h2 : (((x.1 a - 1 : ℕ) : ℝ) + 1) = x.1 a := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]; push_cast; ring
      have h3 : ((√(x.1 a : ℝ) : ℝ) : ℂ) * ((√(x.1 a : ℝ) : ℝ) : ℂ) = (x.1 a : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
      rw [h2, ← mul_assoc, h3]; ring
  · rw [ite_eq_right h, up_ne _ (Ne.symm h), down_ne _ h, up_down_comm _ h]
    simp only [LinearMap.zero_apply, Pi.zero_apply, zero_add]
    ring

/-! ### Fermions -/

/-- An operator on the fermions, given by its matrix. -/
def fer (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) : Op d where
  toFun ψ x := ∑ K, A x.2 K * ψ (x.1, K)
  map_add' ψ φ := by
    funext x; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c ψ := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun K _ => by ring

lemma fer_apply (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) (ψ : Occ d → ℂ) (x : Occ d) :
    fer A ψ x = ∑ K, A x.2 K * ψ (x.1, K) := rfl

lemma fer_mul (A B : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) : fer (A * B) = (fer A * fer B : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, fer_apply, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by ring

lemma fer_one : fer (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) = (1 : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp [fer_apply, Matrix.one_apply]

lemma fer_smul (c : ℂ) (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) : fer (c • A) = (c • fer A : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, fer_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun K _ => by ring

lemma fer_add (A B : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) : fer (A + B) = (fer A + fer B : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, fer_apply, Matrix.add_apply, add_mul, sum_add_distrib]

lemma bos_fer (a : Fin d) (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) : bos a * fer A = (fer A * bos a : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, bos_apply, fer_apply, mul_sum]
  exact sum_congr rfl fun K _ => by ring

lemma bosd_fer (a : Fin d) (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) :
    bosd a * fer A = (fer A * bosd a : Op d) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, bosd_apply, fer_apply, mul_sum]
  exact sum_congr rfl fun K _ => by ring

/-- The parity of the number of fermions. -/
def parity (d : ℕ) : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ := diagonal fun J => (-1) ^ J.card

lemma parity_sq : parity d * parity d = 1 := by
  unfold parity
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext J
  rw [← mul_pow]; norm_num

lemma parity_fockC (p : Fin d) : parity d * fockC d p = -(fockC d p * parity d) := by
  ext I K
  rw [parity, diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases h : fockC d p I K = 0
  · rw [h]; ring
  · have h1 := isDeg_fockC p I K h
    have h2 : K.card = I.card + 1 := by omega
    rw [h2, pow_succ]; ring

lemma parity_fockC_star (p : Fin d) : parity d * (fockC d p)ᴴ = -((fockC d p)ᴴ * parity d) := by
  have h := congrArg conjTranspose (parity_fockC p)
  have hp : (parity d)ᴴ = parity d := by
    unfold parity
    rw [diagonal_conjTranspose]; congr 1; funext J; simp
  rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, hp] at h
  rw [h, neg_neg]

/-! ### The oscillators of all colours -/

variable (odd : Fin d → Prop) [DecidablePred odd]

/-- Bosons for the even colours and Jordan–Wigner fermions for the odd ones. -/
def osc : Osc odd (Op d) where
  c a := if odd a then fer (fockC d a) else bos a
  cd a := if odd a then fer (fockC d a)ᴴ else bosd a
  par a := if odd a then fer (parity d) else 1
  c_c a b := by
    by_cases ha : odd a <;> by_cases hb : odd b <;> simp only [ha, hb, sg, ite_true, ite_false, and_self, and_true, and_false,
      one_smul]
    · rw [← fer_mul, ← fer_mul, fockC_anti a b, ← fer_smul, neg_one_smul]
    · exact (bos_fer b _).symm
    · exact bos_fer a _
    · exact bos_bos a b
  cd_cd a b := by
    by_cases ha : odd a <;> by_cases hb : odd b <;> simp only [ha, hb, sg, ite_true, ite_false, and_self, and_true, and_false,
      one_smul]
    · have h : (fockC d a)ᴴ * (fockC d b)ᴴ = -((fockC d b)ᴴ * (fockC d a)ᴴ) := (fockCAR d).anti' a b
      rw [← fer_mul, ← fer_mul, h, ← fer_smul, neg_one_smul]
    · exact (bosd_fer b _).symm
    · exact bosd_fer a _
    · exact bosd_bosd a b
  c_cd a b := by
    by_cases ha : odd a <;> by_cases hb : odd b <;> simp only [ha, hb, sg, ite_true, ite_false, and_self, and_true, and_false,
      one_smul]
    · have h : fockC d a * (fockC d b)ᴴ = (if a = b then 1 else 0) - (fockC d b)ᴴ * fockC d a :=
        (fockCAR d).canon a b
      rw [← fer_mul, ← fer_mul, h, ← fer_smul, neg_one_smul, sub_eq_add_neg, fer_add]
      congr 1
      split_ifs
      · exact fer_one
      · refine LinearMap.ext fun ψ => funext fun x => ?_
        simp [fer_apply]
    · rw [ite_eq_right (by rintro rfl; exact hb ha), zero_add]; exact (bosd_fer b _).symm
    · rw [ite_eq_right (by rintro rfl; exact ha hb), zero_add]; exact bos_fer a _
    · exact bos_bosd a b
  par_c a b := by
    by_cases ha : odd a <;> by_cases hb : odd b <;> simp only [ha, hb, sg, ite_true, ite_false, and_self, and_true, and_false,
      one_smul, one_mul, mul_one]
    · rw [← fer_mul, ← fer_mul, parity_fockC, ← fer_smul]; congr 1; simp
    · exact (bos_fer b _).symm
  par_cd a b := by
    by_cases ha : odd a <;> by_cases hb : odd b <;> simp only [ha, hb, sg, ite_true, ite_false, and_self, and_true, and_false,
      one_smul, one_mul, mul_one]
    · rw [← fer_mul, ← fer_mul, parity_fockC_star, ← fer_smul]; congr 1; simp
    · exact (bosd_fer b _).symm
  par_comm a b := by
    split_ifs <;> simp
  par_sq a := by
    split_ifs
    · rw [← fer_mul, parity_sq, fer_one]
    · exact mul_one _

end Kpz.Graded
