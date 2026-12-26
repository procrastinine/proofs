import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Creation and annihilation operators of colours with a parity

The colours `a : Fin d` of a graded chain are even or odd. For `ε_{ab} = -1` if `a` and `b` are both odd and
`ε_{ab} = 1` otherwise, the operators `c_a`, `c_a^†` of this file satisfy

  `c_a c_b = ε_{ab} c_b c_a`,  `c_a^† c_b^† = ε_{ab} c_b^† c_a^†`,  `c_a c_b^† = δ_{ab} + ε_{ab} c_b^† c_a`,

so the even colours are bosons, the odd ones are fermions, and bosons commute with fermions (`Osc`). The operators
`P_a` contain the parity of the total number of odd particles: `P_a = 1` for even `a`, and for odd `a` it is the
operator `(-1)^F`.

The operators `e_{ab} = c_a^† c_b` keep the number of particles. Their commutation relations with each other and with
the parity are collected in the structure `Rep`. For a register with such operators let `X_{ba} = ε_{ab} e_{ab} P_a`
(`Rep.exch`): these are the matrix entries, from the colour `a` to the colour `b` of a site, of the exchange of a
particle of the register with that site. The two relations needed for a row are

* `Rep.exch_comm`: `ε_{bb'} X_{ba'} X_{b'a} - ε_{aa'} X_{b'a} X_{ba'} = X_{b'a'} S_{ba} - S_{b'a'} X_{ba}` with
  `S_{ba} = δ_{ab} P_a`;
* `Osc.exch_sq`: `Σ_b ε_{bc} ε_{ab} e_{bc} e_{ab} = δ_{ac} 𝒩 + ε_{ac} e_{ac} (𝒩 - 1)` with the number of particles `𝒩`.
-/

noncomputable section

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd]

/-- The sign `ε_{ab}`: `-1` if both colours are odd. -/
def sg (a b : Fin d) : ℂ := if odd a ∧ odd b then -1 else 1

lemma sg_comm (a b : Fin d) : sg odd a b = sg odd b a := by unfold sg; simp only [and_comm]

lemma sg_sq (a b : Fin d) : sg odd a b * sg odd a b = 1 := by unfold sg; split_ifs <;> norm_num

/-- The commutation relations with signs of the operators `e_{ab}` that replace a particle of colour `b` by one of colour
`a`, and their relations with the parity. -/
structure Rep (R : Type*) [Ring R] [Algebra ℂ R] where
  e : Fin d → Fin d → R
  par : Fin d → R
  e_comm : ∀ a b x y, e a b * e x y =
    (sg odd a x * sg odd a y * sg odd b x * sg odd b y) • (e x y * e a b - if y = a then e x b else 0) +
      if b = x then e a y else 0
  par_e : ∀ a x y, par a * e x y = (sg odd a x * sg odd a y) • (e x y * par a)
  par_comm : ∀ a b, par a * par b = par b * par a
  par_sq : ∀ a, par a * par a = 1

namespace Rep

variable {odd} {R : Type*} [Ring R] [Algebra ℂ R] (F : Rep odd R)

/-- The exchange `X_{ba} = ε_{ab} e_{ab} P_a` of a particle with a site, from the site colour `a` to `b`. -/
def exch (b a : Fin d) : R := sg odd a b • (F.e a b * F.par a)

/-- `S_{ba} = δ_{ab} P_a`. -/
def twist (b a : Fin d) : R := if b = a then F.par a else 0

/-- The exchange relation of two sites. -/
theorem exch_comm (a a' b b' : Fin d) :
    sg odd b b' • (F.exch b a' * F.exch b' a) - sg odd a a' • (F.exch b' a * F.exch b a') =
      F.exch b' a' * F.twist b a - F.twist b' a' * F.exch b a := by
  have h1 : F.exch b a' * F.exch b' a =
      (sg odd a' b * sg odd a b' * (sg odd a' a * sg odd a' b')) • (F.e a' b * F.e a b' * (F.par a' * F.par a)) := by
    unfold exch
    rw [smul_mul_smul_comm, show F.e a' b * F.par a' * (F.e a b' * F.par a) =
      F.e a' b * (F.par a' * F.e a b') * F.par a by simp only [mul_assoc], F.par_e, mul_smul_comm, smul_mul_assoc, smul_smul]
    simp only [mul_assoc]
  have h2 : F.exch b' a * F.exch b a' =
      (sg odd a b' * sg odd a' b * (sg odd a a' * sg odd a b)) • (F.e a b' * F.e a' b * (F.par a' * F.par a)) := by
    unfold exch
    rw [smul_mul_smul_comm, show F.e a b' * F.par a * (F.e a' b * F.par a') =
      F.e a b' * (F.par a * F.e a' b) * F.par a' by simp only [mul_assoc], F.par_e, mul_smul_comm, smul_mul_assoc, smul_smul,
      F.par_comm a' a]
    simp only [mul_assoc]
  obtain ⟨P, hP⟩ : ∃ P, P = F.par a' * F.par a := ⟨_, rfl⟩
  have h3 : F.e a b' * F.e a' b * P = (sg odd a a' * sg odd a b * sg odd b' a' * sg odd b' b) •
      (F.e a' b * F.e a b' * P - if b = a then F.e a' b' * P else 0) + if b' = a' then F.e a b * P else 0 := by
    rw [F.e_comm a b' a' b, add_mul, smul_mul_assoc, sub_mul]
    split_ifs <;> simp
  have h4 : F.exch b' a' * F.twist b a = sg odd a' b' • (if b = a then F.e a' b' * P else 0) := by
    unfold exch twist
    split_ifs
    · rw [smul_mul_assoc, hP, mul_assoc]
    · simp
  have h5 : F.twist b' a' * F.exch b a =
      (sg odd a b * (sg odd a' a * sg odd a' b)) • (if b' = a' then F.e a b * P else 0) := by
    unfold exch twist
    split_ifs
    · rw [mul_smul_comm, ← mul_assoc, F.par_e, smul_mul_assoc, smul_smul, hP, mul_assoc]
    · simp
  rw [h1, h2, h4, h5, ← hP, h3]
  by_cases hba : b = a <;> by_cases hba' : b' = a' <;> simp only [hba, hba', ite_true, ite_false] <;>
    by_cases o1 : odd a <;> by_cases o2 : odd a' <;> by_cases o3 : odd b <;> by_cases o4 : odd b' <;>
    simp only [sg, o1, o2, o3, o4, and_self, and_true, true_and, and_false, false_and, ite_true, ite_false] <;> module

/-- The exchange relation of two sites, for one exchange and one parity. -/
theorem exch_twist (a a' b b' : Fin d) :
    sg odd b b' • (F.exch b a' * F.twist b' a + F.twist b a' * F.exch b' a) =
      sg odd a a' • (F.exch b' a * F.twist b a' + F.twist b' a * F.exch b a') := by
  have h : ∀ x y z, F.par x * F.exch y z = (sg odd x z * sg odd x y) • (F.exch y z * F.par x) := fun x y z => by
    unfold exch
    rw [mul_smul_comm, ← mul_assoc, F.par_e, smul_mul_assoc, mul_assoc, F.par_comm x z, smul_mul_assoc, ← mul_assoc,
      smul_comm]
  unfold twist
  by_cases h1 : b = a' <;> by_cases h2 : b' = a
  · subst h1 h2
    simp only [ite_true]
    rw [h, h, sg_sq, sg_sq, one_smul, one_smul, add_comm, sg_comm]
  · subst h1
    simp only [ite_true, h2, ite_false, mul_zero, zero_mul, add_zero, zero_add]
    rw [h, smul_smul]
    congr 1
    rw [sg_comm odd a b]
    linear_combination (sg odd b a) * sg_sq odd b b'
  · subst h2
    simp only [ite_true, h1, ite_false, mul_zero, zero_mul, add_zero, zero_add]
    rw [h, smul_smul]
    congr 1
    rw [sg_comm odd b b']
    linear_combination -(sg odd b' b) * sg_sq odd b' a'
  · simp [h1, h2]

/-- The parities of two sites commute with the graded exchange. -/
theorem twist_twist (a a' b b' : Fin d) :
    sg odd b b' • (F.twist b a' * F.twist b' a) = sg odd a a' • (F.twist b' a * F.twist b a') := by
  unfold twist
  by_cases h1 : b = a' <;> by_cases h2 : b' = a
  · subst h1 h2
    simp only [ite_true]
    rw [F.par_comm, sg_comm]
  all_goals simp [h1, h2]

end Rep

/-- Bosons for the even colours and fermions for the odd ones, together with the parity. -/
structure Osc (R : Type*) [Ring R] [Algebra ℂ R] where
  c : Fin d → R
  cd : Fin d → R
  par : Fin d → R
  c_c : ∀ a b, c a * c b = sg odd a b • (c b * c a)
  cd_cd : ∀ a b, cd a * cd b = sg odd a b • (cd b * cd a)
  c_cd : ∀ a b, c a * cd b = (if a = b then 1 else 0) + sg odd a b • (cd b * c a)
  par_c : ∀ a b, par a * c b = sg odd a b • (c b * par a)
  par_cd : ∀ a b, par a * cd b = sg odd a b • (cd b * par a)
  par_comm : ∀ a b, par a * par b = par b * par a
  par_sq : ∀ a, par a * par a = 1

namespace Osc

variable {odd} {R : Type*} [Ring R] [Algebra ℂ R] (F : Osc odd R)

/-- `e_{ab} = c_a^† c_b`. -/
def e (a b : Fin d) : R := F.cd a * F.c b

/-- The number of particles. -/
def num : R := ∑ a, F.e a a

lemma e_mul (a b x y : Fin d) : F.e a b * F.e x y =
    (if b = x then F.e a y else 0) + sg odd b x • (F.cd a * F.cd x * (F.c b * F.c y)) := by
  unfold e
  rw [show F.cd a * F.c b * (F.cd x * F.c y) = F.cd a * (F.c b * F.cd x) * F.c y by simp only [mul_assoc], F.c_cd,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  congr 1
  · split_ifs <;> simp
  · simp only [mul_assoc]

/-- The commutation relation of the `e_{ab}` with signs. -/
lemma e_comm (a b x y : Fin d) : F.e a b * F.e x y =
    (sg odd a x * sg odd a y * sg odd b x * sg odd b y) • (F.e x y * F.e a b - if y = a then F.e x b else 0) +
      if b = x then F.e a y else 0 := by
  rw [F.e_mul a b x y, F.e_mul x y a b, F.cd_cd a x, F.c_c b y, add_sub_cancel_left, add_comm]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [sg_comm odd y a]
  linear_combination (sg odd b x * sg odd a x * sg odd b y) * (1 - sg_sq odd a y) - sg odd b x * sg odd a x * sg odd b y

lemma par_e (a x y : Fin d) : F.par a * F.e x y = (sg odd a x * sg odd a y) • (F.e x y * F.par a) := by
  unfold e
  rw [← mul_assoc, F.par_cd, smul_mul_assoc, mul_assoc, F.par_c, mul_smul_comm, smul_smul, mul_assoc]

/-- The operators `e_{ab}` of the oscillators. -/
def rep : Rep odd R where
  e := F.e
  par := F.par
  e_comm := F.e_comm
  par_e := F.par_e
  par_comm := F.par_comm
  par_sq := F.par_sq

lemma num_c (a : Fin d) : F.num * F.c a = F.c a * F.num - F.c a := by
  have h : ∀ b, F.e b b * F.c a = F.c a * F.e b b - if a = b then F.c a else 0 := fun b => by
    unfold e
    rw [mul_assoc, F.c_c b a, ← mul_assoc (F.c a), F.c_cd a b, add_mul, smul_mul_assoc, mul_smul_comm, sg_comm odd b a,
      mul_assoc]
    split_ifs with h
    · subst h; simp
    · simp
  unfold num
  rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => h b, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
  simp

/-- The square of the exchange. -/
theorem exch_sq (a c : Fin d) : ∑ b, (sg odd b c * sg odd a b) • (F.e b c * F.e a b) =
    (if c = a then F.num else 0) + sg odd a c • (F.e a c * (F.num - 1)) := by
  have h : ∀ b, (sg odd b c * sg odd a b) • (F.e b c * F.e a b) =
      (if c = a then F.e b b else 0) + sg odd a c • (F.cd a * (F.e b b * F.c c)) := fun b => by
    rw [F.e_mul b c a b, F.cd_cd b a, F.c_c c b, smul_add]
    congr 1
    · split_ifs with h
      · subst h; rw [sg_comm odd b c, sg_sq, one_smul]
      · rw [smul_zero]
    · unfold e
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      congr 1
      rw [sg_comm odd b c, sg_comm odd b a, sg_comm odd c a]
      linear_combination (sg odd a b * sg odd a b * sg odd a c) * sg_sq odd c b + sg odd a c * sg_sq odd a b
  rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · split_ifs <;> simp [num]
  · rw [show ∑ b, F.e b b = F.num from rfl, F.num_c]
    unfold e
    rw [mul_sub, mul_sub, mul_one, mul_assoc]

end Osc

end Kpz.Graded
