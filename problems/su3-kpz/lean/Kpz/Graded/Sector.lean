import Kpz.Graded.Fock

/-!
# The register with `s` particles

The states with `s` particles whose bosons have even colours and whose fermions have odd colours form a finite set
`Sec odd s`. An operator that maps such states to such states is restricted to them as a matrix (`mat`). For the
operators `e_{ab}` this gives the matrices of a register:

* `reg odd s`: they satisfy the commutation relations of `Rep`;
* `reg_star`, `reg_par_star`: `(e_{ab})ᴴ = e_{ba}` and the parity is Hermitian;
* `reg_sq`: `Σ_b ε_{bc} ε_{ab} e_{bc} e_{ab} = δ_{ac} s + (s - 1) ε_{ac} e_{ac}`;
* `reg_sum`: `Σ_a e_{aa} = s`.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexConjugate

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd]

/-- The states with `s` particles: bosons of even colours and fermions of odd colours. -/
def OfSec (s : ℕ) (x : Occ d) : Prop :=
  (∀ a, odd a → x.1 a = 0) ∧ (∀ a ∈ x.2, odd a) ∧ (∑ a, x.1 a) + x.2.card = s

/-- The finite set of states with `s` particles. -/
abbrev Sec (s : ℕ) : Type := {x : Occ d // OfSec odd s x}

variable {odd}

lemma OfSec.le {s : ℕ} {x : Occ d} (h : OfSec odd s x) (a : Fin d) : x.1 a ≤ s := by
  have h1 := single_le_sum (f := x.1) (fun i _ => Nat.zero_le _) (mem_univ a)
  have h2 := h.2.2
  omega

instance (s : ℕ) : Fintype (Sec odd s) :=
  Fintype.ofInjective (β := (Fin d → Fin (s + 1)) × Finset (Fin d))
    (fun x => (fun a => ⟨x.1.1 a, Nat.lt_succ_of_le (x.2.le a)⟩, x.1.2)) fun x y h => by
      apply Subtype.ext
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine Prod.ext (funext fun a => ?_) h2
      exact congrArg Fin.val (congrFun h1 a)

/-! ### Operators between states with a fixed number of particles -/

/-- The operator maps states with `s` particles to states with `t` particles. -/
def Shift (odd : Fin d → Prop) (T : Op d) (s t : ℕ) : Prop :=
  ∀ x y, OfSec odd s y → T (Pi.single y 1) x ≠ 0 → OfSec odd t x

/-- An operator applied to a function supported on the states with `s` particles. -/
lemma apply_eq_sum (T : Op d) {s : ℕ} {φ : Occ d → ℂ} (hφ : ∀ x, φ x ≠ 0 → OfSec odd s x) (x : Occ d) :
    T φ x = ∑ z : Sec odd s, φ z.1 * T (Pi.single z.1 1) x := by
  have e : φ = ∑ z : Sec odd s, φ z.1 • Pi.single z.1 (1 : ℂ) := by
    funext y
    rw [Finset.sum_apply]
    by_cases h : φ y = 0
    · rw [h]
      refine (sum_eq_zero fun z _ => ?_).symm
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hz : y = z.1
      · rw [← hz, h, zero_mul]
      · rw [Pi.single_eq_of_ne hz, mul_zero]
    · rw [sum_eq_single (⟨y, hφ y h⟩ : Sec odd s)]
      · simp
      · intro z _ hz
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h' => hz (Subtype.ext h'.symm)), smul_zero]
      · simp
  conv_lhs => rw [e]
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun z _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]

lemma mul_apply_eq_sum {T S : Op d} {s t : ℕ} (hS : Shift odd S s t) (x : Occ d) {y : Occ d} (hy : OfSec odd s y) :
    (T * S) (Pi.single y 1) x = ∑ z : Sec odd t, S (Pi.single y 1) z.1 * T (Pi.single z.1 1) x := by
  rw [Module.End.mul_apply]
  exact apply_eq_sum T (fun z hz => hS z y hy hz) x

lemma Shift.mul {T S : Op d} {s t u : ℕ} (hT : Shift odd T t u) (hS : Shift odd S s t) : Shift odd (T * S) s u :=
  fun x y hy h => by
    rw [mul_apply_eq_sum hS x hy] at h
    obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hT x z.1 z.2 (right_ne_zero_of_mul hz)

/-- The matrix of an operator on the states with `s` particles. -/
def mat (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) (T : Op d) : Matrix (Sec odd s) (Sec odd s) ℂ :=
  Matrix.of fun x y => T (Pi.single y.1 1) x.1

lemma mat_apply (s : ℕ) (T : Op d) (x y : Sec odd s) : mat odd s T x y = T (Pi.single y.1 1) x.1 := rfl

lemma mat_mul {s : ℕ} (T : Op d) {S : Op d} (hS : Shift odd S s s) : mat odd s (T * S) = mat odd s T * mat odd s S := by
  ext x y
  rw [mat_apply, mul_apply_eq_sum hS x.1 y.2, Matrix.mul_apply]
  exact sum_congr rfl fun z _ => mul_comm _ _

lemma mat_add (s : ℕ) (T S : Op d) : mat odd s (T + S) = mat odd s T + mat odd s S := rfl

lemma mat_sub (s : ℕ) (T S : Op d) : mat odd s (T - S) = mat odd s T - mat odd s S := rfl

lemma mat_smul (s : ℕ) (c : ℂ) (T : Op d) : mat odd s (c • T) = c • mat odd s T := rfl

lemma mat_zero (s : ℕ) : mat odd s (0 : Op d) = 0 := rfl

lemma mat_one (s : ℕ) : mat odd s (1 : Op d) = 1 := by
  ext x y
  rw [mat_apply, Module.End.one_apply, Matrix.one_apply, Pi.single_apply]
  simp only [Subtype.ext_iff]

lemma mat_sum {ι : Type*} (s : ℕ) (I : Finset ι) (T : ι → Op d) :
    mat odd s (∑ i ∈ I, T i) = ∑ i ∈ I, mat odd s (T i) := by
  ext x y
  rw [mat_apply, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply]
  rfl

lemma mat_ite (s : ℕ) (P : Prop) [Decidable P] (T : Op d) :
    mat odd s (if P then T else 0) = if P then mat odd s T else 0 := by split_ifs <;> rfl

/-! ### The oscillators -/

lemma bos_single (a : Fin d) (x y : Occ d) :
    bos a (Pi.single y 1) x = if up x.1 a = y.1 ∧ x.2 = y.2 then (√((x.1 a : ℝ) + 1) : ℂ) else 0 := by
  rw [bos_apply, Pi.single_apply]
  simp only [Prod.ext_iff, mul_ite, mul_one, mul_zero]

lemma bosd_single (a : Fin d) (x y : Occ d) :
    bosd a (Pi.single y 1) x = if down x.1 a = y.1 ∧ x.2 = y.2 then (√(x.1 a : ℝ) : ℂ) else 0 := by
  rw [bosd_apply, Pi.single_apply]
  simp only [Prod.ext_iff, mul_ite, mul_one, mul_zero]

lemma fer_single (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) (x y : Occ d) :
    fer A (Pi.single y 1) x = if x.1 = y.1 then A x.2 y.2 else 0 := by
  rw [fer_apply]
  simp only [Pi.single_apply, Prod.ext_iff]
  by_cases h : x.1 = y.1
  · simp [h]
  · simp [h]

variable (odd)

/-- The creation operators are the adjoints of the annihilation operators. -/
lemma osc_adjoint (a : Fin d) (x z : Occ d) :
    (osc odd).cd a (Pi.single z 1) x = conj ((osc odd).c a (Pi.single x 1) z) := by
  show (if odd a then fer (fockC d a)ᴴ else bosd a) (Pi.single z 1) x =
    conj ((if odd a then fer (fockC d a) else bos a) (Pi.single x 1) z)
  split_ifs with h
  · rw [fer_single, fer_single, conjTranspose_apply]
    simp only [eq_comm (a := x.1)]
    split_ifs <;> simp
  · rw [bosd_single, bos_single]
    by_cases h0 : x.1 a = 0
    · have h1 : ¬(up z.1 a = x.1 ∧ z.2 = x.2) := fun h' => by
        have := congrFun h'.1 a
        rw [up_self, h0] at this; omega
      rw [ite_eq_right h1, h0]; simp
    · have h1 : (down x.1 a = z.1 ∧ x.2 = z.2) ↔ (up z.1 a = x.1 ∧ z.2 = x.2) := by
        constructor
        · rintro ⟨h2, h3⟩; exact ⟨by rw [← h2, up_down _ h0], h3.symm⟩
        · rintro ⟨h2, h3⟩; exact ⟨by rw [← h2, down_up], h3.symm⟩
      by_cases h2 : up z.1 a = x.1 ∧ z.2 = x.2
      · rw [ite_eq_left (h1.2 h2), ite_eq_left h2, Complex.conj_ofReal, ← h2.1, up_self]
        push_cast; rfl
      · rw [ite_eq_right (fun h' => h2 (h1.1 h')), ite_eq_right h2, map_zero]

lemma sum_up (N : Fin d → ℕ) (a : Fin d) : ∑ b, up N a b = ∑ b, N b + 1 := by
  unfold up
  rw [sum_update_of_mem (mem_univ a), add_right_comm, ← sum_sdiff (subset_univ ({a} : Finset (Fin d))), sum_singleton]
  ring

/-- An annihilation operator lowers the number of particles by one. -/
lemma ofSec_c (a : Fin d) (s : ℕ) {x y : Occ d} (h : (osc odd).c a (Pi.single y 1) x ≠ 0) :
    OfSec odd (s + 1) y ↔ OfSec odd s x := by
  change (if odd a then fer (fockC d a) else bos a) (Pi.single y 1) x ≠ 0 at h
  split_ifs at h with ha
  · rw [fer_single] at h
    split_ifs at h with h1
    · rw [fockC_apply] at h
      split_ifs at h with h2
      · obtain ⟨h3, h4⟩ := h2
        have h5 : x.2.card + 1 = y.2.card := by rw [h4]; exact card_erase_add_one h3
        constructor
        · rintro ⟨g1, g2, g3⟩
          refine ⟨h1 ▸ g1, fun b hb => g2 b ?_, by rw [h1]; omega⟩
          rw [h4] at hb; exact mem_of_mem_erase hb
        · rintro ⟨g1, g2, g3⟩
          refine ⟨h1 ▸ g1, fun b hb => ?_, by rw [← h1]; omega⟩
          rcases eq_or_ne b a with rfl | hba
          · exact ha
          · exact g2 b (by rw [h4]; exact mem_erase.2 ⟨hba, hb⟩)
      · exact absurd rfl h
    · exact absurd rfl h
  · rw [bos_single] at h
    split_ifs at h with h1
    · have h2 : ∀ b, odd b → y.1 b = x.1 b := fun b hb => by
        rw [← h1.1, up_ne _ (by rintro rfl; exact ha hb)]
      have h3 : ∑ b, y.1 b = ∑ b, x.1 b + 1 := by rw [← h1.1, sum_up]
      constructor
      · rintro ⟨g1, g2, g3⟩
        exact ⟨fun b hb => (h2 b hb) ▸ g1 b hb, h1.2 ▸ g2, by rw [h1.2]; omega⟩
      · rintro ⟨g1, g2, g3⟩
        exact ⟨fun b hb => (h2 b hb).trans (g1 b hb), h1.2 ▸ g2, by rw [← h1.2]; omega⟩
    · exact absurd rfl h

lemma shift_c (a : Fin d) (s : ℕ) : Shift odd ((osc odd).c a) (s + 1) s :=
  fun _ _ hy h => (ofSec_c odd a s h).1 hy

lemma shift_cd (a : Fin d) (s : ℕ) : Shift odd ((osc odd).cd a) s (s + 1) := fun x y hy h => by
  rw [osc_adjoint] at h
  exact (ofSec_c odd a s (fun h' => h (by rw [h', map_zero]))).2 hy

lemma shift_c_zero (a : Fin d) : ∀ x y, OfSec odd 0 y → (osc odd).c a (Pi.single y 1) x = 0 := fun x y hy => by
  by_contra h
  have h1 : OfSec odd (∑ b, x.1 b + x.2.card + 1) y ∨ ¬OfSec odd (∑ b, x.1 b + x.2.card + 1) y := em _
  change (if odd a then fer (fockC d a) else bos a) (Pi.single y 1) x ≠ 0 at h
  have hy2 := hy.2.2
  split_ifs at h with ha
  · rw [fer_single] at h
    split_ifs at h with h2
    · have h3 := isDeg_fockC a _ _ h
      omega
    · exact h rfl
  · rw [bos_single] at h
    split_ifs at h with h2
    · have h3 : ∑ b, y.1 b = ∑ b, x.1 b + 1 := by rw [← h2.1, sum_up]
      omega
    · exact h rfl

lemma shift_e (a b : Fin d) (s : ℕ) : Shift odd ((osc odd).e a b) s s := by
  rcases s with _ | s
  · intro x y hy h
    exact absurd (by
      show ((osc odd).cd a) ((osc odd).c b (Pi.single y 1)) x = 0
      rw [show (osc odd).c b (Pi.single y 1) = 0 from funext fun z => shift_c_zero odd b z y hy, map_zero]; rfl) h
  · exact (shift_cd odd a s).mul (shift_c odd b s)

lemma par_single (a : Fin d) (x y : Occ d) :
    (osc odd).par a (Pi.single y 1) x = if x = y then (if odd a then (-1 : ℂ) ^ y.2.card else 1) else 0 := by
  show (if odd a then fer (parity d) else 1) (Pi.single y 1) x = _
  by_cases ha : odd a
  · rw [ite_eq_left ha, ite_eq_left ha, fer_single, parity, diagonal_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right h]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) h
      · rfl
      · rfl
  · rw [ite_eq_right ha, ite_eq_right ha, Module.End.one_apply, Pi.single_apply]

lemma shift_par (a : Fin d) (s : ℕ) : Shift odd ((osc odd).par a) s s := fun x y hy h => by
  rw [par_single] at h
  split_ifs at h with h1
  · exact h1 ▸ hy
  · exact h1 ▸ hy
  · exact absurd rfl h

/-! ### The register -/

/-- The operators `e_{ab}` and the parity on the states with `s` particles. -/
def reg (s : ℕ) : Rep odd (Matrix (Sec odd s) (Sec odd s) ℂ) where
  e a b := mat odd s ((osc odd).e a b)
  par a := mat odd s ((osc odd).par a)
  e_comm a b x y := by
    rw [← mat_mul _ (shift_e odd x y s), ← mat_mul _ (shift_e odd a b s), (osc odd).e_comm a b x y, mat_add, mat_smul,
      mat_sub, mat_ite, mat_ite]
  par_e a x y := by
    rw [← mat_mul _ (shift_e odd x y s), ← mat_mul _ (shift_par odd a s), (osc odd).par_e a x y, mat_smul]
  par_comm a b := by
    rw [← mat_mul _ (shift_par odd b s), ← mat_mul _ (shift_par odd a s), (osc odd).par_comm a b]
  par_sq a := by
    rw [← mat_mul _ (shift_par odd a s), (osc odd).par_sq a, mat_one]

lemma reg_e (s : ℕ) (a b : Fin d) : (reg odd s).e a b = mat odd s ((osc odd).e a b) := rfl

/-- The parity is diagonal, with entries `±1`. -/
lemma reg_par (s : ℕ) (a : Fin d) :
    (reg odd s).par a = diagonal fun x => if odd a then (-1 : ℂ) ^ x.1.2.card else 1 := by
  ext x y
  show (osc odd).par a (Pi.single y.1 1) x.1 = _
  rw [par_single, diagonal_apply]
  simp only [Subtype.ext_iff]
  split_ifs with h1 <;> simp_all

lemma reg_par_star (s : ℕ) (a : Fin d) : ((reg odd s).par a)ᴴ = (reg odd s).par a := by
  rw [reg_par, diagonal_conjTranspose]
  congr 1; funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The matrix entries of `e_{ab}` in terms of the annihilation operators. -/
lemma e_entry (s : ℕ) (a b : Fin d) (x y : Occ d) (hy : OfSec odd (s + 1) y) :
    (osc odd).e a b (Pi.single y 1) x =
      ∑ z : Sec odd s, (osc odd).c b (Pi.single y 1) z.1 * conj ((osc odd).c a (Pi.single x 1) z.1) := by
  unfold Osc.e
  rw [mul_apply_eq_sum (shift_c odd b s) x hy]
  exact sum_congr rfl fun z _ => by rw [osc_adjoint]

theorem reg_star (s : ℕ) (a b : Fin d) : ((reg odd s).e a b)ᴴ = (reg odd s).e b a := by
  ext x y
  rw [conjTranspose_apply, reg_e, reg_e, mat_apply, mat_apply]
  rcases s with _ | s
  · have h : ∀ a b (u v : Sec odd 0), (osc odd).e a b (Pi.single v.1 1) u.1 = 0 := fun a b u v => by
      show ((osc odd).cd a) ((osc odd).c b (Pi.single v.1 1)) u.1 = 0
      rw [show (osc odd).c b (Pi.single v.1 1) = 0 from funext fun z => shift_c_zero odd b z v.1 v.2, map_zero]; rfl
    rw [h, h, star_zero]
  · rw [e_entry odd s a b _ _ x.2, e_entry odd s b a _ _ y.2, star_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_conj, mul_comm]

/-- The number operator of one colour is diagonal. -/
lemma osc_e_self (a : Fin d) (x y : Occ d) :
    (osc odd).e a a (Pi.single y 1) x =
      if x = y then (if odd a then (if a ∈ y.2 then (1 : ℂ) else 0) else (y.1 a : ℂ)) else 0 := by
  by_cases ha : odd a
  · have h1 : (osc odd).e a a = fer ((fockCAR d).e a a) := by
      show (if odd a then fer (fockC d a)ᴴ else bosd a) * (if odd a then fer (fockC d a) else bos a) = _
      rw [ite_eq_left ha, ite_eq_left ha, ← fer_mul]; rfl
    rw [h1, fer_single, fockCAR_e_apply, ite_eq_left ha]
    by_cases h : x = y
    · subst h
      by_cases h2 : a ∈ x.2 <;> simp [h2, jsg_mul_self]
    · rw [ite_eq_right h]
      split_ifs with h2 h3
      · refine absurd (Prod.ext h2 ?_) h
        rw [← insert_erase h3.2.1, ← h3.2.2, insert_erase h3.1]
      · rfl
      · rfl
  · have h1 : (osc odd).e a a = bosd a * bos a := by
      show (if odd a then fer (fockC d a)ᴴ else bosd a) * (if odd a then fer (fockC d a) else bos a) = _
      rw [ite_eq_right ha, ite_eq_right ha]
    rw [h1, ite_eq_right ha, Module.End.mul_apply, bosd_apply, bos_single]
    by_cases h0 : x.1 a = 0
    · rw [h0]
      split_ifs with h2 h3 h3
      · rw [← h3, h0]; simp
      · simp
      · rw [← h3, h0]; simp
      · simp
    · simp only [up_down _ h0, down_self]
      have h2 : (((x.1 a - 1 : ℕ) : ℝ) + 1) = x.1 a := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]; push_cast; ring
      have h3 : ((√(x.1 a : ℝ) : ℝ) : ℂ) * ((√(x.1 a : ℝ) : ℝ) : ℂ) = (x.1 a : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
      simp only [← Prod.ext_iff]
      split_ifs with h4
      · rw [h2, h3, h4]
      · rw [mul_zero]

/-- The number of particles of colour `a` in a state. -/
def cnt (a : Fin d) (x : Occ d) : ℕ := if odd a then (if a ∈ x.2 then 1 else 0) else x.1 a

lemma reg_e_self (s : ℕ) (a : Fin d) : (reg odd s).e a a = diagonal fun x => (cnt odd a x.1 : ℂ) := by
  ext x y
  rw [reg_e, mat_apply, osc_e_self, diagonal_apply]
  simp only [Subtype.ext_iff, cnt]
  split_ifs <;> simp_all

lemma sum_cnt {s : ℕ} (x : Sec odd s) : ∑ a, cnt odd a x.1 = s := by
  have h1 : ∀ a, cnt odd a x.1 = x.1.1 a + if a ∈ x.1.2 then 1 else 0 := fun a => by
    unfold cnt
    by_cases ha : odd a
    · rw [ite_eq_left ha, x.2.1 a ha, zero_add]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (x.2.2.1 a h)), add_zero]
  rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
  exact x.2.2.2

/-- The number of particles is `s`. -/
theorem reg_sum (s : ℕ) : ∑ a, (reg odd s).e a a = (s : ℂ) • 1 := by
  rw [sum_congr rfl fun a _ => reg_e_self odd s a]
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [diagonal_apply_eq, ite_true, smul_eq_mul, mul_one]
    rw [← Nat.cast_sum, sum_cnt]
  · simp [diagonal_apply_ne _ h, h]

/-- The square of the exchange on the states with `s` particles. -/
theorem reg_sq (s : ℕ) (a c : Fin d) :
    ∑ b, (sg odd b c * sg odd a b) • ((reg odd s).e b c * (reg odd s).e a b) =
      (if c = a then (s : ℂ) • 1 else 0) + ((s - 1 : ℂ) * sg odd a c) • (reg odd s).e a c := by
  have h1 : mat odd s (osc odd).num = (s : ℂ) • 1 := by
    rw [Osc.num, mat_sum]; exact reg_sum odd s
  have h2 : Shift odd ((osc odd).num - 1) s s := fun x y hy h => by
    by_contra h3
    have hne : x ≠ y := fun h' => h3 (h' ▸ hy)
    refine h ?_
    rw [LinearMap.sub_apply, Pi.sub_apply, Module.End.one_apply, Pi.single_eq_of_ne hne, sub_zero, Osc.num,
      LinearMap.sum_apply, Finset.sum_apply]
    exact sum_eq_zero fun b _ => by rw [osc_e_self, ite_eq_right hne]
  have h := congrArg (mat odd s) ((osc odd).exch_sq a c)
  rw [mat_sum, mat_add, mat_ite, h1, mat_smul, mat_mul _ h2, mat_sub, h1, mat_one] at h
  rw [show (fun b => (sg odd b c * sg odd a b) • ((reg odd s).e b c * (reg odd s).e a b)) =
    fun b => mat odd s ((sg odd b c * sg odd a b) • ((osc odd).e b c * (osc odd).e a b)) from funext fun b => by
      rw [mat_smul, mat_mul _ (shift_e odd a b s)]; rfl, h, ← reg_e]
  congr 1
  rw [show (s : ℂ) • (1 : Matrix (Sec odd s) (Sec odd s) ℂ) - 1 = (s - 1 : ℂ) • 1 by rw [sub_smul, one_smul],
    mul_smul_comm, mul_one, smul_smul, mul_comm]

end Kpz.Graded
