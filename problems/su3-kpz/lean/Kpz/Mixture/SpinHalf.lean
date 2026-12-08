import Kpz.Mixture.Ladder
import Kpz.Experiment.Fsim

/-!
# Spin sectors of an `SU(2)`-invariant evolution of qubits

Setting of thm:mixture for `d = 2`: `W` is an operator on `(ℂ²)^{⊗L}` commuting with
`g^{⊗L}` for every `g ∈ SU(2)` (`SU2Invariant`), `A` is a set of sites and
`Q_A = Σ_{x ∈ A} σ^z_x / 2` (`spinZ A` in the product basis).  The hypotheses of the ladder step
`Kpz.Mixture.sector_weight_step` are verified with `S^+ = Σ_{x ∈ A} σ^+_x` and
`T^+ = Σ_{x ∉ A} σ^+_x`, and the spin flip gives the evenness of the sector weights:

* `secWeight_spin_step`: the weight of the transfer sector `m + 1` is at most that of the sector
  `m`, for `m > -1`;
* `secWeight_spin_neg`: the sectors `s` and `-s` have the same weight.
-/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace Kpz.Mixture

open Kpz.CurrentBound
open Kpz.Lax Kpz.Experiment

variable {d L : ℕ} [NeZero d]

/-- `W` commutes with `g^{⊗L}` for every `g ∈ SU(2)` (thm:mixture). -/
def SU2Invariant (W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ) : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g * gᴴ = 1 → g.det = 1 → tp g * W = W * tp g

/-- `Σ_{i ∈ A} X_i`. -/
def totalOp (A : Finset (Fin L)) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  ∑ i ∈ A, loc i X

/-- The eigenvalue of `σ^z / 2` on the basis vector `a`. -/
def halfSpin (a : Fin 2) : ℝ := if a = 0 then 1 / 2 else -1 / 2

/-- The charge `Q_A = Σ_{x ∈ A} σ^z_x / 2` in the product basis. -/
def spinZ (A : Finset (Fin L)) (σ : Cfg 2 L) : ℝ := ∑ i ∈ A, halfSpin (σ i)

/-! ### Algebra of the total spin operators -/

lemma totalOp_conjTranspose (A : Finset (Fin L)) (X : Matrix (Fin d) (Fin d) ℂ) :
    (totalOp A X)ᴴ = totalOp A Xᴴ := by
  unfold totalOp
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => conjTranspose_loc i X

lemma totalOp_add (A : Finset (Fin L)) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    totalOp A (X + Y) = totalOp A X + totalOp A Y := by
  unfold totalOp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => loc_add i X Y

lemma totalOp_smul (A : Finset (Fin L)) (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    totalOp A (c • X) = c • totalOp A X := by
  unfold totalOp
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => loc_smul i c X

lemma totalOp_add_compl (A : Finset (Fin L)) (X : Matrix (Fin d) (Fin d) ℂ) :
    totalOp A X + totalOp Aᶜ X = totalOp univ X := Finset.sum_add_sum_compl A _

lemma totalOp_commute {A B : Finset (Fin L)} (h : Disjoint A B) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    totalOp A X * totalOp B Y = totalOp B Y * totalOp A X := by
  have : Commute (totalOp A X) (totalOp B Y) := by
    unfold totalOp
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
    exact loc_comm (fun e => (Finset.disjoint_left.1 h hi) (by rw [e]; exact hj)) X Y
  exact this.eq

lemma totalOp_commutator (A : Finset (Fin L)) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    totalOp A X * totalOp A Y - totalOp A Y * totalOp A X = totalOp A (X * Y - Y * X) := by
  unfold totalOp
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := A) (t := A)
    (f := fun i j => loc i Y * loc j X), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [loc_mul_loc, loc_mul_loc, loc_sub]
  · intro j _ hji
    rw [loc_comm (Ne.symm hji) X Y, sub_self]
  · intro h; exact absurd hi h

lemma totalOp_diagonal (A : Finset (Fin L)) (f : Fin d → ℂ) :
    totalOp A (diagonal f) = diagonal fun σ : Cfg d L => ∑ i ∈ A, f (σ i) := by
  unfold totalOp
  ext w w'
  rw [Matrix.sum_apply]
  simp only [loc_diagonal, diagonal_apply]
  by_cases h : w = w'
  · simp [h]
  · simp [h]

lemma eu_conjTranspose : (eu (0 : Fin 2) 1)ᴴ = eu (1 : Fin 2) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eu_apply, conjTranspose_apply]

lemma eu_commutator : eu (0 : Fin 2) 1 * eu (1 : Fin 2) 0 - eu (1 : Fin 2) 0 * eu (0 : Fin 2) 1 =
    diagonal fun a => (2 : ℂ) * (halfSpin a : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eu_apply, Matrix.mul_apply, halfSpin] <;> norm_num

/-- `[S^+_A, S^-_A] = 2 Q_A`. -/
lemma spin_commutator (A : Finset (Fin L)) :
    totalOp A (eu 0 1) * (totalOp A (eu 0 1))ᴴ - (totalOp A (eu 0 1))ᴴ * totalOp A (eu 0 1) =
      (2 : ℂ) • diagonal fun σ => ((spinZ A σ : ℝ) : ℂ) := by
  rw [totalOp_conjTranspose, eu_conjTranspose, totalOp_commutator, eu_commutator, totalOp_diagonal]
  ext w w'
  simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul, spinZ]
  by_cases h : w = w'
  · rw [if_pos h, if_pos h, Complex.ofReal_sum, Finset.mul_sum]
  · rw [if_neg h, if_neg h, mul_zero]

/-- A nonzero matrix element of `Σ_{i ∈ S} X_i` changes exactly one site of `S`. -/
lemma totalOp_ne_zero {S : Finset (Fin L)} {X : Matrix (Fin d) (Fin d) ℂ} {y z : Cfg d L}
    (h : totalOp S X y z ≠ 0) : ∃ i ∈ S, X (y i) (z i) ≠ 0 ∧ ∀ j, j ≠ i → y j = z j := by
  unfold totalOp at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [loc_apply] at hne
  by_cases hz : z = Function.update y i (z i)
  · rw [if_pos hz] at hne
    refine ⟨i, hi, hne, fun j hj => ?_⟩
    rw [hz, Function.update_of_ne hj]
  · rw [if_neg hz] at hne
    exact absurd rfl hne

/-- A nonzero matrix element of `Σ_{i ∈ S} σ^+_i` raises exactly one spin of `S`. -/
lemma totalOp_up_ne_zero {S : Finset (Fin L)} {y z : Cfg 2 L}
    (h : totalOp S (eu 0 1) y z ≠ 0) : ∃ i ∈ S, y i = 0 ∧ z i = 1 ∧ ∀ j, j ≠ i → y j = z j := by
  unfold totalOp at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [loc_apply] at hne
  by_cases hz : z = Function.update y i (z i)
  · rw [if_pos hz, eu_apply] at hne
    have h2 : (0 : Fin 2) = y i ∧ (1 : Fin 2) = z i := by
      by_contra hc
      exact hne (if_neg hc)
    refine ⟨i, hi, h2.1.symm, h2.2.symm, fun j hj => ?_⟩
    rw [hz, Function.update_of_ne hj]
  · rw [if_neg hz] at hne
    exact absurd rfl hne

lemma spinZ_sub_of_raise (A : Finset (Fin L)) {y z : Cfg 2 L} {i : Fin L} (hy : y i = 0)
    (hz : z i = 1) (hj : ∀ j, j ≠ i → y j = z j) :
    spinZ A y = spinZ A z + if i ∈ A then 1 else 0 := by
  unfold spinZ
  rw [← Finset.sum_ite_eq' A i (fun _ => (1 : ℝ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · rw [h, if_pos rfl, hy, hz]
    norm_num [halfSpin]
  · rw [if_neg h, hj j h, add_zero]

lemma shifts_up_of_subset {A S : Finset (Fin L)} (hS : S ⊆ A) :
    Shifts (spinZ A) 1 (totalOp S (eu 0 1)) := by
  intro y z h
  obtain ⟨i, hi, hy, hz, hj⟩ := totalOp_up_ne_zero h
  rw [spinZ_sub_of_raise A hy hz hj, if_pos (hS hi)]

lemma shifts_up_of_disjoint {A S : Finset (Fin L)} (hS : Disjoint S A) :
    Shifts (spinZ A) 0 (totalOp S (eu 0 1)) := by
  intro y z h
  obtain ⟨i, hi, hy, hz, hj⟩ := totalOp_up_ne_zero h
  rw [spinZ_sub_of_raise A hy hz hj, if_neg (Finset.disjoint_left.1 hS hi)]

/-! ### From the group to the Lie algebra -/

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operator commuting with the one-parameter group `e^{uT}` commutes with `T`. -/
lemma commute_of_commute_exp {T W : Matrix ι ι ℂ}
    (h : ∀ u : ℝ, exp (u • T) * W = W * exp (u • T)) : T * W = W * T := by
  have hd : HasDerivAt (fun u : ℝ => exp (u • T)) (exp ((0 : ℝ) • T) * T) 0 :=
    hasDerivAt_exp_smul_const T 0
  have h1 : HasDerivAt (fun u : ℝ => exp (u • T) * W - W * exp (u • T))
      (exp ((0 : ℝ) • T) * T * W - W * (exp ((0 : ℝ) • T) * T)) 0 :=
    (hd.mul_const W).sub (hd.const_mul W)
  have h2 : (fun u : ℝ => exp (u • T) * W - W * exp (u • T)) = fun _ => 0 := by
    funext u; rw [h u, sub_self]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (0 : Matrix ι ι ℂ))
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, sub_eq_zero] at h3
  exact h3

end Generic

lemma list_rotation (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) : ∀ l : List (Fin L),
    chargeRotation ((l.map fun j => loc j q).sum) u = (l.map fun j => loc j (chargeRotation q u)).prod
  | [] => by simp [chargeRotation, NormedSpace.exp_zero]
  | j :: l => by
    have hc : Commute (loc j q) ((l.map fun k => loc k q).sum) := by
      refine Commute.list_sum_right _ _ fun b hb => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hb
      by_cases hjk : j = k
      · subst hjk; exact Commute.refl _
      · exact loc_comm hjk q q
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, rotation_sum hc, rotation_loc,
      list_rotation q u l]

/-- `(e^{iuq})^{⊗L} = e^{iu Σ_x q_x}`. -/
lemma tp_rotation (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :
    (tp (chargeRotation q u) : Matrix (Cfg d L) (Cfg d L) ℂ) = chargeRotation (totalOp univ q) u := by
  unfold totalOp
  rw [Fin.sum_univ_def, list_rotation, tpS_list _ _ (List.nodup_finRange L)]
  unfold tpS tp
  refine congrArg tpv (funext fun i => ?_)
  simp

/-- The Pauli matrix `σ^x`. -/
def sigX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ^y`. -/
def sigY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

lemma sigX_herm : sigXᴴ = sigX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigX, conjTranspose_apply]

lemma sigY_herm : sigYᴴ = sigY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigY, conjTranspose_apply]

lemma sigX_sq : (Complex.I • sigX) * (Complex.I • sigX) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigX, Matrix.mul_apply, Fin.sum_univ_two]

lemma sigY_sq : (Complex.I • sigY) * (Complex.I • sigY) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigY, Matrix.mul_apply, Fin.sum_univ_two]

lemma chargeRotation_eq (q : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ) :
    chargeRotation q u = exp (u • (Complex.I • q)) := by
  unfold chargeRotation
  rw [← Complex.coe_smul u, smul_smul]

lemma det_rotation_sigX (u : ℝ) : (chargeRotation sigX u).det = 1 := by
  rw [chargeRotation_eq, exp_smul_of_sq_eq_neg_one sigX_sq, Matrix.det_fin_two]
  have h := Complex.cos_sq_add_sin_sq (u : ℂ)
  simp [sigX]
  linear_combination h - (Complex.sin u) ^ 2 * Complex.I_sq

lemma det_rotation_sigY (u : ℝ) : (chargeRotation sigY u).det = 1 := by
  rw [chargeRotation_eq, exp_smul_of_sq_eq_neg_one sigY_sq, Matrix.det_fin_two]
  have h := Complex.cos_sq_add_sin_sq (u : ℂ)
  simp [sigY]
  linear_combination h

lemma commute_total_of_rotations {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ} (hW : SU2Invariant W)
    {q : Matrix (Fin 2) (Fin 2) ℂ} (hq : qᴴ = q) (hdet : ∀ u : ℝ, (chargeRotation q u).det = 1) :
    totalOp univ q * W = W * totalOp univ q := by
  have h1 : ∀ u : ℝ, exp (u • (Complex.I • totalOp univ q)) * W =
      W * exp (u • (Complex.I • totalOp univ q)) := by
    intro u
    have hu : chargeRotation q u * (chargeRotation q u)ᴴ = 1 := by
      rw [rotation_adjoint hq, rotation_inverse]
    have h := hW _ hu (hdet u)
    rw [tp_rotation] at h
    unfold chargeRotation at h
    rw [← Complex.coe_smul u, smul_smul]
    exact h
  have h2 := commute_of_commute_exp h1
  rw [Matrix.smul_mul, Matrix.mul_smul] at h2
  exact smul_right_injective _ Complex.I_ne_zero h2

lemma eu_eq_sig : eu (0 : Fin 2) 1 = (1 / 2 : ℂ) • sigX + (Complex.I / 2) • sigY := by
  ext i j
  have hI : Complex.I / 2 * Complex.I = -(1 / 2) := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring
  fin_cases i <;> fin_cases j <;> simp [eu_apply, sigX, sigY, hI] <;> norm_num

/-- An `SU(2)`-invariant operator commutes with the total raising operator. -/
lemma commute_total_up {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ} (hW : SU2Invariant W) :
    totalOp univ (eu 0 1) * W = W * totalOp univ (eu 0 1) := by
  have hx := commute_total_of_rotations hW sigX_herm det_rotation_sigX
  have hy := commute_total_of_rotations hW sigY_herm det_rotation_sigY
  rw [eu_eq_sig, totalOp_add, totalOp_smul, totalOp_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hx, hy]

/-- An `SU(2)`-invariant operator commutes with the total lowering operator. -/
lemma commute_total_down {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ} (hW : SU2Invariant W) :
    (totalOp univ (eu 0 1))ᴴ * W = W * (totalOp univ (eu 0 1))ᴴ := by
  have hx := commute_total_of_rotations hW sigX_herm det_rotation_sigX
  have hy := commute_total_of_rotations hW sigY_herm det_rotation_sigY
  rw [totalOp_conjTranspose, eu_eq_sig, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    sigX_herm, sigY_herm, totalOp_add, totalOp_smul, totalOp_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hx, hy]

/-- **Ladder step for qubits**: for an `SU(2)`-invariant `W` and `m > -1`, the weight of the
transfer sector `m + 1` of the charge `Q_A` is at most the weight of the sector `m`. -/
theorem secWeight_spin_step {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ} (hW : SU2Invariant W)
    (A : Finset (Fin L)) {m : ℝ} (hm : -1 < m) :
    secWeight (spinZ A) (m + 1) W ≤ secWeight (spinZ A) m W := by
  have hdisj : Disjoint Aᶜ A := disjoint_compl_left
  refine sector_weight_step (Sp := totalOp A (eu 0 1)) (Tp := totalOp Aᶜ (eu 0 1))
    (shifts_up_of_subset (Finset.Subset.refl A)) (shifts_up_of_disjoint hdisj)
    (spin_commutator A) (totalOp_commute hdisj _ _) ?_ ?_ ?_ hm
  · rw [totalOp_conjTranspose]
    exact totalOp_commute hdisj _ _
  · rw [totalOp_add_compl]
    exact commute_total_up hW
  · rw [← conjTranspose_add, totalOp_add_compl]
    exact commute_total_down hW

/-! ### The spin flip -/

/-- The spin flip of all sites. -/
def flipCfg : Cfg 2 L ≃ Cfg 2 L := Equiv.arrowCongr (Equiv.refl _) (Equiv.swap 0 1)

lemma flipCfg_apply (σ : Cfg 2 L) (i : Fin L) : flipCfg σ i = Equiv.swap 0 1 (σ i) := rfl

lemma flipCfg_flipCfg (σ : Cfg 2 L) : flipCfg (flipCfg σ) = σ := by
  funext i; simp [flipCfg_apply]

lemma spinZ_flip (A : Finset (Fin L)) (σ : Cfg 2 L) : spinZ A (flipCfg σ) = -spinZ A σ := by
  unfold spinZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flipCfg_apply]
  generalize σ i = a
  fin_cases a <;> simp [halfSpin] <;> norm_num

/-- `iσ^x`, an element of `SU(2)` exchanging the two basis vectors. -/
def flipG : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

lemma flipG_unitary : flipG * flipGᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flipG, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

lemma flipG_det : flipG.det = 1 := by
  simp [flipG, Matrix.det_fin_two]

lemma flipG_apply (a b : Fin 2) : flipG a b = if b = Equiv.swap 0 1 a then Complex.I else 0 := by
  fin_cases a <;> fin_cases b <;> simp [flipG]

lemma tp_flipG (y z : Cfg 2 L) :
    (tp flipG : Matrix (Cfg 2 L) (Cfg 2 L) ℂ) y z = if z = flipCfg y then Complex.I ^ L else 0 := by
  unfold tp tpv
  simp only [flipG_apply]
  rw [Fintype.prod_ite_zero]
  have e : (∀ i, z i = Equiv.swap 0 1 (y i)) ↔ z = flipCfg y :=
    ⟨fun h => funext h, fun h i => by rw [h, flipCfg_apply]⟩
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- An `SU(2)`-invariant operator is invariant under the simultaneous flip of both indices. -/
lemma flip_invariant {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ} (hW : SU2Invariant W) (y x : Cfg 2 L) :
    W (flipCfg y) (flipCfg x) = W y x := by
  have key : ∀ y x : Cfg 2 L, W (flipCfg y) x = W y (flipCfg x) := by
    intro y x
    have h := congrFun (congrFun (hW flipG flipG_unitary flipG_det) y) x
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [tp_flipG] at h
    rw [Finset.sum_eq_single (flipCfg y) (fun z _ hz => by rw [if_neg hz, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
      Finset.sum_eq_single (flipCfg x) (fun z _ hz => by
        rw [if_neg (fun h' => hz (by rw [h', flipCfg_flipCfg])), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos (flipCfg_flipCfg x).symm, mul_comm] at h
    exact mul_right_cancel₀ (pow_ne_zero L Complex.I_ne_zero) h
  rw [key, flipCfg_flipCfg]

/-- **Evenness**: for an `SU(2)`-invariant `W`, the transfer sectors `s` and `-s` of the charge
`Q_A` have the same weight. -/
theorem secWeight_spin_neg {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ} (hW : SU2Invariant W)
    (A : Finset (Fin L)) (s : ℝ) : secWeight (spinZ A) (-s) W = secWeight (spinZ A) s W :=
  secWeight_neg flipCfg (spinZ_flip A) (flip_invariant hW) s

end Kpz.Mixture
