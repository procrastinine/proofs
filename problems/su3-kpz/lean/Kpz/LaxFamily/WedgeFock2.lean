import Kpz.LaxFamily.WedgeAux

/-!
# Two copies of `∧^a ℂ^d` as a fermionic Fock space with `2d` modes

Tools for lem:wedge-sutherland. The space `V ⊗ V = ∧^a ℂ^d ⊗ ∧^a ℂ^d` is the sector
`N_A = N_B = a` of the Fock space `∧ℂ^d ⊗ ∧ℂ^d` of two species of fermions `A`, `B` with `d` modes
each. With the parity `P = (-1)^{N}` of the first factor (a Klein factor), `A_p = c_p ⊗ 1` and
`B_p = P ⊗ c_p` satisfy the canonical anticommutation relations for `2d` modes (`kleinCAR`), with
`A_p^* A_q = e_pq ⊗ 1` and `B_p^* B_q = 1 ⊗ e_pq`. In these terms
`X_VV = Σ_pq e^∧_pq ⊗ e^∧_qp` is the restriction of `Σ_pq A_p^*A_q B_q^*B_p = N_A - J_+J_-`, where
`J_+ = Σ_r A_r^* B_r`, `J_- = J_+^*`, `J_z = (N_A - N_B)/2` generate an `𝔰𝔩(2)` and
`J_z = 0` on the sector.

* `kz_identity`: for `T_0 = A_q^*A_p - B_q^*B_p` (a weight-zero component of an `𝔰𝔩(2)` vector
  operator) and `K = J_+J_-`, `[K,[K,T_0]] - 2{K,T_0} = -4(J_+T_- + T_+J_-)J_z`, an identity in
  any ring with the commutation relations of the generators.
* `wedge_double_comm`: hence on `V ⊗ V`, `[X,[X,A]] = 4aA - 2{X,A}` for `X = X_VV` and
  `A = e^∧_qp ⊗ 1 - 1 ⊗ e^∧_qp`.
* `wedge_spec`: `Π_{j=0}^{m_a} (X_VV - θ_j) = 0` with `θ_j = a - j(j+1)` (lem:wedge-basic(iii)),
  from `J_-^k J_+^k = Π_{i<k}(K - i(i+1))` on the sector and `J_+^{m_a+1} = 0` there (particle
  numbers lie in `[0, d]`).
* `low_kill`: on the kernel of `a - X_VV` (the summand `j = 0`), `J_± = 0`.

These replace the representation theory used in the manuscript (Pieri's rule for vertical
strips, ext:pieri-strips) by explicit fermionic algebra.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Polynomial
open scoped Kronecker ComplexOrder

namespace Kpz.LaxFamily

/-! ### Kronecker helpers -/

section KronHelp

variable {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma neg_kron (A : Matrix α α ℂ) (B : Matrix β β ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [kronecker_apply]

lemma kron_neg (A : Matrix α α ℂ) (B : Matrix β β ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [kronecker_apply]

lemma kron_mul_kron (A A' : Matrix α α ℂ) (B B' : Matrix β β ℂ) :
    (A ⊗ₖ B) * (A' ⊗ₖ B') = (A * A') ⊗ₖ (B * B') := (mul_kronecker_mul A A' B B').symm

end KronHelp

/-! ### The parity of `∧ℂ^d` -/

section Parity

variable {d : ℕ}

/-- The parity `(-1)^N` on `∧ℂ^d`. -/
def fockPar (d : ℕ) : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ :=
  Matrix.diagonal fun I => (-1) ^ I.card

lemma fockPar_mul_self : fockPar d * fockPar d = 1 := by
  rw [fockPar, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext I
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma fockPar_conjTranspose : (fockPar d)ᴴ = fockPar d := by
  rw [fockPar, diagonal_conjTranspose]
  congr 1; funext I; simp

lemma fockPar_anti (p : Fin d) : fockPar d * fockC d p = -(fockC d p * fockPar d) := by
  ext I J
  rw [fockPar, Matrix.neg_apply, diagonal_mul, mul_diagonal]
  by_cases h : fockC d p I J = 0
  · simp [h]
  · have hd := isDeg_fockC p I J h
    have hJ : J.card = I.card + 1 := by omega
    rw [hJ, pow_succ]; ring

lemma fockPar_anti' (p : Fin d) : fockPar d * (fockC d p)ᴴ = -((fockC d p)ᴴ * fockPar d) := by
  have h := congrArg conjTranspose (fockPar_anti p)
  rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, fockPar_conjTranspose] at h
  rw [h, neg_neg]

end Parity

/-! ### The canonical anticommutation relations for `2d` modes -/

section Klein

variable {d : ℕ}

/-- Mode `p` of species `A`. -/
def lo (d : ℕ) (p : Fin d) : Fin (d + d) := Fin.castAdd d p
/-- Mode `p` of species `B`. -/
def hi (d : ℕ) (p : Fin d) : Fin (d + d) := Fin.natAdd d p

lemma lo_ne_hi (p q : Fin d) : lo d p ≠ hi d q := by
  intro h; have := congrArg Fin.val h; simp [lo, hi] at this; omega

lemma hi_ne_lo (p q : Fin d) : hi d p ≠ lo d q := fun h => lo_ne_hi q p h.symm

lemma lo_inj {p q : Fin d} : lo d p = lo d q ↔ p = q := Fin.castAdd_inj

lemma hi_inj {p q : Fin d} : hi d p = hi d q ↔ p = q := Fin.natAdd_inj d

/-- The annihilators `A_p = c_p ⊗ 1` and `B_p = P ⊗ c_p` on `∧ℂ^d ⊗ ∧ℂ^d`. -/
def kleinC (d : ℕ) :
    Fin (d + d) → Matrix (Finset (Fin d) × Finset (Fin d)) (Finset (Fin d) × Finset (Fin d)) ℂ :=
  Fin.addCases (fun p => fockC d p ⊗ₖ (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ))
    (fun p => fockPar d ⊗ₖ fockC d p)

lemma kleinC_lo (p : Fin d) : kleinC d (lo d p) = fockC d p ⊗ₖ 1 := by
  simp only [kleinC, lo, Fin.addCases_left]

lemma kleinC_hi (p : Fin d) : kleinC d (hi d p) = fockPar d ⊗ₖ fockC d p := by
  simp only [kleinC, hi, Fin.addCases_right]

lemma kleinC_anti (i j : Fin (d + d)) :
    kleinC d i * kleinC d j = -(kleinC d j * kleinC d i) := by
  refine Fin.addCases (fun p => ?_) (fun p => ?_) i <;>
    refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;>
    simp only [kleinC, Fin.addCases_left, Fin.addCases_right]
  · rw [ kron_mul_kron, kron_mul_kron, fockC_anti, neg_kron]
  · rw [kron_mul_kron, kron_mul_kron, fockPar_anti, neg_kron,
      Matrix.mul_one, Matrix.one_mul, neg_neg]
  · rw [kron_mul_kron, kron_mul_kron, fockPar_anti, neg_kron,
      Matrix.mul_one, Matrix.one_mul]
  · rw [kron_mul_kron, kron_mul_kron, fockC_anti, kron_neg]

lemma kleinC_canon (i j : Fin (d + d)) :
    kleinC d i * (kleinC d j)ᴴ = (if i = j then 1 else 0) - (kleinC d j)ᴴ * kleinC d i := by
  refine Fin.addCases (fun p => ?_) (fun p => ?_) i <;>
    refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;>
    simp only [kleinC, Fin.addCases_left, Fin.addCases_right]
  · rw [conjTranspose_kronecker, conjTranspose_one, kron_mul_kron,
      kron_mul_kron, fockC_canon, Matrix.mul_one, sub_kron]
    by_cases h : p = q
    · rw [if_pos h, if_pos (Fin.castAdd_inj.mpr h), one_kronecker_one]
    · rw [if_neg h, if_neg (fun h' => h (Fin.castAdd_inj.mp h')), zero_kronecker]
  · have hne : Fin.castAdd d p ≠ Fin.natAdd d q := lo_ne_hi p q
    rw [conjTranspose_kronecker, fockPar_conjTranspose, kron_mul_kron,
      kron_mul_kron, if_neg hne, Matrix.mul_one, Matrix.one_mul, fockPar_anti, neg_kron]
    abel
  · have hne : Fin.natAdd d p ≠ Fin.castAdd d q := hi_ne_lo p q
    rw [conjTranspose_kronecker, conjTranspose_one, kron_mul_kron,
      kron_mul_kron, if_neg hne, Matrix.mul_one, Matrix.one_mul, fockPar_anti',
      neg_kron]
    abel
  · rw [conjTranspose_kronecker, fockPar_conjTranspose, kron_mul_kron,
      kron_mul_kron, fockPar_mul_self, fockC_canon, kron_sub]
    by_cases h : p = q
    · rw [if_pos h, if_pos ((Fin.natAdd_inj d).mpr h), one_kronecker_one]
    · rw [if_neg h, if_neg (fun h' => h ((Fin.natAdd_inj d).mp h')), kronecker_zero]

/-- The canonical anticommutation relations for the `2d` modes `A_p`, `B_p`. -/
def kleinCAR (d : ℕ) :
    CAR (Matrix (Finset (Fin d) × Finset (Fin d)) (Finset (Fin d) × Finset (Fin d)) ℂ) (d + d) where
  c := kleinC d
  cd i := (kleinC d i)ᴴ
  anti := kleinC_anti
  anti' i j := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, kleinC_anti, conjTranspose_neg]
  canon := kleinC_canon

lemma kleinCAR_e (i j : Fin (d + d)) : (kleinCAR d).e i j = (kleinC d i)ᴴ * kleinC d j := rfl

lemma kleinCAR_e_conjTranspose (i j : Fin (d + d)) :
    ((kleinCAR d).e i j)ᴴ = (kleinCAR d).e j i := by
  rw [kleinCAR_e, kleinCAR_e, conjTranspose_mul, conjTranspose_conjTranspose]

lemma kleinCAR_e_lo (p q : Fin d) :
    (kleinCAR d).e (lo d p) (lo d q) = (fockCAR d).e p q ⊗ₖ 1 := by
  rw [kleinCAR_e, kleinC_lo, kleinC_lo, conjTranspose_kronecker, conjTranspose_one, kron_mul_kron,
    Matrix.mul_one]
  rfl

lemma kleinCAR_e_hi (p q : Fin d) :
    (kleinCAR d).e (hi d p) (hi d q) = 1 ⊗ₖ (fockCAR d).e p q := by
  rw [kleinCAR_e, kleinC_hi, kleinC_hi, conjTranspose_kronecker, fockPar_conjTranspose,
    kron_mul_kron, fockPar_mul_self]
  rfl

end Klein

/-! ### The `𝔰𝔩(2)` generators and their relations -/

/-- The noncommutative identity behind lem:wedge-sutherland: for `K = J_+J_-` and a weight-zero
component `T_0` of a vector operator (`[J_-,T_0] = 2T_-`, `[J_+,T_0] = -2T_+`, `[J_+,T_-] = T_0`,
`[J_-,T_+] = -T_0`, `[J_±,T_±] = 0`, `[J_+,J_-] = J_z`, `[J_z,T_-] = -2T_-`, `[J_z,J_-] = -2J_-`),
`[K,[K,T_0]] - 2{K,T_0} = -2(J_+T_- + T_+J_-)J_z`. -/
lemma kz_identity {R : Type*} [Ring R] {Jp Jm Jz Tp Tm T0 : R}
    (hb : Jm * T0 = T0 * Jm + (Tm + Tm))
    (hc : T0 * Jp = Jp * T0 + (Tp + Tp))
    (hd : Tm * Jp = Jp * Tm - T0)
    (he : Jm * Tp = Tp * Jm - T0)
    (hf : Jp * Tp = Tp * Jp)
    (hg : Jm * Tm = Tm * Jm)
    (hh : Jm * Jp = Jp * Jm - Jz)
    (hi : Jz * Tm = Tm * Jz - (Tm + Tm))
    (hj : Jz * Jm = Jm * Jz - (Jm + Jm)) :
    (Jp * Jm) * ((Jp * Jm) * T0 - T0 * (Jp * Jm)) - ((Jp * Jm) * T0 - T0 * (Jp * Jm)) * (Jp * Jm)
      - ((Jp * Jm) * T0 + T0 * (Jp * Jm)) - ((Jp * Jm) * T0 + T0 * (Jp * Jm))
      = -((Jp * Tm + Tp * Jm) * Jz + (Jp * Tm + Tp * Jm) * Jz) := by
  have C1 : (Jp * Jm) * T0 - T0 * (Jp * Jm) = (Jp * Tm + Jp * Tm) - (Tp * Jm + Tp * Jm) := by
    calc (Jp * Jm) * T0 - T0 * (Jp * Jm) = Jp * (Jm * T0) - (T0 * Jp) * Jm := by noncomm_ring
      _ = Jp * (T0 * Jm + (Tm + Tm)) - (Jp * T0 + (Tp + Tp)) * Jm := by rw [hb, hc]
      _ = _ := by noncomm_ring
  have A1 : (Jp * Jm) * T0 + T0 * (Jp * Jm)
      = (Jp * T0 * Jm + Jp * T0 * Jm) + (Jp * Tm + Jp * Tm) + (Tp * Jm + Tp * Jm) := by
    calc (Jp * Jm) * T0 + T0 * (Jp * Jm) = Jp * (Jm * T0) + (T0 * Jp) * Jm := by noncomm_ring
      _ = Jp * (T0 * Jm + (Tm + Tm)) + (Jp * T0 + (Tp + Tp)) * Jm := by rw [hb, hc]
      _ = _ := by noncomm_ring
  have K1 : (Jp * Jm) * (Jp * Tm) - (Jp * Tm) * (Jp * Jm) = Jp * T0 * Jm - Jp * (Jz * Tm) := by
    calc (Jp * Jm) * (Jp * Tm) - (Jp * Tm) * (Jp * Jm)
        = Jp * (Jm * Jp) * Tm - Jp * (Tm * Jp) * Jm := by noncomm_ring
      _ = Jp * (Jp * Jm - Jz) * Tm - Jp * (Jp * Tm - T0) * Jm := by rw [hh, hd]
      _ = Jp * Jp * (Jm * Tm) - Jp * (Jz * Tm) - Jp * Jp * Tm * Jm + Jp * T0 * Jm := by
          noncomm_ring
      _ = _ := by rw [hg]; noncomm_ring
  have K2 : (Jp * Jm) * (Tp * Jm) - (Tp * Jm) * (Jp * Jm) = Tp * (Jz * Jm) - Jp * T0 * Jm := by
    calc (Jp * Jm) * (Tp * Jm) - (Tp * Jm) * (Jp * Jm)
        = Jp * (Jm * Tp) * Jm - Tp * (Jm * Jp) * Jm := by noncomm_ring
      _ = Jp * (Tp * Jm - T0) * Jm - Tp * (Jp * Jm - Jz) * Jm := by rw [he, hh]
      _ = (Jp * Tp) * Jm * Jm - Jp * T0 * Jm - Tp * Jp * Jm * Jm + Tp * (Jz * Jm) := by
          noncomm_ring
      _ = _ := by rw [hf]; noncomm_ring
  calc (Jp * Jm) * ((Jp * Jm) * T0 - T0 * (Jp * Jm)) - ((Jp * Jm) * T0 - T0 * (Jp * Jm)) * (Jp * Jm)
        - ((Jp * Jm) * T0 + T0 * (Jp * Jm)) - ((Jp * Jm) * T0 + T0 * (Jp * Jm))
      = (((Jp * Jm) * (Jp * Tm) - (Jp * Tm) * (Jp * Jm))
            + ((Jp * Jm) * (Jp * Tm) - (Jp * Tm) * (Jp * Jm)))
          - (((Jp * Jm) * (Tp * Jm) - (Tp * Jm) * (Jp * Jm))
            + ((Jp * Jm) * (Tp * Jm) - (Tp * Jm) * (Jp * Jm)))
          - ((Jp * T0 * Jm + Jp * T0 * Jm) + (Jp * Tm + Jp * Tm) + (Tp * Jm + Tp * Jm))
          - ((Jp * T0 * Jm + Jp * T0 * Jm) + (Jp * Tm + Jp * Tm) + (Tp * Jm + Tp * Jm)) := by
        rw [C1, A1]; noncomm_ring
    _ = -(Jp * (Jz * Tm + (Tm + Tm)) + Tp * (Jz * Jm + (Jm + Jm)))
          - (Jp * (Jz * Tm + (Tm + Tm)) + Tp * (Jz * Jm + (Jm + Jm))) := by
        rw [K1, K2]; noncomm_ring
    _ = _ := by rw [hi, hj]; noncomm_ring

namespace CAR

variable {R : Type*} [Ring R] {d : ℕ} (F : CAR R (d + d))

/-- `J_+ = Σ_r A_r^* B_r`. -/
def Jp : R := ∑ r, F.e (lo d r) (hi d r)
/-- `J_- = Σ_r B_r^* A_r`. -/
def Jm : R := ∑ r, F.e (hi d r) (lo d r)
/-- `2J_z = N_A - N_B`. -/
def Jz : R := ∑ r, (F.e (lo d r) (lo d r) - F.e (hi d r) (hi d r))
/-- `N_A = Σ_r A_r^* A_r`. -/
def Na : R := ∑ r, F.e (lo d r) (lo d r)
/-- `T_+ = A_q^* B_p`. -/
def Tp (q p : Fin d) : R := F.e (lo d q) (hi d p)
/-- `T_- = B_q^* A_p`. -/
def Tm (q p : Fin d) : R := F.e (hi d q) (lo d p)
/-- `T_0 = A_q^* A_p - B_q^* B_p`. -/
def T0 (q p : Fin d) : R := F.e (lo d q) (lo d p) - F.e (hi d q) (hi d p)
/-- `Σ_pq A_p^*A_q B_q^*B_p`, whose restriction to the sector is `X_VV`. -/
def YF : R := ∑ p, ∑ q, F.e (lo d p) (lo d q) * F.e (hi d q) (hi d p)

lemma comm_sub' (X A B : R) : X * (A - B) - (A - B) * X = (X * A - A * X) - (X * B - B * X) := by
  noncomm_ring

lemma comm_sum' (X : R) (f : Fin d → R) :
    X * (∑ u, f u) - (∑ u, f u) * X = ∑ u, (X * f u - f u * X) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

lemma jp_comm (i j : Fin (d + d)) :
    F.Jp * F.e i j - F.e i j * F.Jp
      = ∑ r, ((if hi d r = i then F.e (lo d r) j else 0) - (if j = lo d r then F.e i (hi d r) else 0)) := by
  unfold Jp
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => F.comm _ _ _ _

lemma jm_comm (i j : Fin (d + d)) :
    F.Jm * F.e i j - F.e i j * F.Jm
      = ∑ r, ((if lo d r = i then F.e (hi d r) j else 0) - (if j = hi d r then F.e i (lo d r) else 0)) := by
  unfold Jm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => F.comm _ _ _ _

lemma jz_comm (i j : Fin (d + d)) :
    F.Jz * F.e i j - F.e i j * F.Jz
      = ∑ r, (((if lo d r = i then F.e (lo d r) j else 0) - (if j = lo d r then F.e i (lo d r) else 0))
          - ((if hi d r = i then F.e (hi d r) j else 0) - (if j = hi d r then F.e i (hi d r) else 0))) := by
  unfold Jz
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← F.comm, ← F.comm]; noncomm_ring

attribute [local simp] lo_inj hi_inj

lemma lo_eq_hi_iff (p q : Fin d) : lo d p = hi d q ↔ False := ⟨lo_ne_hi p q, False.elim⟩
lemma hi_eq_lo_iff (p q : Fin d) : hi d p = lo d q ↔ False := ⟨hi_ne_lo p q, False.elim⟩

attribute [local simp] lo_eq_hi_iff hi_eq_lo_iff

lemma rel_b (q p : Fin d) : F.Jm * F.T0 q p = F.T0 q p * F.Jm + (F.Tm q p + F.Tm q p) := by
  rw [← sub_eq_iff_eq_add']
  unfold T0
  rw [comm_sub', jm_comm, jm_comm]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Tm]

lemma rel_c (q p : Fin d) : F.T0 q p * F.Jp = F.Jp * F.T0 q p + (F.Tp q p + F.Tp q p) := by
  have h : F.Jp * F.T0 q p - F.T0 q p * F.Jp = -(F.Tp q p + F.Tp q p) := by
    unfold T0
    rw [comm_sub', jp_comm, jp_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Tp]
    abel
  rw [← sub_eq_iff_eq_add', ← neg_sub, h, neg_neg]

lemma rel_d (q p : Fin d) : F.Tm q p * F.Jp = F.Jp * F.Tm q p - F.T0 q p := by
  have h : F.Jp * F.Tm q p - F.Tm q p * F.Jp = F.T0 q p := by
    unfold Tm
    rw [jp_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', T0]
  rw [← h]; abel

lemma rel_e (q p : Fin d) : F.Jm * F.Tp q p = F.Tp q p * F.Jm - F.T0 q p := by
  have h : F.Jm * F.Tp q p - F.Tp q p * F.Jm = -F.T0 q p := by
    unfold Tp
    rw [jm_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', T0]
  rw [sub_eq_iff_eq_add'] at h
  rw [h]; abel

lemma rel_f (q p : Fin d) : F.Jp * F.Tp q p = F.Tp q p * F.Jp := by
  rw [← sub_eq_zero]
  unfold Tp
  rw [jp_comm]
  simp

lemma rel_g (q p : Fin d) : F.Jm * F.Tm q p = F.Tm q p * F.Jm := by
  rw [← sub_eq_zero]
  unfold Tm
  rw [jm_comm]
  simp

lemma rel_h : F.Jm * F.Jp = F.Jp * F.Jm - F.Jz := by
  have h : F.Jp * F.Jm - F.Jm * F.Jp = F.Jz := by
    conv_lhs => rw [Jm]
    rw [comm_sum']
    simp_rw [jp_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Jz]
  rw [← h]; abel

lemma rel_i (q p : Fin d) : F.Jz * F.Tm q p = F.Tm q p * F.Jz - (F.Tm q p + F.Tm q p) := by
  have h : F.Jz * F.Tm q p - F.Tm q p * F.Jz = -(F.Tm q p + F.Tm q p) := by
    unfold Tm
    rw [jz_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    abel
  rw [sub_eq_iff_eq_add'] at h
  rw [h]; abel

lemma rel_j : F.Jz * F.Jm = F.Jm * F.Jz - (F.Jm + F.Jm) := by
  have h : F.Jz * F.Jm - F.Jm * F.Jz = -(F.Jm + F.Jm) := by
    conv_lhs => rw [Jm]
    rw [comm_sum']
    simp_rw [jz_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Jm]
    abel
  rw [sub_eq_iff_eq_add'] at h
  rw [h]; abel

lemma rel_k : F.Jz * F.Jp = F.Jp * F.Jz + (F.Jp + F.Jp) := by
  have h : F.Jz * F.Jp - F.Jp * F.Jz = F.Jp + F.Jp := by
    conv_lhs => rw [Jp]
    rw [comm_sum']
    simp_rw [jz_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_add_distrib, Jp]
  rw [← h]; abel

/-- `J_+J_- = N_A - Σ_pq A_p^*A_q B_q^*B_p`. -/
lemma jpjm : F.Jp * F.Jm = F.Na - F.YF := by
  unfold Jp Jm Na YF
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h : ∀ r u, F.e (lo d r) (hi d r) * F.e (hi d u) (lo d u)
      = (if r = u then F.e (lo d r) (lo d u) else 0) - F.e (lo d r) (lo d u) * F.e (hi d u) (hi d r) := by
    intro r u
    have h1 := F.wanti (lo d r) (hi d r) (hi d u) (lo d u)
    have h2 := F.comm (hi d u) (hi d r) (lo d r) (lo d u)
    simp only [hi_inj, hi_eq_lo_iff, lo_eq_hi_iff, if_false, sub_zero] at h1 h2
    rw [sub_eq_zero] at h2
    rw [← h2, eq_sub_iff_add_eq, h1]
    by_cases hru : r = u
    · subst hru; simp
    · simp [hru, Ne.symm hru]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

end CAR

namespace CAR

variable {R : Type*} [Ring R] {d : ℕ} (F : CAR R (d + d))

attribute [local simp] lo_inj hi_inj lo_eq_hi_iff hi_eq_lo_iff

/-- `N_B = Σ_r B_r^* B_r`. -/
def Nb : R := ∑ r, F.e (hi d r) (hi d r)

lemma jz_eq : F.Jz = F.Na - F.Nb := by
  unfold Jz Na Nb; rw [Finset.sum_sub_distrib]

lemma na_jp : F.Na * F.Jp = F.Jp * F.Na + F.Jp := by
  have h : F.Jp * F.Na - F.Na * F.Jp = -F.Jp := by
    conv_lhs => rw [Na]
    rw [comm_sum']
    simp_rw [jp_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Jp]
  calc F.Na * F.Jp = F.Jp * F.Na - (F.Jp * F.Na - F.Na * F.Jp) := by abel
    _ = _ := by rw [h, sub_neg_eq_add]

lemma nb_jp : F.Nb * F.Jp = F.Jp * F.Nb - F.Jp := by
  have h : F.Jp * F.Nb - F.Nb * F.Jp = F.Jp := by
    conv_lhs => rw [Nb]
    rw [comm_sum']
    simp_rw [jp_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Jp]
  calc F.Nb * F.Jp = F.Jp * F.Nb - (F.Jp * F.Nb - F.Nb * F.Jp) := by abel
    _ = _ := by rw [h]

end CAR

/-! ### Ladder identities

For `J_±`, `J_z` with `[J_+, J_-] = J_z`, `[J_z, J_+] = 2J_+`, and a map `ι` with `J_z ι = 0` and
`J_+J_- ι = ι (c - Y)`: `J_-^k J_+^k ι = (-1)^k ι Π_{i<k} (Y - θ_i)` with `θ_i = c - i(i+1)`. -/

section Ladder

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {Jp Jm Jz : Matrix α α ℂ} {ι : Matrix α β ℂ} {Y : Matrix β β ℂ} {c : ℂ}

/-- A weight operator `N` (`[N, J_+] = e J_+`, `N ι = c₀ ι`) acts on `J_+^k ι` as `c₀ + k e`. -/
lemma ladder_weight {Nw : Matrix α α ℂ} {e c₀ : ℂ} (hN : Nw * Jp = Jp * Nw + e • Jp)
    (hι : Nw * ι = c₀ • ι) (k : ℕ) : Nw * (Jp ^ k * ι) = (c₀ + k * e) • (Jp ^ k * ι) := by
  induction k with
  | zero => simp [hι]
  | succ k ih =>
    calc Nw * (Jp ^ (k + 1) * ι) = (Nw * Jp) * (Jp ^ k * ι) := by
          simp only [pow_succ', Matrix.mul_assoc]
      _ = Jp * (Nw * (Jp ^ k * ι)) + e • (Jp * (Jp ^ k * ι)) := by
          rw [hN, Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul]
      _ = _ := by
          rw [ih, Matrix.mul_smul, show Jp ^ (k + 1) * ι = Jp * (Jp ^ k * ι) by
            rw [pow_succ', Matrix.mul_assoc]]
          push_cast; module

lemma ladder_k (hh : Jm * Jp = Jp * Jm - Jz) (hk : Jz * Jp = Jp * Jz + (Jp + Jp))
    (hz : Jz * ι = 0) (hK : Jp * Jm * ι = ι * (c • 1 - Y)) (k : ℕ) :
    Jp * Jm * (Jp ^ k * ι) = Jp ^ k * ι * (c • 1 - Y) - ((k : ℂ) * ((k : ℂ) - 1)) • (Jp ^ k * ι) := by
  have hk' : Jz * Jp = Jp * Jz + (2 : ℂ) • Jp := by rw [hk, two_smul]
  have hz' : Jz * ι = (0 : ℂ) • ι := by rw [hz, zero_smul]
  induction k with
  | zero => simp [hK]
  | succ k ih =>
    calc Jp * Jm * (Jp ^ (k + 1) * ι) = Jp * ((Jm * Jp) * (Jp ^ k * ι)) := by
          simp only [pow_succ', Matrix.mul_assoc]
      _ = Jp * (Jp * Jm * (Jp ^ k * ι)) - Jp * (Jz * (Jp ^ k * ι)) := by
          rw [hh, Matrix.sub_mul, Matrix.mul_sub]
      _ = Jp * (Jp ^ k * ι * (c • 1 - Y) - ((k : ℂ) * ((k : ℂ) - 1)) • (Jp ^ k * ι))
            - Jp * ((0 + k * 2 : ℂ) • (Jp ^ k * ι)) := by
          rw [ih, ladder_weight hk' hz' k]
      _ = _ := by
          rw [show Jp ^ (k + 1) * ι = Jp * (Jp ^ k * ι) by rw [pow_succ', Matrix.mul_assoc]]
          simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
          push_cast; module

lemma ladder_down (hh : Jm * Jp = Jp * Jm - Jz) (hk : Jz * Jp = Jp * Jz + (Jp + Jp))
    (hz : Jz * ι = 0) (hK : Jp * Jm * ι = ι * (c • 1 - Y)) (k : ℕ) :
    Jm * (Jp ^ (k + 1) * ι)
      = Jp ^ k * ι * (c • 1 - Y) - ((k : ℂ) * ((k : ℂ) + 1)) • (Jp ^ k * ι) := by
  have hk' : Jz * Jp = Jp * Jz + (2 : ℂ) • Jp := by rw [hk, two_smul]
  have hz' : Jz * ι = (0 : ℂ) • ι := by rw [hz, zero_smul]
  calc Jm * (Jp ^ (k + 1) * ι) = (Jm * Jp) * (Jp ^ k * ι) := by
        simp only [pow_succ', Matrix.mul_assoc]
    _ = Jp * Jm * (Jp ^ k * ι) - Jz * (Jp ^ k * ι) := by rw [hh, Matrix.sub_mul]
    _ = _ := by
        rw [ladder_k hh hk hz hK, ladder_weight hk' hz' k]
        module

/-- `J_-^k J_+^k ι = (-1)^k ι Π_{i<k} (Y - θ_i)`, `θ_i = c - i(i+1)`. -/
lemma ladder_prod (hh : Jm * Jp = Jp * Jm - Jz) (hk : Jz * Jp = Jp * Jz + (Jp + Jp))
    (hz : Jz * ι = 0) (hK : Jp * Jm * ι = ι * (c • 1 - Y)) {θ : ℕ → ℂ}
    (hθ : ∀ i, θ i = c - (i : ℂ) * ((i : ℂ) + 1)) (k : ℕ) :
    Jm ^ k * (Jp ^ k * ι)
      = ((-1 : ℂ) ^ k) • (ι * aeval Y (∏ i ∈ range k, (X - C (θ i)))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Jm ^ (k + 1) * (Jp ^ (k + 1) * ι) = Jm ^ k * (Jm * (Jp ^ (k + 1) * ι)) := by
          rw [pow_succ, Matrix.mul_assoc]
      _ = (Jm ^ k * (Jp ^ k * ι)) * (c • 1 - Y)
            - ((k : ℂ) * ((k : ℂ) + 1)) • (Jm ^ k * (Jp ^ k * ι)) := by
          rw [ladder_down hh hk hz hK, Matrix.mul_sub, Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [ih, Finset.prod_range_succ, map_mul, map_sub, aeval_X, aeval_C,
            Algebra.algebraMap_eq_smul_one, hθ]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc, pow_succ]
          module

end Ladder

/-- If `diag(f) M = c M` and `f` never takes the value `c`, then `M = 0`. -/
lemma eq_zero_of_diagonal_mul {α β : Type*} [Fintype α] [DecidableEq α] {f : α → ℂ}
    {M : Matrix α β ℂ} {c : ℂ} (h : Matrix.diagonal f * M = c • M) (hf : ∀ x, f x ≠ c) :
    M = 0 := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : (f i - c) * M i j = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) (hf i)
  · simpa using h3

/-! ### The sector `N_A = N_B = a` -/

section Sector

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

/-- The isometric embedding `ι : V ⊗ V → ∧ℂ^d ⊗ ∧ℂ^d` onto the sector `N_A = N_B = a`. -/
def iota2 : Matrix (Finset (Fin d) × Finset (Fin d)) (Fin n × Fin n) ℂ := wemb w ⊗ₖ wemb w

/-- `A_qp = e^∧_qp ⊗ 1 - 1 ⊗ e^∧_qp` on `V ⊗ V`. -/
def wedgeA (q p : Fin d) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  wedgeE w q p ⊗ₖ 1 - 1 ⊗ₖ wedgeE w q p

lemma iota2_conj_mul : (iota2 w)ᴴ * iota2 w = 1 := by
  rw [iota2, conjTranspose_kronecker, ← mul_kronecker_mul, wemb_conj_mul, one_kronecker_one]

lemma fockE_wemb (p q : Fin d) : (fockCAR d).e p q * wemb w = wemb w * wedgeE w p q := by
  rw [deg0_mul_wemb w (isDeg_e p q), ← wedgeE_eq]

lemma eLo_iota (p q : Fin d) :
    (kleinCAR d).e (lo d p) (lo d q) * iota2 w = iota2 w * (wedgeE w p q ⊗ₖ 1) := by
  rw [kleinCAR_e_lo, iota2, ← mul_kronecker_mul, ← mul_kronecker_mul, fockE_wemb,
    Matrix.one_mul, Matrix.mul_one]

lemma eHi_iota (p q : Fin d) :
    (kleinCAR d).e (hi d p) (hi d q) * iota2 w = iota2 w * (1 ⊗ₖ wedgeE w p q) := by
  rw [kleinCAR_e_hi, iota2, ← mul_kronecker_mul, ← mul_kronecker_mul, fockE_wemb,
    Matrix.one_mul, Matrix.mul_one]

lemma na_iota : (kleinCAR d).Na * iota2 w = (a : ℂ) • iota2 w := by
  unfold CAR.Na
  rw [Matrix.sum_mul]
  simp_rw [eLo_iota]
  rw [← Matrix.mul_sum, ← sum_kron, wedgeE_tr, smul_kronecker, one_kronecker_one, Matrix.mul_smul,
    Matrix.mul_one]

lemma nb_iota : (kleinCAR d).Nb * iota2 w = (a : ℂ) • iota2 w := by
  unfold CAR.Nb
  rw [Matrix.sum_mul]
  simp_rw [eHi_iota]
  rw [← Matrix.mul_sum, ← kron_sum, wedgeE_tr, kronecker_smul, one_kronecker_one, Matrix.mul_smul,
    Matrix.mul_one]

lemma jz_iota : (kleinCAR d).Jz * iota2 w = 0 := by
  rw [CAR.jz_eq, Matrix.sub_mul, na_iota, nb_iota, sub_self]

lemma yf_iota : (kleinCAR d).YF * iota2 w = iota2 w * wedgeXX w := by
  unfold CAR.YF wedgeXX
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_assoc, eHi_iota, ← Matrix.mul_assoc, eLo_iota, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `K = J_+J_-` acts on the sector as `a - X_VV`. -/
lemma k_iota :
    (kleinCAR d).Jp * (kleinCAR d).Jm * iota2 w = iota2 w * ((a : ℂ) • 1 - wedgeXX w) := by
  rw [CAR.jpjm, Matrix.sub_mul, na_iota, yf_iota, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

lemma t0_iota (q p : Fin d) : (kleinCAR d).T0 q p * iota2 w = iota2 w * wedgeA w q p := by
  unfold CAR.T0 wedgeA
  rw [Matrix.sub_mul, eLo_iota, eHi_iota, Matrix.mul_sub]

lemma jm_conj : ((kleinCAR d).Jm)ᴴ = (kleinCAR d).Jp := by
  unfold CAR.Jm CAR.Jp
  rw [conjTranspose_sum]
  simp_rw [kleinCAR_e_conjTranspose]

lemma jp_conj : ((kleinCAR d).Jp)ᴴ = (kleinCAR d).Jm := by
  unfold CAR.Jm CAR.Jp
  rw [conjTranspose_sum]
  simp_rw [kleinCAR_e_conjTranspose]

lemma wedgeXX_conjTranspose : (wedgeXX w)ᴴ = wedgeXX w := by
  unfold wedgeXX
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum, conjTranspose_kronecker, wedgeE_conjTranspose]
  exact Finset.sum_comm

lemma klein_Na_eq : (kleinCAR d).Na = Matrix.diagonal fun x => ((x.1.card : ℕ) : ℂ) := by
  unfold CAR.Na
  simp_rw [kleinCAR_e_lo]
  rw [← sum_kron]
  have hN : (∑ r, (fockCAR d).e r r) = (fockCAR d).num := rfl
  rw [hN]
  ext ⟨I, J⟩ ⟨I', J'⟩
  rw [kronecker_apply, Matrix.diagonal_apply, num_apply, Matrix.one_apply]
  by_cases h1 : I = I' <;> by_cases h2 : J = J' <;> simp [h1, h2]

lemma klein_Nb_eq : (kleinCAR d).Nb = Matrix.diagonal fun x => ((x.2.card : ℕ) : ℂ) := by
  unfold CAR.Nb
  simp_rw [kleinCAR_e_hi]
  rw [← kron_sum]
  have hN : (∑ r, (fockCAR d).e r r) = (fockCAR d).num := rfl
  rw [hN]
  ext ⟨I, J⟩ ⟨I', J'⟩
  rw [kronecker_apply, Matrix.diagonal_apply, num_apply, Matrix.one_apply]
  by_cases h1 : I = I' <;> by_cases h2 : J = J' <;> simp [h1, h2]

/-- `J_+^{m_a+1} ι = 0`: `J_+` raises `N_A` and lowers `N_B` by one, and particle numbers lie in
`[0, d]`. -/
lemma jp_pow_iota (had : a ≤ d) : (kleinCAR d).Jp ^ (wedgeM d a + 1) * iota2 w = 0 := by
  set F := kleinCAR d
  by_cases hle : a ≤ d - a
  · have hm : wedgeM d a = a := min_eq_left hle
    have h1 : F.Nb * F.Jp = F.Jp * F.Nb + (-1 : ℂ) • F.Jp := by
      rw [CAR.nb_jp, neg_one_smul, sub_eq_add_neg]
    have h2 := ladder_weight h1 (nb_iota w) (a + 1)
    rw [klein_Nb_eq] at h2
    rw [hm]
    refine eq_zero_of_diagonal_mul (f := fun x => ((x.2.card : ℕ) : ℂ)) (c := -1) ?_ ?_
    · rw [h2]; congr 1; push_cast; ring
    · intro x h
      have h3 := congrArg Complex.re h
      simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at h3
      have : (0 : ℝ) ≤ x.2.card := Nat.cast_nonneg _
      linarith
  · have hm : wedgeM d a = d - a := min_eq_right (le_of_lt (not_le.mp hle))
    have h1 : F.Na * F.Jp = F.Jp * F.Na + (1 : ℂ) • F.Jp := by
      rw [CAR.na_jp, one_smul]
    have h2 := ladder_weight h1 (na_iota w) (d - a + 1)
    rw [klein_Na_eq] at h2
    rw [hm]
    refine eq_zero_of_diagonal_mul (f := fun x => ((x.1.card : ℕ) : ℂ)) (c := (d : ℂ) + 1) ?_ ?_
    · rw [h2]; congr 1; push_cast [Nat.cast_sub had]; ring
    · intro x h
      have h3 := congrArg Complex.re h
      simp only [Complex.natCast_re, Complex.add_re, Complex.one_re] at h3
      have : x.1.card ≤ d := by
        have := Finset.card_le_univ x.1; rwa [Fintype.card_fin] at this
      have : (x.1.card : ℝ) ≤ d := by exact_mod_cast this
      linarith

/-- lem:wedge-basic(iii), spectral part: `Π_{j=0}^{m_a} (X_VV - θ_j) = 0` with
`θ_j = a - j(j+1)` distinct. -/
theorem wedge_spec (had : a ≤ d) : Kpz.Rows.Finite.Spec (range (wedgeM d a + 1)) (wedgeNodes a) (wedgeXX w) := by
  set F := kleinCAR d
  refine ⟨?_, ⟨0, by simp⟩, ?_⟩
  · intro i _ j _ h
    simp only [wedgeNodes] at h
    have h1 : (i : ℂ) * ((i : ℂ) + 1) = (j : ℂ) * ((j : ℂ) + 1) := by linear_combination -h
    have h2 : i * (i + 1) = j * (j + 1) := by exact_mod_cast h1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3 <;> nlinarith
  · have h4 := ladder_prod (Jp := F.Jp) (Jm := F.Jm) (Jz := F.Jz) (ι := iota2 w)
      (Y := wedgeXX w) (c := (a : ℂ)) F.rel_h F.rel_k (jz_iota w) (k_iota w)
      (θ := wedgeNodes a) (fun i => rfl) (wedgeM d a + 1)
    rw [jp_pow_iota w had, Matrix.mul_zero] at h4
    have h5 : iota2 w * aeval (wedgeXX w) (Lagrange.nodal (range (wedgeM d a + 1)) (wedgeNodes a))
        = 0 := by
      have h6 := h4.symm
      rw [smul_eq_zero] at h6
      rcases h6 with h6 | h6
      · exact absurd h6 (pow_ne_zero _ (by norm_num))
      · exact h6
    calc aeval (wedgeXX w) (Lagrange.nodal (range (wedgeM d a + 1)) (wedgeNodes a))
        = (iota2 w)ᴴ * (iota2 w * aeval (wedgeXX w)
            (Lagrange.nodal (range (wedgeM d a + 1)) (wedgeNodes a))) := by
          rw [← Matrix.mul_assoc, iota2_conj_mul, Matrix.one_mul]
      _ = 0 := by rw [h5, Matrix.mul_zero]

/-- Pushing products through an intertwiner. -/
lemma push_mul {α β : Type*} [Fintype α] [Fintype β] {ι : Matrix α β ℂ}
    {X Z : Matrix α α ℂ} {X' Z' : Matrix β β ℂ} (hX : X * ι = ι * X') (hZ : Z * ι = ι * Z') :
    (X * Z) * ι = ι * (X' * Z') := by
  rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]

lemma push_add {α β : Type*} [Fintype α] [Fintype β] {ι : Matrix α β ℂ}
    {X Z : Matrix α α ℂ} {X' Z' : Matrix β β ℂ} (hX : X * ι = ι * X') (hZ : Z * ι = ι * Z') :
    (X + Z) * ι = ι * (X' + Z') := by
  rw [Matrix.add_mul, hX, hZ, Matrix.mul_add]

lemma push_sub {α β : Type*} [Fintype α] [Fintype β] {ι : Matrix α β ℂ}
    {X Z : Matrix α α ℂ} {X' Z' : Matrix β β ℂ} (hX : X * ι = ι * X') (hZ : Z * ι = ι * Z') :
    (X - Z) * ι = ι * (X' - Z') := by
  rw [Matrix.sub_mul, hX, hZ, Matrix.mul_sub]

/-- The double commutator identity on `V ⊗ V`: `[X,[X,A]] = 4aA - 2{X,A}` for `X = X_VV` and
`A = A_qp`. It follows from `kz_identity`, restricted to the sector where `J_z = 0`. -/
theorem wedge_double_comm (q p : Fin d) :
    wedgeXX w * (wedgeXX w * wedgeA w q p - wedgeA w q p * wedgeXX w)
        - (wedgeXX w * wedgeA w q p - wedgeA w q p * wedgeXX w) * wedgeXX w
      = (4 * (a : ℂ)) • wedgeA w q p
        - (2 : ℂ) • (wedgeXX w * wedgeA w q p + wedgeA w q p * wedgeXX w) := by
  set F := kleinCAR d
  set Y := wedgeXX w
  set A := wedgeA w q p
  set KV : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := (a : ℂ) • 1 - Y with hKV
  have kz := kz_identity (F.rel_b q p) (F.rel_c q p) (F.rel_d q p) (F.rel_e q p) (F.rel_f q p)
    (F.rel_g q p) F.rel_h (F.rel_i q p) F.rel_j
  have hK : F.Jp * F.Jm * iota2 w = iota2 w * KV := k_iota w
  have hT : F.T0 q p * iota2 w = iota2 w * A := t0_iota w q p
  have h1 := push_sub (push_mul hK hT) (push_mul hT hK)
  have h2 := push_add (push_mul hK hT) (push_mul hT hK)
  have h3 := push_sub (push_sub (push_sub (push_mul hK h1) (push_mul h1 hK)) h2) h2
  rw [kz] at h3
  have h4 : iota2 w * (KV * (KV * A - A * KV) - (KV * A - A * KV) * KV - (KV * A + A * KV)
      - (KV * A + A * KV)) = 0 := by
    have hz : F.Jz * iota2 w = 0 := jz_iota w
    rw [← h3]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, hz, Matrix.mul_zero,
      add_zero, neg_zero]
  have h5 : KV * (KV * A - A * KV) - (KV * A - A * KV) * KV - (KV * A + A * KV)
      - (KV * A + A * KV) = 0 := by
    calc _ = (iota2 w)ᴴ * (iota2 w * (KV * (KV * A - A * KV) - (KV * A - A * KV) * KV
          - (KV * A + A * KV) - (KV * A + A * KV))) := by
            rw [← Matrix.mul_assoc, iota2_conj_mul, Matrix.one_mul]
      _ = 0 := by rw [h4, Matrix.mul_zero]
  rw [← sub_eq_zero, ← h5, hKV]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, smul_sub, Matrix.add_mul, Matrix.mul_add, smul_add]
  module

/-- On the kernel of `X_VV - a`, `J_- ι = J_+ ι = 0` (positivity: `K = J_-^*J_-`,
`J_-J_+ = K - J_z = J_+^*J_+`). -/
lemma low_kill {β : Type*} [Fintype β] (M : Matrix (Fin n × Fin n) β ℂ)
    (hM : wedgeXX w * M = (a : ℂ) • M) :
    (kleinCAR d).Jm * (iota2 w * M) = 0 ∧ (kleinCAR d).Jp * (iota2 w * M) = 0 := by
  set F := kleinCAR d
  have hK0 : F.Jp * F.Jm * (iota2 w * M) = 0 := by
    rw [← Matrix.mul_assoc, k_iota, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, hM, sub_self, Matrix.mul_zero]
  have hz : F.Jz * (iota2 w * M) = 0 := by rw [← Matrix.mul_assoc, jz_iota, Matrix.zero_mul]
  constructor
  · rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, jm_conj, Matrix.mul_assoc,
      ← Matrix.mul_assoc F.Jp, hK0, Matrix.mul_zero]
  · rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, jp_conj, Matrix.mul_assoc,
      ← Matrix.mul_assoc F.Jm, F.rel_h, Matrix.sub_mul, hK0, hz, sub_zero, Matrix.mul_zero]

/-- The block of `A_qp` on the kernel of `X_VV - a` vanishes. -/
theorem low_block (q p : Fin d) (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hP : wedgeXX w * P = (a : ℂ) • P) (hP' : P * wedgeXX w = (a : ℂ) • P) :
    P * wedgeA w q p * P = 0 := by
  set F := kleinCAR d
  have hPh : wedgeXX w * Pᴴ = (a : ℂ) • Pᴴ := by
    have h := congrArg conjTranspose hP'
    rw [conjTranspose_mul, wedgeXX_conjTranspose, conjTranspose_smul] at h
    rw [h]; simp
  have hA : wedgeA w q p = (iota2 w)ᴴ * (F.T0 q p * iota2 w) := by
    rw [t0_iota, ← Matrix.mul_assoc, iota2_conj_mul, Matrix.one_mul]
  have hT0 : F.T0 q p = F.Tp q p * F.Jm - F.Jm * F.Tp q p := by rw [F.rel_e]; abel
  have hJmP : F.Jm * (iota2 w * P) = 0 := (low_kill w P hP).1
  have hPJm : P * (iota2 w)ᴴ * F.Jm = 0 := by
    have h := congrArg conjTranspose (low_kill w Pᴴ hPh).2
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, jp_conj,
      conjTranspose_zero] at h
  calc P * wedgeA w q p * P
      = P * (iota2 w)ᴴ * F.Tp q p * (F.Jm * (iota2 w * P))
        - (P * (iota2 w)ᴴ * F.Jm) * (F.Tp q p * (iota2 w * P)) := by
        rw [hA, hT0]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    _ = 0 := by rw [hJmP, hPJm, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

end Sector

end Kpz.LaxFamily
