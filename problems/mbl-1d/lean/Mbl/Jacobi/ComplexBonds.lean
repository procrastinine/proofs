module

public import Mbl.Jacobi.Mobile

/-!
# Complex hopping on arbitrary disjoint paths

Take arbitrary complex coefficients for the upper diagonal, with lower
diagonal given by conjugation. Multiplying neighboring phases along the
path realizes these hoppings by the diagonal change of basis used in the
sector Hamiltonian. A zero bond simply starts a new component.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function

namespace Mbl.Jacobi

open Memory Memory.Ising Mbl.Localization

section Phase

variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → unitary ℂ)

/-- Product of the phases of the occupied sites. -/
def productPhase (a : Bits J) : unitary ℂ := ∏ i, if a i then p i else 1

lemma productPhase_flip {a : Bits J} {i : J} (ha : a i = false) :
    productPhase p (flip i a) = productPhase p a * p i := by
  have h : (∏ j ∈ univ.erase i, if flip i a j then p j else 1) =
      ∏ j ∈ univ.erase i, if a j then p j else 1 :=
    prod_congr rfl fun j hj => by rw [flip_other (mem_erase.mp hj).1]
  rw [productPhase, productPhase, ← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ (fun j => if a j then p j else 1) (mem_univ i), h]
  simp [ha]

lemma gauge_lower (i : J) :
    coords (gauge (productPhase p)) (Spin.lower i) = (p i : ℂ) • Spin.lower i := by
  ext a b
  rw [coords, gauge, star_diag, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : flip i a = b
  · subst b
    cases ha : a i
    · simp only [Spin.lower, Spin.ladder, of_apply, ite_true, ha, Spin.parity_zero, mul_one]
      rw [productPhase_flip p ha, Submonoid.coe_mul, ← mul_assoc,
        (Unitary.mem_iff.mp (productPhase p a).property).1, one_mul]
    · simp [Spin.lower, Spin.ladder, ha]
  · simp [Spin.lower, Spin.ladder, hab]

/-- Each spin hop picks up the quotient of the two site phases. -/
theorem gauge_exchange (A : Matrix J J ℝ) :
    coords (gauge (productPhase p)) (Spin.exchange A) =
      ∑ i, ∑ j, ((A i j : ℂ) * (star (p i : ℂ) * (p j : ℂ))) •
        (star (Spin.lower i) * Spin.lower j) := by
  have h (i j : J) :
      coords (gauge (productPhase p)) (star (Spin.lower i) * Spin.lower j) =
        (star (p i : ℂ) * (p j : ℂ)) • (star (Spin.lower i) * Spin.lower j) := by
    rw [coords_mul (gauge_unitary _) _ _, coords_star, gauge_lower, gauge_lower,
      star_smul, Matrix.smul_mul, Matrix.mul_smul, mul_smul]
  have he (r : ℝ) (B : Spin.Operator J) : r • B = (r : ℂ) • B := by
    ext a b
    exact Complex.real_smul
  have hs (i j : J) :
      coords (gauge (productPhase p)) (A i j • (star (Spin.lower i) * Spin.lower j)) =
        ((A i j : ℂ) * (star (p i : ℂ) * (p j : ℂ))) •
          (star (Spin.lower i) * Spin.lower j) := by
    rw [mul_smul, ← h, he]
    simp only [coords, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [← hs]
  simp only [Spin.exchange, coords, Matrix.mul_sum, Matrix.sum_mul]

end Phase

namespace Bond

/-- At a vanishing bond the phase can be chosen freely. -/
def phase (z : ℂ) : unitary ℂ :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), by
      have hn : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
      have ht : star (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          hn, one_pow, Complex.ofReal_one]
      exact Unitary.mem_iff.mpr ⟨ht, by rwa [mul_comm]⟩⟩

lemma phase_mul (z : ℂ) : (‖z‖ : ℂ) * (phase z : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [phase, dite_eq_right hz]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

variable (z : ℕ → ℂ)

/-- A choice of site phases along the path. Bond k joins the sites
with zero-based indices k-1 and k. -/
def sitePhase : ℕ → unitary ℂ
  | 0 => 1
  | k + 1 => sitePhase k * phase (z (k + 1))

lemma sitePhase_step (k : ℕ) :
    (‖z (k+1)‖ : ℂ) * (star (sitePhase z k : ℂ) * (sitePhase z (k+1) : ℂ)) = z (k+1) := by
  rw [sitePhase, Submonoid.coe_mul, ← mul_assoc (star _),
    (Unitary.mem_iff.mp (sitePhase z k).property).1, one_mul, phase_mul]

variable (n : ℕ)

/-- Real hopping amplitudes used in the deterministic Jacobi estimates. -/
def chain : Chain n where
  v := 0
  t i := if 0 < i ∧ i < n then ‖z i‖ else 0
  left := by simp
  right := by simp

/-- Matrix of the hopping terms before removal of their phases. -/
def hopping : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if site i = j.val then z j.val else 0) +
    (if site j = i.val then star (z i.val) else 0)

def phases := productPhase (fun i : Fin n => sitePhase z i.val)

lemma hopping_eq (i j : Fin n) :
    (((chain z n).hopping i j : ℝ) : ℂ) *
      (star (sitePhase z i.val : ℂ) * (sitePhase z j.val : ℂ)) = hopping z n i j := by
  have he : (chain z n).hopping i j =
      (if site j = i.val then (chain z n).t i.val else 0) +
        (if site i = j.val then (chain z n).t j.val else 0) := by
    simp [Chain.hopping, Chain.matrix, Chain.sample, Chain.edgeMatrix]
  rw [he,hopping,of_apply]
  by_cases hij : site i = j.val
  · have hji : site j ≠ i.val := by unfold site at *; omega
    have hj : 0 < j.val ∧ j.val < n := by unfold site at *; omega
    simp only [hij,hji,ite_true,ite_false, zero_add, add_zero, chain, hj, and_self]
    rw [← hij]
    exact sitePhase_step z i.val
  by_cases hji : site j = i.val
  · have hi : 0 < i.val ∧ i.val < n := by unfold site at *; omega
    simp only [hij,hji,ite_true,ite_false, zero_add, add_zero, chain, hi, and_self]
    rw [← hji]
    have hh := congrArg star (sitePhase_step z j.val)
    rw [star_mul, star_mul, star_star, mul_comm, Complex.star_def, Complex.conj_ofReal] at hh
    exact hh
  simp [hij,hji]

/-- Equality as spin operators for arbitrary complex bonds, including
an arbitrary number of disconnected components. -/
theorem exchange_eq :
    coords (gauge (phases z n)) (Spin.exchange (chain z n).hopping) =
      ∑ i, ∑ j, hopping z n i j • (star (Spin.lower i) * Spin.lower j) := by
  rw [phases,gauge_exchange]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hopping_eq]

end Bond

namespace Mobile

variable {I : Type*} (n : ℕ) (z : ℕ → ℂ) (offset : ℝ)
    (shift : Fin n → ℝ) (base : I → ℝ) (gain : I → Fin n → ℝ)

/-- A path or a concatenation of paths with arbitrary complex exchange
amplitudes, affine mobile potentials and an affine scalar offset. -/
def path : Mobile I where
  m := n
  chain := Bond.chain z n
  phase := Bond.phases z n
  offset := offset
  shift := shift
  base := base
  gain := gain

variable [Fintype I]

theorem path_hamiltonian (x : I → ℝ) :
    (path n z offset shift base gain).hamiltonian x =
      (∑ i, ∑ j, Bond.hopping z n i j • (star (Spin.lower i) * Spin.lower j)) +
        realDiag (fun a => Spin.energy (fun j => shift j + ∑ i, x i * gain i j) a +
          (offset + ∑ i, x i * base i)) := by
  rw [← Bond.exchange_eq]
  rfl

theorem path_bounded (x : I → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hz : ∀ i, 0 < i → i < n → ‖z i‖ ≤ M)
    (hv : ∀ j, |shift j + ∑ i, x i * gain i j| ≤ M) :
    let S := path n z offset shift base gain
    Bounded (S.chain.sample (S.potential x)) M := by
  intro S
  refine ⟨hM, ?_, ?_⟩
  · intro i hi hn
    obtain ⟨j,rfl⟩ := exists_site hi hn
    change |extend (S.potential x) (site j)| ≤ M
    rw [extend_site]
    exact hv j
  · intro i _
    change |if 0 < i ∧ i < n then ‖z i‖ else 0| ≤ M
    split
    · next h => rw [abs_of_nonneg (norm_nonneg _)]; exact hz i h.1 h.2
    · rw [abs_zero]
      exact zero_le_one.trans hM

end Mobile

end Mbl.Jacobi
