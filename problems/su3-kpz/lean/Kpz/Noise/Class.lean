import Kpz.Noise.Hamiltonian

/-! Proof of the classification of the two-site colour-conserving Lindblad generators
(thm:noise-class): `Kpz.Noise.NoiseClass`.

The proof follows the manuscript.
* For a Hermitian `Q`, `𝓛(Q²) - (𝓛Q)Q - Q(𝓛Q) = Σ_{α,j} [M_{α,j}, Q]* [M_{α,j}, Q]`
  (`lindblad_leibniz`). If `𝓛Q = 0`, the trace of this against a faithful stationary state
  vanishes, and positivity gives `[M_{α,j}, Q] = 0` (`trace_conj_posDef`).
* A two-site operator commuting with every `A ⊗ 1 + 1 ⊗ A` is `a 1 + b P`
  (`Kpz.Noise.commutant_two_site`), so `M_{α,j} = a_α 1 + b_α P_{j,j+1}`.
* The dissipators then annihilate the charges, so `[H, Q] = 0` for every total charge, and
  `H = k + J₀ Σ_j P_{j,j+1}` (`Kpz.Noise.hamiltonian_structure`).
* For `M = a 1 + b P`, `M* X M - ½{M* M, X} = |b|² (P X P - X) + i Im(b̄ a) [P, X]`
  (`dissip_exchange`).
Summing gives eq:noise-gen with `J = J₀ + Σ_α Im(b̄_α a_α)` and `r = Σ_α |b_α|²`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### One-site operators and charges are Hermitian when their matrix is -/

theorem siteOp_conjTranspose (x : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x A : Op d L)ᴴ = siteOp x Aᴴ := by
  ext w w'
  rw [conjTranspose_apply, siteOp_apply, siteOp_apply, conjTranspose_apply]
  by_cases hc : w' = Function.update w x (w' x)
  · rw [ite_eq_left hc, ite_eq_left ((update_eq_iff x w w').1 hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc ((update_eq_iff x w w').2 h), star_zero]

theorem charge_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    (charge L A : Op d L)ᴴ = charge L Aᴴ := by
  unfold charge
  rw [conjTranspose_sum]
  simp only [siteOp_conjTranspose]

theorem charge_isHerm {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = A) :
    (charge L A : Op d L)ᴴ = charge L A := by
  rw [charge_conjTranspose, hA]

/-! ### The dissipator of one jump operator -/

/-- The dissipator `M* X M - ½ {M* M, X}` of one jump operator `M`. -/
def dissip (M X : Op d L) : Op d L :=
  Mᴴ * X * M - (1 / 2 : ℂ) • (Mᴴ * M * X + X * (Mᴴ * M))

theorem lindblad_eq {ι : Type} [Fintype ι] (h : Op d 2) (M : ι → Op d 2) (X : Op d L) :
    lindblad h M X = Complex.I • ((∑ j : Fin L, bondOp j h) * X - X * ∑ j : Fin L, bondOp j h)
      + ∑ α : ι, ∑ j : Fin L, dissip (bondOp j (M α)) X := rfl

/-- The defect of the Leibniz rule of a dissipator at a Hermitian `Q` is the square of a
commutator: `D(Q²) - D(Q) Q - Q D(Q) = [M, Q]* [M, Q]` (proof of thm:noise-class). -/
theorem dissip_leibniz (M Q : Op d L) (hQ : Qᴴ = Q) :
    dissip M (Q * Q) - dissip M Q * Q - Q * dissip M Q
      = (M * Q - Q * M)ᴴ * (M * Q - Q * M) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hQ]
  unfold dissip
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  module

/-- **The Leibniz defect of a Lindblad generator** (proof of thm:noise-class): for Hermitian `Q`,
`𝓛(Q²) - (𝓛Q)Q - Q(𝓛Q) = Σ_{α,j} [M_{α,j}, Q]* [M_{α,j}, Q]`; the Hamiltonian part satisfies
the Leibniz rule. -/
theorem lindblad_leibniz {ι : Type} [Fintype ι] (h : Op d 2) (M : ι → Op d 2) (Q : Op d L)
    (hQ : Qᴴ = Q) :
    lindblad h M (Q * Q) - lindblad h M Q * Q - Q * lindblad h M Q
      = ∑ α : ι, ∑ j : Fin L, (bondOp j (M α) * Q - Q * bondOp j (M α) : Op d L)ᴴ *
          (bondOp j (M α) * Q - Q * bondOp j (M α)) := by
  set H : Op d L := ∑ j : Fin L, bondOp j h
  have hH : Complex.I • (H * (Q * Q) - Q * Q * H) - Complex.I • (H * Q - Q * H) * Q
      - Q * (Complex.I • (H * Q - Q * H)) = 0 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    module
  have hF : (∑ α : ι, ∑ j : Fin L, dissip (bondOp j (M α)) (Q * Q))
      - (∑ α : ι, ∑ j : Fin L, dissip (bondOp j (M α)) Q) * Q
      - Q * (∑ α : ι, ∑ j : Fin L, dissip (bondOp j (M α)) Q)
      = ∑ α : ι, ∑ j : Fin L, (dissip (bondOp j (M α)) (Q * Q)
          - dissip (bondOp j (M α)) Q * Q - Q * dissip (bondOp j (M α)) Q) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [lindblad_eq, lindblad_eq, Matrix.add_mul, Matrix.mul_add]
  have e : ∀ A1 A2 A3 B1 B2 B3 : Op d L,
      A1 + B1 - (A2 + B2) - (A3 + B3) = (A1 - A2 - A3) + (B1 - B2 - B3) := by
    intros; abel
  rw [e, hH, hF, zero_add]
  simp only [dissip_leibniz _ Q hQ]

/-- A dissipator annihilates a Hermitian operator that commutes with the jump operator. -/
theorem dissip_eq_zero_of_comm (M Q : Op d L) (hQ : Qᴴ = Q) (hMQ : M * Q = Q * M) :
    dissip M Q = 0 := by
  have hMQ' : Mᴴ * Q = Q * Mᴴ := by
    have := congrArg conjTranspose hMQ
    rw [conjTranspose_mul, conjTranspose_mul, hQ] at this
    exact this.symm
  have e1 : Mᴴ * Q * M = Mᴴ * M * Q := by
    rw [Matrix.mul_assoc, ← hMQ, Matrix.mul_assoc]
  have e2 : Q * (Mᴴ * M) = Mᴴ * M * Q := by
    rw [← Matrix.mul_assoc, ← hMQ', Matrix.mul_assoc, ← hMQ, ← Matrix.mul_assoc]
  unfold dissip
  rw [e1, e2]
  module

/-- The dissipator of `M = a 1 + b P` for a Hermitian involution `P` (proof of thm:noise-class):
`M* X M - ½{M* M, X} = |b|² (P X P - X) + i Im(b̄ a) [P, X]`. -/
theorem dissip_exchange (P X : Op d L) (hP : Pᴴ = P) (hPP : P * P = 1) (a b : ℂ) :
    dissip (a • 1 + b • P) X = ((Complex.normSq b : ℝ) : ℂ) • (P * X * P - X)
      + (Complex.I * ((conj b * a).im : ℂ)) • (P * X - X * P) := by
  have h1 : ((Complex.normSq b : ℝ) : ℂ) = conj b * b := Complex.normSq_eq_conj_mul_self
  have h2 : Complex.I * ((conj b * a).im : ℂ) = (conj b * a - conj a * b) / 2 := by
    apply Complex.ext <;> simp <;> ring
  rw [h1, h2]
  unfold dissip
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, hPP, Complex.star_def]
  module

/-! ### Faithful states -/

/-- For a positive definite `ρ`, `tr(C ρ C*)` is nonnegative, and it vanishes only for
`C = 0`. -/
theorem trace_conj_posDef {ρ : Op d L} (hρ : ρ.PosDef) (C : Op d L) :
    0 ≤ trace (C * ρ * Cᴴ) ∧ (trace (C * ρ * Cᴴ) = 0 → C = 0) := by
  set v : Config d L → Config d L → ℂ := fun i l => star (C i l) with hv
  have key : ∀ i, (C * ρ * Cᴴ) i i = star (v i) ⬝ᵥ (ρ *ᵥ v i) := by
    intro i
    simp only [hv, Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hnn : ∀ i, 0 ≤ (C * ρ * Cᴴ) i i := fun i => by
    rw [key]
    exact hρ.posSemidef.dotProduct_mulVec_nonneg _
  have htr : trace (C * ρ * Cᴴ) = ∑ i, (C * ρ * Cᴴ) i i := rfl
  refine ⟨htr ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  ext i l
  have hvi : v i = 0 := by
    by_contra hne
    have := hρ.dotProduct_mulVec_pos hne
    rw [← key, h0 i (Finset.mem_univ _)] at this
    exact lt_irrefl _ this
  have := congrFun hvi l
  simp only [hv, Pi.zero_apply, star_eq_zero] at this
  rw [this, Matrix.zero_apply]

/-! ### The jump operators -/

/-- A two-site jump operator whose translate commutes with every total charge is a combination
of the identity and the permutation (proof of thm:noise-class). -/
theorem jump_structure (hd : 2 ≤ d) (hL : 2 ≤ L) (m : Op d 2) (j : Fin L)
    (hm : ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 →
      (bondOp j m : Op d L) * charge L q = charge L q * bondOp j m) :
    ∃ a b : ℂ, m = a • 1 + b • swapOp 0 1 := by
  apply commutant_two_site hd
  intro p q
  apply bondOp_eq_zero (L := L) hL j
  rw [← bondOp_comm_charge hL, comm_charge_of_traceless (by omega) _ hm, sub_self]

/-! ### The classification -/

/-- **Two-site colour-conserving generators** (thm:noise-class). -/
theorem noiseClass : NoiseClass := by
  intro d L ι _ h M hd hL hh hQ hρ
  obtain ⟨ρ, hρ, hst⟩ := hρ
  have hL2 : 2 ≤ L := by omega
  -- the jumps commute with the total charges
  have hcomm : ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 → ∀ (α : ι) (j : Fin L),
      (bondOp j (M α) : Op d L) * charge L q = charge L q * bondOp j (M α) := by
    intro q hq htr α j
    have hsum := lindblad_leibniz (L := L) h M (charge L q) (charge_isHerm hq)
    rw [hQ q hq htr, Matrix.zero_mul, Matrix.mul_zero, sub_zero, sub_zero] at hsum
    have h0 := hst (charge L q * charge L q)
    rw [hsum] at h0
    simp only [Matrix.mul_sum, trace_sum] at h0
    have hterm : ∀ C : Op d L, trace (ρ * (Cᴴ * C)) = trace (C * ρ * Cᴴ) := by
      intro C
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [hterm] at h0
    have hnn : ∀ C : Op d L, 0 ≤ trace (C * ρ * Cᴴ) := fun C => (trace_conj_posDef hρ C).1
    rw [Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ => hnn _] at h0
    have h1 := h0 α (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn _] at h1
    exact sub_eq_zero.1 ((trace_conj_posDef hρ _).2 (h1 j (Finset.mem_univ _)))
  -- hence every jump is a combination of the identity and the permutation
  have hjump : ∀ α, ∃ a b : ℂ, M α = a • 1 + b • swapOp 0 1 := fun α =>
    jump_structure hd hL2 (M α) (⟨0, by omega⟩ : Fin L) fun q hq htr => hcomm q hq htr α _
  choose a b hab using hjump
  -- the Hamiltonian commutes with the total charges
  have hHQ : ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 →
      (∑ j : Fin L, bondOp j h : Op d L) * charge L q = charge L q * ∑ j : Fin L, bondOp j h := by
    intro q hq htr
    have h0 := hQ q hq htr
    rw [lindblad_eq, Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun j _ =>
      dissip_eq_zero_of_comm _ _ (charge_isHerm hq) (hcomm q hq htr α j), add_zero] at h0
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)
  obtain ⟨J₀, k, hH⟩ := hamiltonian_structure hd hL h hh fun p q =>
    comm_charge_of_traceless (by omega) _ hHQ (unit p q)
  refine ⟨J₀ + ∑ α, (conj (b α) * a α).im, ∑ α, Complex.normSq (b α),
    Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _, fun X => ?_⟩
  have hM : ∀ (α : ι) (j : Fin L), (bondOp j (M α) : Op d L) = a α • 1 + b α • bondSwap j := by
    intro α j
    rw [hab α, bondOp_add, bondOp_smul, bondOp_smul, bondOp_one, bondOp_swap]
  have hcommH : ((k • 1 + (J₀ : ℂ) • ∑ j : Fin L, bondSwap j) * X
      - X * (k • 1 + (J₀ : ℂ) • ∑ j : Fin L, bondSwap j) : Op d L)
      = (J₀ : ℂ) • ∑ j : Fin L, (bondSwap j * X - X * bondSwap j) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  rw [lindblad_eq, hH, hcommH]
  simp only [hM, dissip_exchange _ X (bondSwap_conjTranspose _) (bondSwap_mul_self _)]
  rw [Finset.sum_congr rfl fun α _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.smul_sum]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.mul_sum]
  unfold generator
  push_cast
  module

end Kpz.Noise
