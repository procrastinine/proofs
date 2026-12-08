import Kpz.LaxFamily.WedgeReal
import Kpz.LaxFamily.PermCoherent

/-!
# (R4) for exterior-power sites

lem:wedge-coherent: with `ξ_s = e_1^{⊗s}` and the torus element
`θ = π(e_11 - 1/d)` (so `exp(iθ) = e^{-iπ/d} diag(-1, 1, …, 1) ∈ SU(d)`), the gate `R_s(0)`
satisfies `‖R_s(0)(ξ_s ⊗ ψ) - ω ξ_s ⊗ π_V(exp iθ) ψ‖² ≤ 4a/(s+a) ‖ψ‖²`, and the normalized
adjoint character of `exp(iθ)` is `(d-3)/(d+1)`, of modulus `< 1`.

Instead of the explicit basis computation of the manuscript, the defect is computed through its
Gram matrix: with `K` the isometry `ψ ↦ ξ_s ⊗ ψ`, `n_1 = e^∧_11` and `g = 1 - 2 n_1`,
the defect operator is `i (2/(s+a)) Z_s K + i K g`, and from `Z_s² = W_s`, `K^*K = 1` and
`K^* X^{gl} K = s n_1` (the coherent-state expectation of `G_pq`) its Gram matrix is
`4a/(s+a) (1 - n_1)`.

Indices are `0`-based, so `e_1` of the manuscript is `Pi.single 0 1` and `n_1` is `wedgeE w 0 0`.

* `WRel.sum_conj_diag`: `Σ_pq e_pq e_kk e_qp = (a(d+1-a) - d) e_kk + a`.
* `wedge_exp_θ`: `exp(i π_V(θ)) = e^{-iπa/d} (1 - 2 n_1)`.
* `wedge_coh_gram`: the Gram identity above.
* `wedge_cadj`: the adjoint condition, with value `a(d-a)(d-3)/(2d)` against
  `N c_V = (d+1)a(d-a)/(2d)`.
* `wedge_R4`: (R4) with `C_coh = 2√a`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.Rows.Finite

/-! ### Two identities of the exterior-power relations -/

namespace WRel

variable {A : Type*} [Ring A] [Algebra ℂ A] {d a : ℕ} (E : WRel A d a)

/-- `Σ_q e_kq e_qk = (d + 1 - a) e_kk`. -/
lemma sum_kq_qk (k : Fin d) : ∑ q, E.g k q * E.g q k = ((d : ℂ) + 1 - a) • E.g k k := by
  have h : ∀ q, E.g k q * E.g q k = E.g k k + (if q = k then E.g q k else 0) - E.g q q * E.g k k := by
    intro q
    have := E.anti k q q k
    rw [if_pos rfl] at this
    rw [← this]; abel
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, E.tr, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_mul_assoc, one_mul]
  rw [← Nat.cast_smul_eq_nsmul ℂ]; module

/-- `Σ_pq e_pq e_kk e_qp = (a(d+1-a) - d) e_kk + a`. -/
lemma sum_conj_diag (k : Fin d) :
    ∑ p, ∑ q, E.g p q * E.g k k * E.g q p
      = ((a : ℂ) * ((d : ℂ) + 1 - a) - d) • E.g k k + (a : ℂ) • (1 : A) := by
  have h : ∀ p q, E.g p q * E.g k k * E.g q p
      = E.g p q * E.g q p * E.g k k + (if k = q then E.g p q * E.g k p else 0)
        - (if p = k then E.g p q * E.g q k else 0) := by
    intro p q
    have h1 : E.g k k * E.g q p = E.g q p * E.g k k
        + ((if k = q then E.g k p else 0) - (if p = k then E.g q k else 0)) := by
      rw [← E.comm k k q p]; abel
    rw [mul_assoc, h1, mul_add, mul_sub, ← mul_assoc]
    split_ifs <;> noncomm_ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ p, ∑ q, E.g p q * E.g q p * E.g k k = icCas E.g * E.g k k := by
    unfold icCas; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by rw [Finset.sum_mul]
  have e2 : ∑ p, ∑ q, (if k = q then E.g p q * E.g k p else 0) = ∑ p, E.g p k * E.g k p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have e3 : ∑ p, ∑ q, (if p = k then E.g p q * E.g q k else 0) = ∑ q, E.g k q * E.g q k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite_eq']; simp
  rw [e1, e2, e3, E.wcas, E.sum_rp_qr k k, E.sum_kq_qk k, if_pos rfl, smul_mul_assoc, one_mul]
  module

/-- All `e_kk` have the same trace. -/
lemma trace_diag_eq {n : ℕ} (E : WRel (Matrix (Fin n) (Fin n) ℂ) d a) (p q : Fin d) :
    trace (E.g p p) = trace (E.g q q) := by
  have h := congrArg trace (E.comm p q q p)
  rw [trace_sub, trace_mul_comm, sub_self, if_pos rfl, if_pos rfl, trace_sub] at h
  exact (sub_eq_zero.mp h.symm)

end WRel

/-! ### The torus element and the coherent defect -/

section Coherent

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (hd : 2 ≤ d)
  (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)

/-- The phase `e^{-iπa/d}`. -/
def wphase (d a : ℕ) : ℂ := Complex.exp (-(((Real.pi * a / d : ℝ)) : ℂ) * Complex.I)

lemma norm_wphase (d a : ℕ) : ‖wphase d a‖ = 1 := by
  unfold wphase
  rw [show -(((Real.pi * a / d : ℝ)) : ℂ) * Complex.I
      = ((-(Real.pi * a / d) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma wphase_ne (d a : ℕ) : wphase d a ≠ 0 := by
  intro h; have := norm_wphase d a; rw [h, norm_zero] at this; exact zero_ne_one this

include hD in
/-- `exp(i π_V(θ)) = e^{-iπa/d} (1 - 2 n_1)` for `θ = π(e_11 - 1/d)`: the element
`diag(-1, 1, …, 1)` acts on `e_I` by `-1` if `1 ∈ I` and by `1` otherwise (proof of lem:wedge-coherent). -/
lemma wedge_exp_θ [NeZero d] (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) :
    NormedSpace.exp (Complex.I • S.V.act (Real.pi • torusH (fundSetting S.𝔤 D hd) 0))
      = wphase d a • (1 - (2 : ℂ) • wedgeE w 0 0) := by
  have hdiag : Complex.I • S.V.act (Real.pi • torusH (fundSetting S.𝔤 D hd) 0)
      = Matrix.diagonal (fun x => Complex.I * ((Real.pi : ℂ)
          * ((if (0 : Fin d) ∈ (w x).1 then 1 else 0) - (a : ℂ) / d))) := by
    rw [Rep.act_smul, wedge_act_torus D w hd hD hV]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, wedgeE_diag_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [hdiag, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    wedgeE_diag_apply, smul_eq_mul, wphase]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : (0 : Fin d) ∈ (w x).1
    · simp only [if_pos rfl, hx, and_self, if_true, true_and]
      rw [show Complex.I * ((Real.pi : ℂ) * (1 - (a : ℂ) / d))
          = (Real.pi : ℂ) * Complex.I + (-(((Real.pi * a / d : ℝ)) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    · simp only [if_pos rfl, hx, and_false, if_false, true_and, if_true, ite_true]
      rw [show Complex.I * ((Real.pi : ℂ) * (0 - (a : ℂ) / d))
          = -(((Real.pi * a / d : ℝ)) : ℂ) * Complex.I by push_cast; ring]
      ring
  · simp [hxy]

/-- The Gram matrix of `c A₁ + A₂` for real `c`. -/
lemma gram_real {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k] (c : ℝ)
    (A₁ A₂ : Matrix m k ℂ) :
    ((c : ℂ) • A₁ + A₂)ᴴ * ((c : ℂ) • A₁ + A₂)
      = ((c : ℂ) * c) • (A₁ᴴ * A₁) + (c : ℂ) • (A₁ᴴ * A₂ + A₂ᴴ * A₁) + A₂ᴴ * A₂ := by
  simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  abel

/-- The Gram identity behind lem:wedge-coherent, for an abstract isometry `K`, a Hermitian `Z`
with `Z² = (s+a)²/4` and a projection `P` with `K^* Z K = sP - (s-a)/2`:
`(c Z K + K(1-2P))^*(c Z K + K(1-2P)) = 4a/(s+a) (1 - P)` for `c = 2/(s+a)`. -/
lemma coh_gram {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Z : Matrix α α ℂ) (K : Matrix α β ℂ) (P : Matrix β β ℂ) (s a : ℝ) (hsa : 0 < s + a)
    (hZ : Zᴴ = Z) (hZ2 : Z * Z = (((s + a) ^ 2 / 4 : ℝ) : ℂ) • 1) (hKK : Kᴴ * K = 1)
    (hKZK : Kᴴ * Z * K = (s : ℂ) • P - (((s - a) / 2 : ℝ) : ℂ) • 1) (hP : P * P = P)
    (hPh : Pᴴ = P) :
    (((2 / (s + a) : ℝ) : ℂ) • (Z * K) + K * (1 - (2 : ℂ) • P))ᴴ
      * (((2 / (s + a) : ℝ) : ℂ) • (Z * K) + K * (1 - (2 : ℂ) • P))
      = ((4 * a / (s + a) : ℝ) : ℂ) • (1 - P) := by
  set G := 1 - (2 : ℂ) • P with hG
  have hGh : Gᴴ = G := by
    rw [hG, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hPh]
    congr 2
  have h11 : (Z * K)ᴴ * (Z * K) = (((s + a) ^ 2 / 4 : ℝ) : ℂ) • 1 := by
    rw [conjTranspose_mul, hZ, Matrix.mul_assoc, ← Matrix.mul_assoc Z Z K, hZ2, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hKK]
  have h12 : (Z * K)ᴴ * (K * G) = (Kᴴ * Z * K) * G := by
    rw [conjTranspose_mul, hZ]; simp only [Matrix.mul_assoc]
  have h21 : (K * G)ᴴ * (Z * K) = G * (Kᴴ * Z * K) := by
    rw [conjTranspose_mul, hGh]; simp only [Matrix.mul_assoc]
  have h22 : (K * G)ᴴ * (K * G) = G * G := by
    rw [conjTranspose_mul, hGh, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K G, hKK, Matrix.one_mul]
  rw [gram_real, h11, h12, h21, h22, hKZK, hG]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hP]
  have hsa' : ((s : ℂ) + a) ≠ 0 := by exact_mod_cast hsa.ne'
  match_scalars <;> field_simp <;> ring

/-- `(1 - n_1)` is a diagonal `0/1` matrix, so `⟨ψ, (1 - n_1)ψ⟩ ≤ ‖ψ‖²`. -/
lemma dot_one_sub_N0 [NeZero d] (ψ : Fin n → ℂ) :
    (star ψ ⬝ᵥ ((1 - wedgeE w 0 0) *ᵥ ψ)).re ≤ nsq ψ := by
  have hdg : (1 : Matrix (Fin n) (Fin n) ℂ) - wedgeE w 0 0
      = Matrix.diagonal (fun x => if (0 : Fin d) ∈ (w x).1 then 0 else 1) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, wedgeE_diag_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : (0 : Fin d) ∈ (w x).1 <;> simp [hx]
    · simp [hxy]
  rw [hdg]
  unfold nsq dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Matrix.mulVec_diagonal]
  have hx : (star (ψ x) * ψ x).re = ‖ψ x‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  simp only [Pi.star_apply]
  split_ifs
  · simp only [zero_mul, mul_zero, Complex.zero_re]; positivity
  · rw [one_mul, hx]

/-- `K^* X^{gl} K = s n_1` for `K ψ = ξ_s ⊗ ψ`, `ξ_s = e_1^{⊗s}`: the coherent expectation
`⟨ξ_s, G_pq ξ_s⟩ = s δ_p1 δ_q1` (proof of lem:wedge-coherent). -/
lemma wedge_KXK [NeZero d] (s : ℕ) :
    (Kz (β := Fin n) (cohv (s := s) (ez d)))ᴴ * wXgl w s * Kz (cohv (s := s) (ez d))
      = (s : ℂ) • wedgeE w 0 0 := by
  have hc : ∀ p q, star (cohv (s := s) (ez d)) ⬝ᵥ ((symRep d s).g p q *ᵥ cohv (ez d))
      = if p = 0 ∧ q = 0 then (s : ℂ) else 0 := by
    intro p q
    rw [symRep_g, star_cohv_symG, nr_ez]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [ez, hp, hq, Pi.single_apply]
  unfold wXgl icOm
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, GlRel.map_g, WRel.map_g]
  simp_rw [Kz_aux_site, hc]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp; rfl
    · intro q _ hq; simp [hq]
    · simp
  · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp]
  · simp

/-- The coherent defect has Gram matrix `4a/(s+a) (1 - n_1)` (lem:wedge-coherent). -/
lemma wedge_coh_gram [NeZero d] (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (s : ℕ) (hs : 1 ≤ s) :
    (Complex.I • ((((2 / ((s : ℝ) + a)) : ℝ) : ℂ)
        • ((wedgeData D hd hD a).Z s * Kz (β := Fin n) (cohv (s := s) (ez d)))
      + Kz (β := Fin n) (cohv (s := s) (ez d)) * (1 - (2 : ℂ) • wedgeE w 0 0)))ᴴ
      * (Complex.I • ((((2 / ((s : ℝ) + a)) : ℝ) : ℂ)
        • ((wedgeData D hd hD a).Z s * Kz (β := Fin n) (cohv (s := s) (ez d)))
      + Kz (β := Fin n) (cohv (s := s) (ez d)) * (1 - (2 : ℂ) • wedgeE w 0 0)))
      = ((4 * a / ((s : ℝ) + a) : ℝ) : ℂ) • (1 - wedgeE w 0 0) := by
  set F := wedgeData D hd hD a
  set K := Kz (β := Fin n) (cohv (s := s) (ez d)) with hK
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsa : (0 : ℝ) < s + a := by positivity
  have hZh : (F.Z s)ᴴ = F.Z s := Zof_herm (F.aux s) F.κX (F.c s)
  have hZ2 : F.Z s * F.Z s = ((((s : ℝ) + a) ^ 2 / 4 : ℝ) : ℂ) • 1 :=
    (wedge_R1 D hd hD w hV s hs).2
  have hKK : Kᴴ * K = 1 := by
    rw [hK, Kz_conj_mul, star_cohv_cohv, nr_ez]; simp
  have hKZK : Kᴴ * F.Z s * K = (s : ℂ) • wedgeE w 0 0 - ((((s : ℝ) - a) / 2 : ℝ) : ℂ) • 1 := by
    rw [wedgeData_Z D hd hD w hV, Matrix.mul_sub, Matrix.sub_mul, hK, wedge_KXK, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Kz_conj_mul, star_cohv_cohv, nr_ez]
    push_cast; simp
  have hI : ∀ (B : Matrix (SymIdx d s × Fin n) (Fin n) ℂ),
      (Complex.I • B)ᴴ * (Complex.I • B) = Bᴴ * B := by
    intro B
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [hI]
  exact coh_gram (F.Z s) K (wedgeE w 0 0) s a hsa hZh hZ2 hKK hKZK
    ((wedgeRel w).g_mul_self 0) (wedgeE_conjTranspose w 0 0)

/-- The gate at `u = 0`: `R_s(0) = (2/(s+a)) i Z_s`. -/
lemma wedge_R0 (s : ℕ) :
    (wedgeData D hd hD a).R s 0
      = (((2 / ((s : ℝ) + a)) : ℝ) : ℂ) • (Complex.I • (wedgeData D hd hD a).Z s) := by
  rw [LaxData.R, LaxData.L]
  have hW : Real.sqrt ((0 : ℝ) ^ 2 + (wedgeData D hd hD a).W s) = ((s : ℝ) + a) / 2 := by
    change Real.sqrt ((0 : ℝ) ^ 2 + ((s : ℝ) + a) ^ 2 / 4) = _
    rw [show (0 : ℝ) ^ 2 + ((s : ℝ) + a) ^ 2 / 4 = (((s : ℝ) + a) / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hW]
  simp only [Complex.ofReal_zero, zero_smul, zero_add]
  congr 1
  push_cast
  field_simp

include hd hD in
/-- The adjoint condition of (R4): `Σ_b τ_V(D^b g D^b g^*) = a(d-a)(d-3)/(2d)` for
`g = π_V(exp iθ)`, of modulus `< N c_V = (d+1)a(d-a)/(2d)` (proof of lem:wedge-coherent). -/
lemma wedge_cadj [NeZero d] (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a)
    (had : a + 1 ≤ d) :
    ‖∑ b, ntr (S.V.T b * (wphase d a • (1 - (2 : ℂ) • wedgeE w 0 0)) * S.V.T b
        * (wphase d a • (1 - (2 : ℂ) • wedgeE w 0 0))ᴴ)‖ < N * S.V.cT := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := S.two_le; omega)
  set E := wedgeRel w with hE
  set P := wedgeE w 0 0 with hP
  set G : Matrix (Fin n) (Fin n) ℂ := 1 - (2 : ℂ) • P with hG
  have hPh : Pᴴ = P := wedgeE_conjTranspose w 0 0
  have hPP : P * P = P := E.g_mul_self 0
  have hGh : Gᴴ = G := by
    rw [hG, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hPh]
    congr 2
  have hGG : G * G = 1 := by
    rw [hG]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP, smul_smul]
    module
  have hph : wphase d a * star (wphase d a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_wphase]; simp
  -- reduce to `Σ_b τ(D^b G D^b G)`
  have e0 : ∀ b, S.V.T b * (wphase d a • G) * S.V.T b * (wphase d a • G)ᴴ
      = S.V.T b * G * S.V.T b * G := by
    intro b
    rw [conjTranspose_smul, hGh]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star (wphase d a)),
      hph, one_smul]
  simp_rw [e0]
  -- the completeness relation
  have e1 : ∑ b, S.V.T b * G * S.V.T b * G
      = (1 / 2 : ℂ) • (∑ i, ∑ j, E.g j i * G * E.g i j * G
          - (1 / (d : ℂ)) • ∑ i, ∑ p, E.g p p * G * E.g i i * G) := by
    rw [← complete_sum hd hD (fun i j p q => E.g p q * G * E.g i j * G)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hV b]
    unfold wedgeOf
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      smul_smul]
    rfl
  have e2 : ∑ i, ∑ p, E.g p p * G * E.g i i * G = ((a : ℂ) * a) • 1 := by
    have h1 : ∀ i, ∑ p, E.g p p * G * E.g i i * G = (a : ℂ) • (G * E.g i i * G) := by
      intro i
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, E.tr, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, one_mul]
    simp_rw [h1]
    rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, E.tr, mul_smul_comm,
      smul_mul_assoc, mul_one, hGG, smul_smul]
  have e3' : ∑ i, ∑ j, E.g j i * G * E.g i j * G = ∑ i, ∑ j, E.g i j * G * E.g j i * G :=
    Finset.sum_comm
  have e3 : ∑ i, ∑ j, E.g i j * G * E.g j i * G
      = (((a : ℂ) * ((d : ℂ) + 1 - a) - 2 * a) • 1 + ((4 : ℂ) * a - 2 * d) • P) := by
    have h1 : ∑ i, ∑ j, E.g i j * G * E.g j i
        = icCas E.g - (2 : ℂ) • ∑ i, ∑ j, E.g i j * E.g 0 0 * E.g j i := by
      unfold icCas
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG, hP, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.smul_mul]
      rfl
    have : ∑ i, ∑ j, E.g i j * G * E.g j i * G = (∑ i, ∑ j, E.g i j * G * E.g j i) * G := by
      simp only [Finset.sum_mul]
    rw [this, h1, E.wcas, E.sum_conj_diag 0]
    change (_ - (2 : ℂ) • (_ • P + _)) * G = _
    rw [hG]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hPP, smul_add, Matrix.add_mul]
    module
  have htrP : trace P = (a : ℂ) * n / d := by
    have h := congrArg trace E.tr
    rw [trace_sum, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h
    rw [Finset.sum_congr rfl fun p _ => E.trace_diag_eq p 0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    rw [hP]
    change trace (E.g 0 0) = _
    field_simp
    linear_combination h
  have hsum : ∑ b, ntr (S.V.T b * G * S.V.T b * G)
      = ((((a : ℝ) * ((d : ℝ) - a) * ((d : ℝ) - 3) / (2 * d)) : ℝ) : ℂ) := by
    unfold ntr
    rw [← Finset.mul_sum, ← trace_sum, e1, e2, e3', e3]
    simp only [trace_smul, trace_sub, trace_add, trace_one, Fintype.card_fin, smul_eq_mul, htrP]
    push_cast
    field_simp
    ring
  have hS := fund_isDefiningSU hd hD
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, wedge_cV D hd hD w hV ha had, hS.card]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have had' : (a : ℝ) + 1 ≤ d := by exact_mod_cast had
  have hpos : 0 < (a : ℝ) * ((d : ℝ) - a) := by nlinarith
  have hrhs : ((d : ℝ) ^ 2 - 1) * ((a : ℝ) * ((d : ℝ) - a) / (2 * d * ((d : ℝ) - 1)))
      = ((d : ℝ) + 1) * ((a : ℝ) * ((d : ℝ) - a)) / (2 * d) := by
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hrhs, abs_lt]
  have hd0' : (0 : ℝ) < 2 * d := by linarith
  constructor
  · rw [lt_div_iff₀ hd0', neg_mul, div_mul_cancel₀ _ hd0'.ne']
    nlinarith
  · rw [div_lt_div_iff_of_pos_right hd0']
    nlinarith

/-- **(R4) for exterior-power sites** (lem:wedge-coherent), with `C_coh = 2√a`,
`θ = π(e_11 - 1/d)`, `ξ_s = e_1^{⊗s}` and `ω = -i e^{iπa/d}`. -/
theorem wedge_R4 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    (wedgeData D hd hD a).R4 := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨Real.pi • torusH (fundSetting S.𝔤 D hd) 0, 2 * Real.sqrt a,
    fun s => cohv (s := s) (ez d), fun _ => -Complex.I * (wphase d a)⁻¹,
    fun s hs => ⟨?_, ?_, fun ψ => ?_⟩, ?_⟩
  · have h := star_cohv_cohv (s := s) (ez d)
    rw [nr_ez] at h
    rw [nsq_eq_vn_sq, vn_sq_dot, h]
    simp
  · rw [norm_mul, norm_neg, Complex.norm_I, norm_inv, norm_wphase]; simp
  · rw [wedge_exp_θ D hd hD w hV]
    set K := Kz (β := Fin n) (cohv (s := s) (ez d)) with hK
    have hkv : ∀ φ : Fin n → ℂ, kvec (cohv (s := s) (ez d)) φ = K *ᵥ φ := by
      intro φ; funext x; rw [hK, Kz_mulVec]; rfl
    have hvec : (wedgeData D hd hD a).R s 0 *ᵥ kvec (cohv (s := s) (ez d)) ψ
        - (-Complex.I * (wphase d a)⁻¹) • kvec (cohv (s := s) (ez d))
            ((wphase d a • (1 - (2 : ℂ) • wedgeE w 0 0)) *ᵥ ψ)
        = (Complex.I • ((((2 / ((s : ℝ) + a)) : ℝ) : ℂ)
            • ((wedgeData D hd hD a).Z s * K) + K * (1 - (2 : ℂ) • wedgeE w 0 0))) *ᵥ ψ := by
      have hφ : -Complex.I * (wphase d a)⁻¹ * wphase d a = -Complex.I := by
        field_simp [wphase_ne d a]
      have hmat : (wedgeData D hd hD a).R s 0 * K - (-Complex.I * (wphase d a)⁻¹)
            • (K * (wphase d a • (1 - (2 : ℂ) • wedgeE w 0 0)))
          = Complex.I • ((((2 / ((s : ℝ) + a)) : ℝ) : ℂ)
            • ((wedgeData D hd hD a).Z s * K) + K * (1 - (2 : ℂ) • wedgeE w 0 0)) := by
        rw [wedge_R0, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hφ]
        module
      rw [hkv, hkv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec,
        ← Matrix.sub_mulVec, hmat]
    rw [hvec, nsq_eq_vn_sq, vn_mulVec_sq, wedge_coh_gram D hd hD w hV s hs, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have hψ : 0 ≤ nsq ψ := Finset.sum_nonneg fun i _ => by positivity
    have hq : 0 ≤ 4 * (a : ℝ) / ((s : ℝ) + a) := by positivity
    calc 4 * (a : ℝ) / ((s : ℝ) + a) * (star ψ ⬝ᵥ ((1 - wedgeE w 0 0) *ᵥ ψ)).re
        ≤ 4 * (a : ℝ) / ((s : ℝ) + a) * nsq ψ :=
          mul_le_mul_of_nonneg_left (dot_one_sub_N0 w ψ) hq
      _ ≤ (2 * Real.sqrt a) ^ 2 / s * nsq ψ := by
          apply mul_le_mul_of_nonneg_right _ hψ
          rw [mul_pow, Real.sq_sqrt ha0, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  · rw [wedge_exp_θ D hd hD w hV]
    exact wedge_cadj D hd hD w hV ha had

end Coherent

end Kpz.LaxFamily
