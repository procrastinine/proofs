import Kpz.Rows.Window
import Kpz.Rows.GateColumn

/-!
# Rows whose one-site channel has several eigenvalues

For the rows of a Lax family the one-site channel multiplies the auxiliary charge by a number `λ`.
For other gates the iterates `N^n Q` of the charge under the channel are combinations of several
powers. This file computes the overlaps of the row with the charge and the current at every
wavevector in that case.

* `Gate.current_pairing`: if the gate satisfies the relation `DriftGate` with the operator `D`, then
  `d^{-2} Tr(j^* 𝒯_b(M)) = w (τ_A ⊗ τ)((1 ⊗ q)(D^*(M ⊗ 1)R + R^*(M ⊗ 1)D))`.
* `Gate.charge_fibre`, `Gate.current_fibre`: when `⟨q_0, b_n⟩ = Σ_i A_i ν_i^n` and
  `⟨j_0, b_{n+1}⟩ = c Σ_i A_i ν_i^n` with `|ν_i| < 1`,
  `⟨e_k, T(k) e_k⟩ = 1 + χ^{-1}(z-1) 𝒢(z)` and `⟨x_k, T(k) e_k⟩ = χ^{-1} c z(z-1) 𝒢(z)`, where
  `𝒢(z) = Σ_i A_i/(1 - ν_i z)` and `z = e^{-ik}`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Topology Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.Setting

/-! ### The current on two sites -/

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d] (G : Gate α d) (η : Bond d)

/-- The algebra of `current_pairing`: `H` commutes with `A`, `Q` with `R₀` and `D₀`, and the
commutator of `H` with `R₁R₀` is `w(R₁D₀ - D₁R₀)`. -/
lemma pairing_trace {m : Type*} [Fintype m] [DecidableEq m]
    {H A Q R₀ R₁ D₀ D₁ : Matrix m m ℂ} {w : ℝ} (hH : Hᴴ = H) (hHA : H * A = A * H)
    (hQR : Q * R₀ = R₀ * Q) (hQR' : Q * R₀ᴴ = R₀ᴴ * Q) (hQD : Q * D₀ = D₀ * Q)
    (hQD' : Q * D₀ᴴ = D₀ᴴ * Q) (hu : R₀ * R₀ᴴ = 1) (hs : R₀ * D₀ᴴ = -(D₀ * R₀ᴴ))
    (hr : Complex.I • (H * (R₁ * R₀) - R₁ * R₀ * H) = (w : ℂ) • (R₁ * D₀ - D₁ * R₀)) :
    trace (Complex.I • (H * Q - Q * H) * ((R₁ * R₀)ᴴ * A * (R₁ * R₀)))
      = w * trace (Q * (D₁ᴴ * A * R₁ + R₁ᴴ * A * D₁)) := by
  have hr' : Complex.I • (H * (R₁ * R₀)ᴴ - (R₁ * R₀)ᴴ * H)
      = (w : ℂ) • (D₀ᴴ * R₁ᴴ - R₀ᴴ * D₁ᴴ) := by
    have h := congrArg conjTranspose hr
    rw [conjTranspose_smul, conjTranspose_smul, conjTranspose_sub, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul _ H, hH, conjTranspose_mul R₁ D₀,
      conjTranspose_mul D₁ R₀, show star Complex.I = -Complex.I from Complex.conj_I,
      show star (w : ℂ) = (w : ℂ) from Complex.conj_ofReal w, neg_smul, ← smul_neg, neg_sub] at h
    exact h
  obtain ⟨U, hU⟩ : ∃ U, U = R₁ * R₀ := ⟨_, rfl⟩
  rw [← hU] at hr hr' ⊢
  have e1 : trace (Complex.I • (H * Q - Q * H) * (Uᴴ * A * U))
      = -trace (Q * (Complex.I • (H * Uᴴ - Uᴴ * H) * A * U
          + Uᴴ * A * (Complex.I • (H * U - U * H)))) := by
    have e2 : Complex.I • (H * Uᴴ - Uᴴ * H) * A * U + Uᴴ * A * (Complex.I • (H * U - U * H))
        = Complex.I • (H * (Uᴴ * A * U) - Uᴴ * A * U * H) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      congr 1
      have : H * (Uᴴ * A * U) - Uᴴ * A * U * H
          - ((H * Uᴴ - Uᴴ * H) * A * U + Uᴴ * A * (H * U - U * H))
          = Uᴴ * (H * A - A * H) * U := by noncomm_ring
      rw [hHA, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_eq_zero] at this
      exact this.symm
    rw [e2, Matrix.smul_mul, trace_smul, Matrix.mul_smul, trace_smul, ← smul_neg, Matrix.sub_mul,
      Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc H Q, trace_mul_comm H,
      Matrix.mul_assoc Q H, ← Matrix.mul_assoc Q (Uᴴ * A * U) H]
    congr 1; ring
  rw [e1, hr, hr', hU]
  have e3 : (w : ℂ) • (D₀ᴴ * R₁ᴴ - R₀ᴴ * D₁ᴴ) * A * (R₁ * R₀)
        + (R₁ * R₀)ᴴ * A * ((w : ℂ) • (R₁ * D₀ - D₁ * R₀))
      = (w : ℂ) • ((D₀ᴴ * (R₁ᴴ * A * R₁) * R₀ + R₀ᴴ * (R₁ᴴ * A * R₁) * D₀)
        - R₀ᴴ * (D₁ᴴ * A * R₁ + R₁ᴴ * A * D₁) * R₀) := by
    rw [conjTranspose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    congr 1
    noncomm_ring
  rw [e3]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = R₁ᴴ * A * R₁ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = D₁ᴴ * A * R₁ + R₁ᴴ * A * D₁ := ⟨_, rfl⟩
  rw [← hZ, ← hE, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sub, trace_sub,
    Matrix.mul_add, trace_add]
  have t1 : trace (Q * (D₀ᴴ * Z * R₀)) = trace (Q * (R₀ * D₀ᴴ) * Z) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hQR, Matrix.mul_assoc Q]
  have t2 : trace (Q * (R₀ᴴ * Z * D₀)) = trace (Q * (D₀ * R₀ᴴ) * Z) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hQD, Matrix.mul_assoc Q]
  have t3 : trace (Q * (R₀ᴴ * E * R₀)) = trace (Q * E) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hQR, Matrix.mul_assoc Q, hu, Matrix.mul_one]
  rw [t1, t2, t3, hs, Matrix.mul_neg, Matrix.neg_mul, trace_neg]
  ring

lemma bondF_two : η.bondF 0 2 0 = η.h := by
  have h := bondF_eq_padL η 0 (L := 2) (o := 0) le_rfl
  rw [Nat.cast_zero, add_zero] at h
  rw [h, padL_self]

/-- The current overlap on two sites, from the relation between the gate and the bond. -/
theorem current_pairing [Nonempty α] {D : Matrix (α × Fin d) (α × Fin d) ℂ} {w : ℝ}
    (hG : DriftGate G η D w) {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (M : Matrix α α ℂ) :
    ((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb M 1)
      = w * tauA (ptrS (siteHom α (Fin d) q
          * (Dᴴ * auxHom α (Fin d) M * G.R + G.Rᴴ * auxHom α (Fin d) M * D))) := by
  obtain ⟨⟨h, hη, hS⟩, -, hright⟩ := hG
  have hfr := G.drift_frame η hη hS 0 (L := 2) (o := 0) le_rfl
  rw [Nat.cast_zero, add_zero, bondF_two] at hfr
  have hj : (η.jcur2 q)ᴴ = η.jcur2 q := by
    unfold Bond.jcur2
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, η.herm,
      conjTranspose_loc, hq, show star Complex.I = -Complex.I from Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  have hQ : ∀ X : Matrix (α × Fin d) (α × Fin d) ℂ,
      siteHom α (Cfg d 2) (loc 1 q) * thA (0 : Fin 2) X
        = thA (0 : Fin 2) X * siteHom α (Cfg d 2) (loc 1 q) := fun X =>
    (commute_siteHom_thA (fun a b => loc_comm (by decide) _ _) X).eq
  have hQs : ∀ X : Matrix (α × Fin d) (α × Fin d) ℂ,
      siteHom α (Cfg d 2) (loc 1 q) * (thA (0 : Fin 2) X)ᴴ
        = (thA (0 : Fin 2) X)ᴴ * siteHom α (Cfg d 2) (loc 1 q) := fun X => by
    rw [← thA_conjTranspose]; exact hQ _
  have key := pairing_trace (H := siteHom α (Cfg d 2) η.h) (A := auxHom α (Cfg d 2) M)
    (Q := siteHom α (Cfg d 2) (loc 1 q)) (R₀ := G.Rg 0) (R₁ := G.Rg 1) (D₀ := thA 0 D)
    (D₁ := thA 1 D) (w := w)
    (by rw [conjTranspose_siteHom, η.herm]) (aux_site_comm _ _).symm (hQ _) (hQs _) (hQ _)
    (hQs _) (G.Rg_unitary 0).2 (by
      unfold Rg
      rw [← thA_conjTranspose, ← thA_conjTranspose, ← map_mul, ← map_mul, ← map_neg, ← hright,
        conjTranspose_mul, conjTranspose_conjTranspose]) hfr
  have e1 : trace ((η.jcur2 q)ᴴ * G.Tb M 1) = (Fintype.card α : ℂ)⁻¹
      * trace (Complex.I • (siteHom α (Cfg d 2) η.h * siteHom α (Cfg d 2) (loc 1 q)
        - siteHom α (Cfg d 2) (loc 1 q) * siteHom α (Cfg d 2) η.h)
        * ((G.Rg 1 * G.Rg 0)ᴴ * auxHom α (Cfg d 2) M * (G.Rg 1 * G.Rg 0))) := by
    unfold Tb
    rw [hj, trace_mul_ptrA, map_one, Matrix.mul_one, G.Ug_two]
    unfold Bond.jcur2
    rw [map_smul, map_sub, map_mul, map_mul]
  have e2 : siteHom α (Cfg d 2) (loc 1 q) * ((thA 1 D)ᴴ * auxHom α (Cfg d 2) M * G.Rg 1
      + (G.Rg 1)ᴴ * auxHom α (Cfg d 2) M * thA 1 D)
      = thA (1 : Fin 2) (siteHom α (Fin d) q
          * (Dᴴ * auxHom α (Fin d) M * G.R + G.Rᴴ * auxHom α (Fin d) M * D)) := by
    unfold Rg
    simp only [map_mul, map_add, thA_conjTranspose, thA_aux, thA_site]
  rw [e1, key, e2, trace_thA]
  unfold tauA
  rw [trace_ptrS, Fintype.card_fin]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp
  simp [mul_comm]

end Gate

/-! ### The series over the wavevectors -/

/-- `Σ_m z^m (o_{m-1} - o_m) = g z(z-1)/(1-λz)` for `o_n = λ^{n-1} g 1_{n≥1}` and `|λz| < 1`. -/
theorem hasSum_current_series {lam z : ℂ} (g : ℂ) (hz : z ≠ 0) (hl : ‖lam * z‖ < 1) :
    HasSum (fun m : ℤ => z ^ m * (Gate.ovG lam g (m - 1) - Gate.ovG lam g m))
      (g * (z * (z - 1)) / (1 - lam * z)) := by
  have h := (((hasSum_window_series g hl).sub (hasSum_window_series 0 hl)).mul_left z)
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff]
  convert h using 1
  · funext m
    simp only [Function.comp_apply, Equiv.coe_addRight]
    have e : ∀ n : ℤ, Gate.ovG lam g (n + 1) = g * ovQ lam n := fun n => by
      unfold Gate.ovG ovQ
      by_cases hn : 0 ≤ n
      · rw [if_pos hn, if_pos (by omega), add_sub_cancel_right, mul_comm]
      · rw [if_neg hn, if_neg (by omega), mul_zero]
    rw [add_sub_cancel_right, e, show Gate.ovG lam g m = g * ovQ lam (m - 1) by
      rw [← e, sub_add_cancel], zpow_add_one₀ hz]
    ring
  · ring

lemma norm_wave (k : ℝ) : ‖Complex.exp (-(k : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(k : ℂ) * Complex.I = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d] {G : Gate α d}
  {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ} {κ : Type} [Fintype κ] {ν : κ → ℝ} {A : κ → ℂ}

/-- `⟨e_k, T(k) e_k⟩ = 1 + χ^{-1} Σ_i A_i (z-1)/(1-ν_i z)`, `z = e^{-ik}`, when
`⟨q_0, b_n⟩ = Σ_i A_i ν_i^n` for `n ≥ 0` and `|ν_i| < 1`. -/
theorem charge_fibre (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (hν : ∀ i, |ν i| < 1)
    (hA : ∀ n : ℕ, ((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb (G.channel^[n] Q) 1)
      = ∑ i, A i * (ν i : ℂ) ^ n) (k : ℝ) :
    ⟪ek q k, G.Tf k (ek q k)⟫_ℂ = 1 + ((chi q : ℝ) : ℂ)⁻¹
      * ∑ i, A i * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
        / (1 - ν i * Complex.exp (-(k : ℂ) * Complex.I)) := by
  have hs : ∀ n : ℤ, ⟪qv q 0, G.bn Q n⟫_ℂ = ∑ i, A i * ovQ (ν i) n := by
    intro n
    rw [G.inner_qv_bn_channel hq]
    unfold ovQ
    split_ifs with hn
    · exact hA _
    · simp
  have hcm : ∀ m : ℤ, ⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ = (if m = 0 then 1 else 0)
      + ((chi q : ℝ) : ℂ)⁻¹ * ∑ i, A i * (ovQ (ν i) (m - 1) - ovQ (ν i) m) := fun m => by
    rw [G.inner_ev_Trow_Sh_ev_of_comm hC hqH hq0 hq, hs, hs, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m : ℤ => z ^ m * ⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ)
      (1 + ((chi q : ℝ) : ℂ)⁻¹ * ∑ i, A i * (z - 1) / (1 - ν i * z)) := by
    intro z hz
    have hl : ∀ i, ‖(ν i : ℂ) * z‖ < 1 := fun i => by
      rw [norm_mul, hz, mul_one, Complex.norm_real]; exact hν i
    have h0 := hasSum_window_series (lam := 0) (z := z) 0 (by simp)
    have h1 : HasSum (fun m : ℤ => ∑ i, (z ^ m * ((if m = 0 then 1 else 0)
        + A i * (ovQ (ν i) (m - 1) - ovQ (ν i) m))
        - z ^ m * ((if m = 0 then 1 else 0) + 0 * (ovQ 0 (m - 1) - ovQ 0 m))))
        (∑ i, (1 + A i * (z - 1) / (1 - ν i * z) - (1 + 0 * (z - 1) / (1 - 0 * z)))) :=
      hasSum_sum fun i _ => (hasSum_window_series (A i) (hl i)).sub h0
    have h2 := h0.add (h1.mul_left ((chi q : ℝ) : ℂ)⁻¹)
    convert h2 using 1
    · funext m
      rw [hcm]
      simp only [zero_mul, add_zero, ← mul_sub, add_sub_cancel_left, ← Finset.mul_sum]
      ring
    · simp
  have hz := norm_wave k
  have h := G.hasSum_inner_ek_fib hq k (by
    rw [summable_norm_iff]
    simpa using (hsum 1 norm_one).summable)
  exact h.unique (hsum _ hz)

/-- `⟨x_k, T(k) e_k⟩ = χ^{-1} c Σ_i A_i z(z-1)/(1-ν_i z)`, `z = e^{-ik}`, when
`⟨j_0, b_{n+1}⟩ = c Σ_i A_i ν_i^n` for `n ≥ 0` and `|ν_i| < 1`. -/
theorem current_fibre (η : Bond d) (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (hν : ∀ i, |ν i| < 1)
    {c : ℂ} (hA : ∀ n : ℕ, ((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb (G.channel^[n] Q) 1)
      = c * ∑ i, A i * (ν i : ℂ) ^ n) (k : ℝ) :
    ⟪η.xk q k, G.Tf k (ek q k)⟫_ℂ = ((chi q : ℝ) : ℂ)⁻¹ * c
      * ∑ i, A i * (Complex.exp (-(k : ℂ) * Complex.I)
          * (Complex.exp (-(k : ℂ) * Complex.I) - 1))
        / (1 - ν i * Complex.exp (-(k : ℂ) * Complex.I)) := by
  have hs : ∀ n : ℤ, ⟪η.jv q 0, G.bn Q n⟫_ℂ = c * ∑ i, ovG (ν i) (A i) n := by
    intro n
    rw [G.inner_jv_bn_channel η]
    unfold ovG
    split_ifs with hn
    · rw [hA]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp
  have hcm : ∀ m : ℤ, ⟪η.xv q, G.Trow (Sh m (ev q))⟫_ℂ = ((chi q : ℝ) : ℂ)⁻¹ * c
      * ∑ i, (ovG (ν i) (A i) (m - 1) - ovG (ν i) (A i) m) := fun m => by
    rw [G.inner_xv_Trow_Sh_ev_of_comm η hC hc hqH hq0 hq, hs, hs, Finset.sum_sub_distrib]
    ring
  have hsum : ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun m : ℤ => z ^ m * ⟪η.xv q, G.Trow (Sh m (ev q))⟫_ℂ)
        (((chi q : ℝ) : ℂ)⁻¹ * c * ∑ i, A i * (z * (z - 1)) / (1 - ν i * z)) := by
    intro z hz
    have hl : ∀ i, ‖(ν i : ℂ) * z‖ < 1 := fun i => by
      rw [norm_mul, hz, mul_one, Complex.norm_real]; exact hν i
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have h1 : HasSum (fun m : ℤ => ∑ i, z ^ m * (ovG (ν i) (A i) (m - 1) - ovG (ν i) (A i) m))
        (∑ i, A i * (z * (z - 1)) / (1 - ν i * z)) :=
      hasSum_sum fun i _ => hasSum_current_series (A i) hz0 (hl i)
    convert h1.mul_left (((chi q : ℝ) : ℂ)⁻¹ * c) using 1
    funext m
    rw [hcm, ← Finset.mul_sum]
    ring
  have hz := norm_wave k
  have h := fiber_ip_op G.shComm_Trow (η.hasFib_xv hc k) (hasFib_ev hq k) (by
    rw [summable_norm_iff]
    simpa using (hsum 1 norm_one).summable)
  simp only [ph_neg_eq] at h
  exact h.unique (hsum _ hz)

end Gate

end Kpz.Rows
