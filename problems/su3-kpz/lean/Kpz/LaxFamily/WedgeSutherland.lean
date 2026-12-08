import Kpz.LaxFamily.WedgeFock2

/-!
# (R2) for exterior-power sites (lem:wedge-sutherland)

lem:wedge-sutherland: for `Aux_s = Sym^s ℂ^d`, `V = ∧^a ℂ^d`, `Z_s = X^{𝔤𝔩} - (s-a)/2`
and the bond `h = h^{(a)}` of eq:wedge-bond, `i[h_12, L_2 L_1] = L_1 - L_2` on
`Aux_s ⊗ V_1 ⊗ V_2`.

The manuscript derives this from lem:sutherland-criterion and Pieri's rule for
horizontal strips. Here the argument is reorganized so that only identities on `V ⊗ V` are needed:

* `sutherland_of_comm`: if `h` commutes with `Z_1 + Z_2`, `Z_1² = Z_2² = W`, and
  `[h, [Z_2, Z_1]] = 2(Z_2 - Z_1)`, then `i[h, L_2L_1] = L_1 - L_2` for all `u` (the first
  paragraph of the proof of lem:sutherland-criterion).
* With `X_k = Σ_pq G_pq e^{(k)}_qp`, `[X_1, X_2] = [X_VV, X_1]` (`icOm_comm_icOm`), where
  `X_VV = Σ_pq e^{(1)}_pq e^{(2)}_qp` acts on the two sites only. Hence the key identity reduces
  to `[h, [X_VV, e^{(1)}_qp]] = 2(e^{(1)}_qp - e^{(2)}_qp)` on `V ⊗ V` for all `p, q`
  (`wedge_key_VV`).
* On `V ⊗ V`, `X_VV` commutes with `e^{(1)} + e^{(2)}` (`icOm_comm_add`), so the latter is
  `[h, [X_VV, A_qp]] = 4A_qp` for `A_qp = e^{(1)}_qp - e^{(2)}_qp`. In the spectral decomposition
  `X_VV = Σ_j θ_j P_j`, `h = Σ_j η_j P_j` (`θ_j = a - j(j+1)`, `η_j = -2H_j`) this is
  `(θ_j - θ_l)(η_j - η_l) P_jAP_l = 4 P_jAP_l`. The double commutator identity
  `[X_VV,[X_VV,A]] = 4aA - 2{X_VV,A}` (`wedge_double_comm`) gives
  `((j-l)² - 1)((j+l+1)² - 1) P_jAP_l = 0`, so only `|j - l| = 1` and `j = l = 0` survive;
  the block `P_0AP_0` vanishes (`low_block`), and for `|j - l| = 1`,
  `(θ_j - θ_l)(η_j - η_l) = 2(j+1) · 2/(j+1) = 4` (the relation eq:tpg of the manuscript).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax Polynomial
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Rows.Finite

/-! ### Algebraic lemmas -/

section Alg

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `Ω = Σ_ab g_ab h_ba` commutes with the diagonal generators `g_rt + h_rt`. -/
lemma icOm_comm_add {d : ℕ} {g h : Fin d → Fin d → A} (hg : GlComm g) (hh : GlComm h)
    (c : ∀ a b c e, Commute (g a b) (h c e)) (r t : Fin d) :
    icOm g h * (g r t + h r t) = (g r t + h r t) * icOm g h := by
  have hg' : ∀ p q r t, g p q * g r t - g r t * g p q
      = (if q = r then g p t else 0) - (if t = p then g r q else 0) := hg
  have hh' : ∀ p q r t, h p q * h r t - h r t * h p q
      = (if q = r then h p t else 0) - (if t = p then h r q else 0) := hh
  have e1 : icOm g h * g r t - g r t * icOm g h
      = ∑ a, ∑ b, (g a b * g r t - g r t * g a b) * h b a := by
    unfold icOm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc := (c r t b a).eq
    calc g a b * h b a * g r t - g r t * (g a b * h b a)
        = g a b * (h b a * g r t) - g r t * g a b * h b a := by noncomm_ring
      _ = _ := by rw [← hc]; noncomm_ring
  have e2 : icOm g h * h r t - h r t * icOm g h
      = ∑ a, ∑ b, g a b * (h b a * h r t - h r t * h b a) := by
    unfold icOm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc := (c a b r t).eq
    calc g a b * h b a * h r t - h r t * (g a b * h b a)
        = g a b * h b a * h r t - (h r t * g a b) * h b a := by noncomm_ring
      _ = _ := by rw [← hc]; noncomm_ring
  have e3 : (icOm g h * g r t - g r t * icOm g h) + (icOm g h * h r t - h r t * icOm g h) = 0 := by
    rw [e1, e2]
    simp_rw [hg', hh', sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [← sub_eq_zero, ← e3]; noncomm_ring

/-- `P (X M - M X) Q = (x - y) P M Q` if `P X = x P` and `X Q = y Q`. -/
lemma sandwich_comm {P Q X M : A} {x y : ℂ} (hP : P * X = x • P) (hQ : X * Q = y • Q) :
    P * (X * M - M * X) * Q = (x - y) • (P * M * Q) := by
  have e1 : P * (X * M) * Q = x • (P * M * Q) := by
    rw [← mul_assoc, hP, smul_mul_assoc, smul_mul_assoc]
  have e2 : P * (M * X) * Q = y • (P * M * Q) := by
    rw [mul_assoc, mul_assoc M, hQ, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  rw [mul_sub, sub_mul, e1, e2, sub_smul]

lemma sandwich_anti {P Q X M : A} {x y : ℂ} (hP : P * X = x • P) (hQ : X * Q = y • Q) :
    P * (X * M + M * X) * Q = (x + y) • (P * M * Q) := by
  have e1 : P * (X * M) * Q = x • (P * M * Q) := by
    rw [← mul_assoc, hP, smul_mul_assoc, smul_mul_assoc]
  have e2 : P * (M * X) * Q = y • (P * M * Q) := by
    rw [mul_assoc, mul_assoc M, hQ, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  rw [mul_add, add_mul, e1, e2, add_smul]

/-- The block argument of lem:sutherland-criterion: if `Y` has the spectral decomposition
`Σ_j θ_j P_j`, `h = Σ_j η_j P_j`, `[Y,[Y,M]] = cM - 2{Y,M}`, and every block `P_jMP_l` allowed by
the latter satisfies `(θ_j - θ_l)(η_j - η_l) = 4` or vanishes, then `[h,[Y,M]] = 4M`. -/
lemma block_key {S : Finset ℕ} {θ η : ℕ → ℂ} {Y h M : A} {c : ℂ} (hS : Spec S θ Y)
    (hh : h = ∑ j ∈ S, η j • spP S θ Y j)
    (hdc : Y * (Y * M - M * Y) - (Y * M - M * Y) * Y = c • M - (2 : ℂ) • (Y * M + M * Y))
    (hblk : ∀ j ∈ S, ∀ l ∈ S, (θ j - θ l) ^ 2 = c - 2 * (θ j + θ l) →
      (θ j - θ l) * (η j - η l) = 4 ∨ spP S θ Y j * M * spP S θ Y l = 0) :
    h * (Y * M - M * Y) - (Y * M - M * Y) * h = (4 : ℂ) • M := by
  have hPh : ∀ j ∈ S, spP S θ Y j * h = η j • spP S θ Y j := by
    intro j hj
    calc spP S θ Y j * h = ∑ i ∈ S, η i • (spP S θ Y j * spP S θ Y i) := by
          rw [hh, Finset.mul_sum]; simp_rw [mul_smul_comm]
      _ = ∑ i ∈ S, η i • (if j = i then spP S θ Y i else 0) :=
          Finset.sum_congr rfl fun i hi => by rw [hS.mul hi]
      _ = _ := by simp only [smul_ite, smul_zero]; rw [Finset.sum_ite_eq, if_pos hj]
  have hhP : ∀ l ∈ S, h * spP S θ Y l = η l • spP S θ Y l := by
    intro l hl
    calc h * spP S θ Y l = ∑ i ∈ S, η i • (spP S θ Y i * spP S θ Y l) := by
          rw [hh, Finset.sum_mul]; simp_rw [smul_mul_assoc]
      _ = ∑ i ∈ S, η i • (if i = l then spP S θ Y l else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [hS.mul hl]
      _ = _ := by simp only [smul_ite, smul_zero]; rw [Finset.sum_ite_eq', if_pos hl]
  conv_lhs => rw [hS.decomp (h * (Y * M - M * Y) - (Y * M - M * Y) * h)]
  conv_rhs => rw [hS.decomp ((4 : ℂ) • M)]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
  have hB : ((θ j - θ l) ^ 2 - (c - 2 * (θ j + θ l))) • (spP S θ Y j * M * spP S θ Y l) = 0 := by
    have e := congrArg (fun Z => spP S θ Y j * Z * spP S θ Y l) hdc
    rw [sandwich_comm (hS.eig' hj) (hS.eig hl), sandwich_comm (hS.eig' hj) (hS.eig hl),
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      sandwich_anti (hS.eig' hj) (hS.eig hl)] at e
    rw [show ((θ j - θ l) ^ 2 - (c - 2 * (θ j + θ l))) • (spP S θ Y j * M * spP S θ Y l)
        = (θ j - θ l) • (θ j - θ l) • (spP S θ Y j * M * spP S θ Y l)
          - (c • (spP S θ Y j * M * spP S θ Y l)
            - (2 : ℂ) • (θ j + θ l) • (spP S θ Y j * M * spP S θ Y l)) by module, e, sub_self]
  rw [sandwich_comm (hPh j hj) (hhP l hl), sandwich_comm (hS.eig' hj) (hS.eig hl),
    mul_smul_comm, smul_mul_assoc, smul_smul]
  by_cases hc : (θ j - θ l) ^ 2 = c - 2 * (θ j + θ l)
  · rcases hblk j hj l hl hc with h4 | h0
    · rw [mul_comm, h4]
    · rw [h0, smul_zero, smul_zero]
  · have h0 : spP S θ Y j * M * spP S θ Y l = 0 := by
      rcases smul_eq_zero.mp hB with h1 | h1
      · exact absurd (sub_eq_zero.mp h1) hc
      · exact h1
    rw [h0, smul_zero, smul_zero]

/-- The first step of the proof of lem:sutherland-criterion: if `h` commutes with
`Z_1 + Z_2`, `Z_1² = Z_2² = W` and `[h, [Z_2, Z_1]] = 2(Z_2 - Z_1)`, then
`i[h, L_2 L_1] = L_1 - L_2` with `L_k = u + iZ_k`. -/
lemma sutherland_of_comm {h Z1 Z2 : A} {W : ℂ} (hS : h * (Z1 + Z2) = (Z1 + Z2) * h)
    (h1 : Z1 * Z1 = W • 1) (h2 : Z2 * Z2 = W • 1)
    (hkey : h * (Z2 * Z1 - Z1 * Z2) - (Z2 * Z1 - Z1 * Z2) * h = (2 : ℂ) • (Z2 - Z1)) (u : ℂ) :
    Complex.I • (h * ((u • 1 + Complex.I • Z2) * (u • 1 + Complex.I • Z1))
        - ((u • 1 + Complex.I • Z2) * (u • 1 + Complex.I • Z1)) * h)
      = (u • 1 + Complex.I • Z1) - (u • 1 + Complex.I • Z2) := by
  have hSS : h * ((Z1 + Z2) * (Z1 + Z2)) = ((Z1 + Z2) * (Z1 + Z2)) * h := by
    rw [← mul_assoc, hS, mul_assoc, hS, ← mul_assoc]
  have hAC : h * (Z2 * Z1 + Z1 * Z2) - (Z2 * Z1 + Z1 * Z2) * h = 0 := by
    calc h * (Z2 * Z1 + Z1 * Z2) - (Z2 * Z1 + Z1 * Z2) * h
        = (h * ((Z1 + Z2) * (Z1 + Z2)) - ((Z1 + Z2) * (Z1 + Z2)) * h)
          - (h * (Z1 * Z1) - (Z1 * Z1) * h) - (h * (Z2 * Z2) - (Z2 * Z2) * h) := by noncomm_ring
      _ = 0 := by
        rw [hSS, h1, h2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
  have hZZ : h * (Z2 * Z1) - (Z2 * Z1) * h = Z2 - Z1 := by
    calc h * (Z2 * Z1) - (Z2 * Z1) * h
        = (1 / 2 : ℂ) • ((h * (Z2 * Z1 + Z1 * Z2) - (Z2 * Z1 + Z1 * Z2) * h)
          + (h * (Z2 * Z1 - Z1 * Z2) - (Z2 * Z1 - Z1 * Z2) * h)) := by
          simp only [mul_add, add_mul, mul_sub, sub_mul]; module
      _ = _ := by rw [hAC, hkey]; module
  have hS0 : h * (Z1 + Z2) - (Z1 + Z2) * h = 0 := by rw [hS, sub_self]
  have e : h * ((u • 1 + Complex.I • Z2) * (u • 1 + Complex.I • Z1))
        - ((u • 1 + Complex.I • Z2) * (u • 1 + Complex.I • Z1)) * h
      = (u * Complex.I) • (h * (Z1 + Z2) - (Z1 + Z2) * h)
        + (Complex.I * Complex.I) • (h * (Z2 * Z1) - (Z2 * Z1) * h) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, mul_sub, sub_mul, smul_sub]
    module
  rw [e, hS0, hZZ, smul_zero, zero_add, smul_smul,
    show Complex.I * (Complex.I * Complex.I) = -Complex.I by rw [Complex.I_mul_I]; ring]
  module

/-- `[h, [Y, X_1]] = 2(X_1 - X_2)` for `X_k = Σ_pq G_pq e^{(k)}_qp`, from the same identity for
the `e^{(1)}_qp`, when `h` and `Y` commute with all `G_pq`. -/
lemma comm_icOm_of {d : ℕ} {G e1 e2 : Fin d → Fin d → A} {h Y : A}
    (cGh : ∀ p q, Commute (G p q) h) (cGY : ∀ p q, Commute (G p q) Y)
    (hk : ∀ q p, h * (Y * e1 q p - e1 q p * Y) - (Y * e1 q p - e1 q p * Y) * h
      = (2 : ℂ) • (e1 q p - e2 q p)) :
    h * (Y * icOm G e1 - icOm G e1 * Y) - (Y * icOm G e1 - icOm G e1 * Y) * h
      = (2 : ℂ) • (icOm G e1 - icOm G e2) := by
  let L : A →+ A :=
    { toFun := fun M => h * (Y * M - M * Y) - (Y * M - M * Y) * h
      map_zero' := by simp
      map_add' := fun M M' => by noncomm_ring }
  have hL : ∀ M, L M = h * (Y * M - M * Y) - (Y * M - M * Y) * h := fun _ => rfl
  have term : ∀ p q, L (G p q * e1 q p) = (2 : ℂ) • (G p q * e1 q p - G p q * e2 q p) := by
    intro p q
    have h1 := (cGY p q).eq
    have h2 := (cGh p q).eq
    rw [hL]
    calc h * (Y * (G p q * e1 q p) - G p q * e1 q p * Y) - (Y * (G p q * e1 q p)
          - G p q * e1 q p * Y) * h
        = h * ((Y * G p q) * e1 q p) - h * (G p q * e1 q p * Y) - (Y * G p q) * e1 q p * h
          + G p q * e1 q p * Y * h := by noncomm_ring
      _ = (h * G p q) * (Y * e1 q p) - (h * G p q) * (e1 q p * Y) - G p q * (Y * e1 q p * h)
          + G p q * (e1 q p * Y * h) := by rw [← h1]; noncomm_ring
      _ = G p q * (h * (Y * e1 q p - e1 q p * Y) - (Y * e1 q p - e1 q p * Y) * h) := by
          rw [← h2]; noncomm_ring
      _ = _ := by rw [hk, mul_smul_comm, mul_sub]
  rw [← hL]
  unfold icOm
  rw [map_sum]
  simp_rw [map_sum, term]
  simp only [← Finset.smul_sum, ← smul_sub, ← Finset.sum_sub_distrib]

end Alg

/-! ### Embeddings into `Aux ⊗ V ⊗ V` -/

section Emb

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

lemma emb12_aux_eq (M : Matrix ι ι ℂ) :
    emb12 (κ' := κ') (M ⊗ₖ (1 : Matrix κ κ ℂ)) = M ⊗ₖ (1 : Matrix (κ × κ') (κ × κ') ℂ) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

lemma emb23_eq (H : Matrix (κ × κ') (κ × κ') ℂ) :
    emb23 (ι := ι) H = (1 : Matrix ι ι ℂ) ⊗ₖ H := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, kronecker_apply, Matrix.one_apply]

lemma emb12_aux_comm (M : Matrix ι ι ℂ) (H : Matrix (κ × κ') (κ × κ') ℂ) :
    Commute (emb12 (κ' := κ') (M ⊗ₖ (1 : Matrix κ κ ℂ))) (emb23 (ι := ι) H) := by
  rw [emb12_aux_eq, emb23_eq]
  show _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

end Emb

/-! ### The identities on `V ⊗ V` -/

section VV

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

/-- `e^{(1)}_pq = e^∧_pq ⊗ 1` on `V ⊗ V`. -/
abbrev wE1 : WRel (Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) d a :=
  (wedgeRel w).map (auxHom (Fin n) (Fin n))

/-- `e^{(2)}_pq = 1 ⊗ e^∧_pq` on `V ⊗ V`. -/
abbrev wE2 : WRel (Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) d a :=
  (wedgeRel w).map (siteHom (Fin n) (Fin n))

lemma wE12_comm (p q r t : Fin d) : Commute ((wE1 w).g p q) ((wE2 w).g r t) :=
  aux_site_comm _ _

lemma wedgeXX_icOm : wedgeXX w = icOm (wE1 w).g (wE2 w).g := by
  unfold wedgeXX icOm
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [WRel.map_g, auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]
  rfl

/-- `X_VV` commutes with the diagonal action `e^{(1)}_pq + e^{(2)}_pq`. -/
lemma wedgeXX_comm_diag (p q : Fin d) :
    Commute (wedgeXX w) ((wE1 w).g p q + (wE2 w).g p q) := by
  rw [wedgeXX_icOm]
  exact icOm_comm_add (wE1 w).glComm (wE2 w).glComm (wE12_comm w) p q

/-- `η_j = -2 H_j`. -/
def wedgeEta (j : ℕ) : ℂ := -2 * ((harmonic j : ℚ) : ℂ)

lemma wedgeBond_eq :
    wedgeBond w = ∑ j ∈ range (wedgeM d a + 1),
      wedgeEta j • spP (range (wedgeM d a + 1)) (wedgeNodes a) (wedgeXX w) j := rfl

/-- eq:tpg for neighbouring summands: `(θ_{l+1} - θ_l)(η_{l+1} - η_l) = (-2(l+1))(-2/(l+1)) = 4`
(lem:wedge-basic(iii) and the proof of lem:wedge-sutherland). -/
lemma wedge_adjacent (l : ℕ) :
    (wedgeNodes a (l + 1) - wedgeNodes a l) * (wedgeEta (l + 1) - wedgeEta l) = 4 := by
  have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  simp only [wedgeNodes, wedgeEta, harmonic_succ]
  push_cast
  field_simp
  ring

lemma wedge_hblk (had : a ≤ d) (q p : Fin d) :
    ∀ j ∈ range (wedgeM d a + 1), ∀ l ∈ range (wedgeM d a + 1),
      (wedgeNodes a j - wedgeNodes a l) ^ 2 = 4 * (a : ℂ) - 2 * (wedgeNodes a j + wedgeNodes a l) →
      (wedgeNodes a j - wedgeNodes a l) * (wedgeEta j - wedgeEta l) = 4 ∨
        spP (range (wedgeM d a + 1)) (wedgeNodes a) (wedgeXX w) j * wedgeA w q p
          * spP (range (wedgeM d a + 1)) (wedgeNodes a) (wedgeXX w) l = 0 := by
  intro j hj l hl hc
  have key : ((((j : ℤ) - l) ^ 2 - 1) * (((j : ℤ) + l + 1) ^ 2 - 1) : ℤ) = 0 := by
    have : (((((j : ℤ) - l) ^ 2 - 1) * (((j : ℤ) + l + 1) ^ 2 - 1) : ℤ) : ℂ) = 0 := by
      push_cast
      simp only [wedgeNodes] at hc
      linear_combination hc
    exact_mod_cast this
  rcases mul_eq_zero.mp key with h1 | h1
  · have h2 : ((j : ℤ) - l - 1) * ((j : ℤ) - l + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      obtain rfl : j = l + 1 := by omega
      exact wedge_adjacent l
    · left
      obtain rfl : l = j + 1 := by omega
      have := wedge_adjacent (a := a) j
      linear_combination this
  · have h2 : ((j : ℤ) + l) * ((j : ℤ) + l + 2) = 0 := by linear_combination h1
    have hjl : j = 0 ∧ l = 0 := by
      rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega
    obtain ⟨rfl, rfl⟩ := hjl
    right
    have hS := wedge_spec w had
    have h0 : (0 : ℕ) ∈ range (wedgeM d a + 1) := by simp
    have hθ0 : wedgeNodes a 0 = (a : ℂ) := by simp [wedgeNodes]
    refine low_block w q p _ ?_ ?_
    · rw [hS.eig h0, hθ0]
    · rw [hS.eig' h0, hθ0]

/-- On `V ⊗ V`: `[h^{(a)}, [X_VV, A_qp]] = 4 A_qp`. -/
theorem wedge_comm4 (had : a ≤ d) (q p : Fin d) :
    wedgeBond w * (wedgeXX w * wedgeA w q p - wedgeA w q p * wedgeXX w)
      - (wedgeXX w * wedgeA w q p - wedgeA w q p * wedgeXX w) * wedgeBond w
      = (4 : ℂ) • wedgeA w q p := by
  refine block_key (wedge_spec w had) (wedgeBond_eq w) ?_ (wedge_hblk w had q p)
  rw [wedge_double_comm]

/-- `h^{(a)}` commutes with the diagonal action on `V ⊗ V`. -/
lemma wedgeBond_comm_diag (p q : Fin d) :
    Commute (wedgeBond w) ((wE1 w).g p q + (wE2 w).g p q) := by
  rw [wedgeBond_eq]
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  exact (commute_spP (wedgeXX_comm_diag w p q).symm _ _ j).symm

/-- The identity on `V ⊗ V` behind lem:wedge-sutherland:
`[h^{(a)}, [X_VV, e^{(1)}_qp]] = 2(e^{(1)}_qp - e^{(2)}_qp)`. -/
theorem wedge_key_VV (had : a ≤ d) (q p : Fin d) :
    wedgeBond w * (wedgeXX w * (wE1 w).g q p - (wE1 w).g q p * wedgeXX w)
      - (wedgeXX w * (wE1 w).g q p - (wE1 w).g q p * wedgeXX w) * wedgeBond w
      = (2 : ℂ) • ((wE1 w).g q p - (wE2 w).g q p) := by
  have hA : wedgeA w q p = (wE1 w).g q p - (wE2 w).g q p := rfl
  have hc := (wedgeXX_comm_diag w q p).eq
  have h1 : wedgeXX w * (wE1 w).g q p - (wE1 w).g q p * wedgeXX w
      = (1 / 2 : ℂ) • (wedgeXX w * wedgeA w q p - wedgeA w q p * wedgeXX w) := by
    rw [hA]
    have : wedgeXX w * (wE2 w).g q p - (wE2 w).g q p * wedgeXX w
        = -(wedgeXX w * (wE1 w).g q p - (wE1 w).g q p * wedgeXX w) := by
      rw [mul_add, add_mul] at hc
      rw [neg_sub, ← sub_eq_zero]
      calc _ = (wedgeXX w * (wE1 w).g q p + wedgeXX w * (wE2 w).g q p)
            - ((wE1 w).g q p * wedgeXX w + (wE2 w).g q p * wedgeXX w) := by abel
        _ = 0 := by rw [hc, sub_self]
    rw [show wedgeXX w * ((wE1 w).g q p - (wE2 w).g q p) - ((wE1 w).g q p - (wE2 w).g q p) * wedgeXX w
        = (wedgeXX w * (wE1 w).g q p - (wE1 w).g q p * wedgeXX w)
          - (wedgeXX w * (wE2 w).g q p - (wE2 w).g q p * wedgeXX w) by noncomm_ring, this]
    module
  rw [h1, mul_smul_comm, smul_mul_assoc, ← smul_sub, wedge_comm4 w had, smul_smul, ← hA]
  norm_num

end VV

/-! ### (R2) -/

section R2

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (hd : 2 ≤ d)
  (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)

/-- `G_pq` on `Aux_s ⊗ V ⊗ V`. -/
abbrev g3 (d n s : ℕ) :
    GlRel (Matrix (SymIdx d s × Fin n × Fin n) (SymIdx d s × Fin n × Fin n) ℂ) d s :=
  (wL d n s).map (emb12Hom (SymIdx d s) (Fin n) (Fin n))

/-- `e^{(1)}_pq` on `Aux_s ⊗ V ⊗ V`. -/
abbrev e3a (s : ℕ) :
    WRel (Matrix (SymIdx d s × Fin n × Fin n) (SymIdx d s × Fin n × Fin n) ℂ) d a :=
  (wE1 w).map (emb23Hom (SymIdx d s) (Fin n) (Fin n))

/-- `e^{(2)}_pq` on `Aux_s ⊗ V ⊗ V`. -/
abbrev e3b (s : ℕ) :
    WRel (Matrix (SymIdx d s × Fin n × Fin n) (SymIdx d s × Fin n × Fin n) ℂ) d a :=
  (wE2 w).map (emb23Hom (SymIdx d s) (Fin n) (Fin n))

lemma g3_comm_emb23 (s : ℕ) (p q : Fin d) (H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    Commute ((g3 d n s).g p q) (emb23 (ι := SymIdx d s) H) :=
  emb12_aux_comm _ _

lemma emb12_wXgl (s : ℕ) :
    emb12 (κ' := Fin n) (wXgl w s) = icOm (g3 d n s).g (e3a w s).g := by
  rw [← emb12Hom_apply, icOm_map]
  congr 1
  funext p q
  simp only [WRel.map_g, siteHom_apply, auxHom_apply, emb12Hom_apply, emb23Hom_apply]
  exact emb12_one_kron _

lemma emb13_wXgl (s : ℕ) :
    emb13 (κ := Fin n) (wXgl w s) = icOm (g3 d n s).g (e3b w s).g := by
  rw [← emb13Hom_apply, icOm_map]
  congr 1 <;> funext p q
  · simp only [GlRel.map_g, auxHom_apply, emb12Hom_apply, emb13Hom_apply]
    exact (emb12_kron_one _).symm
  · simp only [WRel.map_g, siteHom_apply, emb13Hom_apply, emb23Hom_apply]
    exact emb13_one_kron _

lemma emb23_wedgeXX (s : ℕ) :
    emb23 (ι := SymIdx d s) (wedgeXX w) = icOm (e3a w s).g (e3b w s).g := by
  rw [wedgeXX_icOm, ← emb23Hom_apply, icOm_map]
  rfl

lemma wedge_R2_comm (s : ℕ) {α : ℂ} :
    emb23 (ι := SymIdx d s) (wedgeBond w)
        * ((icOm (g3 d n s).g (e3a w s).g - α • 1) + (icOm (g3 d n s).g (e3b w s).g - α • 1))
      = ((icOm (g3 d n s).g (e3a w s).g - α • 1) + (icOm (g3 d n s).g (e3b w s).g - α • 1))
        * emb23 (ι := SymIdx d s) (wedgeBond w) := by
  have cGh : ∀ p q, Commute ((g3 d n s).g p q) (emb23 (ι := SymIdx d s) (wedgeBond w)) :=
    fun p q => g3_comm_emb23 s p q _
  have cE : ∀ p q, Commute (emb23 (ι := SymIdx d s) (wedgeBond w))
      ((e3a w s).g p q + (e3b w s).g p q) := by
    intro p q
    have := congrArg (emb23Hom (SymIdx d s) (Fin n) (Fin n)) (wedgeBond_comm_diag w p q).eq
    rw [map_mul, map_mul, map_add] at this
    exact this
  have e : icOm (g3 d n s).g (e3a w s).g + icOm (g3 d n s).g (e3b w s).g
      = ∑ p, ∑ q, (g3 d n s).g p q * ((e3a w s).g q p + (e3b w s).g q p) := by
    unfold icOm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_add]
  have hS : Commute (emb23 (ι := SymIdx d s) (wedgeBond w))
      (icOm (g3 d n s).g (e3a w s).g + icOm (g3 d n s).g (e3b w s).g) := by
    rw [e]
    exact Commute.sum_right _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
      ((cGh p q).symm.mul_right (cE q p))
  rw [show (icOm (g3 d n s).g (e3a w s).g - α • 1) + (icOm (g3 d n s).g (e3b w s).g - α • 1)
      = (icOm (g3 d n s).g (e3a w s).g + icOm (g3 d n s).g (e3b w s).g) - (2 * α) • 1 by module,
    mul_sub, sub_mul, hS.eq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma wedge_R2_key (had : a ≤ d) (s : ℕ) {α : ℂ} :
    emb23 (ι := SymIdx d s) (wedgeBond w)
        * ((icOm (g3 d n s).g (e3b w s).g - α • 1) * (icOm (g3 d n s).g (e3a w s).g - α • 1)
          - (icOm (g3 d n s).g (e3a w s).g - α • 1) * (icOm (g3 d n s).g (e3b w s).g - α • 1))
      - ((icOm (g3 d n s).g (e3b w s).g - α • 1) * (icOm (g3 d n s).g (e3a w s).g - α • 1)
          - (icOm (g3 d n s).g (e3a w s).g - α • 1) * (icOm (g3 d n s).g (e3b w s).g - α • 1))
        * emb23 (ι := SymIdx d s) (wedgeBond w)
      = (2 : ℂ) • ((icOm (g3 d n s).g (e3b w s).g - α • 1)
          - (icOm (g3 d n s).g (e3a w s).g - α • 1)) := by
  set X1 := icOm (g3 d n s).g (e3a w s).g with hX1
  set X2 := icOm (g3 d n s).g (e3b w s).g with hX2
  set Y3 := emb23 (ι := SymIdx d s) (wedgeXX w) with hY3
  set h3 := emb23 (ι := SymIdx d s) (wedgeBond w) with hh3
  have cGh : ∀ p q, Commute ((g3 d n s).g p q) h3 := fun p q => g3_comm_emb23 s p q _
  have cGY : ∀ p q, Commute ((g3 d n s).g p q) Y3 := fun p q => g3_comm_emb23 s p q _
  -- `[X_1, X_2] = [X_VV, X_1]`
  have hXX : X1 * X2 - X2 * X1 = Y3 * X1 - X1 * Y3 := by
    have c12 : ∀ p q r t, Commute ((e3a w s).g p q) ((e3b w s).g r t) := by
      intro p q r t
      show emb23Hom _ _ _ _ * emb23Hom _ _ _ _ = emb23Hom _ _ _ _ * emb23Hom _ _ _ _
      rw [← map_mul, ← map_mul, (wE12_comm w p q r t).eq]
    have c1G : ∀ p q r t, Commute ((e3a w s).g p q) ((g3 d n s).g r t) :=
      fun p q r t => (g3_comm_emb23 s r t _).symm
    have c2G : ∀ p q r t, Commute ((e3b w s).g p q) ((g3 d n s).g r t) :=
      fun p q r t => (g3_comm_emb23 s r t _).symm
    have h := icOm_comm_icOm (e3a w s).glComm (GlRel.glComm (g3 d n s)) c12 c1G c2G
    rw [← icOm_swap c1G, ← icOm_swap c2G, ← emb23_wedgeXX] at h
    exact h
  -- `[h, [X_VV, e^{(1)}_qp]] = 2(e^{(1)}_qp - e^{(2)}_qp)`
  have hk : ∀ q p, h3 * (Y3 * (e3a w s).g q p - (e3a w s).g q p * Y3)
      - (Y3 * (e3a w s).g q p - (e3a w s).g q p * Y3) * h3
      = (2 : ℂ) • ((e3a w s).g q p - (e3b w s).g q p) := by
    intro q p
    have := congrArg (emb23Hom (SymIdx d s) (Fin n) (Fin n)) (wedge_key_VV w had q p)
    simp only [map_sub, map_mul, map_smul] at this
    exact this
  have hYX := comm_icOm_of cGh cGY hk
  have e1 : (X2 - α • 1) * (X1 - α • 1) - (X1 - α • 1) * (X2 - α • 1) = -(Y3 * X1 - X1 * Y3) := by
    rw [← hXX]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  rw [e1, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hYX]
  module

/-- (R2) for exterior-power sites (lem:wedge-sutherland). -/
theorem wedge_R2 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w)
    (had : a ≤ d) : (wedgeData D hd hD a).R2 := by
  intro s hs u
  rw [hh]
  have hZ1 : emb12 (κ' := Fin n) ((wedgeData D hd hD a).Z s)
      = icOm (g3 d n s).g (e3a w s).g - (((s : ℂ) - a) / 2) • 1 := by
    rw [wedgeData_Z D hd hD w hV, emb12_sub, emb12_smul, emb12_one, emb12_wXgl]
  have hZ2 : emb13 (κ := Fin n) ((wedgeData D hd hD a).Z s)
      = icOm (g3 d n s).g (e3b w s).g - (((s : ℂ) - a) / 2) • 1 := by
    rw [wedgeData_Z D hd hD w hV, emb13_sub, emb13_smul, emb13_one, emb13_wXgl]
  have hL1 : emb12 (κ' := Fin n) ((wedgeData D hd hD a).L s u)
      = (u : ℂ) • 1 + Complex.I • emb12 (κ' := Fin n) ((wedgeData D hd hD a).Z s) := by
    rw [LaxData.L, emb12_add, emb12_smul, emb12_smul, emb12_one]
  have hL2 : emb13 (κ := Fin n) ((wedgeData D hd hD a).L s u)
      = (u : ℂ) • 1 + Complex.I • emb13 (κ := Fin n) ((wedgeData D hd hD a).Z s) := by
    rw [LaxData.L, emb13_add, emb13_smul, emb13_smul, emb13_one]
  rw [hL1, hL2]
  have hR1 := (wedge_R1 D hd hD w hV s hs).2
  have hsq1 : emb12 (κ' := Fin n) ((wedgeData D hd hD a).Z s)
      * emb12 (κ' := Fin n) ((wedgeData D hd hD a).Z s)
      = (((wedgeData D hd hD a).W s : ℝ) : ℂ) • 1 := by
    rw [← emb12_mul, hR1, emb12_smul, emb12_one]
  have hsq2 : emb13 (κ := Fin n) ((wedgeData D hd hD a).Z s)
      * emb13 (κ := Fin n) ((wedgeData D hd hD a).Z s)
      = (((wedgeData D hd hD a).W s : ℝ) : ℂ) • 1 := by
    rw [← emb13_mul, hR1, emb13_smul, emb13_one]
  refine sutherland_of_comm ?_ hsq1 hsq2 ?_ (u : ℂ)
  · rw [hZ1, hZ2]
    exact wedge_R2_comm w s
  · rw [hZ1, hZ2]
    exact wedge_R2_key w had s

end R2

end Kpz.LaxFamily
