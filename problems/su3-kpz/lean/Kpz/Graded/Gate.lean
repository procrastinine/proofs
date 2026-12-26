import Kpz.Graded.Sector
import Kpz.Rows.Entries

/-!
# The gate of a row for a graded chain

The graded exchange of two sites is `h(e_a ⊗ e_b) = ε_{ab} e_b ⊗ e_a` (`bond`). Its row uses the register with `s`
particles. Let `B` be the operator on the register and a site with the entries `ε_{ab} e_{ab}` from the colour `a` to
the colour `b` of the site, and let `S` be the diagonal operator with the parity `P_a` of the register at the colour
`a` of the site. Put `Z = B - (s-1)/2` and `W = u² + (s+1)²/4`. Then the gate is

  `R = (u + iZ) S/√W`  (`gate`).

The factor `S` contains the signs of the interchanges of odd particles, so the row is an ordinary product of matrices.

* `exchM_sq`, `centred_sq`: `B² = s + (s-1) B` and `Z² = (s+1)²/4`, so `R` is unitary.
* `drift`: `i[h_{12}, R_2 R_1] = -(R_2 R_1' - R_2' R_1)` with the derivative `R'` in `u`.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows Kpz.CurrentBound Kpz.Setting

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd]

lemma sg_star (a b : Fin d) : star (sg odd a b) = sg odd a b := by unfold sg; split_ifs <;> simp

/-! ### The graded exchange of two sites -/

/-- The graded exchange `h(e_a ⊗ e_b) = ε_{ab} e_b ⊗ e_a`. -/
def swapM : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then sg odd p.1 p.2 else 0

lemma swapM_star : (swapM odd)ᴴ = swapM odd := by
  ext ⟨a, c⟩ ⟨b, e⟩
  simp only [swapM, conjTranspose_apply, Matrix.of_apply]
  by_cases h : b = c ∧ e = a
  · obtain ⟨rfl, rfl⟩ := h
    simp [sg_star, sg_comm odd b e]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), star_zero]

lemma swapM_sum {V : Type*} [AddCommMonoid V] [Module ℂ V] (a c : Fin d) (f : Fin d × Fin d → V) :
    ∑ y : Fin d × Fin d, swapM odd (a, c) y • f y = sg odd a c • f (c, a) := by
  rw [Finset.sum_eq_single (c, a) (fun y _ hy => ?_) (by simp)]
  · simp [swapM]
  · rw [swapM, Matrix.of_apply, ite_eq_right (fun h => hy (Prod.ext h.2.symm h.1.symm)), zero_smul]

lemma swapM_sum' {V : Type*} [AddCommMonoid V] [Module ℂ V] (b e : Fin d) (f : Fin d × Fin d → V) :
    ∑ y : Fin d × Fin d, swapM odd y (b, e) • f y = sg odd b e • f (e, b) := by
  rw [Finset.sum_eq_single (e, b) (fun y _ hy => ?_) (by simp)]
  · simp [swapM, sg_comm odd e b]
  · rw [swapM, Matrix.of_apply, ite_eq_right (fun h => hy (Prod.ext h.1 h.2)), zero_smul]

/-- The bond of the graded permutation chain. -/
def bond [NeZero d] : Bond d := Bond.ofHerm (toCfg (swapM odd)) (by rw [toCfg_conjTranspose, swapM_star])

/-! ### The exchange with the register -/

variable (s : ℕ)

/-- The register with an even colour is not empty. -/
lemma nonempty_sec {a : Fin d} (ha : ¬odd a) (s : ℕ) : Nonempty (Sec odd s) :=
  ⟨⟨(Function.update 0 a s, ∅), fun b hb => by
    show Function.update (0 : Fin d → ℕ) a s b = 0
    rw [Function.update_of_ne (by rintro rfl; exact ha hb)]; rfl, by simp, by
    rw [card_empty, add_zero, sum_update_of_mem (mem_univ a)]; simp⟩⟩

/-- The exchange `B` of a particle of the register with a site, without the signs of the parity. -/
def exchM : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ :=
  Matrix.of fun p q => (sg odd q.2 p.2 • (reg odd s).e q.2 p.2) p.1 q.1

/-- The parity `S` of the register, depending on the colour of the site. -/
def signM : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ :=
  Matrix.of fun p q => ((reg odd s).twist p.2 q.2) p.1 q.1

lemma ent_exchM (b a : Fin d) : ent (exchM odd s) b a = sg odd a b • (reg odd s).e a b := rfl

lemma ent_signM (b a : Fin d) : ent (signM odd s) b a = (reg odd s).twist b a := rfl

lemma ent_mul_signM (X : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ) (b a : Fin d) :
    ent (X * signM odd s) b a = ent X b a * (reg odd s).par a := by
  rw [ent_mul]
  simp only [ent_signM, Rep.twist, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

lemma ent_exch (b a : Fin d) : ent (exchM odd s * signM odd s) b a = (reg odd s).exch b a := by
  rw [ent_mul_signM, ent_exchM, Rep.exch, smul_mul_assoc]

lemma signM_star : (signM odd s)ᴴ = signM odd s := ext_ent fun a b => by
  rw [ent_conjTranspose, ent_signM, ent_signM, Rep.twist, Rep.twist]
  by_cases h : a = b
  · subst h; simp [reg_par_star]
  · simp [h, Ne.symm h]

lemma signM_sq : signM odd s * signM odd s = 1 := ext_ent fun a b => by
  rw [ent_mul_signM, ent_signM, ent_one, Rep.twist]
  split_ifs with h
  · subst h; exact (reg odd s).par_sq a
  · exact zero_mul _

lemma exchM_star : (exchM odd s)ᴴ = exchM odd s := ext_ent fun a b => by
  rw [ent_conjTranspose, ent_exchM, ent_exchM, conjTranspose_smul, reg_star, sg_star, sg_comm]

/-- `B² = s + (s-1) B`. -/
theorem exchM_sq : exchM odd s * exchM odd s = (s : ℂ) • 1 + (s - 1 : ℂ) • exchM odd s := ext_ent fun c a => by
  rw [ent_mul, ent_add, ent_smul, ent_smul, ent_one, ent_exchM]
  simp only [ent_exchM, smul_mul_smul_comm]
  rw [reg_sq]
  split_ifs <;> simp [smul_smul]

/-- `Z = B - (s-1)/2`. -/
def centred : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ := exchM odd s - ((s - 1 : ℂ) / 2) • 1

lemma centred_star : (centred odd s)ᴴ = centred odd s := by
  rw [centred, conjTranspose_sub, exchM_star, conjTranspose_smul, conjTranspose_one]
  congr 2
  simp

theorem centred_sq : centred odd s * centred odd s = (((s : ℂ) + 1) ^ 2 / 4) • 1 := by
  rw [centred, sub_mul, mul_sub, exchM_sq, smul_one_mul, mul_smul_one, smul_sub, smul_smul]
  module

/-- `W = u² + (s+1)²/4`. -/
def wt (s : ℕ) (u : ℝ) : ℝ := u ^ 2 + ((s : ℝ) + 1) ^ 2 / 4

lemma wt_pos (s : ℕ) (u : ℝ) : 0 < wt s u := by unfold wt; positivity

/-- `1/√W`. -/
def nc (s : ℕ) (u : ℝ) : ℂ := (((√(wt s u))⁻¹ : ℝ) : ℂ)

lemma nc_sq (s : ℕ) (u : ℝ) : nc s u * nc s u = (((wt s u)⁻¹ : ℝ) : ℂ) := by
  unfold nc
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (wt_pos s u).le]

lemma nc_star (s : ℕ) (u : ℝ) : star (nc s u) = nc s u := Complex.conj_ofReal _

lemma wt_mul (s : ℕ) (u : ℝ) : (((wt s u)⁻¹ : ℝ) : ℂ) * ((u : ℂ) ^ 2 + ((s : ℂ) + 1) ^ 2 / 4) = 1 := by
  have h : ((u : ℂ) ^ 2 + ((s : ℂ) + 1) ^ 2 / 4) = ((wt s u : ℝ) : ℂ) := by unfold wt; push_cast; ring
  rw [h, ← Complex.ofReal_mul, inv_mul_cancel₀ (wt_pos s u).ne', Complex.ofReal_one]

/-- `u + iZ`. -/
def lax (u : ℝ) : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ := (u : ℂ) • 1 + Complex.I • centred odd s

lemma lax_star (u : ℝ) : (lax odd s u)ᴴ = (u : ℂ) • 1 - Complex.I • centred odd s := by
  rw [lax, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, centred_star,
    show star (u : ℂ) = u from Complex.conj_ofReal u, show star Complex.I = -Complex.I from Complex.conj_I, neg_smul,
    sub_eq_add_neg]

lemma lax_mul_star (u : ℝ) : lax odd s u * (lax odd s u)ᴴ = ((u : ℂ) ^ 2 + ((s : ℂ) + 1) ^ 2 / 4) • 1 := by
  rw [lax_star, lax, add_mul, mul_sub, mul_sub, smul_one_mul, smul_one_mul, mul_smul_one, smul_mul_smul_comm,
    centred_sq, Complex.I_mul_I]
  module

lemma lax_star_mul (u : ℝ) : (lax odd s u)ᴴ * lax odd s u = ((u : ℂ) ^ 2 + ((s : ℂ) + 1) ^ 2 / 4) • 1 := by
  rw [lax_star, lax, sub_mul, mul_add, mul_add, smul_one_mul, smul_one_mul, mul_smul_one, smul_mul_smul_comm,
    centred_sq, Complex.I_mul_I]
  module

/-- The gate `R = (u + iZ) S/√W`. -/
def gate (u : ℝ) : Gate (Sec odd s) d where
  R := nc s u • (lax odd s u * signM odd s)
  unit_left := by
    rw [conjTranspose_smul, conjTranspose_mul, signM_star, nc_star, smul_mul_smul_comm, nc_sq,
      show signM odd s * (lax odd s u)ᴴ * (lax odd s u * signM odd s) =
        signM odd s * ((lax odd s u)ᴴ * lax odd s u) * signM odd s by simp only [mul_assoc], lax_star_mul,
      mul_smul_one, smul_mul_assoc, signM_sq, smul_smul, wt_mul, one_smul]
  unit_right := by
    rw [conjTranspose_smul, conjTranspose_mul, signM_star, nc_star, smul_mul_smul_comm, nc_sq,
      show lax odd s u * signM odd s * (signM odd s * (lax odd s u)ᴴ) =
        lax odd s u * (signM odd s * signM odd s) * (lax odd s u)ᴴ by simp only [mul_assoc], signM_sq, mul_one,
      lax_mul_star, smul_smul, wt_mul, one_smul]

/-- The derivative of the gate in `u`. -/
def gateD (u : ℝ) : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ :=
  nc s u • signM odd s - ((u * (wt s u)⁻¹ : ℝ) : ℂ) • (gate odd s u).R

lemma gate_R (u : ℝ) : (gate odd s u).R = nc s u • (lax odd s u * signM odd s) := rfl

lemma gate_star (u : ℝ) : ((gate odd s u).R)ᴴ = nc s u • (signM odd s * (lax odd s u)ᴴ) := by
  rw [gate_R, conjTranspose_smul, conjTranspose_mul, signM_star, nc_star]

lemma ent_gate (u : ℝ) (b a : Fin d) : ent (gate odd s u).R b a =
    nc s u • (((u : ℂ) - Complex.I * ((s - 1 : ℂ) / 2)) • (reg odd s).twist b a + Complex.I • (reg odd s).exch b a) := by
  have h : lax odd s u * signM odd s = ((u : ℂ) - Complex.I * ((s - 1 : ℂ) / 2)) • signM odd s +
      Complex.I • (exchM odd s * signM odd s) := by
    rw [lax, centred, add_mul, smul_one_mul, smul_mul_assoc, sub_mul, smul_one_mul]
    module
  rw [gate_R, ent_smul, h, ent_add, ent_smul, ent_smul, ent_signM, ent_exch]

/-- The algebra of `sutherland` for one entry. -/
lemma sutherland_entry {R : Type*} [Ring R] [Algebra ℂ R] {X₁ X₂ X₃ X₄ S₁ S₂ S₃ S₄ : R} {ε ε' : ℂ} (c n r : ℂ)
    (h1 : ε • (X₁ * X₂) - ε' • (X₂ * X₁) = X₃ * S₄ - S₃ * X₄)
    (h2 : ε • (X₁ * S₂ + S₁ * X₂) = ε' • (X₂ * S₁ + S₂ * X₁)) (h3 : ε • (S₁ * S₂) = ε' • (S₂ * S₁)) :
    ε • (n • (c • S₁ + Complex.I • X₁) * n • (c • S₂ + Complex.I • X₂))
        - ε' • (n • (c • S₂ + Complex.I • X₂) * n • (c • S₁ + Complex.I • X₁))
      = Complex.I • (n • (c • S₃ + Complex.I • X₃) * (n • S₄ - r • n • (c • S₄ + Complex.I • X₄))
        - (n • S₃ - r • n • (c • S₃ + Complex.I • X₃)) * n • (c • S₄ + Complex.I • X₄)) := by
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  have e1 : (n * n * (Complex.I * Complex.I)) • (ε • (X₁ * X₂) - ε' • (X₂ * X₁)) =
      (n * n * (Complex.I * Complex.I)) • (X₃ * S₄ - S₃ * X₄) := by rw [h1]
  have e2 := congrArg (fun x => (n * n * c * Complex.I) • x) h2
  have e3 := congrArg (fun x => (n * n * c * c) • x) h3
  linear_combination (norm := module) e1 + e2 + e3

/-- The relation between the gate and the bond. -/
theorem sutherland (u : ℝ) :
    Complex.I • (emb23 (ι := Sec odd s) (swapM odd) * (emb13 (κ := Fin d) (gate odd s u).R * emb12 (κ' := Fin d) (gate odd s u).R)
        - emb13 (κ := Fin d) (gate odd s u).R * emb12 (κ' := Fin d) (gate odd s u).R * emb23 (swapM odd))
      = ((-1 : ℝ) : ℂ) • (emb13 (κ := Fin d) (gate odd s u).R * emb12 (κ' := Fin d) (gateD odd s u)
        - emb13 (κ := Fin d) (gateD odd s u) * emb12 (κ' := Fin d) (gate odd s u).R) := by
  rw [commutator_of_entries (X₁ := (gate odd s u).R) (Y₁ := gateD odd s u) (X₂ := gateD odd s u)
    (Y₂ := (gate odd s u).R) (w := Complex.I), smul_smul, Complex.I_mul_I]
  · simp
  intro b b' a a'
  rw [swapM_sum odd b b' fun y => ent (gate odd s u).R y.2 a' * ent (gate odd s u).R y.1 a,
    swapM_sum' odd a a' fun y => ent (gate odd s u).R b' y.2 * ent (gate odd s u).R b y.1]
  simp only [gateD, ent_sub, ent_smul, ent_signM]
  simp only [ent_gate]
  exact sutherland_entry _ _ _ ((reg odd s).exch_comm a a' b b') ((reg odd s).exch_twist a a' b b')
    ((reg odd s).twist_twist a a' b b')

lemma star_mul_drift (u : ℝ) : ((gate odd s u).R)ᴴ * gateD odd s u =
    -(Complex.I * (((wt s u)⁻¹ : ℝ) : ℂ)) • (signM odd s * centred odd s * signM odd s) := by
  rw [gateD, mul_sub, mul_smul_comm ((u * (wt s u)⁻¹ : ℝ) : ℂ), (gate odd s u).unit_left, gate_star, smul_mul_smul_comm,
    nc_sq, lax_star, mul_sub, mul_smul_one, sub_mul, smul_mul_assoc, signM_sq, mul_smul_comm, smul_mul_assoc]
  push_cast
  module

lemma drift_mul_star (u : ℝ) : gateD odd s u * ((gate odd s u).R)ᴴ =
    -(Complex.I * (((wt s u)⁻¹ : ℝ) : ℂ)) • centred odd s := by
  rw [gateD, sub_mul, smul_mul_assoc ((u * (wt s u)⁻¹ : ℝ) : ℂ), (gate odd s u).unit_right, gate_star, smul_mul_smul_comm,
    nc_sq, lax_star, ← mul_assoc, signM_sq, one_mul]
  push_cast
  module

lemma star_drift_coef (s : ℕ) (u : ℝ) :
    star (-(Complex.I * (((wt s u)⁻¹ : ℝ) : ℂ))) = Complex.I * (((wt s u)⁻¹ : ℝ) : ℂ) := by
  rw [star_neg, star_mul', show star Complex.I = -Complex.I from Complex.conj_I,
    show star (((wt s u)⁻¹ : ℝ) : ℂ) = _ from Complex.conj_ofReal _, neg_mul, neg_neg]

/-- **The gate commutes with the dynamics up to the ends of an interval.** -/
theorem drift [NeZero d] (u : ℝ) : DriftGate (gate odd s u) (bond odd) (gateD odd s u) (-1) := by
  refine ⟨⟨swapM odd, rfl, sutherland odd s u⟩, ?_, ?_⟩
  · rw [star_mul_drift, conjTranspose_smul, star_drift_coef, conjTranspose_mul, conjTranspose_mul, signM_star,
      centred_star, ← mul_assoc, neg_smul, neg_neg]
  · rw [drift_mul_star, conjTranspose_smul, star_drift_coef, centred_star, neg_smul, neg_neg]

end Kpz.Graded
