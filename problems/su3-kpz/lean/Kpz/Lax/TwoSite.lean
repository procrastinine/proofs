import Kpz.Lax.Lax

/-!
# Two sites: lem:lax-algebra (iv)–(vi) and lem:onesite(v)

For two commuting matrix-unit systems `U` (site 1) and `V` (site 2) on which the auxiliary
generators act trivially, `swap U V = Σ_pq e_pq^{(1)} e_qp^{(2)}` is the swap `P_12`.

* `lax_iv`: `[X_1, X_2] P_12 = X_2 - X_1` (lem:lax-algebra(iv));
* `sutherland`: `i[P_12, R_2(u) R_1(u)] = W^{-1/2}(R_1(u) - R_2(u))` (lem:lax-algebra(v));
* `telescoping`: eq:telescoping (lem:lax-algebra(vi)) for sites `σ 0, …, σ n`;
* `onesite_v`: `τ_0(R_0(u) P_01 R_0(u)^*) = 1/d + (X_1 - s/d)/W` (lem:onesite(v)).

The proofs use only the relations `GlRel.comm`, `GlRel.quad` and matrix-unit calculus; the
manuscript's proofs go through the permutation picture of `(ℂ^d)^{⊗s}`.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset Complex

namespace Kpz.Lax

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ}

/-- The swap `P_12 = Σ_pq e_pq^{(1)} e_qp^{(2)}` of the sites of `U` and `V`. -/
def swap (U V : MU A (Fin d)) : A := ∑ p, ∑ q, U.E p q * V.E q p

variable {U V : MU A (Fin d)}

lemma EE_swap (hUV : U.Commutes V) (x y z w : Fin d) :
    U.E x y * V.E z w * swap U V = U.E x w * V.E z y := by
  unfold swap
  rw [Finset.mul_sum]
  have : ∀ p q, U.E x y * V.E z w * (U.E p q * V.E q p)
      = (if y = p then U.E x q else 0) * (if w = q then V.E z p else 0) := by
    intro p q
    rw [mul_assoc, ← mul_assoc (V.E z w), ← hUV p q z w, mul_assoc (U.E p q),
      ← mul_assoc (U.E x y), U.mul_E, V.mul_E]
  simp_rw [Finset.mul_sum, this]
  rw [Finset.sum_eq_single y (fun p _ hp => by simp [Ne.symm hp]) (by simp)]
  rw [Finset.sum_eq_single w (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
  simp

lemma swap_mul_swap (hUV : U.Commutes V) : swap U V * swap U V = 1 := by
  nth_rewrite 1 [swap]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, EE_swap hUV]
  rw [← U.sum_E]
  simp_rw [← Finset.mul_sum, V.sum_E, mul_one]

lemma swap_E1 (hUV : U.Commutes V) (a b : Fin d) :
    swap U V * U.E a b = V.E a b * swap U V := by
  unfold swap
  rw [Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ p, (∑ q, U.E p q * V.E q p) * U.E a b = U.E p b * V.E a p := by
    intro p
    rw [Finset.sum_mul]
    have : ∀ q, U.E p q * V.E q p * U.E a b = (if q = a then U.E p b else 0) * V.E q p := by
      intro q; rw [mul_assoc, ← hUV a b q p, ← mul_assoc, U.mul_E]
    simp_rw [this]
    simp
  have h2 : ∀ p, V.E a b * ∑ q, U.E p q * V.E q p = U.E p b * V.E a p := by
    intro p
    rw [Finset.mul_sum]
    have : ∀ q, V.E a b * (U.E p q * V.E q p) = U.E p q * (if b = q then V.E a p else 0) := by
      intro q; rw [← mul_assoc, ← hUV p q a b, mul_assoc, V.mul_E]
    simp_rw [this]
    simp
  simp_rw [h1, h2]

lemma swap_E2 (a b : Fin d) :
    swap U V * V.E a b = U.E a b * swap U V := by
  unfold swap
  rw [Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ p, (∑ q, U.E p q * V.E q p) * V.E a b = ∑ q, U.E a q * V.E q b := by
    have : ∀ p q, U.E p q * V.E q p * V.E a b = U.E p q * (if p = a then V.E q b else 0) := by
      intro p q; rw [mul_assoc, V.mul_E]
    simp_rw [Finset.sum_mul, this]
    rw [Finset.sum_eq_single a (fun p _ hp => by simp [hp]) (by simp)]
    simp
  have h2 : ∑ p, U.E a b * ∑ q, U.E p q * V.E q p = ∑ q, U.E a q * V.E q b := by
    have : ∀ p q, U.E a b * (U.E p q * V.E q p) = (if b = p then U.E a q else 0) * V.E q p := by
      intro p q; rw [← mul_assoc, U.mul_E]
    simp_rw [Finset.mul_sum, this]
    rw [Finset.sum_eq_single b (fun p _ hp => by simp [Ne.symm hp]) (by simp)]
    simp
  rw [h1, h2]

/-- The swap commutes with everything acting trivially on both sites. -/
lemma swap_comm_of {x : A} (hx : U.Comm x) (hy : V.Comm x) : Commute (swap U V) x := by
  unfold swap Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [mul_assoc, ← hy q p, ← mul_assoc, ← hx p q, mul_assoc]

variable {L : GlRel A d s}

lemma swap_X1 (hUV : U.Commutes V) (hc1 : CommU L U) (hc2 : CommU L V) :
    swap U V * Xop L U = Xop L V * swap U V := by
  unfold Xop MU.blk
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y _
  rw [← mul_assoc, (swap_comm_of (hc1 y x) (hc2 y x)).eq, mul_assoc, swap_E1 hUV, ← mul_assoc]

lemma swap_X2 (hc1 : CommU L U) (hc2 : CommU L V) :
    swap U V * Xop L V = Xop L U * swap U V := by
  unfold Xop MU.blk
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y _
  rw [← mul_assoc, (swap_comm_of (hc1 y x) (hc2 y x)).eq, mul_assoc, swap_E2, ← mul_assoc]

lemma swap_Z1 (hUV : U.Commutes V) (hc1 : CommU L U) (hc2 : CommU L V) :
    swap U V * Zop L U = Zop L V * swap U V := by
  unfold Zop
  rw [mul_sub, sub_mul, swap_X1 hUV hc1 hc2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma swap_Z2 (hc1 : CommU L U) (hc2 : CommU L V) :
    swap U V * Zop L V = Zop L U * swap U V := by
  unfold Zop
  rw [mul_sub, sub_mul, swap_X2 hc1 hc2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- `X_1 X_2 P_12 = Σ G_yx G_wz e^{(1)}_xw e^{(2)}_zy`. -/
lemma XXswap (hUV : U.Commutes V) (hc1 : CommU L U) :
    Xop L U * Xop L V * swap U V
      = ∑ x, ∑ y, ∑ z, ∑ w, (L.g y x * L.g w z) * (U.E x w * V.E z y) := by
  unfold Xop MU.blk
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro w _
  rw [mul_assoc (L.g y x), ← mul_assoc (U.E x y), ← hc1 w z x y, mul_assoc (L.g w z),
    ← mul_assoc (L.g y x), mul_assoc _ _ (swap U V), EE_swap hUV]

lemma XXswap' (hUV : U.Commutes V) (hc2 : CommU L V) :
    Xop L V * Xop L U * swap U V
      = ∑ x, ∑ y, ∑ z, ∑ w, (L.g w z * L.g y x) * (U.E x w * V.E z y) := by
  unfold Xop MU.blk
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro w _
  rw [mul_assoc (L.g w z), ← mul_assoc (V.E z w), ← hc2 y x z w, mul_assoc (L.g y x),
    ← mul_assoc (L.g w z), ← hUV x y z w, mul_assoc _ _ (swap U V), EE_swap hUV]

/-- lem:lax-algebra(iv): `[X_1, X_2] P_12 = X_2 - X_1`. -/
theorem lax_iv (hUV : U.Commutes V) (hc1 : CommU L U) (hc2 : CommU L V) :
    (Xop L U * Xop L V - Xop L V * Xop L U) * swap U V = Xop L V - Xop L U := by
  rw [sub_mul, XXswap hUV hc1, XXswap' hUV hc2]
  have h3 : ∀ x y z w, (L.g y x * L.g w z) * (U.E x w * V.E z y)
      - (L.g w z * L.g y x) * (U.E x w * V.E z y)
      = (if x = w then L.g y z * (U.E x w * V.E z y) else 0)
        - (if z = y then L.g w x * (U.E x w * V.E z y) else 0) := by
    intro x y z w
    rw [← sub_mul, L.comm y x w z, sub_mul]
    simp only [ite_mul, zero_mul]
  have hS1 : ∑ x, ∑ y, ∑ z, ∑ w, (if x = w then L.g y z * (U.E x w * V.E z y) else 0)
      = Xop L V := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∀ x y z, L.g y z * (U.E x x * V.E z y) = U.E x x * (L.g y z * V.E z y) := by
      intro x y z; rw [← mul_assoc, ← mul_assoc, hc1 y z x x]
    simp_rw [this, ← Finset.mul_sum]
    rw [← Finset.sum_mul, U.sum_E, one_mul]
    unfold Xop MU.blk
    exact Finset.sum_comm
  have hS2 : ∑ x, ∑ y, ∑ z, ∑ w, (if z = y then L.g w x * (U.E x w * V.E z y) else 0)
      = Xop L U := by
    have : ∀ x y, ∑ z, ∑ w, (if z = y then L.g w x * (U.E x w * V.E z y) else 0)
        = ∑ w, L.g w x * (U.E x w * V.E y y) := by
      intro x y
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    simp_rw [this]
    unfold Xop MU.blk
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [← Finset.mul_sum, ← Finset.mul_sum, V.sum_E, mul_one]
  calc _ = ∑ x, ∑ y, ∑ z, ∑ w, ((if x = w then L.g y z * (U.E x w * V.E z y) else 0)
        - (if z = y then L.g w x * (U.E x w * V.E z y) else 0)) := by
          simp only [← Finset.sum_sub_distrib, h3]
    _ = _ := by simp only [Finset.sum_sub_distrib]; rw [hS1, hS2]

lemma Z_comm_Z (U V : MU A (Fin d)) :
    Zop L U * Zop L V - Zop L V * Zop L U = Xop L U * Xop L V - Xop L V * Xop L U := by
  unfold Zop
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

lemma swap_lin {P Z1 Z2 : A} (h1 : P * Z1 = Z2 * P) (h2 : P * Z2 = Z1 * P) (α β : ℂ) :
    P * ((α • (1 : A) + β • Z2) * (α • (1 : A) + β • Z1))
      - ((α • (1 : A) + β • Z2) * (α • (1 : A) + β • Z1)) * P
      = (β * β) • ((Z1 * Z2 - Z2 * Z1) * P) := by
  have h3 : P * (Z2 * Z1) = Z1 * (Z2 * P) := by rw [← mul_assoc, h2, mul_assoc, h1]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, h1, h2,
    h3, sub_mul, smul_sub]
  module

lemma Rop_lin (L : GlRel A d s) (U : MU A (Fin d)) (u : ℝ) :
    Rop L U u = ((((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) * u) • (1 : A)
      + ((((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) * Complex.I) • Zop L U := by
  unfold Rop; rw [smul_add, smul_smul, smul_smul]

/-- lem:lax-algebra(v) (Sutherland): `i[P_12, R_2(u)R_1(u)] = W^{-1/2}(R_1(u) - R_2(u))`. -/
theorem sutherland (hUV : U.Commutes V) (hc1 : CommU L U) (hc2 : CommU L V) (u : ℝ) :
    Complex.I • (swap U V * (Rop L V u * Rop L U u) - (Rop L V u * Rop L U u) * swap U V)
      = (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) • (Rop L U u - Rop L V u) := by
  rw [Rop_lin L U, Rop_lin L V, swap_lin (swap_Z1 hUV hc1 hc2) (swap_Z2 hc1 hc2),
    Z_comm_Z, lax_iv hUV hc1 hc2]
  unfold Zop
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  match_scalars <;> (ring_nf; try (simp only [Complex.I_sq, hI3]; ring_nf))

/-! ### Telescoping (lem:lax-algebra(vi)) -/

lemma comm_X_other (hUV : U.Commutes V) (hc : CommU L U) : U.Comm (Xop L V) := by
  unfold Xop MU.blk
  exact U.comm_sum _ (fun x _ => U.comm_sum _ (fun y _ =>
    U.comm_mul (hc y x) (fun a b => (hUV a b x y).symm)))

lemma swap_commute_X {U1 U2 : MU A (Fin d)} (h1 : V.Commutes U1) (h2 : V.Commutes U2)
    (hc1 : CommU L U1) (hc2 : CommU L U2) : Commute (swap U1 U2) (Xop L V) := by
  unfold Xop MU.blk
  apply Commute.sum_right; intro x _
  apply Commute.sum_right; intro y _
  exact Commute.mul_right (swap_comm_of (hc1 y x) (hc2 y x))
    (swap_comm_of (fun c e => h1 x y c e) (fun c e => h2 x y c e))

lemma swap_commute_R {U1 U2 : MU A (Fin d)} (h1 : V.Commutes U1) (h2 : V.Commutes U2)
    (hc1 : CommU L U1) (hc2 : CommU L U2) (u : ℝ) : Commute (swap U1 U2) (Rop L V u) := by
  rw [Rop_lin]
  unfold Zop
  have h := swap_commute_X (L := L) h1 h2 hc1 hc2
  exact Commute.add_right (Commute.smul_right (Commute.one_right _) _)
    (Commute.smul_right (Commute.sub_right h (Commute.smul_right (Commute.one_right _) _)) _)

/-- `U_{[0,k-1]} = R_{k-1} ⋯ R_0` (with `Uprod 0 = 1`), sites `σ 0, σ 1, …`. -/
def Uprod (L : GlRel A d s) (σ : ℕ → MU A (Fin d)) (u : ℝ) : ℕ → A
  | 0 => 1
  | k + 1 => Rop L (σ k) u * Uprod L σ u k

lemma Uprod_succ (σ : ℕ → MU A (Fin d)) (u : ℝ) (k : ℕ) :
    Uprod L σ u (k + 1) = Rop L (σ k) u * Uprod L σ u k := rfl

/-- `H_{[0,n]} = Σ_{x<n} P_{x,x+1}`. -/
def Hsum (σ : ℕ → MU A (Fin d)) (n : ℕ) : A := ∑ x ∈ Finset.range n, swap (σ x) (σ (x + 1))

lemma commute_Uprod {P : A} (σ : ℕ → MU A (Fin d)) (u : ℝ) (k : ℕ)
    (h : ∀ i < k, Commute P (Rop L (σ i) u)) : Commute P (Uprod L σ u k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih =>
    rw [Uprod_succ]
    exact Commute.mul_right (h k (Nat.lt_succ_self k)) (ih (fun i hi => h i (by omega)))

section Star

variable [StarRing A] [StarModule ℂ A]

/-- lem:lax-algebra(vi), eq:telescoping, for the interval of sites `σ 0, …, σ n`:
`i[H, U] = W^{-1/2}(R_n^* U - U R_0^*)` with `U = R_n ⋯ R_0`, `H = Σ_{x<n} P_{x,x+1}`. -/
theorem telescoping (hg : StarG L) (σ : ℕ → MU A (Fin d)) (u : ℝ) (n : ℕ)
    (hσ : ∀ i j, i ≤ n → j ≤ n → i ≠ j → (σ i).Commutes (σ j))
    (hc : ∀ i, i ≤ n → CommU L (σ i)) (hU : ∀ i, i ≤ n → StarU (σ i)) :
    Complex.I • (Hsum σ n * Uprod L σ u (n + 1) - Uprod L σ u (n + 1) * Hsum σ n)
      = (((Real.sqrt (Kpz.Wu s u))⁻¹ : ℝ) : ℂ) •
        (star (Rop L (σ n) u) * Uprod L σ u (n + 1)
          - Uprod L σ u (n + 1) * star (Rop L (σ 0) u)) := by
  induction n with
  | zero =>
    simp only [Hsum, Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero, sub_zero,
      smul_zero, Uprod_succ, Uprod, mul_one]
    rw [star_R_mul_R hg (hU 0 le_rfl) (hc 0 le_rfl), R_mul_star_R hg (hU 0 le_rfl) (hc 0 le_rfl),
      sub_self, smul_zero]
  | succ n ih =>
    have ih' := ih (fun i j hi hj hij => hσ i j (by omega) (by omega) hij)
      (fun i hi => hc i (by omega)) (fun i hi => hU i (by omega))
    have hH : Hsum σ n * Rop L (σ (n + 1)) u = Rop L (σ (n + 1)) u * Hsum σ n := by
      unfold Hsum
      apply Commute.eq
      apply Commute.sum_left; intro x hx
      rw [Finset.mem_range] at hx
      exact swap_commute_R (hσ _ _ le_rfl (by omega) (by omega))
        (hσ _ _ le_rfl (by omega) (by omega)) (hc x (by omega)) (hc (x + 1) (by omega)) u
    have hV : Uprod L σ u n * swap (σ n) (σ (n + 1)) = swap (σ n) (σ (n + 1)) * Uprod L σ u n :=
      (commute_Uprod σ u n (fun i hi => swap_commute_R
        (hσ _ _ (by omega) (by omega) (by omega)) (hσ _ _ (by omega) (by omega) (by omega))
        (hc n (by omega)) (hc (n + 1) le_rfl) u)).eq.symm
    have hsuth := sutherland (L := L) (hσ n (n + 1) (by omega) le_rfl (by omega))
      (hc n (by omega)) (hc (n + 1) le_rfl) u
    rw [Hsum, Finset.sum_range_succ, ← Hsum, Uprod_succ σ u (n + 1)]
    rw [Uprod_succ σ u n] at ih' ⊢
    set H := Hsum σ n
    set P := swap (σ n) (σ (n + 1))
    set Rn := Rop L (σ n) u
    set Rn1 := Rop L (σ (n + 1)) u
    set V := Uprod L σ u n
    have e1 : (H + P) * (Rn1 * (Rn * V)) - Rn1 * (Rn * V) * (H + P)
        = Rn1 * (H * (Rn * V) - Rn * V * H) + (P * (Rn1 * Rn) - Rn1 * Rn * P) * V := by
      calc _ = (H * Rn1) * (Rn * V) + P * (Rn1 * (Rn * V)) - Rn1 * (Rn * V) * H
            - Rn1 * (Rn * (V * P)) := by noncomm_ring
        _ = Rn1 * (H * (Rn * V)) + P * (Rn1 * (Rn * V)) - Rn1 * (Rn * V) * H
            - Rn1 * (Rn * (P * V)) := by rw [hH, hV, mul_assoc]
        _ = _ := by noncomm_ring
    rw [e1, smul_add, ← mul_smul_comm, ← smul_mul_assoc, ih', hsuth]
    have u1 : star Rn * (Rn * V) = V := by
      rw [← mul_assoc, star_R_mul_R hg (hU n (by omega)) (hc n (by omega)), one_mul]
    have u2 : star Rn1 * (Rn1 * (Rn * V)) = Rn * V := by
      rw [← mul_assoc, star_R_mul_R hg (hU (n + 1) le_rfl) (hc (n + 1) le_rfl), one_mul]
    rw [u1, u2, mul_smul_comm, smul_mul_assoc, ← smul_add]
    congr 1
    noncomm_ring

end Star

/-! ### lem:onesite(v) -/

lemma ptr_swap [NeZero d] (hUV : U.Commutes V) : U.ptr (swap U V) = ((d : ℂ))⁻¹ • (1 : A) := by
  unfold swap
  rw [U.ptr_sum]
  have : ∀ p, U.ptr (∑ q, U.E p q * V.E q p) = ((d : ℂ))⁻¹ • V.E p p := by
    intro p
    rw [U.ptr_sum]
    have h : ∀ q, U.ptr (U.E p q * V.E q p) = U.ptr (U.E p q) * V.E q p :=
      fun q => U.ptr_mul_right (fun a b => (hUV a b q p).symm) _
    simp_rw [h, U.ptr_E, Fintype.card_fin, ite_mul, zero_mul]
    simp [smul_mul_assoc]
  simp_rw [this]
  rw [← Finset.smul_sum, V.sum_E]

section Star

variable [StarRing A] [StarModule ℂ A]

/-- lem:onesite(v): `τ_0(R_0(u) P_01 R_0(u)^*) = 1/d + (X_1 - s/d)/W`. -/
theorem onesite_v [NeZero d] (hg : StarG L) (hUV : U.Commutes V) (hU : StarU U)
    (hc1 : CommU L U) (hc2 : CommU L V) (u : ℝ) :
    U.ptr (Rop L U u * swap U V * star (Rop L U u))
      = ((d : ℂ))⁻¹ • (1 : A)
        + (((Kpz.Wu s u : ℝ) : ℂ))⁻¹ • (Xop L V - ((s : ℂ) / d) • (1 : A)) := by
  have hX1 : U.Comm (Xop L V) := comm_X_other hUV hc1
  have hP := ptr_swap (V := V) hUV
  have pXP : U.ptr (Xop L V * swap U V) = ((d : ℂ))⁻¹ • Xop L V := by
    rw [U.ptr_mul_left hX1, hP, mul_smul_comm, mul_one]
  have pPX : U.ptr (swap U V * Xop L V) = ((d : ℂ))⁻¹ • Xop L V := by
    rw [U.ptr_mul_right hX1, hP, smul_mul_assoc, one_mul]
  have pX0P : U.ptr (Xop L U * swap U V) = ((d : ℂ))⁻¹ • Xop L V := by
    rw [← swap_X2 hc1 hc2, pPX]
  have pPX0 : U.ptr (swap U V * Xop L U) = ((d : ℂ))⁻¹ • Xop L V := by
    rw [swap_X1 hUV hc1 hc2, pXP]
  -- `τ_0(X_0 P X_0) = (s+d-1)/d · X_1`
  have pXPX : U.ptr (Xop L U * swap U V * Xop L U)
      = (((d : ℂ))⁻¹ * ((s : ℂ) + d - 1)) • Xop L V := by
    rw [mul_assoc, swap_X1 hUV hc1 hc2, ← mul_assoc, XXswap hUV hc1, U.ptr_sum]
    have h : ∀ x y z w, U.ptr ((L.g y x * L.g w z) * (U.E x w * V.E z y))
        = (if x = w then ((d : ℂ))⁻¹ • (L.g y x * L.g x z * V.E z y) else 0) := by
      intro x y z w
      rw [U.ptr_mul_left (U.comm_mul (hc1 y x) (hc1 w z)),
        U.ptr_mul_right (fun a b => (hUV a b z y).symm), U.ptr_E, Fintype.card_fin]
      split_ifs with hxw
      · subst hxw; rw [smul_mul_assoc, one_mul, mul_smul_comm]
      · rw [zero_mul, mul_zero]
    simp_rw [U.ptr_sum, h]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp_rw [← Finset.smul_sum]
    rw [← smul_smul]
    congr 1
    calc ∑ x, ∑ y, ∑ z, L.g y x * L.g x z * V.E z y
        = ∑ y, ∑ z, (∑ x, L.g y x * L.g x z) * V.E z y := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          rw [Finset.sum_mul]
      _ = ∑ y, ∑ z, ((s : ℂ) + d - 1) • (L.g y z * V.E z y) := by
          simp_rw [L.quad, smul_mul_assoc]
      _ = _ := by
          unfold Xop MU.blk
          rw [Finset.sum_comm]
          simp_rw [Finset.smul_sum]
  have pZPZ : U.ptr (Zop L U * swap U V * Zop L U)
      = Xop L V + ((((s : ℂ) - 1) / 2) ^ 2 * ((d : ℂ))⁻¹) • (1 : A) := by
    unfold Zop
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    rw [U.ptr_sub, U.ptr_sub, U.ptr_sub, U.ptr_smul, U.ptr_smul, U.ptr_smul, U.ptr_smul,
      pXPX, pX0P, pPX0, hP]
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    match_scalars <;> field_simp <;> ring
  have pcomm : U.ptr (swap U V * Zop L U - Zop L U * swap U V) = 0 := by
    unfold Zop
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [U.ptr_sub, U.ptr_sub, U.ptr_sub, pPX0, pX0P]
    simp
  rw [conj_R' hg hU hc1, U.ptr_smul, U.ptr_add, U.ptr_sub, U.ptr_smul, U.ptr_smul, hP, pcomm, pZPZ]
  have hW : ((Kpz.Wu s u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Wu_pos s u).ne'
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hWe := Wc_eq (s := s) u
  unfold W0 at hWe
  push_cast at hWe
  match_scalars
  · generalize ((Kpz.Wu s u : ℝ) : ℂ) = w at hW hWe ⊢
    field_simp
    rw [hWe]; ring
  · ring

end Star

end Kpz.Lax
