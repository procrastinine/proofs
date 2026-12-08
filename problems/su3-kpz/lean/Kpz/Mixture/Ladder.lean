import Kpz.Experiment.Measurement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The ladder inequality behind the `SU(2)` mixture structure

thm:mixture (ii) says that for an `SU(2)`-invariant evolution `W` the two-measurement
transfer `J` of the charge `Q_A = S^z_A` is a mixture of uniform laws on `{-j, …, j}`, i.e. that
`P(J = m)` is even and non-increasing in `|m|`.  The manuscript obtains this from the isotypic
decomposition of the representation `π(g)X = g_A X g_A^*` (proof of thm:mixture).  This file proves the
monotonicity by an elementary ladder argument which uses only the relations of `su(2)`.

Work in the Hilbert--Schmidt space of matrices with the pairing `⟨X, Y⟩ = Tr(X^* Y)`, and let
`K_± = [S^±_A, ·]`, `R_± = [S^±_B, ·]`.  The transfer sectors are the eigenspaces of `[Q_A, ·]`;
`K_-` maps the sector `m` to the sector `m+1`, `K_+ = K_-^*` maps it back, the `R_±` preserve every
sector and commute with the `K_±`, and `K_± W = -R_± W` because `W` commutes with the total spin.
On the sector `m+1` one has `K_- K_+ = K_+ K_- + 2(m+1)`, which is positive definite for `m > -1`;
so the component `Y` of `W` in the sector `m+1` is `K_- K_+ Z` with `Z` in that sector.  With
`P = -K_+ R_- Z` (in the sector `m`) and `X` the component of `W` in the sector `m`, the relations
give `‖Y‖² = ⟨X, P⟩` and `‖P‖² = ⟨P, X⟩`, hence `‖Y‖² = ‖X‖² - ‖X - P‖² ≤ ‖X‖²`
(`sector_weight_step`).
-/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace Kpz.Mixture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hilbert--Schmidt pairing `Tr(A^* B)`. -/
def hs (A B : Matrix ι ι ℂ) : ℂ := trace (Aᴴ * B)

/-- The commutator `[S, A]`. -/
def cm (S A : Matrix ι ι ℂ) : Matrix ι ι ℂ := S * A - A * S

lemma hs_add_right (A B C : Matrix ι ι ℂ) : hs A (B + C) = hs A B + hs A C := by
  simp only [hs, Matrix.mul_add, trace_add]

lemma hs_sub_right (A B C : Matrix ι ι ℂ) : hs A (B - C) = hs A B - hs A C := by
  simp only [hs, Matrix.mul_sub, trace_sub]

lemma hs_sub_left (A B C : Matrix ι ι ℂ) : hs (A - B) C = hs A C - hs B C := by
  simp only [hs, conjTranspose_sub, Matrix.sub_mul, trace_sub]

lemma hs_neg_right (A B : Matrix ι ι ℂ) : hs A (-B) = -hs A B := by
  simp only [hs, Matrix.mul_neg, trace_neg]

lemma hs_neg_left (A B : Matrix ι ι ℂ) : hs (-A) B = -hs A B := by
  simp only [hs, conjTranspose_neg, Matrix.neg_mul, trace_neg]

lemma hs_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) : hs A (c • B) = c * hs A B := by
  simp only [hs, Matrix.mul_smul, trace_smul, smul_eq_mul]

lemma hs_self_re (A : Matrix ι ι ℂ) : (hs A A).re = ∑ x, ∑ y, Complex.normSq (A y x) := by
  simp [hs, trace, Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum]

lemma hs_self_nonneg (A : Matrix ι ι ℂ) : 0 ≤ (hs A A).re := by
  rw [hs_self_re]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _

lemma eq_zero_of_hs_self {A : Matrix ι ι ℂ} (h : (hs A A).re = 0) : A = 0 := by
  rw [hs_self_re] at h
  ext y x
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => Complex.normSq_nonneg (A y x)).1 h x (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg (A y x)).1 h1 y
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.1 h2

/-- `K = [S, ·]` has the adjoint `[S^*, ·]` for the Hilbert--Schmidt pairing. -/
lemma hs_cm (S A B : Matrix ι ι ℂ) : hs A (cm S B) = hs (cm Sᴴ A) B := by
  unfold hs cm
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub]
  have h1 : trace (Aᴴ * (S * B)) = trace (Aᴴ * S * B) := by rw [Matrix.mul_assoc]
  have h2 : trace (Aᴴ * (B * S)) = trace (S * Aᴴ * B) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2]

lemma hs_cm' (S A B : Matrix ι ι ℂ) : hs (cm S A) B = hs A (cm Sᴴ B) := by
  rw [hs_cm, conjTranspose_conjTranspose]

lemma cm_neg (S A : Matrix ι ι ℂ) : cm S (-A) = -cm S A := by
  unfold cm; rw [Matrix.mul_neg, Matrix.neg_mul]; abel

lemma cm_add (S A B : Matrix ι ι ℂ) : cm S (A + B) = cm S A + cm S B := by
  unfold cm; rw [Matrix.mul_add, Matrix.add_mul]; abel

lemma cm_smul (S : Matrix ι ι ℂ) (c : ℂ) (A : Matrix ι ι ℂ) : cm S (c • A) = c • cm S A := by
  unfold cm; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma cm_zero (S : Matrix ι ι ℂ) : cm S 0 = 0 := by
  unfold cm; rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero]

lemma cm_comm {S T : Matrix ι ι ℂ} (h : T * S = S * T) (Z : Matrix ι ι ℂ) :
    cm T (cm S Z) = cm S (cm T Z) := by
  unfold cm
  have h1 : T * (S * Z) = S * (T * Z) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1, h]
  abel

/-- Jacobi identity in the form `K_S K_T - K_T K_S = K_{[S,T]}`. -/
lemma cm_cm_sub (S T Z : Matrix ι ι ℂ) : cm S (cm T Z) - cm T (cm S Z) = cm (S * T - T * S) Z := by
  unfold cm
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-! ### Sectors -/

/-- The component of `A` on which the transfer `Q x - Q y` (initial minus final charge) is `s`. -/
def sector (Q : ι → ℝ) (s : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun y x => if Q x - Q y = s then A y x else 0

/-- The weight `Σ_{Q x - Q y = s} |A_{yx}|²` of the sector `s`. -/
def secWeight (Q : ι → ℝ) (s : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  ∑ x, ∑ y, if Q x - Q y = s then Complex.normSq (A y x) else 0

variable {Q : ι → ℝ}

lemma secWeight_eq (s : ℝ) (A : Matrix ι ι ℂ) :
    secWeight Q s A = (hs (sector Q s A) (sector Q s A)).re := by
  rw [hs_self_re, secWeight]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold sector
  split_ifs <;> simp

lemma sector_sector (s : ℝ) (A : Matrix ι ι ℂ) : sector Q s (sector Q s A) = sector Q s A := by
  ext y x
  unfold sector
  split_ifs <;> rfl

lemma sector_add (s : ℝ) (A B : Matrix ι ι ℂ) :
    sector Q s (A + B) = sector Q s A + sector Q s B := by
  ext y x
  simp only [sector, Matrix.add_apply]
  split_ifs <;> simp

lemma sector_neg (s : ℝ) (A : Matrix ι ι ℂ) : sector Q s (-A) = -sector Q s A := by
  ext y x
  simp only [sector, Matrix.neg_apply]
  split_ifs <;> simp

lemma sector_sub (s : ℝ) (A B : Matrix ι ι ℂ) :
    sector Q s (A - B) = sector Q s A - sector Q s B := by
  rw [sub_eq_add_neg, sector_add, sector_neg, ← sub_eq_add_neg]

lemma sector_smul (s : ℝ) (c : ℂ) (A : Matrix ι ι ℂ) : sector Q s (c • A) = c • sector Q s A := by
  ext y x
  simp only [sector, Matrix.smul_apply]
  split_ifs <;> simp

lemma sector_zero (s : ℝ) : sector Q s (0 : Matrix ι ι ℂ) = 0 := by
  ext y x
  simp [sector]

lemma hs_sector_left (s : ℝ) (A B : Matrix ι ι ℂ) :
    hs (sector Q s A) B = hs A (sector Q s B) := by
  simp only [hs, trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sector]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- `T` changes the charge by `a`: `T_{yz} ≠ 0` only if `Q y = Q z + a`. -/
def Shifts (Q : ι → ℝ) (a : ℝ) (T : Matrix ι ι ℂ) : Prop := ∀ y z, T y z ≠ 0 → Q y = Q z + a

lemma Shifts.conjTranspose {a : ℝ} {T : Matrix ι ι ℂ} (hT : Shifts Q a T) : Shifts Q (-a) Tᴴ := by
  intro y z h
  rw [Matrix.conjTranspose_apply] at h
  have := hT z y (fun h0 => h (by rw [h0, star_zero]))
  linarith

lemma sector_mul_left {a : ℝ} {T : Matrix ι ι ℂ} (hT : Shifts Q a T) {s s' : ℝ} (hs' : s' = s + a)
    (A : Matrix ι ι ℂ) : sector Q s (T * A) = T * sector Q s' A := by
  ext y x
  simp only [sector, Matrix.mul_apply]
  by_cases h : Q x - Q y = s
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : T y z = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [if_pos (by have := hT y z hz; linarith)]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : T y z = 0
    · rw [hz, zero_mul]
    · rw [if_neg (fun h' => h (by have := hT y z hz; linarith)), mul_zero]

lemma sector_mul_right {a : ℝ} {T : Matrix ι ι ℂ} (hT : Shifts Q a T) {s s' : ℝ} (hs' : s' = s + a)
    (A : Matrix ι ι ℂ) : sector Q s (A * T) = sector Q s' A * T := by
  ext y x
  simp only [sector, Matrix.mul_apply]
  by_cases h : Q x - Q y = s
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : T z x = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [if_pos (by have := hT z x hz; linarith)]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : T z x = 0
    · rw [hz, mul_zero]
    · rw [if_neg (fun h' => h (by have := hT z x hz; linarith)), zero_mul]

/-- A commutator with an operator of charge `a` maps the sector `s + a` to the sector `s`. -/
lemma sector_cm {a : ℝ} {T : Matrix ι ι ℂ} (hT : Shifts Q a T) {s s' : ℝ} (hs' : s' = s + a)
    (A : Matrix ι ι ℂ) : sector Q s (cm T A) = cm T (sector Q s' A) := by
  unfold cm
  rw [sector_sub, sector_mul_left hT hs', sector_mul_right hT hs']

/-- On the sector `s` the commutator with the charge is multiplication by `-s`. -/
lemma cm_charge_sector (s : ℝ) (A : Matrix ι ι ℂ) :
    cm (diagonal fun i => (Q i : ℂ)) (sector Q s A) = (-(s : ℂ)) • sector Q s A := by
  ext y x
  simp only [cm, sector, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · have h' : (s : ℂ) = (Q x : ℂ) - (Q y : ℂ) := by rw [← h]; push_cast; ring
    rw [h']; ring
  · simp

/-! ### The ladder step -/

section Step
variable {Sp : Matrix ι ι ℂ}

/-- `K_- K_+ = K_+ K_- + 2(m+1)` on the sector `m+1`. -/
lemma ladder_relation (hSS : Sp * Spᴴ - Spᴴ * Sp = (2 : ℂ) • diagonal fun i => (Q i : ℂ))
    (s : ℝ) (A : Matrix ι ι ℂ) :
    cm Spᴴ (cm Sp (sector Q s A)) =
      cm Sp (cm Spᴴ (sector Q s A)) + ((2 * s : ℝ) : ℂ) • sector Q s A := by
  have h := cm_cm_sub Spᴴ Sp (sector Q s A)
  have e : Spᴴ * Sp - Sp * Spᴴ = (-2 : ℂ) • diagonal fun i => (Q i : ℂ) := by
    rw [← neg_sub, hSS, neg_smul]
  have e2 : cm ((-2 : ℂ) • diagonal fun i => (Q i : ℂ)) (sector Q s A) =
      ((2 * s : ℝ) : ℂ) • sector Q s A := by
    have := cm_charge_sector (Q := Q) s A
    unfold cm at this ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, this, smul_smul]
    congr 1
    push_cast; ring
  rw [e, e2] at h
  rw [← h]; abel

lemma sector_ladder (hS : Shifts Q 1 Sp) (m : ℝ) (A : Matrix ι ι ℂ) :
    sector Q (m + 1) (cm Spᴴ (cm Sp A)) = cm Spᴴ (cm Sp (sector Q (m + 1) A)) := by
  rw [sector_cm hS.conjTranspose (s := m + 1) (s' := m) (by ring),
    sector_cm hS (s := m) (s' := m + 1) rfl]

/-- `K_- K_+` is injective on the sector `m+1` when `m > -1`. -/
lemma ladder_injective (hSS : Sp * Spᴴ - Spᴴ * Sp = (2 : ℂ) • diagonal fun i => (Q i : ℂ))
    {m : ℝ} (hm : -1 < m) {A : Matrix ι ι ℂ}
    (h : cm Spᴴ (cm Sp (sector Q (m + 1) A)) = 0) : sector Q (m + 1) A = 0 := by
  set Z := sector Q (m + 1) A with hZ
  have h1 := ladder_relation hSS (m + 1) A
  rw [← hZ, h] at h1
  have h2 : hs Z (cm Sp (cm Spᴴ Z) + ((2 * (m + 1) : ℝ) : ℂ) • Z) = 0 := by
    rw [← h1]; simp [hs]
  rw [hs_add_right, hs_smul_right, hs_cm, ] at h2
  have h3 := congrArg Complex.re h2
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at h3
  have h4 := hs_self_nonneg (cm Spᴴ Z)
  have h5 := hs_self_nonneg Z
  have h6 : (hs Z Z).re = 0 := by
    have : 0 < 2 * (m + 1) := by linarith
    nlinarith
  exact eq_zero_of_hs_self h6

/-- Every element of the sector `m+1` is `K_- K_+ Z` with `Z` in that sector (`m > -1`). -/
lemma ladder_surjective (hS : Shifts Q 1 Sp)
    (hSS : Sp * Spᴴ - Spᴴ * Sp = (2 : ℂ) • diagonal fun i => (Q i : ℂ))
    {m : ℝ} (hm : -1 < m) (Y : Matrix ι ι ℂ) :
    ∃ Z, sector Q (m + 1) Z = Z ∧ cm Spᴴ (cm Sp Z) = sector Q (m + 1) Y := by
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun Z => cm Spᴴ (cm Sp (sector Q (m + 1) Z)) + (Z - sector Q (m + 1) Z)
      map_add' := fun A B => by
        simp only [sector_add, cm_add]; abel
      map_smul' := fun c A => by
        simp only [sector_smul, cm_smul, RingHom.id_apply, smul_sub, smul_add] }
  have hΦ : ∀ Z, Φ Z = cm Spᴴ (cm Sp (sector Q (m + 1) Z)) + (Z - sector Q (m + 1) Z) :=
    fun _ => rfl
  have hsec : ∀ Z, sector Q (m + 1) (Φ Z) = cm Spᴴ (cm Sp (sector Q (m + 1) Z)) := by
    intro Z
    rw [hΦ, sector_add, sector_ladder hS, sector_sector, sector_sub, sector_sector, sub_self,
      add_zero]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro Z hZ
    have h1 := hsec Z
    rw [hZ, sector_zero] at h1
    have h2 := ladder_injective hSS hm h1.symm
    have h3 := hΦ Z
    rw [hZ, h2] at h3
    rw [cm_zero, cm_zero, sub_zero, zero_add] at h3
    exact h3.symm
  obtain ⟨Z₀, hZ₀⟩ := (LinearMap.injective_iff_surjective.1 hinj) (sector Q (m + 1) Y)
  refine ⟨sector Q (m + 1) Z₀, sector_sector _ _, ?_⟩
  have h1 := hsec Z₀
  rw [hZ₀, sector_sector] at h1
  exact h1.symm

/-- **The ladder step.**  Let `S^+` raise the charge `Q` by one with
`[S^+, S^-] = 2 Q`, let `T^+` preserve `Q` and commute with `S^±`, and let `W` commute with
`S^+ + T^+` and `S^- + T^-`.  Then the weight of the transfer sector `m+1` of `W` is at most the
weight of the sector `m`, for every real `m > -1`. -/
theorem sector_weight_step {Tp W : Matrix ι ι ℂ} (hS : Shifts Q 1 Sp) (hT : Shifts Q 0 Tp)
    (hSS : Sp * Spᴴ - Spᴴ * Sp = (2 : ℂ) • diagonal fun i => (Q i : ℂ))
    (hTS : Tp * Sp = Sp * Tp) (hTS' : Tp * Spᴴ = Spᴴ * Tp)
    (hW : (Sp + Tp) * W = W * (Sp + Tp)) (hW' : (Spᴴ + Tpᴴ) * W = W * (Spᴴ + Tpᴴ))
    {m : ℝ} (hm : -1 < m) :
    secWeight Q (m + 1) W ≤ secWeight Q m W := by
  have hTm : Shifts Q 0 Tpᴴ := by simpa using hT.conjTranspose
  have hSm : Shifts Q (-1) Spᴴ := hS.conjTranspose
  -- commutation of the adjoints
  have hTmSm : Tpᴴ * Spᴴ = Spᴴ * Tpᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hTS]
  have hTmSp : Tpᴴ * Sp = Sp * Tpᴴ := by
    have := congrArg conjTranspose hTS'
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  -- `K_± W = -R_± W`
  have hKp : cm Sp W = -cm Tp W := by
    unfold cm
    rw [Matrix.add_mul, Matrix.mul_add] at hW
    rw [neg_sub, sub_eq_sub_iff_add_eq_add]
    rw [hW]; abel
  have hKm : cm Spᴴ W = -cm Tpᴴ W := by
    unfold cm
    rw [Matrix.add_mul, Matrix.mul_add] at hW'
    rw [neg_sub, sub_eq_sub_iff_add_eq_add]
    rw [hW']; abel
  obtain ⟨Z, hZs, hZ⟩ := ladder_surjective hS hSS hm W
  set X := sector Q m W with hX
  set Y := sector Q (m + 1) W with hY
  set P := -cm Sp (cm Tpᴴ Z) with hP
  -- `P` lies in the sector `m`
  have hPs : sector Q m P = P := by
    rw [hP, sector_neg, sector_cm hS (s := m) (s' := m + 1) rfl,
      sector_cm hTm (s := m + 1) (s' := m + 1) (by ring), hZs]
  -- `R_- Y = -K_- X`
  have hRY : cm Tpᴴ Y = -cm Spᴴ X := by
    rw [hY, ← sector_cm hTm (s := m + 1) (s' := m + 1) (by ring), ← neg_eq_iff_eq_neg, ← sector_neg,
      ← hKm, sector_cm hSm (s := m + 1) (s' := m) (by ring)]
  -- `‖Y‖² = ⟨X, P⟩`
  have c1 : hs Y Y = hs X P := by
    calc hs Y Y = hs W Y := by rw [hY, hs_sector_left, sector_sector]
      _ = hs (cm Sp W) (cm Sp Z) := by rw [← hZ, hs_cm, conjTranspose_conjTranspose]
      _ = -hs W (cm Tpᴴ (cm Sp Z)) := by rw [hKp, hs_neg_left, hs_cm']
      _ = hs W P := by rw [cm_comm hTmSp, hP, hs_neg_right]
      _ = hs X P := by rw [hX, hs_sector_left, hPs]
  -- `‖P‖² = ⟨P, X⟩`
  have c2 : hs P P = hs P X := by
    have e : cm Spᴴ (cm Sp (cm Tpᴴ Z)) = cm Tpᴴ Y := by
      rw [← cm_comm hTmSp, ← cm_comm hTmSm, hZ]
    calc hs P P = hs (cm Sp (cm Tpᴴ Z)) (cm Sp (cm Tpᴴ Z)) := by
          rw [hP, hs_neg_left, hs_neg_right, neg_neg]
      _ = hs (cm Tpᴴ Z) (cm Tpᴴ Y) := by rw [hs_cm', e]
      _ = -hs (cm Tpᴴ Z) (cm Spᴴ X) := by rw [hRY, hs_neg_right]
      _ = hs P X := by rw [← hs_cm', hP, hs_neg_left]
  have h0 := hs_self_nonneg (X - P)
  rw [hs_sub_left, hs_sub_right, hs_sub_right, c2, ← c1] at h0
  simp only [Complex.sub_re, sub_self, sub_zero] at h0
  rw [secWeight_eq, secWeight_eq]
  linarith

end Step

/-- Evenness of the sector weights: if a bijection `π` of the basis reverses the charge and
`W_{πy,πx} = W_{yx}`, then the sectors `s` and `-s` of `W` have the same weight. -/
theorem secWeight_neg {W : Matrix ι ι ℂ} (π : ι ≃ ι) (hπ : ∀ x, Q (π x) = -Q x)
    (hW : ∀ y x, W (π y) (π x) = W y x) (s : ℝ) : secWeight Q (-s) W = secWeight Q s W := by
  unfold secWeight
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hπ, hπ, hW]
  have : (-Q x - -Q y = -s) ↔ (Q x - Q y = s) := by constructor <;> intro h <;> linarith
  simp only [this]

end Kpz.Mixture
