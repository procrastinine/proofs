import Kpz.Experiment.WallColour
import Kpz.Experiment.TiltEstimate
import Kpz.Experiment.Hoeffding

/-!
# The tilted two-measurement estimate for the wall state

Third step of the proof of thm:wall (ii).  Let `V` be a unitary on the colour
configurations of `L` sites that conserves the colour counts, `y` the eigenvalues of `q`, `s` the
signs of the wall (`Σ_i s_i = 0`), and `|μ| max|y| ≤ 1/2`.  Writing

`1 + μ s y = exp(F(y) + s μ g(y))`, `g(y) = artanh(μ y)/μ` (`wallG`),
`F(y) = ½ log(1 - μ² y²)` (`wallF`),

the density of the wall state is `L(σ) = exp(Σ_i F(y(σ_i)) + μ 𝒲(σ))`, `𝒲(σ) = Σ_i s_i g(y(σ_i))`
(`WallData.wallL_eq`), with `Σ_i F` conserved.  For the pair `(σ, ρ)` with law
`d^{-L} |⟨ρ|V|σ⟩|²` put `B = (𝒲(σ) - 𝒲(ρ))/2` (`tiltB`) and
`J = ½ Σ_i s_i (y(σ_i) - y(ρ_i))` (`tiltJ`).  Then the hypotheses of the abstract estimate
(`tilt_upper`, `tilt_lower`) hold, with Hoeffding's lemma under the uniform law controlling the
moments of `𝒲` and of `B - J`; the conclusions are `WallData.upper`, `WallData.lower`.
-/
noncomputable section
open Matrix Finset Real
namespace Kpz.Experiment

open Kpz.Rows
open Kpz.Lax

/-! ### One site -/

lemma abs_log_one_add_sub {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |log (1 + x) - x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  have e : (∑ i ∈ range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + log (1 - -x) =
      log (1 + x) - x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, sub_neg_eq_add]
    norm_num
    ring
  rw [e, abs_neg] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  norm_num
  nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (by linarith : (0 : ℝ) ≤ 1 / 2 - |x|)]

/-- `g(y) = artanh(μ y)/μ`. -/
def wallG (μ y : ℝ) : ℝ := (log (1 + μ * y) - log (1 - μ * y)) / (2 * μ)

/-- `F(y) = ½ log(1 - μ² y²)`. -/
def wallF (μ y : ℝ) : ℝ := (log (1 + μ * y) + log (1 - μ * y)) / 2

lemma wallG_sub_le {μ y : ℝ} (hμ : μ ≠ 0) (h : |μ * y| ≤ 1 / 2) :
    |wallG μ y - y| ≤ 2 * μ ^ 2 * |y| ^ 3 := by
  have h1 := abs_log_one_add_sub h
  have h2 := abs_log_one_add_sub (x := -(μ * y)) (by rwa [abs_neg])
  rw [abs_neg] at h2
  have e : wallG μ y - y = ((log (1 + μ * y) - μ * y + (μ * y) ^ 2 / 2) -
      (log (1 + -(μ * y)) - -(μ * y) + (-(μ * y)) ^ 2 / 2)) / (2 * μ) := by
    unfold wallG
    rw [← sub_eq_add_neg]
    field_simp
    ring
  have h3 := abs_sub (log (1 + μ * y) - μ * y + (μ * y) ^ 2 / 2)
    (log (1 + -(μ * y)) - -(μ * y) + (-(μ * y)) ^ 2 / 2)
  have h4 : |2 * μ| = 2 * |μ| := by rw [abs_mul, abs_two]
  have h5 : |μ * y| ^ 3 = |μ| ^ 3 * |y| ^ 3 := by rw [abs_mul, mul_pow]
  have h6 : 2 * μ ^ 2 * |y| ^ 3 * (2 * |μ|) = 4 * (|μ| ^ 3 * |y| ^ 3) := by
    rw [← sq_abs μ]; ring
  rw [e, abs_div, h4, div_le_iff₀ (by positivity), h6, ← h5]
  linarith

lemma wallF_mem {μ y : ℝ} (h : |μ * y| ≤ 1 / 2) :
    -(2 * (μ * y) ^ 2) ≤ wallF μ y ∧ wallF μ y ≤ 0 := by
  have hx := abs_le.1 h
  have h1 := abs_le.1 (abs_log_one_add_sub h)
  have h2 := abs_le.1 (abs_log_one_add_sub (x := -(μ * y)) (by rwa [abs_neg]))
  rw [abs_neg, ← sub_eq_add_neg] at h2
  have h3 : |μ * y| ^ 3 ≤ (μ * y) ^ 2 / 2 := by
    have e : |μ * y| ^ 3 = |μ * y| * (μ * y) ^ 2 := by rw [← sq_abs (μ * y)]; ring
    rw [e]
    nlinarith [sq_nonneg (μ * y), abs_nonneg (μ * y)]
  have h4 := log_le_sub_one_of_pos (x := 1 + μ * y) (by linarith)
  have h5 := log_le_sub_one_of_pos (x := 1 - μ * y) (by linarith)
  unfold wallF
  constructor
  · nlinarith [h1.1, h2.1]
  · linarith

/-- `1 + μ s y = exp(F(y) + s μ g(y))` for `s = ±1`. -/
lemma one_add_eq_exp {μ y s : ℝ} (hμ : μ ≠ 0) (hs : s = 1 ∨ s = -1) (h : |μ * y| ≤ 1 / 2) :
    1 + μ * s * y = exp (wallF μ y + s * μ * wallG μ y) := by
  have hx := abs_le.1 h
  have e : μ * wallG μ y = (log (1 + μ * y) - log (1 - μ * y)) / 2 := by
    unfold wallG; field_simp
  rcases hs with rfl | rfl
  · have e1 : wallF μ y + 1 * μ * wallG μ y = log (1 + μ * y) := by
      unfold wallF; linarith
    rw [e1, exp_log (by linarith)]; ring
  · have e1 : wallF μ y + -1 * μ * wallG μ y = log (1 - μ * y) := by
      unfold wallF; linarith
    rw [e1, exp_log (by linarith)]; ring

lemma sq_le_two_exp (z : ℝ) : z ^ 2 ≤ 2 * (exp z + exp (-z) - 2) := by
  rcases le_total 0 z with h | h
  · have h1 := quadratic_le_exp_of_nonneg h
    have h2 := add_one_le_exp (-z)
    linarith
  · have h1 := quadratic_le_exp_of_nonneg (x := -z) (by linarith)
    have h2 := add_one_le_exp z
    have e : (-z) ^ 2 = z ^ 2 := by ring
    rw [e] at h1
    linarith

lemma exp_abs_le (z : ℝ) : exp |z| ≤ exp z + exp (-z) := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]; linarith [exp_pos (-z)]
  · rw [abs_of_nonpos h]; linarith [exp_pos z]

lemma exp_add_abs_le {u : ℝ} (hu : 0 ≤ u) (a b : ℝ) :
    exp (u * (|a| + |b|)) ≤ ((exp (2 * u * a) + exp (-(2 * u) * a)) +
      (exp (2 * u * b) + exp (-(2 * u) * b))) / 2 := by
  have h1 : exp (u * (|a| + |b|)) = exp (u * |a|) * exp (u * |b|) := by
    rw [← exp_add]; congr 1; ring
  have h2 : ∀ c : ℝ, exp (u * |c|) ^ 2 ≤ exp (2 * u * c) + exp (-(2 * u) * c) := by
    intro c
    have e : exp (u * |c|) ^ 2 = exp |2 * u * c| := by
      rw [sq, ← exp_add, abs_mul, abs_mul, abs_two, abs_of_nonneg hu]; congr 1; ring
    rw [e, show -(2 * u) * c = -(2 * u * c) by ring]
    exact exp_abs_le _
  rw [h1]
  nlinarith [h2 a, h2 b, sq_nonneg (exp (u * |a|) - exp (u * |b|))]

/-! ### Means over pairs of configurations -/

section Pair
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The weights `|⟨y|V|x⟩|²/dim` of the pair `(x, y)`. -/
def pairW (V : Matrix ι ι ℂ) (x : ι × ι) : ℝ := twoWeight V x.1 x.2

lemma pairW_nonneg (V : Matrix ι ι ℂ) (x : ι × ι) : 0 ≤ pairW V x := twoWeight_nonneg V _ _

lemma wmean_pairW (V : Matrix ι ι ℂ) (F : ι × ι → ℝ) :
    wmean (pairW V) F = ∑ x, ∑ y, twoWeight V x y * F (x, y) := by
  unfold wmean pairW
  rw [Fintype.sum_prod_type]

lemma wmean_fst {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (f : ι → ℝ) :
    wmean (pairW V) (fun x => f x.1) = (∑ x, f x) / Fintype.card ι := by
  rw [wmean_pairW, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∑ y, twoWeight V x y * f x = f x / Fintype.card ι := by
    rw [← Finset.sum_mul, twoWeight_col hV]
    ring
  exact e

lemma wmean_snd {V : Matrix ι ι ℂ} (hV : V * Vᴴ = 1) (f : ι → ℝ) :
    wmean (pairW V) (fun x => f x.2) = (∑ x, f x) / Fintype.card ι := by
  rw [wmean_pairW, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∑ y, twoWeight V y x * f x = f x / Fintype.card ι := by
    rw [← Finset.sum_mul, twoWeight_row hV]
    ring
  exact e

lemma wmean_sym {V : Matrix ι ι ℂ} (h₁ : Vᴴ * V = 1) (h₂ : V * Vᴴ = 1) (f : ι → ℝ) :
    wmean (pairW V) (fun x => (f x.1 + f x.2) / 2) = (∑ x, f x) / Fintype.card ι := by
  have e : (fun x : ι × ι => (f x.1 + f x.2) / 2) =
      fun x => (1 / 2 : ℝ) * (f x.1 + f x.2) := by funext x; ring
  rw [e, wmean_const_mul, wmean_add, wmean_fst h₁, wmean_snd h₂]
  ring

lemma wmean_congr_ae {α : Type*} [Fintype α] {p f g : α → ℝ} (h : ∀ x, p x ≠ 0 → f x = g x) :
    wmean p f = wmean p g := by
  unfold wmean
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [h x hx]

end Pair

/-! ### The uniform law on configurations -/

variable {d : ℕ} [NeZero d] {L : ℕ}

/-- Hoeffding's bound for the moment generating function of a signed colour sum. -/
lemma unif_mgf_le {c : Fin d → ℝ} (hc : ∑ a, c a = 0) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ a, |c a| ≤ M) {s : Fin L → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (u : ℝ) :
    (∑ σ : Cfg d L, exp (u * colSum c s σ)) / (d : ℝ) ^ L ≤ exp (u ^ 2 * M ^ 2 * L / 2) := by
  unfold colSum
  rw [mgf_cfg_prod]
  calc ∏ i, ((∑ a, exp (u * s i * c a)) / d)
      ≤ ∏ _i : Fin L, exp (u ^ 2 * M ^ 2 / 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => div_nonneg
          (Finset.sum_nonneg fun _ _ => (exp_pos _).le) (Nat.cast_nonneg _)) fun i _ => ?_
        have h := hoeffding_one hc hM0 hM (u * s i)
        have e : (u * s i) ^ 2 = u ^ 2 := by
          rcases hs i with h' | h' <;> rw [h'] <;> ring
        rwa [e] at h
    _ = exp (u ^ 2 * M ^ 2 * L / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]
        congr 1; ring

/-- The second moment of a signed colour sum under the uniform law. -/
lemma unif_sq_le {c : Fin d → ℝ} (hc : ∑ a, c a = 0) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ a, |c a| ≤ M) {s : Fin L → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : 0 < L) :
    (∑ σ : Cfg d L, colSum c s σ ^ 2) / (d : ℝ) ^ L ≤ 4 * M ^ 2 * L := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hdL : (0 : ℝ) < (d : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr (NeZero.pos d)) L
  set u : ℝ := 1 / (M * Real.sqrt L) with hu
  have hu2 : u ^ 2 * M ^ 2 * L = 1 := by
    rw [hu, div_pow, mul_pow, Real.sq_sqrt hLr.le]
    field_simp
  have hu0 : 0 < u ^ 2 := by
    rw [hu]; positivity
  have hinv : 1 / u ^ 2 = M ^ 2 * L := by
    rw [eq_comm, eq_div_iff hu0.ne']; linarith
  have h1 := unif_mgf_le hc hM0 hM hs u
  have h2 := unif_mgf_le hc hM0 hM hs (-u)
  rw [neg_sq] at h2
  rw [show u ^ 2 * M ^ 2 * L / 2 = 1 / 2 by rw [hu2]] at h1 h2
  have he : exp (1 / 2 : ℝ) ≤ 2 := by
    have h3 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
    have h4 : exp (-(1 / 2 : ℝ)) * exp (1 / 2) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hpt : ∀ σ : Cfg d L, colSum c s σ ^ 2 ≤
      2 / u ^ 2 * (exp (u * colSum c s σ) + exp (-u * colSum c s σ) - 2) := by
    intro σ
    have h3 := sq_le_two_exp (u * colSum c s σ)
    rw [mul_pow, ← neg_mul] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hu0]
    linarith
  have hsum : ∑ σ : Cfg d L, colSum c s σ ^ 2 ≤
      2 / u ^ 2 * ((∑ σ : Cfg d L, exp (u * colSum c s σ)) +
        (∑ σ : Cfg d L, exp (-u * colSum c s σ)) - 2 * (d : ℝ) ^ L) := by
    refine (Finset.sum_le_sum fun σ _ => hpt σ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, card_Cfg]
    ring
  rw [div_le_iff₀ hdL]
  rw [div_le_iff₀ hdL] at h1 h2
  refine hsum.trans ?_
  have h5 : 2 / u ^ 2 = 2 * (M ^ 2 * L) := by rw [← hinv]; ring
  rw [h5]
  have h6 : 0 ≤ 2 * (M ^ 2 * (L : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6,
    mul_le_mul_of_nonneg_left he (mul_nonneg h6 hdL.le)]

/-! ### The wall weights -/

/-- The centred function `g(y_c) - d⁻¹ Σ_{c'} g(y_{c'})` of the colour. -/
def wallGc (μ : ℝ) (y : Fin d → ℝ) (c : Fin d) : ℝ :=
  wallG μ (y c) - (∑ c', wallG μ (y c')) / d

/-- `𝒲(σ) = Σ_i s_i g(y(σ_i))`, written with the centred `g` (the signs sum to zero). -/
def wallW (μ : ℝ) (y : Fin d → ℝ) (s : Fin L → ℝ) (σ : Cfg d L) : ℝ := colSum (wallGc μ y) s σ

/-- `B = (𝒲(σ) - 𝒲(ρ))/2` (eq:two-measurement). -/
def tiltB (μ : ℝ) (y : Fin d → ℝ) (s : Fin L → ℝ) (x : Cfg d L × Cfg d L) : ℝ :=
  (wallW μ y s x.1 - wallW μ y s x.2) / 2

/-- `½ Σ_i s_i (y(σ_i) - y(ρ_i))`, which is the transfer `J` when the total colour is conserved
(proof of thm:wall). -/
def tiltJ (y : Fin d → ℝ) (s : Fin L → ℝ) (x : Cfg d L × Cfg d L) : ℝ :=
  (colSum y s x.1 - colSum y s x.2) / 2

/-- `S = |𝒲(σ)| + |𝒲(ρ)|`. -/
def tiltS (μ : ℝ) (y : Fin d → ℝ) (s : Fin L → ℝ) (x : Cfg d L × Cfg d L) : ℝ :=
  |wallW μ y s x.1| + |wallW μ y s x.2|

/-- The data of the tilted estimate: a unitary `V` conserving the colour counts, eigenvalues `y`
of trace zero bounded by `Y`, a strength `μ ≠ 0` with `|μ| Y ≤ 1/2`, and signs `s` of sum zero. -/
structure WallData (V : Matrix (Cfg d L) (Cfg d L) ℂ) (y : Fin d → ℝ) (Y μ : ℝ)
    (s : Fin L → ℝ) : Prop where
  left : Vᴴ * V = 1
  right : V * Vᴴ = 1
  cons : ∀ (f : Fin d → ℝ) (σ ρ : Cfg d L), twoWeight V σ ρ ≠ 0 →
    ∑ i, f (σ i) = ∑ i, f (ρ i)
  y0 : ∑ c, y c = 0
  Ypos : 0 < Y
  yY : ∀ c, |y c| ≤ Y
  μ0 : μ ≠ 0
  μY : |μ| * Y ≤ 1 / 2
  sgn : ∀ i, s i = 1 ∨ s i = -1
  s0 : ∑ i, s i = 0
  Lpos : 0 < L

namespace WallData
variable {V : Matrix (Cfg d L) (Cfg d L) ℂ} {y : Fin d → ℝ} {Y μ : ℝ} {s : Fin L → ℝ}

lemma small (h : WallData V y Y μ s) (c : Fin d) : |μ * y c| ≤ 1 / 2 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (h.yY c) (abs_nonneg μ)).trans h.μY

lemma μY_sq (h : WallData V y Y μ s) : μ ^ 2 * Y ^ 2 ≤ 1 / 4 := by
  have h1 := h.μY
  have h2 : 0 ≤ |μ| * Y := mul_nonneg (abs_nonneg μ) h.Ypos.le
  have e : μ ^ 2 * Y ^ 2 = (|μ| * Y) ^ 2 := by rw [mul_pow, sq_abs]
  rw [e]
  nlinarith

lemma wallG_sub (h : WallData V y Y μ s) (c : Fin d) :
    |wallG μ (y c) - y c| ≤ 2 * μ ^ 2 * Y ^ 3 := by
  refine (wallG_sub_le h.μ0 (h.small c)).trans ?_
  have h1 : |y c| ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (h.yY c) 3
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma wallGc_sum (_h : WallData V y Y μ s) : ∑ c, wallGc μ y c = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold wallGc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma wallGc_sub (h : WallData V y Y μ s) (c : Fin d) :
    |wallGc μ y c - y c| ≤ 4 * μ ^ 2 * Y ^ 3 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hmean : |(∑ c', wallG μ (y c')) / d| ≤ 2 * μ ^ 2 * Y ^ 3 := by
    have e : ∑ c', wallG μ (y c') = ∑ c', (wallG μ (y c') - y c') := by
      rw [Finset.sum_sub_distrib, h.y0, sub_zero]
    rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c' _ => h.wallG_sub c').trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e : wallGc μ y c - y c = (wallG μ (y c) - y c) - (∑ c', wallG μ (y c')) / d := by
    unfold wallGc; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [h.wallG_sub c]

lemma wallGc_le (h : WallData V y Y μ s) (c : Fin d) : |wallGc μ y c| ≤ 2 * Y := by
  have h1 := h.wallGc_sub c
  have h2 := h.yY c
  have h3 := h.μY_sq
  have h4 : 4 * μ ^ 2 * Y ^ 3 ≤ Y := by
    have e : 4 * μ ^ 2 * Y ^ 3 = 4 * (μ ^ 2 * Y ^ 2) * Y := by ring
    rw [e]
    nlinarith [h.Ypos]
  have h5 : |wallGc μ y c| ≤ |wallGc μ y c - y c| + |y c| := by
    have := abs_add_le (wallGc μ y c - y c) (y c)
    rwa [sub_add_cancel] at this
  linarith

lemma Ke_pos (h : WallData V y Y μ s) : 0 < 4 * μ ^ 2 * Y ^ 3 := by
  have h1 : 0 < μ ^ 2 := by have := h.μ0; positivity
  have h2 := h.Ypos
  positivity

/-- `L(σ) = exp(Σ_i F(y(σ_i)) + μ 𝒲(σ))` (eq:two-measurement). -/
lemma wallL_eq (h : WallData V y Y μ s) (σ : Cfg d L) :
    wallL y μ s σ = exp ((∑ i, wallF μ (y (σ i))) + μ * wallW μ y s σ) := by
  have hW : μ * wallW μ y s σ = ∑ i, s i * μ * wallG μ (y (σ i)) := by
    unfold wallW colSum wallGc
    have e : ∑ i, s i * (wallG μ (y (σ i)) - (∑ c', wallG μ (y c')) / d) =
        (∑ i, s i * wallG μ (y (σ i))) - (∑ i, s i) * ((∑ c', wallG μ (y c')) / d) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h.s0, zero_mul, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hW, ← Finset.sum_add_distrib, exp_sum]
  unfold wallL
  exact Finset.prod_congr rfl fun i _ => one_add_eq_exp h.μ0 (h.sgn i) (h.small (σ i))

lemma F_nonpos (h : WallData V y Y μ s) (σ : Cfg d L) : ∑ i, wallF μ (y (σ i)) ≤ 0 :=
  Finset.sum_nonpos fun i _ => (wallF_mem (h.small (σ i))).2

lemma F_lower (h : WallData V y Y μ s) (σ : Cfg d L) :
    -(2 * L * μ ^ 2 * Y ^ 2) ≤ ∑ i, wallF μ (y (σ i)) := by
  have h1 : ∀ i, -(2 * μ ^ 2 * Y ^ 2) ≤ wallF μ (y (σ i)) := by
    intro i
    refine le_trans ?_ (wallF_mem (h.small (σ i))).1
    have h2 : (μ * y (σ i)) ^ 2 ≤ μ ^ 2 * Y ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
      rw [← sq_abs (y (σ i))]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.yY _) 2
    linarith
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

lemma abs_wallW (h : WallData V y Y μ s) (σ : Cfg d L) : |wallW μ y s σ| ≤ L * (2 * Y) := by
  unfold wallW colSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i, |s i * wallGc μ y (σ i)| ≤ 2 * Y := by
    intro i
    rw [abs_mul]
    have h2 : |s i| = 1 := by rcases h.sgn i with h' | h' <;> rw [h'] <;> simp
    rw [h2, one_mul]
    exact h.wallGc_le _
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  exact h3

lemma wallL_nonneg (h : WallData V y Y μ s) (σ : Cfg d L) : 0 ≤ wallL y μ s σ := by
  rw [h.wallL_eq]; exact (exp_pos _).le

/-- The tilt identity `2μ E[L B] = E[L (e^{-2μB} - 1 + 2μB)]` (eq:two-measurement). -/
lemma tilt (h : WallData V y Y μ s) :
    2 * μ * wmean (pairW V) (fun x => wallL y μ s x.1 * tiltB μ y s x) =
      wmean (pairW V) (fun x => wallL y μ s x.1 *
        (exp (-(2 * μ * tiltB μ y s x)) - 1 + 2 * μ * tiltB μ y s x)) := by
  have key : wmean (pairW V) (fun x => wallL y μ s x.1 * exp (-(2 * μ * tiltB μ y s x))) =
      wmean (pairW V) (fun x => wallL y μ s x.1) := by
    rw [wmean_fst h.left, ← wmean_snd h.right]
    refine wmean_congr_ae fun x hx => ?_
    rw [h.wallL_eq, h.wallL_eq, ← exp_add, h.cons (fun c => wallF μ (y c)) x.1 x.2 hx]
    congr 1
    unfold tiltB
    ring
  have e : (fun x : Cfg d L × Cfg d L => wallL y μ s x.1 *
      (exp (-(2 * μ * tiltB μ y s x)) - 1 + 2 * μ * tiltB μ y s x)) =
      fun x => (wallL y μ s x.1 * exp (-(2 * μ * tiltB μ y s x)) - wallL y μ s x.1) +
        2 * μ * (wallL y μ s x.1 * tiltB μ y s x) := by
    funext x; ring
  rw [e, wmean_add (fun x : Cfg d L × Cfg d L =>
      wallL y μ s x.1 * exp (-(2 * μ * tiltB μ y s x)) - wallL y μ s x.1)
      (fun x => 2 * μ * (wallL y μ s x.1 * tiltB μ y s x)),
    wmean_sub (fun x : Cfg d L × Cfg d L => wallL y μ s x.1 * exp (-(2 * μ * tiltB μ y s x)))
      (fun x => wallL y μ s x.1), key, sub_self, zero_add,
    wmean_const_mul (2 * μ) (fun x : Cfg d L × Cfg d L => wallL y μ s x.1 * tiltB μ y s x)]

lemma wallL_le (h : WallData V y Y μ s) (x : Cfg d L × Cfg d L) :
    wallL y μ s x.1 ≤ exp (|μ| * tiltS μ y s x) := by
  rw [h.wallL_eq]
  apply exp_le_exp.2
  have h1 := h.F_nonpos x.1
  have h2 : μ * wallW μ y s x.1 ≤ |μ| * |wallW μ y s x.1| := by
    rw [← abs_mul]; exact le_abs_self _
  unfold tiltS
  nlinarith [mul_nonneg (abs_nonneg μ) (abs_nonneg (wallW μ y s x.2))]

lemma le_wallL (h : WallData V y Y μ s) (x : Cfg d L × Cfg d L) :
    exp (-(2 * L * μ ^ 2 * Y ^ 2) - |μ| * tiltS μ y s x) ≤ wallL y μ s x.1 := by
  rw [h.wallL_eq]
  apply exp_le_exp.2
  have h1 := h.F_lower x.1
  have h2 : -(|μ| * |wallW μ y s x.1|) ≤ μ * wallW μ y s x.1 := by
    rw [← abs_mul]; exact neg_abs_le _
  unfold tiltS
  nlinarith [mul_nonneg (abs_nonneg μ) (abs_nonneg (wallW μ y s x.2))]

lemma two_abs_tiltB (_h : WallData V y Y μ s) (x : Cfg d L × Cfg d L) :
    2 * |tiltB μ y s x| ≤ tiltS μ y s x := by
  unfold tiltB tiltS
  rw [abs_div, abs_two]
  have := abs_sub (wallW μ y s x.1) (wallW μ y s x.2)
  linarith

lemma abs_tiltB (h : WallData V y Y μ s) (x : Cfg d L × Cfg d L) :
    |tiltB μ y s x| ≤ 2 * L * Y := by
  have h1 := h.two_abs_tiltB x
  have h2 := h.abs_wallW x.1
  have h3 := h.abs_wallW x.2
  unfold tiltS at h1
  linarith

lemma card_cfg_pos : (0 : ℝ) < (d : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr (NeZero.pos d)) L

/-- `E e^{uS} ≤ 2 e^{4u² · 2Y²L}` for `u ≥ 0`. -/
lemma mgf_tiltS (h : WallData V y Y μ s) {u : ℝ} (hu : 0 ≤ u) :
    wmean (pairW V) (fun x => exp (u * tiltS μ y s x)) ≤ 2 * exp (4 * u ^ 2 * (2 * Y ^ 2 * L)) := by
  have hK : (0 : ℝ) < 2 * Y := by linarith [h.Ypos]
  have h1 := unif_mgf_le h.wallGc_sum hK h.wallGc_le h.sgn (2 * u)
  have h2 := unif_mgf_le h.wallGc_sum hK h.wallGc_le h.sgn (-(2 * u))
  rw [neg_sq] at h2
  have he : (2 * u) ^ 2 * (2 * Y) ^ 2 * L / 2 = 4 * u ^ 2 * (2 * Y ^ 2 * L) := by ring
  rw [he] at h1 h2
  refine (wmean_mono (pairW_nonneg V) fun x => exp_add_abs_le hu (wallW μ y s x.1)
    (wallW μ y s x.2)).trans ?_
  rw [wmean_sym h.left h.right
    (fun σ => exp (2 * u * wallW μ y s σ) + exp (-(2 * u) * wallW μ y s σ)),
    Finset.sum_add_distrib, add_div, card_Cfg]
  unfold wallW
  linarith

/-- `E (B - J)² ≤ (8 μ² Y³ √L)²`. -/
lemma tilt_delta (h : WallData V y Y μ s) :
    wmean (pairW V) (fun x => (tiltB μ y s x - tiltJ y s x) ^ 2) ≤
      (8 * μ ^ 2 * Y ^ 3 * Real.sqrt L) ^ 2 := by
  have hc : ∑ c, (wallGc μ y c - y c) = 0 := by
    rw [Finset.sum_sub_distrib, h.wallGc_sum, h.y0, sub_zero]
  have h1 := unif_sq_le hc h.Ke_pos h.wallGc_sub h.sgn h.Lpos
  have hcol : ∀ σ : Cfg d L, colSum (fun c => wallGc μ y c - y c) s σ =
      wallW μ y s σ - colSum y s σ := by
    intro σ
    unfold wallW colSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpt : ∀ x : Cfg d L × Cfg d L, (tiltB μ y s x - tiltJ y s x) ^ 2 ≤
      (colSum (fun c => wallGc μ y c - y c) s x.1 ^ 2 +
        colSum (fun c => wallGc μ y c - y c) s x.2 ^ 2) / 2 := by
    intro x
    rw [hcol, hcol]
    unfold tiltB tiltJ
    nlinarith [sq_nonneg ((wallW μ y s x.1 - colSum y s x.1) +
      (wallW μ y s x.2 - colSum y s x.2))]
  refine (wmean_mono (pairW_nonneg V) hpt).trans ?_
  rw [wmean_sym h.left h.right (fun σ => colSum (fun c => wallGc μ y c - y c) s σ ^ 2), card_Cfg]
  refine h1.trans (le_of_eq ?_)
  rw [show (8 * μ ^ 2 * Y ^ 3 * Real.sqrt L) ^ 2 = 64 * μ ^ 4 * Y ^ 6 * Real.sqrt L ^ 2 by ring,
    Real.sq_sqrt (Nat.cast_nonneg L)]
  ring

/-- `E L² ≤ (e^{4μ²Y²L})²`. -/
lemma tilt_lam (h : WallData V y Y μ s) :
    wmean (pairW V) (fun x => wallL y μ s x.1 ^ 2) ≤ exp (4 * μ ^ 2 * Y ^ 2 * L) ^ 2 := by
  have hK : (0 : ℝ) < 2 * Y := by linarith [h.Ypos]
  have h1 := unif_mgf_le h.wallGc_sum hK h.wallGc_le h.sgn (2 * μ)
  have he : (2 * μ) ^ 2 * (2 * Y) ^ 2 * L / 2 = 4 * μ ^ 2 * Y ^ 2 * L + 4 * μ ^ 2 * Y ^ 2 * L := by
    ring
  rw [he, exp_add, ← sq] at h1
  have hpt : ∀ x : Cfg d L × Cfg d L, wallL y μ s x.1 ^ 2 ≤ exp (2 * μ * wallW μ y s x.1) := by
    intro x
    rw [h.wallL_eq, sq, ← exp_add]
    apply exp_le_exp.2
    linarith [h.F_nonpos x.1]
  refine (wmean_mono (pairW_nonneg V) hpt).trans ?_
  rw [wmean_fst h.left (fun σ => exp (2 * μ * wallW μ y s σ)), card_Cfg]
  exact h1

/-- **Upper bound for the tilted mean** (proof of thm:wall). -/
theorem upper (h : WallData V y Y μ s) {Y₀ κ : ℝ} (hκ : 0 ≤ κ) :
    wmean (pairW V) (fun x => wallL y μ s x.1 * tiltJ y s x) / μ ≤
      exp (2 * |μ| * Y₀) * (Real.sqrt (wmean (pairW V) fun x => tiltJ y s x ^ 2) +
          8 * μ ^ 2 * Y ^ 3 * Real.sqrt L) ^ 2 +
        (2 * L * Y) ^ 2 * (exp (-(κ * Y₀)) * (2 * exp (4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * L)))) +
        exp (4 * μ ^ 2 * Y ^ 2 * L) * (8 * μ ^ 2 * Y ^ 3 * Real.sqrt L) / |μ| :=
  tilt_upper (pairW_nonneg V) h.μ0 (fun x => h.wallL_nonneg x.1) h.tilt h.wallL_le
    h.two_abs_tiltB h.abs_tiltB (fun _ hu => h.mgf_tiltS hu) h.tilt_delta
    (by have := h.Ypos; positivity) h.tilt_lam (exp_pos _).le hκ

/-- **Lower bound for the tilted mean** (proof of thm:wall). -/
theorem lower (h : WallData V y Y μ s) {Y₀ κ : ℝ} (hκ : 0 ≤ κ) :
    exp (-(2 * L * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) *
        ((max (Real.sqrt (wmean (pairW V) fun x => tiltJ y s x ^ 2) -
            8 * μ ^ 2 * Y ^ 3 * Real.sqrt L) 0) ^ 2 -
          (2 * L * Y) ^ 2 * (exp (-(κ * Y₀)) * (2 * exp (4 * κ ^ 2 * (2 * Y ^ 2 * L))))) -
        exp (4 * μ ^ 2 * Y ^ 2 * L) * (8 * μ ^ 2 * Y ^ 3 * Real.sqrt L) / |μ| ≤
      wmean (pairW V) (fun x => wallL y μ s x.1 * tiltJ y s x) / μ :=
  tilt_lower (pairW_nonneg V) h.μ0 (fun x => h.wallL_nonneg x.1) h.tilt h.le_wallL
    h.two_abs_tiltB h.abs_tiltB (fun _ hu => h.mgf_tiltS hu) h.tilt_delta
    (by have := h.Ypos; positivity) h.tilt_lam (exp_pos _).le hκ

end WallData

end Kpz.Experiment
