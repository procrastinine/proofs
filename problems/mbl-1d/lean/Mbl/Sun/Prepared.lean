module

public import Mbl.Sun.Blocks
public import Mbl.Memory.Plateau

/-!
# Iterating the spin estimates

An approximation at resolution w is a bounded Lipschitz function of the
Hamiltonian. Its squared error is bounded by c times a, where c is the
total deterministic weight assigned so far, and a is the realized sum
of the single-step errors divided by their weights.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A H U Z : Matrix ι ι ℂ} {W : Matrix (ι × Bool) (ι × Bool) ℂ}
variable {c a r w v b : ℝ}

omit [DecidableEq ι] in
lemma hsSq_symm (A B : Matrix ι ι ℂ) : hsSq (A - B) = hsSq (B - A) := by
  rw [← neg_sub, hsSq, star_neg, neg_mul, mul_neg, neg_neg]
  rfl

private lemma weighted_scalar (x y : ℂ) {c v : ℝ} :
    c * v * normSq (x + y) ≤ (c + v) * (v * normSq x + c * normSq y) := by
  simp only [normSq_apply, add_re, add_im]
  nlinarith only [sq_nonneg (v * x.re - c * y.re), sq_nonneg (v * x.im - c * y.im)]

omit [DecidableEq ι] in
lemma weighted_hsSq (A B : Matrix ι ι ℂ) {c v : ℝ} :
    c * v * hsSq (A + B) ≤ (c + v) * (v * hsSq A + c * hsSq B) := by
  simp only [hsSq_eq_sum, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    weighted_scalar (A i j) (B i j)

omit [DecidableEq ι] in
theorem hsSq_chain {A B C : Matrix ι ι ℂ} (hc : 0 < c) (hv : 0 < v)
    (ha : hsSq (A - B) ≤ c * a) (hb : hsSq (B - C) ≤ b) :
    hsSq (A - C) ≤ (c + v) * (a + b / v) := by
  apply le_of_mul_le_mul_left _ (mul_pos hc hv)
  have hh := weighted_hsSq (A - B) (B - C) (c := c) (v := v)
  rw [sub_add_sub_cancel] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha hv.le)
      (mul_le_mul_of_nonneg_left hb hc.le)) (add_nonneg hc.le hv.le)).trans_eq ?_)
  field_simp

/-- A regular approximation to Z which commutes with the current H. -/
def Prepared (H Z : Matrix ι ι ℂ) (w c a : ℝ) : Prop :=
  ∃ (U : Matrix ι ι ℂ) (E : ι → ℝ) (f : ℝ → ℝ),
    U ∈ unitary (Matrix ι ι ℂ) ∧ coords U H = realDiag E ∧
    Regular w f ∧ hsSq (Z - dress U (f ∘ E)) ≤ c * a

theorem Prepared.conserved (hp : Prepared H Z w c a) :
    ∃ Q : Matrix ι ι ℂ, Commute H Q ∧ hsSq (Z - Q) ≤ c * a := by
  obtain ⟨U,E,f,hU,hE,_,h⟩ := hp
  exact ⟨_, dress_commutes hU hE _, h⟩

theorem Prepared.memory [Nonempty ι] (hp : Prepared H Z w c a)
    (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) :
    (∀ t, 1 - corr H Z t ≤ 2 * (c * a)) ∧ 1 - plateau hH Z ≤ c * a := by
  obtain ⟨Q, hQ, h⟩ := hp.conserved
  exact ⟨fun t => (corr_deficit_le_hsSq hH hZ hZZ hQ t).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)),
    (sign_plateau_deficit_le hH hZ hZZ hQ).trans h⟩

/-- Expected cost for this resolution and arbitrary coupling W. -/
def price (ρ w : ℝ) (W : Matrix (ι × Bool) (ι × Bool) ℂ) : ℝ :=
  4 * Real.pi * ρ / w * hsSq W + 4 * Fintype.card (ι × Bool) * (ρ * w)

variable [Nonempty ι] {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ}

variable {D : Bool → Matrix ι ι ℂ}

omit [Nonempty ι] in
theorem Prepared.mono (hp : Prepared H Z w c a) (hc : 0 ≤ c) (hab : a ≤ b) :
    Prepared H Z w c b := by
  obtain ⟨U,E,f,hU,hE,hf,hs⟩ := hp
  exact ⟨U,E,f,hU,hE,hf,hs.trans (mul_le_mul_of_nonneg_left hab hc)⟩

/-- Start tracking the newly added spin, over an arbitrary seed. -/
theorem prepare_split (hH : ∀ s, (D s).IsHermitian) (hW : Reverses W)
    (hμ : BoundedDensity μ ρ) (hw : 0 < w) (hv : 0 < v) :
    ∃ g : ℝ → ℝ, (∀ h, 0 ≤ g h) ∧ Integrable g μ ∧
      (∫ h, g h ∂μ) ≤ price ρ w W / v ∧
      ∀ h, Prepared (join D W h) (spin ι) w v (g h) := by
  let U : Bool → Matrix ι ι ℂ := fun s => (hH s).eigenvectorUnitary
  have hU : ∀ s, U s ∈ unitary (Matrix ι ι ℂ) := fun s => (hH s).eigenvectorUnitary.property
  let P := couple (block_hermitian hH) (block_unitary hU)
    (block_spectral (fun s => coords_spectral (hH s))) (block_spin hU) hW
  obtain ⟨hi, hm⟩ := P.error_average hμ hw
  refine ⟨fun h => P.error w h / v, fun h => div_nonneg (P.error_nonneg w h) hv.le,
    hi.div_const _, ?_, fun h => ?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hm hv.le
  have hb (i : ι × Bool) : |P.σ i| ≤ 1 := by
    rcases P.slopes i with he|he <;> simp [he]
  have hl (i j : ι × Bool) (he : P.σ i = P.σ j) :
      |P.σ i - P.σ j| ≤ 2 / w * |P.d i - P.d j| := by
    rw [he, sub_self, abs_zero]
    positivity
  refine ⟨P.basisAt h, P.energyAt h, P.next w P.σ h, P.basisAt_mem h,
    P.energyAt_eq h, P.next_regular hw hb h, ?_⟩
  rw [mul_div_cancel₀ _ hv.ne', hsSq_symm, ← block_spin hU]
  exact P.change hw hb hl h


/-- Keep tracking an old spin, with the same estimate for each later
step. The new coupling may depend on the entire previous history. -/
theorem Prepared.average {d : Bool → ℝ} (hp : ∀ s, Prepared (D s) Z r c (d s)) (hc : 0 < c)
    (hH : ∀ s, (D s).IsHermitian) (hW : Reverses W) (hμ : BoundedDensity μ ρ)
    (hw : 0 < w) (hle : w ≤ r) (hv : 0 < v) :
    ∃ g : ℝ → ℝ, (∀ h, 0 ≤ g h) ∧ Integrable g μ ∧
      (∫ h, g h ∂μ) ≤ price ρ w W / v ∧
      ∀ h, Prepared (join D W h) (extend Z) w (c + v) ((d false + d true) / 2 + g h) := by
  unfold Prepared at hp
  choose U E f hU hE hf hs using hp
  let P := couple (block_hermitian hH) (block_unitary hU) (block_spectral hE) (block_spin hU) hW
  obtain ⟨hi, hm⟩ := P.error_average hμ hw
  refine ⟨fun h => P.error w h / v, fun h => div_nonneg (P.error_nonneg w h) hv.le,
    hi.div_const _, ?_, fun h => ?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hm hv.le
  let b : ι × Bool → ℝ := fun i => f i.2 (E i.2 i.1)
  have hb (i : ι × Bool) : |b i| ≤ 1 := (hf i.2).bound _
  have hl (i j : ι × Bool) (he : P.σ i = P.σ j) :
      |b i - b j| ≤ 2 / w * |P.d i - P.d j| := by
    change polarity i.2 = polarity j.2 at he
    have h : i.2 = j.2 := by
      cases hi : i.2 <;> cases hj : j.2 <;> try rfl
      all_goals norm_num [hi, hj, polarity] at he
    change |f i.2 (E i.2 i.1) - f j.2 (E j.2 j.1)| ≤ 2 / w * |E i.2 i.1 - E j.2 j.1|
    rw [h]
    exact ((hf j.2).mono hw hle).lip _ _
  refine ⟨P.basisAt h, P.energyAt h, P.next w b h, P.basisAt_mem h, P.energyAt_eq h,
    P.next_regular hw hb h, ?_⟩
  apply hsSq_chain (B := dress P.U b) hc hv
  · change hsSq (extend Z - dress (blockDiagonal U) (fun i => (f i.2 ∘ E i.2) i.1)) ≤ _
    rw [block_error Z U (fun s => f s ∘ E s)]
    linarith only [hs false, hs true]
  · rw [hsSq_symm]
    exact P.change hw hb hl h

theorem Prepared.merge (hp : ∀ s, Prepared (D s) Z r c a) (hc : 0 < c)
    (hH : ∀ s, (D s).IsHermitian) (hW : Reverses W) (hμ : BoundedDensity μ ρ)
    (hw : 0 < w) (hle : w ≤ r) (hv : 0 < v) :
    ∃ g : ℝ → ℝ, (∀ h, 0 ≤ g h) ∧ Integrable g μ ∧
      (∫ h, g h ∂μ) ≤ price ρ w W / v ∧
      ∀ h, Prepared (join D W h) (extend Z) w (c + v) (a + g h) := by
  simpa only [show (a+a)/2 = a by ring] using
    Prepared.average (d := fun _ => a) hp hc hH hW hμ hw hle hv

/-- Start tracking the newly added spin, over an arbitrary seed. -/
theorem prepare_first (hH : H.IsHermitian) (hW : Reverses W)
    (hμ : BoundedDensity μ ρ) (hw : 0 < w) (hv : 0 < v) :
    ∃ g : ℝ → ℝ, (∀ h, 0 ≤ g h) ∧ Integrable g μ ∧
      (∫ h, g h ∂μ) ≤ price ρ w W / v ∧
      ∀ h, Prepared (grow H W h) (spin ι) w v (g h) := by
  simpa only [join_same] using
    prepare_split (D := fun _ => H) (fun _ => hH) hW hμ hw hv

/-- Keep tracking an old spin, with the same estimate for each later
step. The new coupling may depend on the entire previous history. -/
theorem Prepared.grow (hp : Prepared H Z r c a) (hc : 0 < c)
    (hH : H.IsHermitian) (hW : Reverses W) (hμ : BoundedDensity μ ρ)
    (hw : 0 < w) (hle : w ≤ r) (hv : 0 < v) :
    ∃ g : ℝ → ℝ, (∀ h, 0 ≤ g h) ∧ Integrable g μ ∧
      (∫ h, g h ∂μ) ≤ price ρ w W / v ∧
      ∀ h, Prepared (Mbl.Sun.grow H W h) (extend Z) w (c + v) (a + g h) := by
  simpa only [join_same] using
    Prepared.merge (D := fun _ => H) (fun _ => hp) hc (fun _ => hH) hW hμ hw hle hv

end Mbl.Sun
