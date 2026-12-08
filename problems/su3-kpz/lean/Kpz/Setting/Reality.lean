import Kpz.Setting.SwapCharge
import Kpz.Rows.Reality

/-!
# Reality of the charge correlations (lem:symmetries, `c_t(x) ∈ ℝ`)

The manuscript's proof (`\overline{τ(AB)} = τ(B^*A^*) = τ(AB)` for Hermitian `A`, `B`) uses that
`τ_t(q_0)` is Hermitian.  On `ℋ` this reads: the closed real subspace `Hset` of Hermitian
vectors (`Y_w = ω^{hc w} \overline{Y_{w^†}}`, the coefficient form of `Y^* = Y`) is invariant
under `U_t` (`U_mem_Hset`), and the inner product of two Hermitian vectors is real
(`inner_conj_of_Hset`).  Invariance: `iK` maps Hermitian local vectors to Hermitian local
vectors (`I_Kfun_mem_Hset`), so every partial sum of the exponential series is Hermitian
(`AnalyticGen.U_mem_of_invariant`).

* `corr_real`: `⟨q_x, U_t q_0⟩` is real;
* `ct_eq`: `c_t(x) = ⟨q_x, U_t q_0⟩/χ` as complex numbers (the definition `ct` takes the real
  part).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.Rows

/-! ### Invariant closed real cones of an analytic generator -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {K : D →ₗ[ℂ] D} {t₀ : ℝ}

lemma pow_mem_of_invariant {S : Set E}
    (hK : ∀ x : D, (x : E) ∈ S → Complex.I • ((K x : D) : E) ∈ S) :
    ∀ (n : ℕ) (x : D), (x : E) ∈ S → Complex.I ^ n • (((K ^ n) x : D) : E) ∈ S := by
  intro n
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    have h1 := ih (Complex.I • K x) (hK x hx)
    rw [map_smul, Submodule.coe_smul, smul_smul, ← pow_succ, ← pow_succ_apply'] at h1
    exact h1

/-- A closed set that is stable under sums and real multiples, in which the vectors of `D` are
dense, and that `iK` preserves on `D`, is invariant under the group `U t`. -/
theorem AnalyticGen.U_mem_of_invariant (h : AnalyticGen D K t₀) {S : Set E} (hcl : IsClosed S)
    (h0 : (0 : E) ∈ S) (hadd : ∀ x y, x ∈ S → y ∈ S → x + y ∈ S)
    (hsm : ∀ (c : ℝ) (x : E), x ∈ S → (c : ℂ) • x ∈ S)
    (hK : ∀ x : D, (x : E) ∈ S → Complex.I • ((K x : D) : E) ∈ S)
    (hdense : ∀ y ∈ S, ∃ x : ℕ → D, (∀ n, (x n : E) ∈ S) ∧
      Tendsto (fun n => (x n : E)) atTop (𝓝 y))
    (t : ℝ) : ∀ y ∈ S, h.U t y ∈ S := by
  have hD : ∀ a : ℝ, |a| < t₀ / 2 → ∀ x : D, (x : E) ∈ S → h.U a (x : E) ∈ S := by
    intro a ha x hx
    have hs := (h.U_hasSum x ha).tendsto_sum_nat
    refine hcl.mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
    refine Finset.sum_induction _ (fun z => z ∈ S) hadd h0 (fun n _ => ?_)
    have e : ec a n = ((a ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ n := by
      unfold ec; push_cast; rw [mul_pow]; ring
    rw [e, ← smul_smul]
    exact hsm _ _ (pow_mem_of_invariant hK n x hx)
  refine local_induction (half_pos h.pos) (P := fun t => ∀ y ∈ S, h.U t y ∈ S)
    (fun a ha y hy => ?_) (fun a b ha hb y hy => by rw [h.U_add_apply]; exact ha _ (hb y hy)) t
  obtain ⟨x, hx, hlim⟩ := hdense y hy
  exact hcl.mem_of_tendsto (((h.U a).continuous.tendsto y).comp hlim)
    (Eventually.of_forall fun n => hD a ha (x n) (hx n))

end General

/-! ### Hermitian vectors of `ℋ` -/

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The Hermitian vectors of `ℋ`: `Y^* = Y` in coefficients,
`Y_w = ω^{hc w} \overline{Y_{w^†}}` (`cf_conjTranspose`). -/
def Hset : Set (Hs d) :=
  {Y | ∀ w, (Y : Word d → ℂ) w = om d ^ hc w * star ((Y : Word d → ℂ) (wadj w))}

lemma isClosed_Hset : IsClosed (Hset (d := d)) := by
  have : Hset (d := d) = ⋂ w, {Y : Hs d |
      (Y : Word d → ℂ) w = om d ^ hc w * star ((Y : Word d → ℂ) (wadj w))} := by
    ext Y; simp [Hset]
  rw [this]
  exact isClosed_iInter fun w =>
    isClosed_eq (continuous_coef w) (continuous_const.mul (continuous_coef _).star)

lemma zero_mem_Hset : (0 : Hs d) ∈ Hset := fun w => by simp

lemma add_mem_Hset {X Y : Hs d} (hX : X ∈ Hset) (hY : Y ∈ Hset) : X + Y ∈ Hset := fun w => by
  rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, star_add, mul_add, ← hX w, ← hY w]

lemma smul_mem_Hset (c : ℝ) {Y : Hs d} (hY : Y ∈ Hset) : (c : ℂ) • Y ∈ Hset := fun w => by
  have hc' : star ((c : ℂ)) = (c : ℂ) := Complex.conj_ofReal c
  rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', hc',
    mul_left_comm, ← hY w]

lemma toMat_hermitian {Y : Hs d} (hY : Y ∈ Hset) (a : ℤ) (r : ℕ) :
    (toMat a r Y)ᴴ = toMat a r Y := by
  refine ext_cf fun v => ?_
  rw [cf_conjTranspose, cf_toMat, cf_toMat, wd_comp _ ladj_zero, ← sum_wd _ hcL_zero a v]
  exact (hY (wd a v)).symm

lemma emb_mem_Hset {a : ℤ} {r : ℕ} {M : Matrix (Cfg d r) (Cfg d r) ℂ} (hM : Mᴴ = M) :
    emb a r M ∈ Hset := by
  intro w
  by_cases hw : SuppIn (Iv a r) w
  · rw [← wd_rst hw]
    have h := cf_conjTranspose (rst a r w) M
    rw [hM] at h
    rw [emb_apply_wd, h, ← emb_apply_wd a M (ladj ∘ rst a r w), wd_comp _ ladj_zero,
      ← sum_wd _ hcL_zero a (rst a r w)]
    rfl
  · rw [emb_apply_out a M hw, emb_apply_out a M (mt suppIn_wadj.1 hw)]; simp

lemma EL_mem_Hset {Y : Hs d} (hY : Y ∈ Hset) (Λ : Set ℤ) : EL Λ Y ∈ Hset := by
  intro w
  by_cases hw : SuppIn Λ w
  · rw [EL, cproj_apply_pos _ hw, cproj_apply_pos _ (suppIn_wadj.2 hw)]; exact hY w
  · rw [EL, cproj_apply_neg _ hw, cproj_apply_neg _ (mt suppIn_wadj.1 hw)]; simp

lemma exists_seq_Hset {y : Hs d} (hy : y ∈ Hset) :
    ∃ x : ℕ → Loc d, (∀ n, ((x n : Loc d) : Hs d) ∈ Hset) ∧
      Tendsto (fun n => ((x n : Loc d) : Hs d)) atTop (𝓝 y) :=
  ⟨fun N => ⟨EL (Iv (-(N : ℤ)) (2 * N + 1)) y, mem_Loc_of_mem (EL_mem _ y)⟩,
    fun N => EL_mem_Hset hy _, tendsto_EL_box y⟩

lemma wadj_wadj (w : Word d) : wadj (wadj w) = w := by
  refine Finsupp.ext fun x => ?_
  simp [wadj, ladj]

/-- The letterwise adjoint as a permutation of words. -/
def wadjE : Word d ≃ Word d := ⟨wadj, wadj, wadj_wadj, wadj_wadj⟩

/-- The inner product of two Hermitian vectors is real (`\overline{τ(AB)} = τ(AB)`). -/
theorem inner_conj_of_Hset {A B : Hs d} (hA : A ∈ Hset) (hB : B ∈ Hset) :
    conj ⟪A, B⟫_ℂ = ⟪A, B⟫_ℂ := by
  have e : ⟪A, B⟫_ℂ = ∑' w : Word d, conj ((A : Word d → ℂ) w) * (B : Word d → ℂ) w := by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun w => ?_; simp [mul_comm]
  have key : ∀ o a b : ℂ, star o * o = 1 →
      star (star (o * star a) * (o * star b)) = star a * b := by
    intro o a b ho
    rw [star_mul', star_star, star_mul', star_star]
    linear_combination (star a * b) * ho
  have h1 : conj (∑' w : Word d, conj ((A : Word d → ℂ) w) * (B : Word d → ℂ) w)
      = ∑' w : Word d, conj ((A : Word d → ℂ) (wadj w)) * (B : Word d → ℂ) (wadj w) := by
    rw [starRingEnd_apply, tsum_star]
    refine tsum_congr fun w => ?_
    simp only [starRingEnd_apply]
    rw [hA w, hB w]
    exact key _ _ _ (star_om_pow_mul _)
  rw [e, h1]
  exact (wadjE (d := d)).tsum_eq
    (fun w => conj ((A : Word d → ℂ) w) * (B : Word d → ℂ) w)

/-! ### The charge correlations are real -/

lemma qv_mem_Hset (hqH : qᴴ = q) (x : ℤ) : qv q x ∈ Hset := by
  unfold qv; exact emb_mem_Hset (by rw [conjTranspose_loc, hqH])

end Kpz.Setting
