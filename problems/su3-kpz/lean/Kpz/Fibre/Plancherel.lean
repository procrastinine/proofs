import Kpz.Fibre.Abel
import Kpz.Setting.Support
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The fibre decomposition as a unitary, Plancherel, eq:fiber-ip

Manuscript: sec:fibers.

* `fibEquiv : ℋ₀ ≃ₗᵢ ℓ²(ℤ; 𝒦_f)`, `B ↦ (B^{(j)})_j` (`fibEquiv_apply`), with inverse
  `(f_j) ↦ Σ_j 𝖲^j f_j` (`fibEquiv_symm_apply`): the orthogonal decomposition
  `ℋ₀ = ⊕_n 𝖲^n 𝒦_f` (sec:fibers).  `𝖲` becomes the shift of the index (`fibEquiv_Sh`), i.e.
  multiplication by `e^{ik}` after the Fourier series (`fib_Sh`, `HasFib.shift`).
* `hasSum_Sh_comp`: `B = Σ_n 𝖲^n B^{(n)}` for every `B ∈ ℋ₀`;
  `hasSum_norm_comp_sq`: `‖B‖² = Σ_n ‖B^{(n)}‖²`; `hasSum_inner_comp`: polarized form.
* `fiber_ip` (eq:fiber-ip, at EVERY `k`): if `A`, `B` have fibres `a`, `b` at `k` and
  `Σ_m |⟨A, 𝖲^m B⟩| < ∞`, then `Σ_m e^{-ikm} ⟨A, 𝖲^m B⟩ = ⟨a, b⟩`.
  `fiber_ip_op`: the same with a bounded `M` commuting with `𝖲`:
  `Σ_m e^{-ikm} ⟨A, M 𝖲^m B⟩ = ⟨a, M(k) b⟩`, `M(k) = fibOp M k` (for `M = U_t` this is the
  Fourier series of lem:measures-everywhere); `hasSum_abel`: its Abel means.
  `fiber_ip_local`: local `A, B ∈ ℋ₀` (the series is finite).
* `fiber_anchored` (eq:fiber-anchored, at every `k`), and `inner_Kf_Sh_eq`: for `A ∈ 𝒦_f` the
  coefficient `⟨A, 𝖲^m C⟩` is `⟨A, C^{(-m)}⟩`, the Fourier coefficient of `k ↦ ⟨A, C[k]⟩`.
* `plancherel_local`: `∫_0^{2π} ⟨A[k], B[k]⟩ dk = 2π ⟨A, B⟩` for local `A, B ∈ ℋ₀`;
  `plancherel_norm_local`: `∫_0^{2π} ‖B[k]‖² dk = 2π ‖B‖²`.

The extension to all of `ℋ₀` as an isometry into `L²(𝕋; 𝒦_f)` is in `Kpz/Fibre/L2.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### `ℋ₀` is closed and translation invariant -/

lemma shW_zero_word (n : ℤ) : shW n (0 : Word d) = 0 := by
  refine Finsupp.ext fun x => ?_
  rw [shW_apply]; rfl

lemma Sh_mem_H0 (n : ℤ) {v : Hs d} (hv : v ∈ H0) : Sh n v ∈ H0 := by
  rw [mem_H0] at hv ⊢
  rw [Sh_apply, shW_zero_word, hv]

lemma isClosed_H0 : IsClosed ((H0 : Submodule ℂ (Hs d)) : Set (Hs d)) := by
  have hc : Continuous fun v : Hs d => (v : Word d → ℂ) 0 := by
    have : (fun v : Hs d => (v : Word d → ℂ) 0) = fun v => ⟪ew (0 : Word d), v⟫_ℂ := by
      funext v; rw [inner_ew_left]
    rw [this]; exact continuous_const.inner continuous_id
  exact isClosed_eq hc continuous_const

lemma inner_Sh_left (n : ℤ) (A B : Hs d) : ⟪Sh n A, B⟫_ℂ = ⟪A, Sh (-n) B⟫_ℂ := by
  rw [← (Sh (-n)).inner_map_map, Sh_neg_Sh]

lemma inner_PK_right {A : Hs d} (hA : A ∈ Kf d) (v : Hs d) : ⟪A, PK v⟫_ℂ = ⟪A, v⟫_ℂ := by
  have h0 : ⟪A, v - PK v⟫_ℂ = 0 := by
    refine inner_eq_zero_of _ _ fun w => ?_
    by_cases hw : Anch w
    · right; rw [lp.coeFn_sub, Pi.sub_apply, PK, cproj_apply_pos _ hw, sub_self]
    · left; exact hA w hw
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

/-- For anchored `A`, `⟨A, 𝖲^m C⟩ = ⟨A, C^{(-m)}⟩` (the Fourier coefficients in
eq:fiber-anchored). -/
theorem inner_Kf_Sh_eq {A : Hs d} (hA : A ∈ Kf d) (m : ℤ) (C : Hs d) :
    ⟪A, Sh m C⟫_ℂ = ⟪A, comp (-m) C⟫_ℂ := by
  rw [comp, neg_neg, inner_PK_right hA]

/-! ### The orthogonal decomposition `ℋ₀ = ⊕_n 𝖲^n 𝒦_f` -/

/-- The isometric embedding `𝒦_f → ℋ`, `b ↦ 𝖲^j b`. -/
def VK (j : ℤ) : Kf d →ₗᵢ[ℂ] Hs d := (Sh j).toLinearIsometry.comp (Kf d).subtypeₗᵢ

lemma VK_apply (j : ℤ) (b : Kf d) : VK j b = Sh j (b : Hs d) := rfl

lemma orthogonalFamily_VK : OrthogonalFamily ℂ (fun _ : ℤ => Kf d) (VK (d := d)) :=
  fun _ _ hij a b => inner_Sh_Kf a.2 b.2 hij

/-- `(f_j)_j ↦ Σ_j 𝖲^j f_j`, an isometry `ℓ²(ℤ; 𝒦_f) → ℋ`. -/
def PhiK : lp (fun _ : ℤ => Kf d) 2 →ₗᵢ[ℂ] Hs d := orthogonalFamily_VK.linearIsometry

lemma hasSum_PhiK (f : lp (fun _ : ℤ => Kf d) 2) :
    HasSum (fun j : ℤ => Sh j (f j : Hs d)) (PhiK f) :=
  orthogonalFamily_VK.hasSum_linearIsometry f

lemma comp_PhiK (f : lp (fun _ : ℤ => Kf d) 2) (j : ℤ) : comp j (PhiK f) = f j := by
  have h := (hasSum_PhiK f).mapL ((PK (d := d)).comp (ShL (-j)))
  have e : ∀ i : ℤ, ((PK (d := d)).comp (ShL (-j))) (Sh i (f i : Hs d))
      = if i = j then (f j : Hs d) else 0 := by
    intro i
    show comp j (Sh i (f i : Hs d)) = _
    rw [comp_Sh, comp_of_Kf (f i).2]
    by_cases h : i = j
    · subst h; rw [if_pos (sub_self _), if_pos rfl]
    · rw [if_neg (sub_ne_zero.2 (Ne.symm h)), if_neg h]
  simp only [e] at h
  exact h.unique (hasSum_ite_eq j _)

lemma PhiK_mem_H0 (f : lp (fun _ : ℤ => Kf d) 2) : PhiK f ∈ (H0 : Submodule ℂ (Hs d)) :=
  isClosed_H0.mem_of_tendsto (hasSum_PhiK f)
    (Eventually.of_forall fun _ => Submodule.sum_mem _ fun j _ =>
      Sh_mem_H0 j (Kf_le_H0 (f j).2))

lemma local_mem_range {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    B ∈ Set.range (PhiK (d := d)) := by
  classical
  refine ⟨∑ j ∈ Finset.Ico a (a + n), lp.single 2 j (⟨comp j B, comp_mem j B⟩ : Kf d), ?_⟩
  rw [map_sum]
  conv_rhs => rw [local_decomp hB h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact orthogonalFamily_VK.linearIsometry_apply_single _

/-- Every `B ∈ ℋ₀` is `Σ_j 𝖲^j f_j` for a (unique) `f ∈ ℓ²(ℤ; 𝒦_f)`. -/
theorem exists_PhiK_eq {B : Hs d} (hB : B ∈ H0) : ∃ f, PhiK f = B := by
  have hcl : IsClosed (Set.range (PhiK (d := d))) :=
    (PhiK (d := d)).isometry.isUniformInducing.isComplete_range.isClosed
  exact hcl.mem_of_tendsto (tendsto_EL_box B)
    (Eventually.of_forall fun N => local_mem_range (EL_mem _ B) (EL_mem_H0 _ hB))

/-- **Expansion** `B = Σ_n 𝖲^n B^{(n)}` for every `B ∈ ℋ₀` (sec:fibers). -/
theorem hasSum_Sh_comp {B : Hs d} (hB : B ∈ H0) : HasSum (fun j : ℤ => Sh j (comp j B)) B := by
  obtain ⟨f, rfl⟩ := exists_PhiK_eq hB
  simp only [comp_PhiK]
  exact hasSum_PhiK f

/-- **Parseval, polarized**: `⟨A, B⟩ = Σ_n ⟨A^{(n)}, B^{(n)}⟩` for `A, B ∈ ℋ₀`. -/
theorem hasSum_inner_comp {A B : Hs d} (hA : A ∈ H0) (hB : B ∈ H0) :
    HasSum (fun j : ℤ => ⟪comp j A, comp j B⟫_ℂ) ⟪A, B⟫_ℂ := by
  obtain ⟨f, rfl⟩ := exists_PhiK_eq hA
  obtain ⟨g, rfl⟩ := exists_PhiK_eq hB
  rw [(PhiK (d := d)).inner_map_map]
  simp only [comp_PhiK]
  exact lp.hasSum_inner f g

lemma re_inner_self (v : Hs d) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  have h : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h, Complex.ofReal_re]

/-- **Parseval** `‖B‖² = Σ_n ‖B^{(n)}‖²` for every `B ∈ ℋ₀` (sec:fibers). -/
theorem hasSum_norm_comp_sq {B : Hs d} (hB : B ∈ H0) :
    HasSum (fun j : ℤ => ‖comp j B‖ ^ 2) (‖B‖ ^ 2) := by
  have h := (hasSum_inner_comp hB hB).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, re_inner_self] at h
  exact h

lemma range_PhiK : LinearMap.range (PhiK (d := d)).toLinearMap = H0 := by
  ext B
  constructor
  · rintro ⟨f, rfl⟩; exact PhiK_mem_H0 f
  · intro hB; obtain ⟨f, hf⟩ := exists_PhiK_eq hB; exact ⟨f, hf⟩

/-- **The fibre decomposition as a unitary** `ℋ₀ ≃ ℓ²(ℤ; 𝒦_f)`, `B ↦ (B^{(j)})_j`
(sec:fibers: `ℋ₀ = ⊕_n 𝖲^n 𝒦_f` orthogonally). -/
def fibEquiv : (H0 : Submodule ℂ (Hs d)) ≃ₗᵢ[ℂ] lp (fun _ : ℤ => Kf d) 2 :=
  ((PhiK (d := d)).equivRange.trans (LinearIsometryEquiv.ofEq _ _ range_PhiK)).symm

lemma fibEquiv_symm_apply (f : lp (fun _ : ℤ => Kf d) 2) :
    ((fibEquiv.symm f : (H0 : Submodule ℂ (Hs d))) : Hs d) = PhiK f := rfl

theorem fibEquiv_apply (B : (H0 : Submodule ℂ (Hs d))) (j : ℤ) :
    ((fibEquiv B j : Kf d) : Hs d) = comp j (B : Hs d) := by
  have h : (B : Hs d) = PhiK (fibEquiv B) := by
    rw [← fibEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  conv_rhs => rw [h]
  rw [comp_PhiK]

/-- Under `fibEquiv`, `𝖲^n` is the shift of the index (multiplication by `e^{ikn}` after the
Fourier series, cf. `fib_Sh`). -/
theorem fibEquiv_Sh (n : ℤ) (B : (H0 : Submodule ℂ (Hs d))) (j : ℤ) :
    fibEquiv (⟨Sh n (B : Hs d), Sh_mem_H0 n B.2⟩ : (H0 : Submodule ℂ (Hs d))) j
      = fibEquiv B (j - n) := by
  refine Subtype.ext ?_
  rw [fibEquiv_apply, fibEquiv_apply, comp_Sh]

/-! ### eq:fiber-ip and eq:fiber-anchored at every `k` -/

lemma zk_pow (k r : ℝ) (n : ℕ) : zk k r ^ n = (r : ℂ) ^ n * ph k (-(n : ℤ)) := by
  rw [zk, mul_pow, ← Complex.exp_nat_mul, ph]
  congr 2
  push_cast; ring

/-- **Abel means.**  For `M` commuting with `𝖲` and `0 ≤ r < 1`,
`⟨J_{r,k} A, M J_{r,k} B⟩ = Σ_m r^{|m|} e^{-ikm} ⟨A, M 𝖲^m B⟩` (the Poisson–Abel mean of the
series of eq:fiber-ip). -/
theorem hasSum_abel {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (k : ℝ) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r < 1) (A B : Hs d) :
    HasSum (fun m : ℤ => (r : ℂ) ^ m.natAbs * (ph k (-m) * ⟪A, M (Sh m B)⟫_ℂ))
      ⟪Jz k r A, M (Jz k r B)⟫_ℂ := by
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0]; exact h1
  have e := inner_Jz_abel hM k h0 h1 A B
  have hR := hasSum_inner_Rz_right hζ M A B
  have hL := (hasSum_nat_add_iff' 1).2 (hasSum_inner_Rz_left hζ A (M B))
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => (r : ℂ) ^ m.natAbs * (ph k (-m) * ⟪A, M (Sh m B)⟫_ℂ))
    (m := ⟪A, M (Rz (zk k r) B)⟫_ℂ) (m' := ⟪Rz (zk k r) A, M B⟫_ℂ - ⟪A, M B⟫_ℂ) ?_ ?_
  · rw [e]; convert h using 1; ring
  · convert hR using 1
    funext n
    beta_reduce
    rw [zk_pow, Int.natAbs_natCast]; ring
  · have e0 : ∑ i ∈ Finset.range 1, conj (zk k r ^ i) * ⟪Sh (i : ℤ) A, M B⟫_ℂ = ⟪A, M B⟫_ℂ := by
      simp [Sh_zero]
    rw [e0] at hL
    convert hL using 1
    funext n
    have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    beta_reduce
    rw [hna, zk_pow, map_mul, conj_ph, inner_Sh_left, ← hM, hc, neg_neg, map_pow,
      Complex.conj_ofReal]
    ring

/-- Abel summation of an absolutely summable two-sided series. -/
lemma tendsto_abel (k : ℝ) {c : ℤ → ℂ} (hc : Summable fun m : ℤ => ‖c m‖) :
    Tendsto (fun r : ℝ => ∑' m : ℤ, (r : ℂ) ^ m.natAbs * (ph k (-m) * c m)) (𝓝[<] 1)
      (𝓝 (∑' m : ℤ, ph k (-m) * c m)) := by
  have hcn : ∀ m : ℤ, ‖ph k (-m) * c m‖ = ‖c m‖ := fun m => by rw [norm_mul, norm_ph, one_mul]
  have hcs' : Summable fun m : ℤ => ‖ph k (-m) * c m‖ := by simp only [hcn]; exact hc
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m : ℤ => ‖ph k (-m) * c m‖) hcs' (fun m => ?_) ?_
  · have h1 : Tendsto (fun r : ℝ => (r : ℂ) ^ m.natAbs * (ph k (-m) * c m)) (𝓝 1)
        (𝓝 (((1 : ℝ) : ℂ) ^ m.natAbs * (ph k (-m) * c m))) :=
      ((Complex.continuous_ofReal.pow _).mul continuous_const).tendsto 1
    rw [Complex.ofReal_one, one_pow, one_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [ev_unit] with r hr m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

lemma summable_ph_mul (k : ℝ) {c : ℤ → ℂ} (hc : Summable fun m : ℤ => ‖c m‖) :
    Summable fun m : ℤ => ph k (-m) * c m := by
  have hcn : ∀ m : ℤ, ‖ph k (-m) * c m‖ = ‖c m‖ := fun m => by rw [norm_mul, norm_ph, one_mul]
  have hcs' : Summable fun m : ℤ => ‖ph k (-m) * c m‖ := by simp only [hcn]; exact hc
  exact hcs'.of_norm

/-- The compressions converge when the series of eq:fiber-ip converges absolutely. -/
theorem tendsto_inner_Jz_op {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (k : ℝ) {A B : Hs d}
    (hs : Summable fun m : ℤ => ‖⟪A, M (Sh m B)⟫_ℂ‖) :
    Tendsto (fun r => ⟪Jz k r A, M (Jz k r B)⟫_ℂ) (𝓝[<] 1)
      (𝓝 (∑' m : ℤ, ph k (-m) * ⟪A, M (Sh m B)⟫_ℂ)) := by
  refine (tendsto_abel k hs).congr' ?_
  filter_upwards [ev_unit] with r hr using (hasSum_abel hM k hr.1.le hr.2 A B).tsum_eq

/-- **eq:fiber-ip with an operator, at every `k`**: for a bounded `M` commuting with `𝖲` and
`A`, `B` with fibres `a`, `b` at `k`, if `Σ_m |⟨A, M 𝖲^m B⟩| < ∞` then
`Σ_m e^{-ikm} ⟨A, M 𝖲^m B⟩ = ⟨a, M(k) b⟩` (`M(k) = fibOp M k`; no assumption that `M` is
`Fibred`).  With `M = U_t` this is the Fourier series of lem:measures-everywhere. -/
theorem fiber_ip_op {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) {k : ℝ} {A B : Hs d} {a b : Kf d}
    (hA : HasFib k A (a : Hs d)) (hB : HasFib k B (b : Hs d))
    (hs : Summable fun m : ℤ => ‖⟪A, M (Sh m B)⟫_ℂ‖) :
    HasSum (fun m : ℤ => ph k (-m) * ⟪A, M (Sh m B)⟫_ℂ) ⟪a, fibOp M k b⟫_ℂ := by
  rw [inner_fibOp_of_hasFib hA hB (tendsto_inner_Jz_op hM k hs)]
  exact (summable_ph_mul k hs).hasSum

/-- **eq:fiber-ip at every `k`**: if `A`, `B` have fibres `a`, `b` at `k` and
`Σ_m |⟨A, 𝖲^m B⟩| < ∞`, then `Σ_m e^{-ikm} ⟨A, 𝖲^m B⟩ = ⟨a, b⟩`. -/
theorem fiber_ip {k : ℝ} {A B a b : Hs d} (hA : HasFib k A a) (hB : HasFib k B b)
    (hs : Summable fun m : ℤ => ‖⟪A, Sh m B⟫_ℂ‖) :
    HasSum (fun m : ℤ => ph k (-m) * ⟪A, Sh m B⟫_ℂ) ⟪a, b⟫_ℂ := by
  have h2 := tendsto_inner_Jz_op (M := 1) shComm_one k (A := A) (B := B) hs
  simp only [ContinuousLinearMap.one_apply] at h2
  rw [tendsto_nhds_unique (hA.tendsto_inner hB) h2]
  exact (summable_ph_mul k hs).hasSum

/-- **eq:fiber-anchored at every `k`**: for `A ∈ 𝒦_f` and `C` with fibre `c` at `k`,
`⟨A, c⟩ = Σ_m e^{-ikm} ⟨A, 𝖲^m C⟩` when the series converges absolutely.  (The coefficients are
`⟨A, C^{(-m)}⟩`, `inner_Kf_Sh_eq`; the `L²(𝕋)` form for all `C ∈ ℋ₀` is `fiber_anchored_L2`.) -/
theorem fiber_anchored {k : ℝ} {A C c : Hs d} (hA : A ∈ Kf d) (hC : HasFib k C c)
    (hs : Summable fun m : ℤ => ‖⟪A, Sh m C⟫_ℂ‖) :
    HasSum (fun m : ℤ => ph k (-m) * ⟪A, Sh m C⟫_ℂ) ⟪A, c⟫_ℂ :=
  fiber_ip (hasFib_self k hA) hC hs

/-- For local `A, B ∈ ℋ₀`, `⟨A, 𝖲^m B⟩ = 0` outside a finite set of `m`. -/
lemma inner_Sh_eq_zero_local {a b : ℤ} {n n' : ℕ} {A B : Hs d} (hA : A ∈ HL (Iv a n))
    (hA0 : A ∈ H0) (hB : B ∈ HL (Iv b n')) (hB0 : B ∈ H0) {m : ℤ}
    (hm : m ∉ Finset.Ioo (a - b - n') (a + n - b)) : ⟪A, Sh m B⟫_ℂ = 0 := by
  have h := hasSum_inner_comp hA0 (Sh_mem_H0 m hB0)
  have hz : ∀ j : ℤ, ⟪comp j A, comp j (Sh m B)⟫_ℂ = 0 := by
    intro j
    by_cases hj : j ∈ Iv a n
    · have hj' : j - m ∉ Iv b n' := by
        intro hc
        simp only [Iv, Set.mem_setOf_eq] at hj hc
        refine hm (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
      rw [comp_Sh, comp_eq_zero hB hj', inner_zero_right]
    · rw [comp_eq_zero hA hj, inner_zero_left]
  simp only [hz] at h
  exact h.unique hasSum_zero

/-- **eq:fiber-ip for local vectors** (every `k`; the series is finite). -/
theorem fiber_ip_local (k : ℝ) {a b : ℤ} {n n' : ℕ} {A B : Hs d} (hA : A ∈ HL (Iv a n))
    (hA0 : A ∈ H0) (hB : B ∈ HL (Iv b n')) (hB0 : B ∈ H0) :
    HasSum (fun m : ℤ => ph k (-m) * ⟪A, Sh m B⟫_ℂ) ⟪fib k A, fib k B⟫_ℂ := by
  refine fiber_ip (hasFib_local k hA hA0) (hasFib_local k hB hB0) ?_
  refine summable_of_ne_finset_zero (s := Finset.Ioo (a - b - n') (a + n - b)) fun m hm => ?_
  rw [inner_Sh_eq_zero_local hA hA0 hB hB0 hm, norm_zero]

/-! ### Plancherel for local vectors -/

lemma integral_ph (m : ℤ) :
    ∫ k in (0 : ℝ)..2 * Real.pi, ph k m = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl]
    simp only [ph_zero]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · rw [if_neg hm]
    have hc : ((m : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    have e : (fun k : ℝ => ph k m) = fun k : ℝ => Complex.exp (((m : ℂ) * Complex.I) * k) := by
      funext k; rw [ph]; congr 1; ring
    rw [e, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; push_cast; ring
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

lemma continuous_ph (m : ℤ) : Continuous fun k : ℝ => ph k m := by
  unfold ph; fun_prop

/-- **Plancherel for local vectors, polarized** (sec:fibers):
`∫_0^{2π} ⟨A[k], B[k]⟩ dk = 2π ⟨A, B⟩`. -/
theorem plancherel_local {a b : ℤ} {n n' : ℕ} {A B : Hs d} (hA : A ∈ HL (Iv a n))
    (hA0 : A ∈ H0) (hB : B ∈ HL (Iv b n')) (hB0 : B ∈ H0) :
    ∫ k in (0 : ℝ)..2 * Real.pi, ⟪fib k A, fib k B⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ) * ⟪A, B⟫_ℂ := by
  classical
  set F : Finset ℤ := insert 0 (Finset.Ioo (a - b - n') (a + n - b)) with hF
  have hz : ∀ m : ℤ, m ∉ F → ⟪A, Sh m B⟫_ℂ = 0 := fun m hm =>
    inner_Sh_eq_zero_local hA hA0 hB hB0 fun h => hm (Finset.mem_insert_of_mem h)
  have e : ∀ k : ℝ, ⟪fib k A, fib k B⟫_ℂ = ∑ m ∈ F, ph k (-m) * ⟪A, Sh m B⟫_ℂ := fun k =>
    (fiber_ip_local k hA hA0 hB hB0).unique
      (hasSum_sum_of_ne_finset_zero fun m hm => by rw [hz m hm, mul_zero])
  simp only [e]
  rw [intervalIntegral.integral_finsetSum (s := F)
    (f := fun m k => ph k (-m) * ⟪A, Sh m B⟫_ℂ) fun m _ =>
    ((continuous_ph (-m)).mul continuous_const).intervalIntegrable _ _]
  have e2 : ∀ m ∈ F, ∫ k in (0 : ℝ)..2 * Real.pi, ph k (-m) * ⟪A, Sh m B⟫_ℂ
      = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) * ⟪A, B⟫_ℂ else 0 := by
    intro m _
    rw [intervalIntegral.integral_mul_const, integral_ph]
    by_cases hm : m = 0
    · subst hm; rw [if_pos neg_zero, if_pos rfl, Sh_zero]
    · rw [if_neg (neg_ne_zero.2 hm), if_neg hm, zero_mul]
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' F 0, if_pos (Finset.mem_insert_self _ _)]

/-- **Plancherel for local vectors**: `∫_0^{2π} ‖B[k]‖² dk = 2π ‖B‖²`. -/
theorem plancherel_norm_local {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (hB0 : B ∈ H0) :
    ∫ k in (0 : ℝ)..2 * Real.pi, ‖fib k B‖ ^ 2 = 2 * Real.pi * ‖B‖ ^ 2 := by
  have h := plancherel_local hB hB0 hB hB0
  have e : ∀ v : Hs d, ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [e] at h
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

end Kpz.Fibre
