import Kpz.Yangian.Variance

/-!
# An open-chain criterion for invariant bonds

For a fixed spin, the squared norm of the ordered-pair derivative
is affine in the number of sites. Its slope is the squared norm of
a single two-site operator. A zero lower limit per site is therefore
equivalent to the local test in every direction.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker Topology

namespace Kpz.Yangian

section Growth

/-- Vanishing lower limit of the square per site. The extended
nonnegative reals also allow superlinear growth of the square. -/
def Small (F : ℕ → ℝ) : Prop :=
  liminf (fun n : ℕ => ENNReal.ofReal (F n / n)) atTop = 0

variable {F : ℕ → ℝ}

lemma Small.not_linear (hs : Small F) {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, c * n ≤ F n) : c ≤ 0 := by
  have hh : ENNReal.ofReal c ≤ liminf (fun n : ℕ => ENNReal.ofReal (F n / n)) atTop := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [h, eventually_ge_atTop 1] with n hn hp
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr hn)
  rw [hs, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hh
  exact hh

lemma eventually_linear (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ n : ℕ, n * c ≤ F (n+k)) :
    ∀ᶠ m : ℕ in atTop, c/2 * m ≤ F m := by
  filter_upwards [eventually_ge_atTop (2*k)] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ m by omega)
  have hn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  refine le_trans ?_ (h n)
  push_cast
  nlinarith

lemma Small.coeff_zero (hs : Small F) (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n * c ≤ F (n+k)) : c = 0 := by
  have := hs.not_linear (eventually_linear k hc h)
  linarith

lemma small_of_eventually_const {c : ℝ} (h : ∀ᶠ n : ℕ in atTop, F n = c) : Small F := by
  have hh : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr'
      (h.mono fun _ he => congrArg (· / _) he.symm)
  have he := (ENNReal.continuous_ofReal.tendsto 0).comp hh
  rw [ENNReal.ofReal_zero] at he
  exact he.liminf_eq

end Growth

variable {N d : ℕ} [NeZero d] {G : LieAlg N} (V : Rep G (Fin d)) (η : Bond d)

/-- The derivative in the convention with the Hermitian ordered charge. -/
def response (A : One d) (m : ℕ) : ChainOp d m :=
  Complex.I • adM (η.HZ 0 m) (ordered V A m)

def size (A : One d) (m : ℕ) : ℝ := ms (response V η A m)

lemma size_eq_rms (A : One d) (m : ℕ) :
    size V η A m = nrmA (adM (η.HZ 0 m) (ordered V A m)) ^ 2 := by
  rw [size, response, ms_I, ms_nrmA]

variable {V η} {h : Two d} (he : η.h = toCfg h)

include he

lemma Invariant.response_eq (hi : Invariant V h) (v : Fin N → ℝ) (n : ℕ) :
    response V η (V.act v) (n+1) = translateSum (source V h (V.act v)) n := by
  rw [response, HZ_bonds, ad_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum, translateSum]
  exact Finset.sum_congr rfl fun j _ => bond_ordered he hi v j

lemma Invariant.size_affine (hi : Invariant V h) (v : Fin N → ℝ) (n : ℕ) :
    size V η (V.act v) (n+2) = n * ms (defect V h (V.act v)) + ms (source V h (V.act v)) := by
  have hz : ntr (source V h (V.act v)) = 0 := ntr_comm_zero _ _
  rw [size, hi.response_eq he, ms_translate_affine hz]
  rfl

lemma Invariant.small_iff_defect (hi : Invariant V h) (v : Fin N → ℝ) :
    Small (size V η (V.act v)) ↔ defect V h (V.act v) = 0 := by
  constructor
  · intro hs
    apply ms_eq_zero.mp
    apply hs.coeff_zero 2 (ms_nonneg _)
    intro n
    rw [hi.size_affine he]
    exact le_add_of_nonneg_right (ms_nonneg _)
  · intro hd
    apply small_of_eventually_const (c := ms (source V h (V.act v)))
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hi.size_affine he, hd, ms_zero, mul_zero, zero_add]

theorem Invariant.open_criterion (hi : Invariant V h)
    (hV : V.cT ≠ 0) (hn : ∀ z : ℂ, h ≠ z • 1)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    Small (size V η (V.act y)) ↔ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v, Test V h σ (V.act v) := by
  have hh : hᴴ = h := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg hᴴ = toCfg h
    rw [← toCfg_conjTranspose, ← he, η.herm]
  rw [hi.small_iff_defect he, hi.defect_iff hV hh hn hy]

theorem Invariant.linear_failure (hi : Invariant V h)
    {v : Fin N → ℝ} (hd : defect V h (V.act v) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ size V η (V.act v) n := by
  refine ⟨ms (defect V h (V.act v))/2, half_pos (ms_pos hd),
    eventually_linear 2 (ms_nonneg _) fun n => ?_⟩
  rw [hi.size_affine he]
  exact le_add_of_nonneg_right (ms_nonneg _)

end Kpz.Yangian
