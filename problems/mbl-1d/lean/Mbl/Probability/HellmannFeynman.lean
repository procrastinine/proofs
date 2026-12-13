module

public import Mbl.Probability.Diagonalization
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First derivatives at simple levels

For an affine Hermitian family, a level that is simple at one point has
the usual expectation as its derivative there. The proof assumes only
continuity of the list of levels at that point. Applying a product of
the complementary spectral factors to a fixed vector gives a continuous
local eigenvector, without choosing phases for an eigenbasis.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function Filter
open scoped Topology

namespace Mbl.Probability.HasLevels

open Memory

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Every labelled energy has a normalized eigenstate. -/
theorem state {H : Matrix J J ℂ} {e : J → ℝ} (h : HasLevels H e) (a : J) :
    ∃ p : State H, p.energy = e a := by
  obtain ⟨σ,hσ⟩ := h.permutation
  refine ⟨spectralState h.hermitian (σ.symm a), ?_⟩
  change h.hermitian.eigenvalues _ = _
  rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]

section Complement

variable {H : Matrix J J ℂ} {e : J → ℝ}

private def complement (H : Matrix J J ℂ) (e d : J → ℝ)
    (v : J → ℂ) : List J → (J → ℂ)
  | [] => v
  | b :: l =>
    let z := complement H e d v l
    ((d b : ℂ)⁻¹) • (H *ᵥ z - (e b : ℂ) • z)

private lemma diagonal_action {U : Matrix J J ℂ} (hU : U ∈ unitary (Matrix J J ℂ))
    (hu : coords U H = realDiag e) (b : J) (z : J → ℂ) :
    (star U *ᵥ (H *ᵥ z)) b = (e b : ℂ) * (star U *ᵥ z) b := by
  have h : star U * H = realDiag e * star U := by
    rw [← hu, coords, Matrix.mul_assoc (star U * H), (Unitary.mem_iff.mp hU).2,
      Matrix.mul_one]
  rw [mulVec_mulVec, h, ← mulVec_mulVec, realDiag, mulVec_diagonal]

private lemma complement_zero {U : Matrix J J ℂ} (hU : U ∈ unitary (Matrix J J ℂ))
    (hu : coords U H = realDiag e) (d : J → ℝ) (v : J → ℂ) (l : List J) (b : J)
    (hb : b ∈ l) : (star U *ᵥ complement H e d v l) b = 0 := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    simp only [complement, mulVec_smul, mulVec_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, diagonal_action hU hu]
    rcases List.mem_cons.mp hb with rfl | hh
    · simp
    · simp [ih hh]

private lemma complement_eigen (h : HasLevels H e) (a : J) (d : J → ℝ) (v : J → ℂ) :
    let z := complement H e d v (univ.erase a).toList
    H *ᵥ z = (e a : ℂ) • z := by
  obtain ⟨U,hU,hu⟩ := h
  intro z
  have hi : Injective (star U).mulVec := by
    intro v w hv
    have hh := congrArg U.mulVec hv
    rwa [mulVec_mulVec, mulVec_mulVec, (Unitary.mem_iff.mp hU).2, one_mulVec, one_mulVec] at hh
  apply hi
  ext b
  rw [diagonal_action hU hu, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hba : b = a
  · rw [hba]
  · have hz : (star U *ᵥ z) b = 0 :=
      complement_zero hU hu d v _ b (by simp [hba])
    rw [hz, mul_zero, mul_zero]

omit [DecidableEq J] in
private lemma complement_self (p : State H) (a : J) (ha : p.energy = e a)
    (hs : ∀ b, b ≠ a → e b ≠ e a) (l : List J) (hl : a ∉ l) :
    complement H e (fun b => e a - e b) p.vec l = p.vec := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at hl
    have he : (e a : ℂ) - (e b : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hs b (Ne.symm hl.1)).symm)
    rw [complement, ih hl.2, p.eigen, ha, ← sub_smul, Complex.ofReal_sub,
      inv_smul_smul₀ he]

end Complement

variable {H : ℝ → Matrix J J ℂ} {e : ℝ → J → ℝ} {B : Matrix J J ℂ} {s : ℝ}

omit [DecidableEq J] in
private lemma complement_continuous (hH : ContinuousAt H s)
    (he : ∀ b, ContinuousAt (fun t => e t b) s) (d : J → ℝ) (v : J → ℂ) (l : List J) :
    ContinuousAt (fun t => complement (H t) (e t) d v l) s := by
  induction l with
  | nil => exact continuousAt_const
  | cons b l ih =>
    simp only [complement]
    have hb := he b
    fun_prop

/-- The Hellmann–Feynman formula for a labelled simple eigenvalue, with
no regularity requirement on the choice of eigenvectors. -/
theorem hellmann_feynman (h : ∀ t, HasLevels (H t) (e t))
    (he : ∀ b, ContinuousAt (fun t => e t b) s)
    (hB : ∀ t, H t = H s + ((t - s : ℝ) : ℂ) • B)
    (a : J) (hs : ∀ b, b ≠ a → e s b ≠ e s a)
    (p : State (H s)) (ha : p.energy = e s a) :
    HasDerivAt (fun t => e t a) (elem p.vec B p.vec).re s := by
  let d := fun b => e s a - e s b
  let v (t : ℝ) := complement (H t) (e t) d p.vec (univ.erase a).toList
  have hv (t : ℝ) : H t *ᵥ v t = (e t a : ℂ) • v t := complement_eigen (h t) a d p.vec
  have hv₀ : v s = p.vec := complement_self p a ha hs _ (by simp)
  have hc : ContinuousAt H s := by
    have h' : H = fun t => H s + ((t - s : ℝ) : ℂ) • B := funext hB
    exact h'.symm ▸ (show ContinuousAt (fun t => H s + ((t - s : ℝ) : ℂ) • B) s by fun_prop)
  have hvc : ContinuousAt v s := complement_continuous hc he d p.vec _
  let D := fun t => star p.vec ⬝ᵥ v t
  let N := fun t => elem p.vec B (v t)
  have hD : ContinuousAt D s := by unfold D; fun_prop
  have hN : ContinuousAt N s := by unfold N elem; fun_prop
  have hd : D s = 1 := by unfold D; rw [hv₀, p.unit]
  have hn : N s = elem p.vec B p.vec := by unfold N; rw [hv₀]
  have hne := hD.eventually_ne (show D s ≠ 0 by rw [hd]; exact one_ne_zero)
  have hq := Complex.continuous_re.continuousAt.comp
    (hN.div hD (show D s ≠ 0 by rw [hd]; exact one_ne_zero))
  rw [hasDerivAt_iff_tendsto_slope, ← hn]
  have hr : Tendsto (fun t => (N t / D t).re) (𝓝[≠] s) (𝓝 (N s).re) := by
    simpa only [Function.comp_def, Pi.div_apply, hd, div_one] using
      hq.continuousWithinAt (s := {s}ᶜ) |>.tendsto
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hne]
    with t ht ht'
  change t ≠ s at ht
  have heq : (e t a : ℂ) * D t = (e s a : ℂ) * D t + ((t - s : ℝ) : ℂ) * N t := by
    have h₁ : elem p.vec (H t) (v t) = (e t a : ℂ) * D t := by
      rw [elem, hv, dotProduct_smul, smul_eq_mul]
    have h₂ := p.elem_left (h s).hermitian (v t)
    rw [ha, elem] at h₂
    rw [← h₁, elem, hB t, add_mulVec, dotProduct_add, h₂, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    rfl
  have hts : ((t - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht)
  have hquot : N t / D t = (((e t a - e s a) / (t - s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, div_eq_div_iff ht' hts]
    linear_combination -heq
  rw [hquot, Complex.ofReal_re, slope_def_field]

end Mbl.Probability.HasLevels
