import Kpz.Profile.ScatterTransferWeights
import Kpz.Profile.ScatterOccupations

/-!
# The last nonvanishing transfer

Applying the same transfer repeatedly to a functional must eventually
give zero because every application removes one unit of occupation
from its source. At the last nonzero power a commutator identity
excludes transfers to the same destination from earlier sources.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}

lemma commute_transfer_power {A X B : Matrix ι ι ℂ} (h : A * X - X * A = B)
    (hc : Commute B A) (m : ℕ) :
    A ^ (m + 1) * X - X * A ^ (m + 1) = ((m : ℂ) + 1) • (A ^ m * B) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    calc
      _ = A * (A ^ (m + 1) * X - X * A ^ (m + 1)) +
          (A * X - X * A) * A ^ (m + 1) := by
        rw [pow_succ' A (m + 1)]
        noncomm_ring
      _ = _ := by
        rw [ih, h, Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_succ',
          (hc.pow_right (m + 1)).eq, Nat.cast_succ, add_smul ((m : ℂ) + 1), one_smul]

variable (R : RectangleModule ι d a s) (p : Transfer d a)
  (F : (ι → ℂ) →ₗ[ℂ] ℂ)

def after (m : ℕ) : (ι → ℂ) →ₗ[ℂ] ℂ := F.comp (R.step p ^ m).mulVecLin

lemma after_apply (m : ℕ) (v : ι → ℂ) : R.after p F m v = F ((R.step p ^ m) *ᵥ v) := rfl

lemma after_start : R.after p F 0 = F := by
  apply LinearMap.ext
  intro v
  rw [after_apply, pow_zero, one_mulVec]

lemma after_next (m : ℕ) (v : ι → ℂ) :
    R.after p F (m + 1) v = R.after p F m (R.step p *ᵥ v) := by
  rw [after_apply, after_apply, pow_succ, ← mulVec_mulVec]

lemma source_change : change p p.src = -1 := by
  have h : p.src ≠ p.dst := fun e => by
    have := p.inside
    rw [e] at this
    exact this.not_ge p.outside
  simp [change, h]

lemma target_change : change p p.dst = 1 := by
  have h : p.dst ≠ p.src := fun e => by
    have := p.outside
    rw [e] at this
    exact p.inside.not_ge this
  simp [change, h]

lemma after_bound (ha : a < d) {m : ℕ} (hm : R.after p F m ≠ 0) : m ≤ s := by
  obtain ⟨L,hL⟩ := R.creation_test hm
  obtain ⟨r,hr⟩ := R.create_eigen p.src L
  have h₁ : R.create L ≠ 0 := fun h => hL (by rw [h, map_zero])
  have h₂ : (R.step p ^ m) *ᵥ R.create L ≠ 0 := fun h => hL (by rw [after_apply, h, map_zero])
  have h₃ := R.occupation_lower ha p.src h₂ (R.power_eigen p p.src hr m)
  rw [source_change] at h₃
  exact_mod_cast (show (m : ℝ) ≤ s by linarith [R.occupation_upper ha.le p.src h₁ hr])

lemma last_transfer (ha : a < d) (hf : F ≠ 0) :
    ∃ m, R.after p F m ≠ 0 ∧ R.after p F (m + 1) = 0 := by
  classical
  let P := fun m => R.after p F m ≠ 0
  have h₀ : P 0 := by unfold P; rwa [R.after_start]
  refine ⟨Nat.findGreatest P s, Nat.findGreatest_spec (Nat.zero_le s) h₀, ?_⟩
  by_contra h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (R.after_bound p F ha h) h

lemma last_kill {m : ℕ} (hm : R.after p F (m + 1) = 0) (l : Fin d)
    (hl : l.val < a) (h : ∀ v, F (R.X l p.src *ᵥ v) = 0) (v : ι → ℂ) :
    R.after p F m (R.X l p.dst *ᵥ v) = 0 := by
  have h₁ : l ≠ p.dst := fun e => by rw [e] at hl; exact hl.not_ge p.outside
  have h₂ : R.step p * R.X l p.src - R.X l p.src * R.step p = R.X l p.dst := by
    rw [step, R.bracket, ite_eq_left rfl, ite_eq_right h₁, sub_zero]
  have h₃ := commute_transfer_power h₂ (R.step_commute ⟨l,p.dst,hl,p.outside⟩ p) m
  have he := congrArg (fun A : Matrix ι ι ℂ => F (A *ᵥ v)) h₃
  rw [sub_mulVec, map_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← after_apply, hm,
    LinearMap.zero_apply, h, sub_zero, smul_mulVec, map_smul, ← mulVec_mulVec, ← after_apply,
    smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by
    rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero m)

end Kpz.Profile.Scatter.RectangleModule
