import Kpz.YangianCorrected.LeadingTrace

/-!
# Separation of two auxiliary spin actions

Commuting with their weighted sum implies commuting with the sum weighted by
the squared rates, because the generators are spanned by their brackets.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Axis
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {q p : Triple A} {u v : ℂ} {D : A}

def rate (q p : Triple A) (u v : ℂ) (a : Axis) := u • q a + v • p a

lemma rate_lie (ht : Apart q p) (u v : ℂ) (a b : Axis) :
    ⁅rate q p u v a,rate q p u v b⁆ =
      u^2 • ⁅q a,q b⁆ + v^2 • ⁅p a,p b⁆ := by
  have ha := ht.mul a b
  have hb := ht.symm.mul a b
  simp only [rate,Ring.lie_def,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_smul,pow_two,smul_sub,ha,hb,mul_comm v u]
  abel

lemma eliminate {x y : A} (hu : u ≠ 0) (hd : u ≠ v)
    (h₁ : Commute D (u • x + v • y)) (h₂ : Commute D (u^2 • x + v^2 • y)) :
    Commute D x := by
  have h := h₂.sub_right (h₁.smul_right v)
  rw [smul_add,smul_smul,smul_smul,pow_two,pow_two,add_sub_add_right_eq_sub,
    ← sub_smul,← sub_mul] at h
  have hn : (u - v) * u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hd) hu
  simpa only [inv_smul_smul₀ hn] using h.smul_right ((u-v)*u)⁻¹

lemma separate_rates (hq : Spin q) (hp : Spin p) (ht : Apart q p)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (h : ∀ i, Commute D (rate q p u v i)) :
    (∀ i, Commute D (q i)) ∧ (∀ i, Commute D (p i)) := by
  have bracket (a b : Axis) : Commute D (u^2 • ⁅q a,q b⁆ + v^2 • ⁅p a,p b⁆) := by
    rw [← rate_lie ht,Ring.lie_def]
    exact ((h a).mul_right (h b)).sub_right ((h b).mul_right (h a))
  have twice (a : A) (ht : Commute D (a+a)) : Commute D a := by
    rw [← two_smul ℂ] at ht
    simpa using ht.smul_right ((2:ℂ)⁻¹)
  have square (i : Axis) : Commute D (u^2 • q i + v^2 • p i) := by
    cases i with
    | h => simpa only [hq.ef,hp.ef] using bracket e f
    | e =>
      apply twice
      simpa only [hq.he,hp.he,two_mul,smul_add,add_add_add_comm] using bracket Axis.h e
    | f =>
      apply twice
      simpa only [hq.fh,hp.fh,two_mul,smul_add,add_add_add_comm] using bracket f Axis.h
  exact ⟨fun i => eliminate hu hd (h i) (square i),
    fun i => eliminate hv hd.symm (by rw [add_comm]; exact h i)
      (by rw [add_comm]; exact square i)⟩


end Kpz.Yangian.Corrected.Fundamental.Braid
