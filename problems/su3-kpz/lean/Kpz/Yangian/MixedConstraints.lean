import Kpz.Yangian.MixedFar

/-!
# Three exact equations on the error of an exchange

A matrix commuting with the auxiliary spin produces an invariant error.
Cyclicity on the three factors makes its trace zero. The two products
have the same squared singular value, so the two errors satisfy a linear
relation even when the auxiliary matrix is singular.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

open Filter Topology
open scoped Matrix.Norms.Operator

structure Constraints (T : I → Mat α) (U W C H : Mat α) : Prop where
  symmetry : ∀ a, Commute C (T a)
  trace_zero : trace C = 0
  unit : H * U + Wᴴ * C = 0

omit [DecidableEq α] in
lemma Constraints.limit {T : I → Mat α} {U W C H : ℕ → Mat α} {u w c h : Mat α}
    (he : ∀ n, Constraints T (U n) (W n) (C n) (H n))
    (hu : Tendsto U atTop (𝓝 u)) (hw : Tendsto W atTop (𝓝 w))
    (hc : Tendsto C atTop (𝓝 c)) (hh : Tendsto H atTop (𝓝 h)) :
    Constraints T u w c h where
  symmetry a := tendsto_nhds_unique ((hc.mul_const (T a)).congr'
    (.of_forall fun n => ((he n).symmetry a).eq)) (hc.const_mul (T a))
  trace_zero := by
    have htr : Continuous (fun X : Mat α => trace X) := continuous_id.matrix_trace
    exact tendsto_nhds_unique (((htr.tendsto c).comp hc).congr'
      (.of_forall fun n => (he n).trace_zero)) tendsto_const_nhds
  unit := by
    have hv : Tendsto (fun n => (W n)ᴴ) atTop (𝓝 wᴴ) := hw.star
    exact tendsto_nhds_unique (((hh.mul hu).add (hv.mul hc)).congr'
      (.of_forall fun n => (he n).unit)) tendsto_const_nhds

lemma constraints_mul {U W C H : Mat α} {M : Mat α} {T : I → Mat α}
    (hm : ∀ a, Commute M (T a)) (hu : ∀ a, Commute U (T a)) (hw : ∀ a, Commute W (T a))
    (he : C = M * U - W * M) (hg : H = M * Uᴴ - Wᴴ * M)
    (ht : trace (M * U) = trace (W * M)) (hz : ∃ r : ℂ, Uᴴ * U = r • 1 ∧ Wᴴ * W = r • 1) :
    Constraints T U W C H where
  symmetry a := he.symm ▸ (((hm a).mul_left (hu a)).sub_left ((hw a).mul_left (hm a)))
  trace_zero := by rw [he,trace_sub,ht,sub_self]
  unit := by
    obtain ⟨r,hr,hr'⟩ := hz
    rw [he,hg,sub_mul,mul_sub,mul_assoc M,hr,mul_smul_comm,mul_one,
      ← mul_assoc Wᴴ W,hr',smul_mul_assoc,one_mul,mul_assoc]
    abel

lemma crossed_unit {X Y : Mat α} {r s : ℂ}
    (hx : Xᴴ * X = r • 1) (hy : Yᴴ * Y = s • 1) :
    (X*Y)ᴴ * (X*Y) = (r*s) • 1 := by
  rw [conjTranspose_mul,mul_assoc,← mul_assoc Xᴴ,hx,smul_mul_assoc,one_mul,
    mul_smul_comm,hy,smul_smul]

lemma product_unit {X Y : Mat α} (hx : ∃ r : ℂ, Xᴴ * X = r • 1)
    (hy : ∃ s : ℂ, Yᴴ * Y = s • 1) :
    ∃ r : ℂ, (X*Y)ᴴ * (X*Y) = r • 1 ∧ (Y*X)ᴴ * (Y*X) = r • 1 := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  exact ⟨r*s,crossed_unit hr hs, by rw [mul_comm r s]; exact crossed_unit hs hr⟩

lemma scale_unit (c : ℂ) {X : Mat α} (hx : ∃ r : ℂ, Xᴴ * X = r • 1) :
    ∃ r : ℂ, (c • X)ᴴ * (c • X) = r • 1 := by
  obtain ⟨r,hr⟩ := hx
  exact ⟨star c * c * r,by
    rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,hr,smul_smul,smul_smul]⟩

lemma trace_scaled_left (M : PairM α β) (A : PairM α γ) (B : PairM β γ) (c : ℂ) :
    trace (firstTwo α β γ M * ((c • left α β γ A) * right α β γ B)) =
    trace (right α β γ B * (c • left α β γ A) * firstTwo α β γ M) := by
  rw [smul_mul_assoc,mul_smul_comm,trace_smul,mul_smul_comm,smul_mul_assoc,trace_smul,triangle]

lemma trace_scaled_right (M : PairM α β) (A : PairM α γ) (B : PairM β γ) (c : ℂ) :
    trace (firstTwo α β γ M * (left α β γ A * (c • right α β γ B))) =
    trace ((c • right α β γ B) * left α β γ A * firstTwo α β γ M) := by
  rw [mul_smul_comm,mul_smul_comm,trace_smul,smul_mul_assoc,smul_mul_assoc,trace_smul,triangle]

namespace Row

variable (A : Row V α) (B : Row V β)

lemma conditions_A {t : ℝ} (ht : t ≠ 0) (x : ℝ) (X : A.Joint B) :
    Constraints (A.total B) (A.first x * B.farB t x) (B.farB t x * A.first x)
      (Coeff.atA t x ((A.system B t) X).1) (Coeff.atA t x ((A.system B t) X).2) := by
  have h (a) : Commute (B.farB (α:=α) t x) (A.total B a) := by
    rw [B.farB_shift ht]
    exact (A.sym_right B _ a).smul_left _
  exact constraints_mul (fun a => first_commutes _ (A.fixed B X a))
    (fun a => (A.sym_left B x a).mul_left (h a))
    (fun a => (h a).mul_left (A.sym_left B x a))
    (A.value_A B X t x) (A.dual_A B X t x)
    (by rw [B.farB_shift ht]; exact trace_scaled_right _ _ _ _)
    (product_unit (A.first_unit x) (by rw [B.farB_shift ht]; exact scale_unit _ (B.second_unit _)))

lemma conditions_B {t : ℝ} (ht : t ≠ 0) (x : ℝ) (X : A.Joint B) :
    Constraints (A.total B) (A.farA t x * B.second x) (B.second x * A.farA t x)
      (Coeff.atB t x ((A.system B t) X).1) (Coeff.atB t x ((A.system B t) X).2) := by
  have h (a) : Commute (A.farA (β:=β) t x) (A.total B a) := by
    rw [A.farA_shift ht]
    exact (A.sym_left B _ a).smul_left _
  exact constraints_mul (fun a => first_commutes _ (A.fixed B X a))
    (fun a => (h a).mul_left (A.sym_right B x a))
    (fun a => (A.sym_right B x a).mul_left (h a))
    (A.value_B B X t x) (A.dual_B B X t x)
    (by rw [A.farA_shift ht]; exact trace_scaled_left _ _ _ _)
    (product_unit (by rw [A.farA_shift ht]; exact scale_unit _ (A.first_unit _)) (B.second_unit x))

end Row
end Kpz.Yangian.Mixed
