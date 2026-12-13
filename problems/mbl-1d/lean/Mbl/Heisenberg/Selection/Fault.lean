module

public import Mbl.Heisenberg.Selection.Events
public import Mbl.Heisenberg.Selection.Trials

/-!
# Conditional bound on the failure of a neighboring pair

Each core test is charged once per choice of its two adjacent cuts and
per configuration of the control spins. Each of the three index sets
has cardinality at most u. The resulting bound and the probabilities
of the three missed cuts are uniform under exterior observations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}

lemma outsideCube_upper (J : Finset ℤ) : LocalUpper field disorder J (outsideCube J) 0 := by
  intro B _
  rw [zero_mul]
  exact le_of_eq ((measureReal_eq_zero_iff).mpr
    (measure_mono_null (fun _ h => by
      obtain ⟨z,_,hz⟩ := h.1
      exact fun he => hz.not_ge (he z)) (ae_iff.mp fields_bounded)))

lemma cost_union {I : Type*} [Fintype I] {A : I → Set Sample} {S : Finset ℤ}
    {n : ℤ} (hu : 0 < u) (hc : (Fintype.card I : ℝ) ≤ u)
    (h : ∀ i, LocalUpper field disorder S (A i) (u^n)) :
    LocalUpper field disorder S (⋃ i, A i) (u^(n+1)) := by
  refine (LocalUpper.union_const h).mono ?_
  rw [zpow_add₀ hu.ne',zpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (zpow_pos hu _).le

lemma control_count (w : Windows b) (hB : (2:ℝ)^(6*b.B) ≤ u)
    (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t) :
    (Fintype.card (Config (w.controls k i j)) : ℝ) ≤ u := by
  change (Fintype.card (↥(w.controls k i j) → Bool) : ℝ) ≤ u
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num) (card_le_card (w.controls_fields k i j))).trans
    (w.fields_pow k hk i j hB)

namespace System

variable (D : w.System u mesh)

lemma coreFailure_upper (hr : 1 ≤ r) {l k : ℤ} (h : k ≤ l) (h' : l ≤ k+1) :
    LocalUpper field disorder (b.around k R) (D.coreFailure l) (u^(-40*(r:ℤ))) := by
  have h₁ : 1 ≤ u := le_trans (by norm_num) D.hu
  have h₀ : 0 < u := zero_lt_one.trans_le h₁
  have ht : (Fintype.card (Fin w.t) : ℝ) ≤ u := by
    rw [Fintype.card_fin]
    exact w.candidate_count D.hB
  unfold coreFailure
  split
  · rename_i hl
    have hc (i j : Fin w.t) (z : Config (w.controls l i j)) :
        LocalUpper field disorder (b.around k R) (D.sol l hl i j z).fault
          (u^(-((100*r:ℕ):ℤ))) := by
      rw [_root_.zpow_neg,zpow_natCast]
      exact (D.sol l hl i j z).fault_bound.enlarge (fields_near hl h h' i j)
    refine (cost_union h₀ ht (fun i => cost_union h₀ ht fun j =>
      cost_union h₀ (w.control_count D.hB l hl i j) (hc i j))).mono ?_
    exact zpow_le_zpow_right₀ h₁ (by omega)
  · exact LocalUpper.empty (zpow_pos h₀ _).le

lemma fault_power (hr : 1 ≤ r) (ht : w.t = 10*r) (k : ℤ) :
    LocalUpper field disorder (b.around k R) (D.fault k) (u^(-30*(r:ℤ))) := by
  have h₁ : 1 ≤ u := le_trans (by norm_num) D.hu
  have h₀ : 0 < u := zero_lt_one.trans_le h₁
  have f (l : ℤ) (h : k-1 ≤ l) (h' : l ≤ k+1) :=
    w.misses_near D.hu D.hB ht h h'
  have hc := (f (k-1) le_rfl (by omega)).either
    ((f k (by omega) (by omega)).either (f (k+1) (by omega) le_rfl))
  have hp := (D.coreFailure_upper hr (k := k) le_rfl (by omega)).either
    (D.coreFailure_upper hr (by omega) le_rfl)
  refine ((outsideCube_upper _).either (hc.either hp)).mono ?_
  calc
    _ = 5*u^(-40*(r:ℤ)) := by ring
    _ ≤ u * u^(-40*(r:ℤ)) :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) D.hu) (zpow_pos h₀ _).le
    _ ≤ u^(-30*(r:ℤ)) := by
      have he : u^(1:ℤ) * u^(-40*(r:ℤ)) ≤ u^(-30*(r:ℤ)) := by
        rw [← zpow_add₀ h₀.ne']
        exact zpow_le_zpow_right₀ h₁ (by omega)
      rwa [zpow_one] at he

theorem fault_bound (hr : 1 ≤ r) (ht : w.t = 10*r) {T : ℝ}
    (hT : T ≤ (r:ℝ)*Real.log u) (k : ℤ) (_hk : k ∈ b.cells) :
    LocalUpper field disorder (b.around k R) (D.fault k) (Real.exp (-30*T)) := by
  have h₀ : 0 < u := lt_of_lt_of_le (by norm_num) D.hu
  refine (D.fault_power hr ht k).mono ?_
  calc
    u^(-30*(r:ℤ)) = Real.exp (-((30*r:ℕ) : ℝ)*Real.log u) := by
      rw [neg_mul,neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log h₀,
        ← zpow_natCast,← _root_.zpow_neg]
      push_cast
      rfl
    _ ≤ Real.exp (-30*T) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith

end System

end Mbl.Heisenberg.Rotation.Windows
