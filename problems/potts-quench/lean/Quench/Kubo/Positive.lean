module

public import Quench.Kubo.Transition

/-!
# Strict positivity of the finite-mode susceptibility

A transition between distinct energies carries strictly positive
Gibbs weight at every positive inverse temperature. It contributes
to every thermal harmonic and gives a positive initial response.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open Real
variable [NeZero n] {S : RowSpectrum C n}

theorem mass_pos (a : ℝ) : 0 < mass a :=
  intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ => exp_pos _) zero_lt_one

theorem weight_pos (β : ℝ) (hp : ∃ l : ℤ, p*n = 2*π*l) {i j : X}
    (he : S.entry (field p f) i j ≠ 0) :
    0 < weight S β p f i j := by
  have hs : S.spin f i j ≠ 0 := by
    intro hh
    apply he
    simp [field_entry,hh]
  have hn : channel S p i j * ‖S.spin f i j‖^2 ≠ 0 := by
    intro hn
    have h := matrix_element S hp f i j
    rw [hn,Complex.ofReal_zero,S.entry_swap] at h
    exact (mul_ne_zero hs (star_ne_zero.mpr he)) h
  have hh := lt_of_le_of_ne (mul_nonneg (channel_nonneg S p i j)
    (sq_nonneg ‖S.spin f i j‖)) hn.symm
  exact mul_pos (div_pos (mul_pos (exp_pos _) hh) (partition_pos _ _ _)) (mass_pos _)

theorem weight_transition (h : S.Orthonormal) (hf : ∃ a b, f a ≠ f b)
    (hp : ∃ l : ℤ, p*n = 2*π*l) (hβ : β ≠ 0) :
    ∃ i j, frequency S β i j ≠ 0 ∧ 0 < weight S β p f i j := by
  obtain ⟨i,j,hs,he⟩ := transition h hf p
  exact ⟨i,j,div_ne_zero (mul_ne_zero hβ hs) (by positivity),weight_pos _ hp he⟩

theorem positive_test (hf : ∃ a b, f a ≠ f b) (hp : ∃ l : ℤ, p*n = 2*π*l)
    (hβ : β ≠ 0) {g : ℝ → ℝ} (hg : ∀ E, 0 ≤ g E) (hg' : ∀ E, E ≠ 0 → 0 < g E) :
    0 < ∫ E, g E ∂(spectrum β p f n : MeasureTheory.Measure ℝ) := by
  obtain ⟨i,j,hs,he⟩ := weight_transition (basis_orthonormal C n) hf hp hβ
  rw [spectrum_eq,atomic_integral]
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (weight_nonneg _ _ _ _ _ _) (hg _)) ⟨i,mem_univ _,?_⟩
  exact sum_pos' (fun _ _ => mul_nonneg (weight_nonneg _ _ _ _ _ _) (hg _))
    ⟨j,mem_univ _,mul_pos he (hg' _ hs)⟩

theorem reading_pos (hf : ∃ a b, f a ≠ f b) (hp : ∃ l : ℤ, p*n = 2*π*l)
    (hβ : β ≠ 0) (m : ℕ) :
    0 < Thermal.reading (spectrum β p f n) m := by
  refine positive_test hf hp hβ (fun E => (Thermal.kernel_bounds m E).1) ?_
  intro E hE
  unfold Thermal.kernel
  split <;> positivity

theorem initial_pos (hf : ∃ a b, f a ≠ f b) (hp : ∃ l : ℤ, p*n = 2*π*l)
    (hβ : β ≠ 0) :
    0 < Thermal.cosine (spectrum β p f n) 0 := by
  simpa only [Thermal.cosine,mul_zero,cos_zero,Thermal.reading,Thermal.kernel,ite_true]
    using reading_pos hf hp hβ 0

theorem initial_deriv_pos (hf : ∑ i, f i = 0) (hn : f ≠ 0)
    (hp : ∃ l : ℤ, p*n = 2*π*l) (hβ : 0 < β) :
    0 < deriv (release β p 0 f n) 0 := by
  have h := (derivative β hf hp 0).deriv
  rw [mul_zero,zero_div] at h
  exact h.symm ▸ mul_pos hβ (initial_pos (nonconstant hf hn) hp hβ.ne')

theorem kernel_decays {E : ℝ} {m k : ℕ} (hm : m < k) :
    Thermal.kernel k E ≤ Thermal.kernel m E ∧
      (E ≠ 0 → Thermal.kernel k E < Thermal.kernel m E) := by
  have hk := (Nat.zero_le m).trans_lt hm
  by_cases he : E = 0
  · subst E
    simp only [Thermal.kernel,ite_eq_right hk.ne',ne_eq,not_true_eq_false,
      false_implies,and_true]
    split <;> norm_num
  suffices Thermal.kernel k E < Thermal.kernel m E from ⟨this.le,fun _ => this⟩
  rw [Thermal.kernel,ite_eq_right hk.ne',Thermal.kernel]
  split
  · exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  have hh : (m:ℝ) < k := by exact_mod_cast hm
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (by gcongr : (m:ℝ)^2 < (k:ℝ)^2) _)

theorem reading_strict (hf : ∃ a b, f a ≠ f b) (hp : ∃ l : ℤ, p*n = 2*π*l)
    (hβ : β ≠ 0) :
    StrictAnti (Thermal.reading (spectrum β p f n)) := by
  intro m k hm
  have h := positive_test hf hp hβ
    (g := fun E => Thermal.kernel m E - Thermal.kernel k E)
    (fun _ => sub_nonneg.mpr (kernel_decays hm).1) (fun _ he => sub_pos.mpr ((kernel_decays hm).2 he))
  rw [spectrum_eq,atomic_integral] at h
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  simp only [Thermal.reading,spectrum_eq,atomic_integral]
  exact sub_pos.mp h

end Quench.Potts.Kubo
end
