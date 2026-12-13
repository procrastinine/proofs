module

public import Squeezing.GraphEnergyClippedBoxes

@[expose] public section

/-!
# Character differences along a lattice path

The character is multiplicative along repeated steps. Summing the
chord lengths before squaring makes the comparison quadratic in the
side of the box.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}


theorem chord_add (k : Mode Γ) (x y : Γ) :
    ‖1-k (x+y)‖ ≤ ‖1-k x‖ + ‖1-k y‖ := by
  rw [k.map_add_eq_mul,show 1-k x*k y = (1-k x)+k x*(1-k y) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,k.norm_apply,one_mul])

theorem chord_mul (k : Mode Γ) (n : ℕ) (x : Γ) :
    ‖1-k (n • x)‖ ≤ n*‖1-k x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (chord_add _ _ _).trans (add_le_add ih le_rfl)

theorem chord_sum {ι : Type} (k : Mode Γ) (u : ι → Γ) (S : Finset ι) :
    ‖1-k (∑ i ∈ S, u i)‖ ≤ ∑ i ∈ S, ‖1-k (u i)‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (chord_add _ _ _).trans (add_le_add le_rfl ih)

theorem path_step {ι : Type} [Fintype ι] (k : Mode Γ) (u : ι → Γ)
    {a : ι → ℕ} {m : ℕ} (ha : ∀ i, a i ≤ m) :
    step (∑ i, a i • u i) k ≤ Fintype.card ι * (m:ℝ)^2 * ∑ i, step (u i) k := by
  have hc := chord_sum k (fun i => a i • u i) univ
  have ht : ‖1-k (∑ i, a i • u i)‖ ≤ ∑ i, (m:ℝ)*‖1-k (u i)‖ := by
    refine hc.trans (sum_le_sum fun i _ => (chord_mul _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha i)) (norm_nonneg _)
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (m:ℝ)) (fun i => ‖1-k (u i)‖)
  have hv := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans he
  simp only [step_sq,sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum] at hv
  linarith only [hv]

namespace Walk
open Torus (cube Point cube_card)
variable {d L m : ℕ} [NeZero L]

theorem cube_full (d L : ℕ) : cube d L L = univ := by
  ext x
  simp only [mem_univ,iff_true]
  exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,(x i).isLt⟩

theorem boxes_of_cube (p : Walk (Point d L)) {C s : ℝ} (hc : 0 < C) (hs : 0 ≤ s)
    (h : ∀ m : ℕ, 0 < m → m ≤ L → ∀ k : Mode (Point d L),
      ∑ x ∈ cube d L m, step x k ≤ ((m:ℝ)^d)*(C*(m:ℝ)^s)*p.rate k) :
    p.Boxes d L C s := by
  refine ⟨NeZero.pos L,hc,hs,fun m hm hl => ⟨cube d L m,(cube_card _ hl).ge,?_,?_⟩⟩
  · rintro rfl
    exact cube_full _ _
  simpa only [cube_card d hl,Nat.cast_pow] using h m hm hl

end Walk


end Squeezing.GraphEnergy.Clipped
