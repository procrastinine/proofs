module

public import Mbl.Heisenberg.Assembly.Variation

/-!
# Uniform norm and variation of the residual interaction

The discarded term is much smaller than the requested interaction bound.
Part of this extra power of the disorder pays for varying the two gates
that conjugate it.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

include D

lemma pos : 0 < u := by linarith [D.hu]

lemma large : 1 < u := by linarith [D.hu]

lemma raise {c : ℝ} {m n : ℕ} (hc : c ≤ u) (hm : m < n) : c*u^m ≤ u^n := by
  have hu := D.pos
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^m)).trans ?_
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ D.large.le hm

lemma exp_K : Real.exp D.K = u^(1000*corePower r) := by
  rw [K,Real.exp_nat_mul,Real.exp_log D.pos]

lemma exp_Q : Real.exp (-D.Q) = (u^w.m)⁻¹ := by
  rw [Q,Real.exp_neg,Real.exp_nat_mul,Real.exp_log D.pos]

lemma exp_neg_K : Real.exp (-D.K) = (u^(1000*corePower r))⁻¹ := by
  rw [Real.exp_neg,D.exp_K]

lemma power_for_K {c : ℝ} (hc : c ≤ u) :
    c*u^5 ≤ Real.exp D.K := by
  have hp : 0 < corePower r := by unfold corePower; positivity
  rw [D.exp_K]
  exact D.raise hc (by omega)

lemma scale_cost (hm : corePower r ≤ w.m) :
    4*(u^(1000*w.m))⁻¹*u^(10*corePower r) + 4*(u^(1000*w.m))⁻¹*u^150 ≤ Real.exp (-D.Q) := by
  have hu := D.pos
  have hl := D.large.le
  have hp := w.mpos
  let n := 150 + 10*corePower r
  have ha : u^(10*corePower r) ≤ u^n := pow_le_pow_right₀ hl (by omega)
  have hb : u^150 ≤ u^n := pow_le_pow_right₀ hl (by omega)
  have hc : 0 ≤ 4*(u^(1000*w.m))⁻¹ := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb hc)).trans ?_
  rw [D.exp_Q,← add_mul,← add_mul,← div_eq_mul_inv,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact D.raise (by linarith [D.hu]) (by omega)

variable (σ : w.Choice) (k : ℤ) (x y : Sample)

lemma remainder_norm : ‖D.remainder σ k x‖ ≤ (u^(1000*w.m))⁻¹ := by
  have hu := D.pos
  rw [remainder]
  split
  next he =>
    refine (norm_embed_le _ _).trans ?_
    by_cases hx : x ∈ (w.cut k (σ k)).domain u
    · exact term_size (D.red k (σ k)).F hu hx
    · rw [(D.red k (σ k)).F.zero x hx,norm_zero]
      positivity
  next =>
    rw [norm_zero]
    positivity

lemma P_bound : ‖D.P σ k x‖ ≤ Real.exp (-D.Q) := by
  have hu := D.pos
  rw [P,coords_norm (mul_mem (D.gate_unit σ k x) (D.gate_unit σ (k+1) x)),D.exp_Q]
  exact (D.remainder_norm σ k x).trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ D.large.le (by omega)))

lemma remainder_lip (hx : D.good σ k x) (hy : D.good σ k y)
    (a : ℝ) (ha : 0 ≤ a) (hd : ∀ i ∈ b.around k R, |x i-y i| ≤ a) :
    ‖D.remainder σ k x - D.remainder σ k y‖ ≤ 4*(u^(1000*w.m))⁻¹*u^150*a := by
  have hu := D.pos
  rw [remainder,remainder]
  split
  next he =>
    rw [← map_sub]
    have hx' := w.active_domain k he.1 _ _ D.hu D.hB (hx he.1).1
    have hy' := w.active_domain k he.1 _ _ D.hu D.hB (hy he.1).1
    refine (norm_embed_le _ _).trans (term_lip (D.red k (σ k)).F D.large
      (hx'.2.2 he.2) (hy'.2.2 he.2) ha ?_)
    intro i hi
    exact hd _ (cell_around (by omega) (by omega)
      (w.cut_strip k he.1 _ ((w.cut k (σ k)).sites_sub hi)))
  next =>
    rw [sub_zero,norm_zero]
    positivity

lemma gate_lip (l : ℤ) (hl : k ≤ l) (hl' : l ≤ k+1) (hx : D.good σ l x) (hy : D.good σ l y)
    (hs : mesh.same b.volume x y) (a : ℝ) (ha : 0 ≤ a)
    (hd : ∀ i ∈ b.around k R, |x i-y i| ≤ a) :
    ‖D.gate σ l x - D.gate σ l y‖ ≤ u^(10*corePower r)*a := by
  have hu := D.pos
  rw [gate,gate]
  split
  next h =>
    rw [localGate,localGate,← map_sub]
    refine controlled_norm_le _ _ _ (by positivity) fun z => ?_
    refine (D.sol l h (σ (l-1)) (σ l) z).U_bound x ?_ ((hx h).2 z) y ?_ ((hy h).2 z)
      (fun i hi => hs i (w.fields_volume l h _ _ hi)) a ha
      (fun i hi => hd i (fields_near h hl hl' _ _ hi))
    · rw [w.problem_active]
      exact (hx h).1
    · rw [w.problem_active]
      exact (hy h).1
  next =>
    rw [sub_self,norm_zero]
    positivity

lemma P_lip (hm : corePower r ≤ w.m) (hx : D.good σ k x) (hx' : D.good σ (k+1) x)
    (hy : D.good σ k y) (hy' : D.good σ (k+1) y)
    (hs : mesh.same b.volume x y) (a : ℝ) (ha : 0 ≤ a)
    (hd : ∀ i ∈ b.around k R, |x i-y i| ≤ a) :
    ‖D.P σ k x - D.P σ k y‖ ≤ Real.exp (-D.Q)*a := by
  have hu := D.pos
  let V := fun z => D.gate σ k z * D.gate σ (k+1) z
  have hv (z : Sample) := mul_mem (D.gate_unit σ k z) (D.gate_unit σ (k+1) z)
  have hv' : ‖V x - V y‖ ≤ u^(10*corePower r)*a + u^(10*corePower r)*a :=
    (unitary_mul_variation (D.gate_unit σ k x) (D.gate_unit σ (k+1) y)).trans
      (add_le_add (D.gate_lip σ k x y k le_rfl (by omega) hx hy hs a ha hd)
        (D.gate_lip σ k x y (k+1) (by omega) le_rfl hx' hy' hs a ha hd))
  refine (coords_variation (hv x) (hv y) _ _).trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (D.remainder_norm σ k x)
    (by norm_num : (0:ℝ) ≤ 2)) hv' (norm_nonneg _) (by positivity))
      (D.remainder_lip σ k x y hx hy a ha hd)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (D.scale_cost hm) ha)
  exact le_of_eq (by ring)

end Mbl.Heisenberg.Rotation.Windows.System
