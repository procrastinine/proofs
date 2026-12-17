import Kpz.ModeExclusion.PulseCost

/-!
# Scalar displacement at the tuned lengths

One mesh controls the spin contribution to the Poisson stack. Other
meshes are available at the same intensity and will later compare the
stack with the physical time evolution.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}

open Microscopic
variable {P w L M : ℕ}


omit [NeZero d] [NeZero (d-1)] in
lemma choose_mesh (hs : 4 < s) (hn : s^P ≤ N)
    {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ (s^P)^2) :
    ∃ N₀ : ℝ, ∃ m j : ℕ, GridScale P s N N₀ m j ∧ 1 ≤ m*j ∧
      ((m*j:ℕ):ℝ) ≤ N^2/u ∧ N^2/((m*j:ℕ):ℝ) ≤ 4*u := by
  obtain ⟨N₀,m,j,g,h,h'⟩ := grid_exists hs hn hu hu'
  exact ⟨N₀,m,j,g,by simpa using Nat.mul_le_mul g.positive g.fine,h,h'⟩

omit [NeZero d] [NeZero (d-1)] in
lemma tuned_lengths (hs : 4 < s) (hw : (w:ℝ) = s) (hM : s^64 ≤ M)
    (hk : k ≤ (L:ℝ)^2/s^24) :
    k ≤ w^62 * L^2 ∧
    2*((w^62*L^2:ℕ):ℝ) ≤ (2/s)^2*((M*L^2:ℕ):ℝ) := by
  have hs₁ : 1 ≤ s := by linarith
  constructor
  · have h₁ := hk.trans ((div_le_self (by positivity) (one_le_pow₀ hs₁)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n:=62) hs₁)))
    rw [←hw] at h₁
    exact_mod_cast h₁
  push_cast
  rw [hw,←mul_assoc,←mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left hM
    (sq_nonneg _))) (sq_nonneg _)
  field_simp
  norm_num

set_option maxHeartbeats 400000 in
lemma stack_tuned (ha₁ : 1 ≤ a) (ha : a < d)
    (hP : 12 ≤ P) (hw : (w:ℝ) = s) (hM : s^64 ≤ M)
    (hl : a < 2*L) (hn : s^P ≤ L)
    (h : ∀ N₀ m j (g : GridScale P s L N₀ m j), ∀ i, Component hS hb g.scale L t (m*j) i)
    (W : Cell.Window c d B (s^68)⁻¹ L) (hd : (d:ℝ) ≤ (s^68)⁻¹*L)
    (ht : 16*d*B*(1+|t|)^6 ≤ s^68) (hJ : (2:ℝ)^J = (s^68)^7) (hJ' : (J:ℝ) ≤ 476*s) :
    displacement hS hb hs L t (witness hS ha₁ ha L M) ≤
      (2*stackFactor S B t + 8*‖witness hS ha₁ ha L M‖)/s := by
  have hs₁ : 1 ≤ s := by linarith
  obtain ⟨N₀,b,j,g,hk,hk₁,hk₂⟩ := choose_mesh hs hn (one_le_pow₀ (n:=24) hs₁)
    (by rw [←pow_mul];exact pow_le_pow_right₀ hs₁ (by omega))
  let R := exteriorRectangle ha.le (2*L-a)
  let m := w^62*L^2
  have hm : (m:ℝ) = s^62*L^2 := by unfold m;push_cast;rw [hw]
  obtain ⟨hh,hr⟩ := tuned_lengths hs hw hM hk₁
  have he : halfWidth a (2*L-a) = L := by
    unfold halfWidth
    rw [Nat.cast_sub hl.le]
    push_cast
    ring
  have hδ : (s^68)⁻¹ ≤ (s^6)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs₁ (by norm_num))
  have hδ' : (s^68)⁻¹ ≤ ((s^6)⁻¹)^2 := by
    rw [inv_pow,←pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hs₁ (by norm_num))
  rw [div_eq_inv_mul,show (24:ℕ) = 6*4 by decide,pow_mul,←inv_pow] at hk₁
  have hb' := (combined R ha ha₁ (by omega) he (h N₀ b j g) W hd ht hJ hδ hδ'
    hk₁ hk (hk.trans hh) (M*L^2)).trans (balance S hb.one hs₁ W.scale hm.ge hk₂ hJ')
  refine (witness_cost ha₁ ha hk hh (by positivity) hr).trans ?_
  rw [add_div]
  refine add_le_add ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_) (le_of_eq (by ring))
  have hx : s^32 ≤ √M := by
    rw [Real.le_sqrt (by positivity) (by positivity),←pow_mul]
    exact hM
  have hp := stackFactor_nonneg S hb.one t
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀
    (by positivity) hx) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  field_simp

end Kpz.ModeExclusion.Quantum
