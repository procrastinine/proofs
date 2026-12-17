import Kpz.ThermalState.StripDecay

/-!
# Endpoint terms in the thermal Ward identity

The current at the physical cut and the product of an interior energy
term with a spin have the same norm bound. In the second case, at
least two of the three insertion sites are far apart whatever the
position of the spin. Thus a single prefactor accounts for both
endpoint errors.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Experiment
variable {M β u : ℝ} {η : Bond d} {q : One d}

omit [NeZero d] in
theorem Around.current {A D : Obs d n} {i t : ℕ} (ha : Around t i A) (hd : Around t i D) :
    Around t i (-spinDeriv A D) := by
  rw [spinDeriv, ← neg_smul]
  exact ⟨ha.inside,
    ((ha.before.mul hd.before).sub (hd.before.mul ha.before)).smul _,
    ((ha.after.mul hd.after).sub (hd.after.mul ha.after)).smul _⟩

theorem around_chainJ (η : Bond d) (q : One d) (n t : ℕ) :
    Around t (middle n).val (chainJ η q n) :=
  (around_bond η t (middle n)).current (around_loc t (middle n).castSucc q)

theorem chainJ_bound (η : Bond d) (q : One d) (n : ℕ) :
    ‖chainJ η q n‖ ≤ 2 * ‖η.h‖ * ‖q‖ := by
  rw [chainJ, norm_neg, spinDeriv, norm_smul, Complex.norm_I, one_mul]
  have hb : ‖chainBond η (middle n)‖ ≤ ‖η.h‖ := norm_bond η _ _ _
  have hq := norm_loc_op_le (middle n).castSucc q
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  calc
    _ ≤ ‖η.h‖ * ‖q‖ + ‖q‖ * ‖η.h‖ := by gcongr
    _ = _ := by ring

theorem centered_bond_bound (η : Bond d) (β : ℝ) (j : Fin (edges n)) :
    ‖centered (chainH η n) β (chainBond η j)‖ ≤ 2 * ‖η.h‖ :=
  (norm_centered_le _ _ (herm_HZ η (edges n)) _).trans
    (mul_le_mul_of_nonneg_left (norm_bond η _ _ _) (by norm_num))

/-- A site at one of the two ends of an open box. -/
def IsEnd (n : ℕ) (i : Fin (edges n+1)) := i.val = 0 ∨ i.val = edges n

namespace Buffer
variable (B : Buffer M)

/-- One constant suffices for the two endpoint estimates. -/
def endpoint (η : Bond d) (q : One d) := 2 * ((2 * B.coeff + 1) * (2 * ‖η.h‖ * ‖q‖) * M * ‖q‖)

theorem endpoint_nonneg (η : Bond d) (q : One d) : 0 ≤ B.endpoint η q := by
  have hh := B.coeff_pos
  have hm := one_pos.trans_le B.one_le
  unfold endpoint
  positivity

end Buffer

variable (B : Buffer M) (hβ : correctionBound η β ≤ M) (hz : ZeroSpin η β q)
  (hu : u ∈ Set.Icc (0:ℝ) 1)
include hβ hz hu

theorem strip_ends (n : ℕ) (X : Obs d (edges n+1)) (hx : ‖X‖ ≤ 2 * ‖η.h‖ * ‖q‖)
    (h : ∀ i : Fin (edges n+1), IsEnd n i → ∀ A : Obs d (edges n+1),
      Around (n/64) i.val A → gibbs (chainH η n) β A = 0 →
      ‖gibbs (chainH η n) β (A*X)‖ * B.q^(n/64) ≤
        B.coeff * (2 * ‖η.h‖ * ‖q‖) * ‖A‖) :
    ‖strip (chainH η n) β (endSpin q n) X u‖ ≤ B.q * B.endpoint η q * B.rho^n := by
  have hh := B.coeff_pos
  have hm := one_pos.trans_le B.one_le
  have h₁ (i : Fin (edges n+1)) (hi : IsEnd n i) :
      ‖strip (chainH η n) β (loc i q) X u‖ * B.q^(n/64) ≤
      (2 * B.coeff + 1) * (2 * ‖η.h‖ * ‖q‖) * M * ‖q‖ := by
    refine (strip_transfer B hβ hz hu i (by unfold edges; omega : n/64 ≤ edges n) X
      (K := B.coeff * (2 * ‖η.h‖ * ‖q‖)) (by positivity) (h i hi)).trans ?_
    rw [add_mul (2*B.coeff), one_mul, mul_assoc (2:ℝ) B.coeff]
    gcongr
  have h₂ : strip (chainH η n) β (endSpin q n) X u =
      strip (chainH η n) β (loc 0 q) X u - strip (chainH η n) β (loc (Fin.last _) q) X u := by
    simp only [strip, endSpin, imaginary, Matrix.mul_sub, Matrix.sub_mul, gibbs_sub]
  apply B.unweight (B.endpoint_nonneg η q)
  rw [h₂]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
  rw [add_mul, Buffer.endpoint, two_mul]
  exact add_le_add (h₁ 0 (Or.inl rfl)) (h₁ _ (Or.inr rfl))

theorem boundary_decay (n : ℕ) :
    ‖strip (chainH η n) β (endSpin q n) (chainJ η q n) u‖ ≤ B.q * B.endpoint η q * B.rho^n := by
  refine strip_ends B hβ hz hu n _ (chainJ_bound η q n) ?_
  intro i hi A ha ha'
  have hg : n/64 = 0 ∨ i.val+4*(n/64)+3 ≤ (middle n).val ∨
      (middle n).val+4*(n/64)+3 ≤ i.val := by
    unfold IsEnd edges at hi
    unfold middle
    simp only
    omega
  have hh := B.coeff_pos
  refine (centered_pair B hβ ha (around_chainJ η q n _) hg ha').trans ?_
  rw [mul_right_comm B.coeff ‖A‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (chainJ_bound η q n) hh.le) (norm_nonneg _)

theorem interior_decay (n : ℕ) (j : Fin (edges n)) (hj : j ∈ interior n)
    (x : Fin (edges n+1)) :
    ‖strip (chainH η n) β (endSpin q n)
      (centered (chainH η n) β (chainBond η j) * loc x q) u‖ ≤
      B.q * B.endpoint η q * B.rho^n := by
  have hc := centered_bond_bound η β j
  have hq := norm_loc_op_le x q
  refine strip_ends B hβ hz hu n _ ((norm_mul_le _ _).trans
    (mul_le_mul hc hq (norm_nonneg _) (by positivity))) ?_
  intro i hi A ha ha'
  have hg : n/64 = 0 ∨ min i.val (min j.val x.val) + 8*(n/64) + 6 ≤
      max i.val (max j.val x.val) := by
    simp only [interior, mem_between, innerLeft, innerRight, edges, margin] at hj
    unfold IsEnd edges at hi
    omega
  have hd := (around_bond η (n/64) j).center (chainH η n) β
  have hh := B.coeff_pos
  refine (triple_decay B hβ ha hd (around_loc _ x q) hg ha' (zero_center _ _ _) (hz _ x)).trans ?_
  change B.coeff * ‖A‖ * ‖centered (chainH η n) β (chainBond η j)‖ * ‖loc x q‖ ≤ _
  calc
    _ ≤ B.coeff * ‖A‖ * (2 * ‖η.h‖) * ‖q‖ := by gcongr
    _ = _ := by ring

end Kpz.ThermalState
