module

public import Mbl.Heisenberg.Preparation.Core
public import Mbl.Heisenberg.Preparation.Step
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform choices of scale for the core problem
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ}

/-- All estimates in the core use u as the base for powers. It is
enough that u dominates both the number of configurations and the
exponent in the target error. -/
structure Size (u : ℝ) (r : ℕ) (J : Finset ℤ) : Prop where
  large : 2^20 ≤ u
  rank : 1 ≤ r
  power : (corePower r : ℝ) ≤ u
  count : (2:ℝ)^J.card ≤ u

lemma degree_pos (r : ℕ) : 1 ≤ corePower r := by
  unfold corePower
  exact one_le_pow₀ (by norm_num)

lemma degree_large (r : ℕ) : 100000 ≤ corePower r := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 17 ≤ 12*r+50))
  norm_num

lemma rank_le (r : ℕ) : r ≤ corePower r :=
  (show r ≤ 12*r+50 by omega).trans (Nat.lt_two_pow_self).le

lemma dimension (I : Finset ℤ) : dim (Config I) = (2:ℝ)^I.card := by
  change (Fintype.card (↥I → Bool):ℝ) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]

namespace Size

variable (h : Size u r J)
include h

lemma big : 1000000 ≤ u := le_trans (by norm_num) h.large
lemma one : 1 ≤ u := le_trans (by norm_num) h.large
lemma lt : 1 < u := lt_of_lt_of_le (by norm_num) h.large
lemma pos : 0 < u := zero_lt_one.trans h.lt

lemma dim_le (hI : I ⊆ J) : dim (Config I) ≤ u := by
  rw [dimension]
  exact (pow_le_pow_right₀ (by norm_num) (card_le_card hI)).trans h.count

lemma card_le (hI : I ⊆ J) : (I.card:ℝ) ≤ u := by
  refine le_trans ?_ h.count
  exact_mod_cast le_trans (card_le_card hI) Nat.lt_two_pow_self.le

lemma zle {i j : ℤ} (hij : i ≤ j) : u^i ≤ u^j := zpow_le_zpow_right₀ h.one hij

lemma zlt {i j : ℤ} (hij : i < j) : u^i < u^j := zpow_lt_zpow_right₀ h.lt hij

lemma zpos (i : ℤ) : 0 < u^i := zpow_pos h.pos _

lemma zunit {i : ℤ} (hi : i ≤ 0) : u^i ≤ 1 := (h.zle hi).trans_eq (zpow_zero _)

lemma raise {a : ℝ} {i j : ℤ} (ha : a ≤ u) (hij : i < j) :
    a * u^i ≤ u^j := by
  refine (mul_le_mul_of_nonneg_right ha (h.zpos _).le).trans ?_
  simpa only [zpow_add₀ h.pos.ne',zpow_one] using (h.zle (show 1+i ≤ j by omega))

lemma mult {a b : ℝ} {i j k : ℤ} (hb : 0 ≤ b) (ha : a ≤ u^i) (hb' : b ≤ u^j)
    (hij : i+j ≤ k) : a*b ≤ u^k := by
  refine (mul_le_mul ha hb' hb (h.zpos _).le).trans ?_
  rw [← zpow_add₀ h.pos.ne']
  exact h.zle hij

lemma add {a b : ℝ} {i : ℤ} (ha : a ≤ u^i) (hb : b ≤ u^i) :
    a+b ≤ u^(i+1) := by
  exact (add_le_add ha hb).trans ((two_mul _).ge.trans (h.raise (by linarith [h.big]) (by omega)))

lemma add_le {a b : ℝ} {i j k : ℤ} (ha : a ≤ u^i) (hb : b ≤ u^j)
    (hik : i < k) (hjk : j < k) : a+b ≤ u^k := by
  refine (h.add (ha.trans (h.zle (by omega : i ≤ k-1)))
    (hb.trans (h.zle (by omega : j ≤ k-1)))).trans ?_
  exact h.zle (by omega)

lemma small {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι}
    (hι : dim ι ≤ u) {i j k : ℤ} (ha : ‖A‖ ≤ u^i)
    (hjk : i+2 ≤ j+k) (hk : k ≤ -3) : Small A (u^j) (u^k) := by
  have h0 := h.pos
  have hmul : dim ι * u^k ≤ u^(-2:ℤ) := h.raise hι (by omega)
  have hc : (8:ℝ)*u^(-2:ℤ) ≤ 1 :=
    (h.raise (by linarith [h.big] : 8 ≤ u) (by decide : (-2:ℤ) < 0)).trans_eq (zpow_zero _)
  refine ⟨h.zpos _,(h.zpos _).le,?_,by linarith,?_⟩
  · linarith [h.zle (by omega : k ≤ -2),h.zpos (-2)]
  · rw [← zpow_add₀ h0.ne',mul_assoc]
    have hd : dim ι * ‖A‖ ≤ u^(i+1) :=
      (mul_le_mul_of_nonneg_left ha (by unfold dim; positivity)).trans (h.raise hι (by omega))
    exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)).trans
      (h.raise (by linarith [h.big]) (by omega))

end Size

variable (P : CoreProblem u I M J)

include P

lemma left_subset : I ⊆ J := subset_union_left.trans P.subset

lemma mid_subset : M ⊆ J := subset_union_right.trans P.subset

lemma active_subset : P.active ⊆ P.domain := by
  intro x hx
  refine P.margin x hx x fun _ _ => ?_
  simp only [sub_self,abs_zero]
  positivity

lemma matrix_hermitian {x : Sample} (hx : x ∈ P.domain) : (P.matrix x).IsHermitian :=
  (realDiag_hermitian _).add (P.V_adjoint x hx)

end CoreProblem

/-- A clipped uniform partition. Outside the physical cube no bin
size bound is needed. -/
theorem mesh_exists {u : ℝ} (r : ℕ) (hu : 4 ≤ u) : Nonempty (Mesh u r) := by
  let N := u^(100*corePower r)
  have hN : 4 ≤ N := hu.trans (le_self_pow₀ (by linarith) (by have := CoreProblem.degree_pos r; omega))
  have h0 : 0 < N := by linarith
  refine ⟨⟨fun x => if |x| ≤ 1 then ⌊(x+1)*N⌋₊ else 0,?_,?_,?_⟩⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      ((measurable_id'.add_const 1 |>.mul_const N).nat_floor) measurable_const
  · intro x
    rw [show 200 * corePower r = 100*corePower r * 2 by omega,pow_mul]
    change _ < N^2
    split
    · rename_i hx
      have h := Nat.floor_le (mul_nonneg (by linarith [abs_le.mp hx] : 0 ≤ x+1) h0.le)
      nlinarith [abs_le.mp hx]
    · push_cast
      positivity
  intro x y hx hy he
  rw [ite_eq_left hx,ite_eq_left hy] at he
  have hl (v : ℝ) (hv : |v| ≤ 1) : (⌊(v+1)*N⌋₊:ℝ) ≤ (v+1)*N :=
    Nat.floor_le (mul_nonneg (by linarith [abs_le.mp hv]) h0.le)
  have hu' := Nat.lt_floor_add_one ((x+1)*N)
  have hv' := hl x hx
  rw [he] at hu' hv'
  change |x-y| ≤ N⁻¹
  rw [← one_div,le_div_iff₀ h0,← abs_of_pos h0]
  rw [← abs_mul,abs_le]
  constructor <;> linarith [hl y hy,Nat.lt_floor_add_one ((y+1)*N)]

end Rotation

end Mbl.Heisenberg
