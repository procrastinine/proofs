module

public import Mbl.Heisenberg.Preparation.Variation
public import Mbl.Heisenberg.Preparation.PairBounds
public import Mbl.Heisenberg.Rotation.Probability

/-!
# Velocity matrices for the core test
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x y ω v : Sample} {a b : ℝ}
variable (P : CoreProblem u I M J) (h : Size u r J)

/-- Use a finite difference far smaller than the gap threshold but
larger than the mesh width. -/
def increment (u : ℝ) (r : ℕ) : ℝ := u^(-(10*(corePower r:ℤ)))

def differ (r : ℕ) (x : Sample) (i : ↥I) : Op I :=
  ((increment u r:ℂ))⁻¹ • (P.V (x + increment u r • axis i) - P.V x)

def generator (r : ℕ) (x : Sample) (i : ↥I) : Op I :=
  fieldOp I (axis i) + P.differ r x i

/-- A linear combination of ordinary coordinate differences. Its leading
term is made simple by an appropriate direction v. -/
def velocity (r : ℕ) (x v : Sample) : Op I :=
  ∑ i : ↥I, (v i:ℂ) • P.generator r x i

def Regular (r : ℕ) (x v : Sample) (f : Frame (P.matrix x)) : Prop :=
  ∀ i j, i ≠ j → u^(-(corePower r:ℤ)) ≤ |f.E i-f.E j| ∧
    u^(-(corePower r:ℤ)) ≤ ‖f.slope (P.velocity r x v) i-f.slope (P.velocity r x v) j‖

def Good (r : ℕ) (v x : Sample) : Prop :=
  ∃ f : Frame (P.matrix x), P.Regular r x v f

def Direction (u : ℝ) (I J : Finset ℤ) (v : Sample) :=
  Unit J v ∧ Clean I 1 (u^(-4:ℤ)) v

include h

lemma increment_pos : 0 < increment u r := h.zpos _

lemma increment_le : increment u r ≤ u^(-1000:ℤ) :=
  h.zle (by have := degree_large r; omega)

omit h in
lemma mesh_le (m : Mesh u r) (hx : |a| ≤ 1) (hy : |b| ≤ 1) (he : m.bin a = m.bin b) :
    |a-b| ≤ u^(-(100*(corePower r:ℤ))) := by
  have hi : 100*(corePower r:ℤ) = ((100*corePower r:ℕ):ℤ) := by push_cast; rfl
  rw [hi,zpow_neg,zpow_natCast]
  exact m.width _ _ hx hy he

include P in
lemma exists_direction : ∃ v, Direction u I J v := by
  have hu := h.pos
  have hl := (clean_lower (I := I) zero_lt_one (h.zpos (-4)).le
    (fun i _ => conditional_field i)).prob
  have hp : 0 < 1 - 4^I.card * (u^(-4:ℤ)/1) := by
    rw [sub_pos,div_one]
    have hc := h.dim_le P.left_subset
    rw [dimension] at hc
    have hp : (4:ℝ)^I.card ≤ u^(2:ℤ) := by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm, pow_mul,zpow_ofNat]
      exact pow_le_pow_left₀ (by positivity) hc 2
    exact (h.mult (h.zpos _).le hp le_rfl (by decide : (2:ℤ)+(-4) ≤ -1)).trans_lt
      ((h.zlt (by decide : (-1:ℤ) < 0)).trans_eq (zpow_zero _))
  by_contra hn
  have hh : ∀ᵐ ω ∂disorder, ¬ Clean I 1 (u^(-4:ℤ)) ω :=
    fields_bounded.mono fun ω hω hc => hn ⟨ω,fun i _ => hω i,hc⟩
  rw [ae_iff] at hh
  simp only [not_not] at hh
  rw [measureReal_def,hh,ENNReal.toReal_zero] at hl
  exact hp.not_ge hl

lemma move_domain (hx : x ∈ P.active)
    (hy : ∀ z ∈ J, |y z - x z| ≤ u^(-300:ℤ)) (i : ℤ) :
    y + increment u r • axis i ∈ P.domain := by
  refine P.near_domain hx fun z hz => (abs_sub_le _ (y z) _).trans ?_
  have he := field_displacement (v := axis i) (x := y) (J := J) (axis_unit J i)
    (show y+increment u r • axis i = _ from rfl) z hz
  rw [abs_of_pos (increment_pos h)] at he
  exact h.add_le (he.trans (increment_le h)) (hy z hz) (by decide) (by decide)

lemma differ_small (hx : x ∈ P.active) (hy : ∀ z ∈ J, |y z - x z| ≤ u^(-300:ℤ)) (i : ↥I) :
    ‖P.differ r y i‖ ≤ u^(-740:ℤ) := by
  have hp := increment_pos h
  have he := P.V_along_lip h
    (P.near_domain hx (fun z hz => (hy z hz).trans (h.zle (by decide))))
    (axis_unit J i) ((abs_of_pos hp).le.trans ((increment_le h).trans (h.zle (by decide))))
    (P.move_domain h hx hy i)
  rw [abs_of_pos hp] at he
  rw [differ,norm_smul,norm_inv,complex_norm_real,abs_of_pos hp,inv_mul_eq_div,div_le_iff₀ hp]
  exact he

lemma self_close (x : Sample) (z : ℤ) (_ : z ∈ J) : |x z-x z| ≤ u^(-300:ℤ) := by
  rw [sub_self,abs_zero]
  exact (h.zpos _).le

lemma velocity_close (hx : x ∈ P.active) (hy : ∀ z ∈ J, |y z-x z| ≤ u^(-300:ℤ))
    (hv : Unit J v) : ‖P.velocity r y v - fieldOp I v‖ ≤ u^(-730:ℤ) := by
  rw [velocity,field_axes,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ↥I, u^(-740:ℤ) := sum_le_sum fun i _ => by
      rw [← smul_sub,generator,add_sub_cancel_left,norm_smul,complex_norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv i (P.left_subset i.property))).trans
        (P.differ_small h hx hy i)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact h.raise (h.card_le P.left_subset) (by decide)

lemma velocity_norm (hx : x ∈ P.active) (hy : ∀ z ∈ J, |y z-x z| ≤ u^(-300:ℤ))
    (hv : Unit J v) : ‖P.velocity r y v‖ ≤ u^(2:ℤ) := by
  refine (norm_le_norm_sub_add _ (fieldOp I v)).trans
    (h.add_le (P.velocity_close h hx hy hv) ?_ (by decide) (by decide : (1:ℤ)<2))
  rw [zpow_one]
  exact P.field_small h fun z hz => hv z (P.left_subset hz)

end CoreProblem

end Rotation

end Mbl.Heisenberg
