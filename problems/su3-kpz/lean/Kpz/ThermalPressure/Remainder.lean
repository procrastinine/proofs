import Kpz.ThermalPressure.Taylor

/-!
# Interpolating centred end terms before estimating the quadratic remainder
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


structure Approximation (X Y A B : Term α d) (δ ε : ℝ) : Prop where
  size : 0 < δ
  small : δ ≤ 1/4
  gain : 0 < ε
  close : ε ≤ 1/4
  traceless : ptrA X = 0 ∧ ptrA Y = 0
  centered : ptrA A = 0 ∧ ptrA B = 0
  main : ‖A‖ + ‖B‖ ≤ δ/2
  error : ‖X-A‖ + ‖Y-B‖ ≤ ε * (δ/2)

def blend {E : Type} [AddCommGroup E] [Module ℂ E] (A X : E) (w : ℂ) :=
  A + w • (X-A)

variable {η θ : Bond d} {r C δ ε : ℝ} {z : ℂ} {X Y A B : Term α d}

omit [NeZero d] [Nonempty α] in
lemma Approximation.blended (p : Approximation X Y A B δ ε) (w : ℂ)
    (hw : w ∈ ball (0:ℂ) ε⁻¹) :
    ‖blend A X w‖ + ‖blend B Y w‖ ≤ δ := by
  unfold blend
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  rw [add_add_add_comm,size_entry]
  apply (add_le_add p.main (mul_le_mul (mem_ball_zero_iff.mp hw).le p.error
    (by positivity) (inv_nonneg.mpr p.gain.le))).trans_eq
  rw [inv_mul_cancel_left₀ p.gain.ne',add_halves]

omit [NeZero d] [Nonempty α] in
lemma ptr_blend (ha : ptrA A = 0) (hx : ptrA X = 0) (w : ℂ) :
    ptrA (blend A X w) = 0 := by
  rw [blend,←ptrAL_apply,map_add,map_smul,map_sub,ptrAL_apply,ptrAL_apply,hx,ha,
    sub_zero,smul_zero,add_zero]

namespace Disk

variable (h : Disk η θ r C) (hz : z ∈ ball (0:ℂ) r)

include h hz

lemma tube (hd : 0 < δ) (hs : δ ≤ 1/4) (hm : ‖X‖+‖Y‖ ≤ δ) :
    Tube (test η θ z X Y) δ C := by
  have ht : δ⁻¹*(‖X‖+‖Y‖) ≤ 1 := by
    rw [inv_mul_le_iff₀ hd,mul_one]
    exact hm
  refine ⟨hd,hs,zero_le_one.trans h.cost,h.test_diff hz _ _ ht,fun w hw => h.test_bound hz _ _ ?_⟩
  exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (by positivity)).trans ht

lemma gauge_quad (hd : 0 < δ) (hs : δ ≤ 1/4) (hm : ‖X‖+‖Y‖ ≤ δ)
    (hx : ptrA X = 0) (hy : ptrA Y = 0) :
    ‖gauge η θ z X Y - 1‖ ≤ 8*C*δ^2 := by
  have ht := (h.tube hz hd hs hm).quadratic (h.test_zero hz X Y) (h.test_traceless hz hx hy)
  simpa only [test,one_smul] using ht

lemma gauge_cubic (hd : 0 < δ) (hs : δ ≤ 1/4) (hm : ‖X‖+‖Y‖ ≤ δ)
    (hx : ptrA X = 0) (hy : ptrA Y = 0) :
    ‖gauge η θ z X Y - 1 - quad η θ z X Y‖ ≤ 16*C*δ^3 := by
  have ht := (h.tube hz hd hs hm).cubic (h.test_zero hz X Y) (h.test_traceless hz hx hy)
  simpa only [quad,test,one_smul] using ht

lemma interpolation (p : Approximation X Y A B δ ε) :
    ‖gauge η θ z X Y - 1 - (gauge η θ z A B - 1)‖ ≤ 4 * (8*C*δ^2) * ε := by
  let f := fun w => gauge η θ z (blend A X w) (blend B Y w) - 1
  have ht : Tube f ε (8*C*δ^2) := by
    have hc := zero_le_one.trans h.cost
    refine ⟨p.gain,p.close,by positivity,?_,?_⟩
    · exact (h.holomorphic hz isOpen_ball (A := blend A X) (B := blend B Y)
        (by unfold blend;fun_prop) (by unfold blend;fun_prop)
        fun w hw => (p.blended w hw).trans (p.small.trans (by norm_num))).sub_const _
    · intro w hw
      exact h.gauge_quad hz p.size p.small (p.blended w hw)
        (ptr_blend p.centered.1 p.traceless.1 w) (ptr_blend p.centered.2 p.traceless.2 w)
  simpa only [f,blend,one_smul,zero_smul,add_zero,add_sub_cancel] using ht.linear

lemma remainder (p : Approximation X Y A B δ ε) :
    ‖gauge η θ z X Y - 1 - quad η θ z A B‖ ≤ 4 * (8*C*δ^2) * ε + 16*C*δ^3 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gauge η θ z A B - 1) _).trans
    (add_le_add (h.interpolation hz p) (h.gauge_cubic hz p.size p.small ?_ p.centered.1 p.centered.2))
  exact p.main.trans (half_le_self p.size.le)

end Disk

end Kpz.ThermalPressure
