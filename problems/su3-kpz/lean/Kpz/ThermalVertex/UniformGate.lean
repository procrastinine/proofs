import Kpz.ThermalVertex.Pair
import Kpz.ThermalVertex.Rescale
import Kpz.ThermalCurrent.VertexScaled

/-!
# Uniform spin response of rational gates

No formula for the eigenvalues of a gate is needed at large rapidity.
The sum rule gives a lower bound even when the number of distinct
eigenvalues varies with the register size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


variable {v : Fin N → ℝ} {K c C t u a : ℝ}

theorem pair_cost (A : Rep G α) (V : Rep G (Fin d)) (hA : ∀ b, ‖A.T b‖ ≤ t) :
    ‖pairX A V‖ ≤ t * Turn.cost V := by
  rw [pairX,Turn.cost,Finset.mul_sum]
  refine norm_sum_le_of_le _ fun b _ => ?_
  exact (tensor_norm _ _).trans (mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _))

variable [NeZero d] [Nonempty α]

theorem Mode.high (h : Mode V R a) (hv : 0 < V.cT) (hw : v ≠ 0) (hR : GateAt A V u R.R)
    (hu : u ≠ 0) (hc : 0 < c)
    (hA : ∀ b, ‖A.T b‖ ≤ t) (ha : c*t^2 ≤ A.cT) (hp : t * Turn.cost V ≤ |u|)
    (h₁ : 4 / (G.Cadj*c) ≤ C) (h₂ : G.Cadj ≤ C) :
    C⁻¹ * t^2 / u^2 ≤ a ∧ a ≤ C * t^2 / u^2 := by
  have hg := G.Cadj_pos
  have hC : 0 < C := hg.trans_le h₂
  obtain ⟨b,_⟩ := Function.ne_iff.mp hw
  obtain ⟨hL,hU⟩ := h.bounds hv hR b ((pair_cost A V hA).trans hp)
  rw [sq_abs] at hU
  have hi : 4 * C⁻¹ ≤ G.Cadj*c := by
    rw [← div_eq_mul_inv,div_le_iff₀ hC,mul_comm (G.Cadj*c)]
    exact (div_le_iff₀ (by positivity : 0 < G.Cadj*c)).mp h₁
  have he := mul_le_mul_of_nonneg_right hi (sq_nonneg t)
  have hb := mul_le_mul_of_nonneg_left ha hg.le
  have he' := mul_le_mul_of_nonneg_left (spin_variance hw hA) hg.le
  constructor
  · rw [div_le_iff₀ (sq_pos_of_ne_zero hu)]
    linarith only [hU,he,hb]
  · rw [le_div_iff₀ (sq_pos_of_ne_zero hu)]
    linarith only [hL,he',mul_le_mul_of_nonneg_right h₂ (sq_nonneg t),
      mul_nonneg hC.le (sq_nonneg t)]

theorem uniformGate (hV : SingleSpin V) (hv : 0 < V.cT) (hw : v ≠ 0)
    (hK : 1 ≤ K) (hc : 0 < c) : UniformGate V v K c := by
  obtain ⟨D,hD,h⟩ := sweep_bound V v
  let C := max D (max (4 / (G.Cadj*c)) G.Cadj)
  have hCD : D ≤ C := le_max_left ..
  have hC := hD.trans hCD
  obtain ⟨B,L,hB,hL,hg⟩ := good_of_gate V v hw hv hK hc hC
  refine ⟨B,max L (K * max D (Turn.cost V)),hB,hL.trans (le_max_left ..),?_⟩
  intro α _ _ _ A R s Λ hs hΛ hA ha hsec hR
  let t := K * s
  let u := Λ * s
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hk := zero_lt_one.trans_le hK
  have ht : 0 < t := mul_pos hk hs'
  have hl := (le_max_left _ _).trans hΛ
  have hu : 0 < u := mul_pos (zero_lt_one.trans_le (hL.trans hl)) hs'
  have hp (x : ℝ) (hx : x ≤ max D (Turn.cost V)) : t*x ≤ u := by
    unfold t u
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx hk.le).trans
      ((le_max_right _ _).trans hΛ)) hs'.le
  obtain ⟨b,_⟩ := Function.ne_iff.mp hw
  obtain ⟨a,hM⟩ := exists_mode (defect_total hR) hV hv b
  have hsA : 0 < A.cT := lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos ht)) ha
  have hd := singleSpin_of_sectors hsec.some hsA.ne'
  obtain ⟨hlo,hhi⟩ := hM.high hv hw hR hu.ne' hc hA ha
    ((hp _ (le_max_right ..)).trans (le_abs_self u))
    (C:=C) (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))
  refine hg α A R s Λ a hs hl hA ha hR hlo hhi
    (hM.aux (defect_total hR) hd hsA b v) ?_
  intro n
  have hdu := hp _ (le_max_left ..)
  rw [mul_comm] at hdu
  exact (h α A R t u a ht.le hA hu.ne' hR hM (hdu.trans (le_abs_self _)) n).trans
    (by change _ ≤ (n:ℝ)^3 * C * t^3 / u^4; gcongr)

end Kpz.ThermalVertex
