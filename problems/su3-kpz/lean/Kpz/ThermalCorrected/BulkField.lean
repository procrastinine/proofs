import Kpz.ThermalCorrected.LastField
import Kpz.ThermalCorrected.FieldBond

/-!
# A commuting field in the bulk two-spin function

One may evolve the spins with a Hamiltonian including the full
field. Its time evolution on neutral spins agrees with the original
one. Dropping the last field then has vanishing effect on the
correlation at any fixed separation and positive time.
-/

noncomputable section
open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalTransport.FiniteRow

variable {d n r : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β t : ℝ}

def completedSpin (η : Bond d) (β : ℝ) (p q : One d) (t : ℝ) (x : ℤ) (n : ℕ) :=
  let H := chainH η n + loc (Fin.last (edges n)) p
  (gibbs H β (loc (middle n).castSucc q*evo H t (inBox n 0 (translate x (spinDensity q))))).re

theorem lastField_limit (η : Bond d) (hp : pᴴ = p) (q : One d) (β : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    Tendsto (fun n => completedSpin η β p q t x n - finiteSpin η β q t x n) atTop (𝓝 0) := by
  obtain ⟨C,ρ,hρ,h₁,hb⟩ := pair_lastField_bound η hp q β ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h₁).const_mul C
  rw [mul_zero] at hl
  obtain ⟨r,hr,hεr⟩ := (hb.and (hl.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_ge_atTop (4*r+4+x.natAbs)] with n hn
  obtain ⟨j,hj,hX⟩ := inBox_spin_at q x n (by omega)
  simp only [offset,middle,Fin.val_castSucc] at hj
  let i : Fin (edges n) := ⟨j.val,by unfold edges; omega⟩
  have he : j = i.castSucc := Fin.ext rfl
  have ha : Inside n r (middle n) := by unfold Inside middle edges; simp only; omega
  have hi : Inside n r i := by unfold Inside i edges; simp only; omega
  rw [dist_zero_right,completedSpin,finiteSpin,hX,he,← Complex.sub_re,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_lt ((hr n _ _ ha hi).trans_lt hεr)

theorem complete_field (η : Bond d) (hp : pᴴ = p) (x : ℝ) (n : ℕ) :
    (affineBond η (fieldBond hp) x).HZ 0 (n+1) + loc (Fin.last n) ((x:ℂ) • p) =
      η.HZ 0 (n+1) + (x:ℂ) • ∑ i : Fin (n+1), loc i p := by
  rw [affineBond_HZ,fieldBond_HZ,loc_smul,Fin.sum_univ_castSucc,smul_add,add_assoc]

theorem polar_completed (hc : η.Conserves p) (hp : pᴴ = p) (hq : Commute p q)
    (hb : β ≠ 0) (t : ℝ) (x : ℤ) :
    polarSpin η β p q t x =ᶠ[atTop]
      completedSpin (affineBond η (fieldBond hp) (-β⁻¹)) β (((-β⁻¹:ℝ):ℂ) • p) q t x := by
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  obtain ⟨j,_,hX⟩ := inBox_spin_at q x n hn
  have he : fieldEnergy η β p (edges n) = β • (η.HZ 0 (edges n+1) +
      ((-β⁻¹:ℝ):ℂ) • ∑ i : Fin (edges n+1), loc i p) := by
    rw [fieldEnergy,Complex.coe_smul,smul_add,smul_smul,mul_neg,mul_inv_cancel₀ hb,neg_smul,one_smul,sub_eq_add_neg]
  rw [polarSpin,completedSpin,chainH,chainH,complete_field,he,gibbs_scale,hX,
    evo_add_of_commute ((η.HZ_comm_total hc 0 _).symm.smul_left _)
      ((site_total hq.symm j).symm.smul_left _)]

end Kpz.ThermalTransport.FiniteRow
