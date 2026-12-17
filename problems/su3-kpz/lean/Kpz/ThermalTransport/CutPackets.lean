import Kpz.ThermalTransport.CutAverages
import Kpz.ThermalTransport.Family
import Kpz.ThermalTransport.TimeLimit

/-!
# Applying a physical cut to a finite wave

The cut equation is preserved under any finite spatial wave. Multiplying
its normalized spin by the square root of the susceptibility restores the
units of the microscopic current.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

variable {G} {q : One d} {C : ℝ} {k : ℝ} {W : ℕ}

namespace PhysicalCut

def spatialWave (G : GibbsLimit η β) (q : One d) (k : ℝ) (W : ℕ) :=
  ((Real.sqrt (G.susceptibility q)):ℂ) • G.equilibrium.packet k W

theorem spatialWave_current (hp : 0 < G.susceptibility q) (k : ℝ) (W : ℕ) :
    spatialWave G q k W (G.normalizedCurrent q) =
      G.equilibrium.packet k W (G.form.embed (spinCurrent η q)) := by
  have h : (Real.sqrt (G.susceptibility q):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  rw [spatialWave,smul_apply,normalizedCurrent,map_smul,
    smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ h,one_smul]

theorem packet_commute (R : G.PhysicalCut q) (x : G.form.H) :
    G.equilibrium.packet k W (R.T x) = R.T (G.equilibrium.packet k W x) :=
  G.equilibrium.packet_commute k W R.spatial x

theorem packet_prodOp (R : ℕ → G.PhysicalCut q) (L : List (ℕ × ℕ)) (x : G.form.H) :
    G.equilibrium.packet k W (prodOp (operator R) L x) =
      prodOp (operator R) L (G.equilibrium.packet k W x) := by
  have hh : Commute (G.equilibrium.packet k W) (prodOp (operator R) L) :=
    commute_prodOp L (fun p _ => ContinuousLinearMap.ext ((R p.1).packet_commute))
  exact DFunLike.congr_fun hh.eq x

def packetCut (R : G.PhysicalCut q) (k : ℝ) (W : ℕ) :
    Cut G.form.U (spatialWave G q k W (G.normalizedCurrent q)) :=
  mappedCut R.toCut (spatialWave G q k W)
    (by
      intro t x
      change (Real.sqrt (G.susceptibility q):ℂ) •
        G.equilibrium.packet k W (G.equilibrium.U t x) = _
      rw [Equilibrium.packet_time,spatialWave,smul_apply,map_smul]
      rfl)
    (by
      intro x
      rw [spatialWave,smul_apply,smul_apply,
        R.packet_commute,map_smul])

lemma packetCut_bound (R : G.PhysicalCut q)
    (hb : ‖G.equilibrium.packet k W R.b‖ ≤ C) :
    ‖(R.packetCut k W).b‖ ≤ Real.sqrt (G.susceptibility q) * C := by
  change ‖(Real.sqrt (G.susceptibility q):ℂ) • G.equilibrium.packet k W R.b‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

theorem cut_cost (R : ℕ → G.PhysicalCut q) (hp : 0 < G.susceptibility q)
    (hb : ∀ s : ℕ, 1 ≤ s → ‖G.equilibrium.packet k W (R s).b‖ ≤ C * (s:ℝ)^2)
    {L : List (ℕ × ℕ)} (hL : Valid L) :
    Cut.Costed G.form.U (G.equilibrium.packet k W (G.form.embed (spinCurrent η q)))
      (prodOp (operator R) L) (Real.sqrt (G.susceptibility q) * C * cost L) := by
  rw [← spatialWave_current hp]
  exact Cut.costed_product (fun s => (R s).packetCut k W)
    (fun s hs => by rw [mul_assoc]; exact (R s).packetCut_bound (hb s hs)) hL

end PhysicalCut

end Kpz.ThermalTransport.GibbsLimit
