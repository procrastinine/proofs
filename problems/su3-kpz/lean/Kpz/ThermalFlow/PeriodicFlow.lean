import Kpz.ThermalFlow.PeriodicBulk
import Kpz.YangianRange.Span

/-!
# Identifying the periodic Hamiltonian

The bulk expansion in open translation sums uses centered densities.
On a ring large enough to contain the interaction, their cyclic sum
agrees with the hierarchy Hamiltonian up to one scalar. No estimate
in the size of the ring is required.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}


variable (Q : RationalSquare V) {c : Flows}

def jointDensity (m : ℕ) (c : Flows) : Obs d (m+1) :=
  ∑ i ∈ c.support, padL d 0 (m+1) 0 (i+2) ((c i : ℂ) • traceFree (Density Q i))

lemma joint_trace (hw : width c ≤ m+1) : ntr (jointDensity Q m c) = 0 := by
  rw [jointDensity,ntr_sum]
  refine sum_eq_zero fun i hi => ?_
  have := width_le.mp hw i hi
  rw [ntr_pad (by omega),ntr_smul,traceFree_trace,mul_zero]

lemma joint_ends (hw : width c ≤ m+1) :
    Ends (fun L => combination (Density Q) L c - interval (jointDensity Q m c) L) := by
  let Y := fun i => (c i : ℂ) • traceFree (Density Q i)
  have he (L : ℕ) : combination (Density Q) L c =
      ∑ i ∈ c.support, interval (Y i) L := by
    rw [combination_sum]
    refine sum_congr rfl fun i _ => ?_
    exact (Complex.coe_smul _ _).symm.trans (interval_smul _ _ _).symm
  refine ⟨m,0,combination (Density Q) m c,?_⟩
  filter_upwards [eventually_ge_atTop m] with L hL
  rw [he,he,interval_join (n:=m) c.support (fun i => i+1) Y
    (fun i hi => Nat.le_of_succ_le_succ (width_le.mp hw i hi)) hL,
    jointDensity,add_sub_cancel_left,map_zero,zero_add]

def energyOffset (c : Flows) :=
  ∑ i ∈ c.support, (c i : ℂ) * ntr (Density Q i)

variable [NeZero L]

lemma joint_start (hw : width c ≤ m+1) (hL : m+1 ≤ L) :
    padL d 0 L 0 (m+1) (jointDensity Q m c) =
      Q.flowDensity 0 c - energyOffset Q c • 1 := by
  change padL d 0 L 0 (m+1) _ =
    (∑ i ∈ c.support, c i • Q.densityAt i 0) - energyOffset Q c • 1
  rw [jointDensity,map_sum,energyOffset,Finset.sum_smul,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := width_le.mp hw i hi
  rw [pad_nested (by omega) (by omega),zero_add,map_smul,traceFree,map_sub,map_smul,
    padL_one,Density.start _ _ (h.trans hL),smul_sub,smul_smul,Complex.coe_smul]

theorem periodic_joint (hw : width c ≤ m+1) (hL : m+1 ≤ L) :
    periodicSum L (jointDensity Q m c) =
      Q.flow L c - ((L:ℂ)*energyOffset Q c) • 1 := by
  rw [periodicSum_apply,Q.flow_density_sum]
  simp only [joint_start Q hw hL,map_sub,map_smul,map_one,Q.rotate_density (hw.trans hL),
    zero_add,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]

theorem periodic_expansion (hz : ntr A = 0) (ha : Ends (fun L => F L - interval A L))
    (he : Ends (fun L => F L - combination (Density Q) L c))
    (hw : width c ≤ m+1) (hL : m+1 ≤ L) :
    periodicSum L A = Q.flow L c - ((L:ℂ)*energyOffset Q c) • 1 := by
  refine Eq.trans (periodic_eq (hz.trans (joint_trace Q hw).symm) ?_ hL)
    (periodic_joint Q hw hL)
  exact ((he.sub ha).add (joint_ends Q hw)).congr (Eventually.of_forall fun L => by abel)

end Kpz.Yangian.Range
