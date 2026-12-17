import Kpz.ThermalPressure.Polarization
import Kpz.ThermalCurrent.VertexLocal
import Kpz.LaxFamily.Create

/-!
# Response at finite volume with a complex bulk coupling
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable (η θ : Bond d) (z : ℂ)

def interior (n : ℕ) := -(η.HZ 0 (n+1) + z • θ.HZ 0 (n+1))

def insertion (X Y : Term α d) (n : ℕ) :=
  thA (0:Fin (n+1)) (-(X + z • Y))

def simple (X Y : One d) (n : ℕ) :=
  loc (0:Fin (n+1)) (-(X + z • Y))

lemma sample_eq (X Y : Term α d) (n : ℕ) :
    sample η θ z X Y n =
      generating (siteHom α _ (interior η θ z n)) (insertion z X Y n) := by
  funext w
  change (numerator η θ (fun _ => w • X) (fun _ => w • Y) n z 0 / openPartition η θ n z) = _
  have hp := partition_ne_zero _ 1 (free_herm (α:=α) (n:=n) η)
  rw [free] at hp
  rw [numerator,openPartition,←ratio_site α,free,div_div_div_cancel_right₀ hp]
  have he : siteHom α _ (interior η θ z n) + w • insertion z X Y n =
      -(inserted η (w • X) n + z • inserted θ (w • Y) n) := by
    simp only [interior,insertion,inserted,free,map_neg,map_add,map_smul,smul_add,
      smul_neg,smul_comm z w]
    abel
  have hc : (Fintype.card (α × Cfg d (n+1)):ℂ)⁻¹ ≠ 0 := by positivity
  rw [generating,exponent,he]
  simp only [ntr,partition,weight,one_smul,interior,map_neg]
  rw [mul_div_mul_left _ _ hc]

lemma sample_one {n : ℕ} (hn : openPartition η θ n z ≠ 0) (X Y : Term α d) :
    sample η θ z X Y n 0 = 1 := by
  change (numerator η θ (fun _ => (0:ℂ) • X) (fun _ => (0:ℂ) • Y) n z 0 / _) = _
  suffices numerator η θ (fun _ => (0:ℂ) • X) (fun _ => (0:ℂ) • Y) n z 0 =
      openPartition η θ n z from by rw [this,div_self hn]
  simp only [numerator,zero_smul,inserted,map_zero,add_zero,free,←map_smul,←map_add,
    ratio_site,openPartition]

lemma sample_traceless {X Y : Term α d} (hx : ptrA X = 0) (hy : ptrA Y = 0) (n : ℕ) :
    deriv (sample η θ z X Y n) 0 = 0 := by
  rw [sample_eq]
  apply generating_zero
  rw [insertion,ptrA_vertex,←ptrAL_apply,map_neg,map_add,map_smul,ptrAL_apply,ptrAL_apply,
    hx,hy,smul_zero,add_zero,neg_zero,loc_zero]

lemma simple_eq (X Y : One d) (n : ℕ) :
    sample η θ z (siteHom Unit _ X) (siteHom Unit _ Y) n =
      generating (interior η θ z n) (simple z X Y n) := by
  rw [sample_eq,insertion,←map_smul,←map_add,←map_neg,thA_site,generating_site,simple]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sample_tensor {T : ι → Mat α} {u : ℂ}
    (ht : ∀ i j, ntr (T i * T j) = if i = j then u else 0)
    (X Y : ι → One d) (n : ℕ) :
    secondCoeff (sample η θ z (coupled T X) (coupled T Y) n) =
      u * ∑ i, secondCoeff (sample η θ z (siteHom Unit _ (X i)) (siteHom Unit _ (Y i)) n) := by
  have he : insertion z (coupled T X) (coupled T Y) n =
      coupled T (fun i => simple z (X i) (Y i) n) := by
    simp only [insertion,coupled,simple,Finset.smul_sum,←Finset.sum_add_distrib,←Finset.sum_neg_distrib,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←kronecker_smul,←kronecker_add,←neg_one_smul ℂ,←kronecker_smul,neg_one_smul,thA_kron,auxHom_apply,siteHom_apply,
      ←mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [sample_eq,he,generating_tensor _ ht]
  simp only [simple_eq]

end Kpz.ThermalPressure
