import Kpz.Fluctuation.CutoffLimit
import Kpz.Profile.WavePhysical
import Kpz.LaxFamily.Exists

/-!
# Physical evolution of strongly converging inputs

The spectral argument starts with one normalized charge on a
left interval. Translation and linearity give the result on every
bounded rescaled interval. The finite-volume realization of time
evolution then extends it to the full measurement algebra.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

lemma field_smul (c : ℂ) (q : Mat (Fin d)) (b : ℕ → ℤ) (L : ℕ → ℕ) (N : ℕ) :
    field (c • q) b L N = c • field q b L N := by
  simp only [field,qL,qv,loc_smul,emb_smul,← Finset.smul_sum]
  rw [smul_comm]

lemma field_zero (b : ℕ → ℤ) (L : ℕ → ℕ) (N : ℕ) :
    field (0 : Mat (Fin d)) b L N = 0 := by
  simpa only [zero_smul] using field_smul 0 (0 : Mat (Fin d)) b L N

lemma left_scaled (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0)
    (hL : Sized L) (t : ℝ) :
    Strong (fun N => physical d t N (field q (leftStart L) L N)) := by
  by_cases hq : q = 0
  · subst q
    simp only [field_zero,map_zero]
    exact strong_zero
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := exists_physical hS hP (show q.IsHermitian from hh) hq ht
  let c := (Real.sqrt (chi q):ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (chi_pos hh hq)).ne'
  have ha := left_physical hJ hP hh ht hq t hL
  refine (ha.smul c).congr (.of_forall fun N => ?_)
  change c • physical d t N (field (c⁻¹ • q) _ _ N) = _
  rw [field_smul,map_smul,smul_inv_smul₀ hc]

lemma time_on_blocks (hd : 2 ≤ d) (t : ℝ) : OnBlocks (physical d t) := by
  intro b L q hb hL hh ht
  refine ((left_scaled hd hh ht hL t).translate (hb.sub (located_left hL))).congr
    (.of_forall fun N => ?_)
  change Sh _ (U _ (field q (leftStart L) L N)) = U _ (field q b L N)
  rw [← (swapBond d).U_Sh,field,map_smul,translate_block,add_sub_cancel]
  rfl

theorem physical_strong (hd : 2 ≤ d) (t : ℝ) : Propagates (physical d t) :=
  OnBlocks.propagates (fun _ => time_realized _) (time_on_blocks hd t)

end Kpz.Fluctuation
