import Kpz.ThermalDefect.StackMap

/-!
# Conjugation of an incoming term by another register

Passing the second row through the physical probe leaves a conjugation
on the probe. It disappears to every order strictly below the length of
the cell, since the probe is then absent from the first insertion.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


variable {R : Gate κ d} {K : ℝ → Term κ d}

omit [NeZero d] in
private lemma pass_ad {P A S M : Mat ι}
    (ha : Aᴴ * A = 1) (hs : Sᴴ * S = 1)
    (hb : A * S * P = P * S * A) (h : Commute S M) :
    Ad P (Ad Aᴴ M) = Ad Sᴴ (Ad Aᴴ (Ad P M)) := by
  have h1 : A * S * P * Aᴴ = P * S := by
    rw [hb,Matrix.mul_assoc,mul_eq_one_comm.mp ha,Matrix.mul_one]
  have he : P * Aᴴ = Sᴴ * (Aᴴ * (P * S)) := by
    rw [← h1]
    simp only [← Matrix.mul_assoc, ha, hs,
      Matrix.one_mul]
  rw [← Ad_mul,he, Ad_mul, Ad_mul, Ad_mul, Ad_fixed (mul_eq_one_comm.mp hs) h]

def behind (K : ℝ → Term κ d) (F : ℝ → Term ι d) (u : ℝ) :=
  Ad ((gB ι (K u))ᴴ) (gA κ (F u))

omit [NeZero d] in
lemma behind_smooth (hk : Smooth K) (hf : Smooth F) : Smooth (behind K F) :=
  smooth_Ad (smooth_star (smooth_linear ((gB ι).toLinearMap.restrictScalars ℝ) hk))
    (smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf)

def probeInput (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ → Term κ d)
    (m : ℕ) (t : ℝ) := auxHom _ (Cfg d m) (gB ι (K t))

omit [NeZero d] in
lemma input_unit (ι : Type) [Fintype ι] [DecidableEq ι] (h : Intertwines Q R K)
    (m : ℕ) (t : ℝ) :
    (probeInput ι K m t)ᴴ * probeInput ι K m t = 1 := by
  rw [probeInput,conjTranspose_auxHom,gB_conjTranspose,← map_mul,← map_mul,
    h.unitary t,map_one,map_one]

omit [NeZero d] in
lemma input_smooth (ι : Type) [Fintype ι] [DecidableEq ι] (hk : Smooth K) (m : ℕ) :
    Smooth (probeInput ι K m) :=
  smooth_linear ((auxHom _ _).toLinearMap.restrictScalars ℝ)
    (smooth_linear ((gB ι).toLinearMap.restrictScalars ℝ) hk)

omit [NeZero d] in
lemma move_behind (h : Intertwines Q R K) (m : ℕ) [NeZero m] (F : ℝ → Term ι d) (t : ℝ) :
    Probe.moved Q (0:Fin m) m (behind K F) t =
      Ad (eA2 (Fin d) (eB2 ι (R.Ug (r:=m))))ᴴ
        (Ad (probeInput ι K m t)ᴴ (Probe.moved Q 0 m (fun u => gA κ (F u)) t)) := by
  have hs : (eA2 (Fin d) (eB2 ι (R.Ug (r:=m))))ᴴ *
      eA2 (Fin d) (eB2 ι (R.Ug (r:=m))) = 1 := by
    rw [← eA2_conjTranspose, ← eB2_conjTranspose, ← map_mul, ← map_mul,
      R.Ug_unitary.1, map_one, map_one]
  have ee : auxHom _ (Cfg d m) (behind K F t) =
      Ad (probeInput ι K m t)ᴴ (auxHom _ _ (gA κ (F t))) := by
    rw [behind,probeInput,Ad,Ad,map_mul,map_mul,conjTranspose_conjTranspose,
      conjTranspose_conjTranspose,conjTranspose_auxHom]
  rw [Probe.moved,Probe.moved,ee]
  exact pass_ad (input_unit ι h m t) hs (probe_second ι h m t) (source_left (F t) R.Ug)

lemma coeff_left (κ : Type) [Fintype κ] [DecidableEq κ] (Q : RationalSquare V)
    (hf : Smooth F) (hn : n < m) :
    coefficient Q m (fun u => gA κ (F u)) n = eA2 κ (coefficient Q m F n) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
  have h := Wire.coefficient_map (fun z => left_iff.mpr rfl b') Q
    (smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf) hf hn
  simpa [eA2_apply,incLeft,Fintype.sum_prod_type,ite_and] using
    Wire.entry_iff.mp h (a,b) a' i j

end Kpz.ThermalDefect
