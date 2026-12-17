import Kpz.ThermalPressure.Origin

/-!
# Affine lines in the coefficients of the hierarchy

We keep one common cell size for all members of a finite family of flows.
The background bond and the inserted end spin depend linearly on the
coefficients. Consequently the pressure calculated on an affine line
agrees pointwise with the pressure of the interaction on that line.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


namespace Kpz.ThermalPressure

variable {a c : Flows} {L : Line Q m}

private lemma ofHerm_congr {X Y : Matrix (Cfg d 2) (Cfg d 2) ℂ} {hx : Xᴴ = X} {hy : Yᴴ = Y}
    (e : X = Y) : Bond.ofHerm X hx = Bond.ofHerm Y hy := by
  subst Y
  rfl

lemma bond_affine (Q : RationalSquare V) (ha : Periodic.width a + 1 ≤ m)
    (hc : Periodic.width c + 1 ≤ m) (t : ℝ)
    (h : Periodic.width (a + t • c) + 1 ≤ m) :
    Q.cellEnergy h = affineBond (Q.cellEnergy ha) (Q.cellEnergy hc) t := by
  unfold RationalSquare.cellEnergy openBond affineBond
  apply ofHerm_congr
  change toCfg ((Q.localTerm _).bond) =
    toCfg ((Q.localTerm _).bond) + t • toCfg ((Q.localTerm _).bond)
  simp only [LocalTerm.bond,RationalSquare.localTerm,map_add,map_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [← Complex.coe_smul,map_smul,toCfg_add,toCfg_smul,Complex.coe_smul]

omit [NeZero d] in
lemma response_affine (Q : RationalSquare V) (m : ℕ) [NeZero m]
    (F : ℝ → Term α d) (a c : Flows) (t : ℝ) :
    ThermalDefect.response Q m F (a + t • c) = ThermalDefect.response Q m F a +
      (t:ℂ) • ThermalDefect.response Q m F c := by
  let g := Finsupp.linearCombination ℝ
    (fun n => Complex.I • ThermalDefect.coefficient Q m F n)
  have he (x : Flows) : ThermalDefect.response Q m F x = encodeRegister α d m (g x) := rfl
  simp only [he,map_add,map_smul]
  rw [← Complex.coe_smul t (g c),map_smul]

omit [NeZero d] in
lemma spin_affine (Q : RationalSquare V) (m : ℕ) [NeZero m] (a c : Flows) (t : ℝ) :
    endSpin Q m (a + t • c) = offset (endSpin Q m a) (endSpin Q m c) t := by
  funext i
  simp only [endSpin,firstMap,bareMap,registerMap,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,response_affine,map_add,map_smul,offset]


lemma bare_base (η θ : Bond d) (X Y : One d) :
    bare η θ 0 X Y = bare η η 0 X 0 := by
  have e : affineBond η θ 0 = affineBond η η 0 := by
    apply ofHerm_congr
    rw [zero_smul,zero_smul]
  unfold bare quad
  refine congrArg (secondCoeff (E:=ℂ)) ?_
  funext w
  unfold test
  rw [← Complex.ofReal_zero,gauge_real,gauge_real,Complex.ofReal_zero,
    zero_smul,zero_smul,e]

def fullEnergy (Q : RationalSquare V) (b : ℂ) (hc : Periodic.width c + 1 ≤ m) :=
  b * ∑ i, bare (Q.cellEnergy hc) (Q.cellEnergy hc) 0 (endSpin Q m c i) 0

def fullSpeed (site : RowIndex k) (Q : RationalSquare V) (b : ℂ)
    (hc : Periodic.width c + 1 ≤ m) :=
  (ratio k (site.1.val+1) (site.2+1)).re * c 0 - 2 / (k:ℝ) * (fullEnergy Q b hc).re

lemma full_energy_line (L : Line Q m) (b : ℂ) (t : ℝ)
    (hc : Periodic.width (L.interaction t) + 1 ≤ m) :
    fullEnergy Q b hc = endEnergy L b t := by
  unfold fullEnergy endEnergy energy density Line.interaction
  rw [bond_affine Q L.base L.direction t hc,spin_affine]
  exact congrArg (b * ·) (Finset.sum_congr rfl fun i _ => (bare_base _ _ _ _).symm)

lemma full_speed_line (site : RowIndex k) (L : Line Q m) (b : ℂ) (t : ℝ)
    (hc : Periodic.width (L.interaction t) + 1 ≤ m) :
    fullSpeed site Q b hc = speed site L b t := by
  rw [fullSpeed,full_energy_line L b t hc]
  rfl

end Kpz.ThermalPressure
