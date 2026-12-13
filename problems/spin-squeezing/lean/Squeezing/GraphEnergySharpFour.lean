module

public import Squeezing.GraphEnergySharpQuadratic
public import Squeezing.SharpPressureExcess

@[expose] public section

/-!
# Sharp pressure for a diagonal interaction and one signed mixed component

Each spatial matrix has its own spectral decomposition. The argument
requires no common eigenbasis for the matrices or translation symmetry.
The same bound applies on either transverse axis and for either sign.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {A B : Single} {σ : Op N} {T U W x y z : Mat N}
  {D a b c r u J q δ η : ℝ}

def expense (T : Mat N) := diag T + 256*frob T

theorem Centered.estimate (h : Centered T D) (ha : Axis A) (hd : 0 ≤ D) (u r : ℝ) :
    Estimate (component A (r • uniform N + T))
      (fun σ => quad (r • uniform N + T) (mag σ A)/4) u D (1/4) |r| 1 (expense T) (frob T) := by
  obtain ⟨f⟩ := SharpPressure.decomposition_exists h.symm h.center hd h.row
  refine ⟨f.keep,inferInstance,f.mode,f.frame,f.center,?_,?_⟩
  · simpa only [Fintype.card_coe] using f.size
  intro σ d
  have hh := f.excess d ha ha (u/2) r
  change mean σ (component A (r • uniform N + T)) ≤ quad (r • uniform N + T) (mag σ A)/4 +
    SharpPressure.shortfall d (u/2)/4 + diag T + 256*frob T +
      |r| * fluctuations σ (flat N) + D*fluctuations σ f.mode at hh
  rw [expense]
  linarith only [hh]

theorem Centered.estimate_cross (h : Centered W D) (ha : Axis A) (hb : Axis B)
    (hd : 0 ≤ D) (u : ℝ) :
    Estimate (cross A B W) (fun σ => coupling W (mag σ A) (mag σ B)/4)
      u D (1/4) 0 1 (expense W) (frob W) := by
  obtain ⟨f⟩ := SharpPressure.decomposition_exists h.symm h.center hd h.row
  refine ⟨f.keep,inferInstance,f.mode,f.frame,f.center,?_,?_⟩
  · simpa only [Fintype.card_coe] using f.size
  intro σ d
  have h₁ := f.excess d ha hb (u/2) 0
  have h₂ := f.excess d hb ha (u/2) 0
  rw [zero_smul,zero_add,abs_zero] at h₁ h₂
  rw [coupling_comm h.symm] at h₂
  rw [expense,cross,mean_scale,mean_add,fluctuations,fluctuations]
  linarith only [h₁,h₂]

theorem four_estimate (ha : Axis A) (hx : Centered x D) (hy : Centered y D)
    (hz : Centered z D) (hw : Centered W D) (hd : 0 ≤ D) (u a b c : ℝ) :
    Estimate (V (a • uniform N + x) (b • uniform N + y) (c • uniform N + z) + cross A Z W)
      (energy (a • uniform N + x) (b • uniform N + y) (c • uniform N + z) W A)
      u D 1 (|a|+|b|+|c|) 4 (expense x+expense y+expense z+expense W)
      (frob x+frob y+frob z+frob W) := by
  have hh := (((hx.estimate x_axis hd u a).add (hy.estimate y_axis hd u b)).add
    (hz.estimate z_axis hd u c)).add (hw.estimate_cross ha z_axis hd u)
  rw [show 1/4+1/4+1/4+1/4=(1:ℝ) by norm_num,add_zero,show 1+1+1+1=(4:ℝ) by norm_num] at hh
  have he : energy (a • uniform N + x) (b • uniform N + y) (c • uniform N + z) W A =
      fun σ => quad (a • uniform N + x) (mag σ X)/4 + quad (b • uniform N + y) (mag σ Y)/4 +
        quad (c • uniform N + z) (mag σ Z)/4 + coupling W (mag σ A) (mag σ Z)/4 := by
    funext σ
    rw [energy,classicalValue]
    ring
  rw [he]
  exact hh

def remainder (x y z W : Mat N) (D b : ℝ) :=
  overhead D (64*D) 4 (expense x+expense y+expense z+expense W)
    (frob x+frob y+frob z+frob W) b N

theorem four_capped (hn : 0 < N) (ha : A = X ∨ A = Y) (hc : Support u J q)
    (hx : Centered x D) (hy : Centered y D) (hz : Centered z D) (hw : Centered W D)
    (hd : 1 ≤ D) (hr : |a|+|b|+|c| ≤ D)
    (tx : Stiff (a • uniform N + x) J δ) (ty : Stiff (b • uniform N + y) J δ)
    (tz : Stiff (c • uniform N + z) J δ)
    (hη : 0 ≤ η) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η))
    (hb : 0 < r) (hu : r ≤ 1) (he : r*5 ≤ δ-η/2) :
    Capped (V (a • uniform N + x) (b • uniform N + y) (c • uniform N + z) + cross A Z W)
      (N*q + remainder x y z W D r) := by
  have hA : Axis A := ha.imp_right Or.inl
  have hd' : 0 ≤ D := le_trans (by norm_num) hd
  have hx' := local_mono (present_local hx.toLocal hn a)
    (by linarith only [hr,abs_nonneg b,abs_nonneg c] : |a|+D ≤ 2*D)
  have hy' := local_mono (present_local hy.toLocal hn b)
    (by linarith only [hr,abs_nonneg a,abs_nonneg c] : |b|+D ≤ 2*D)
  have hz' := local_mono (present_local hz.toLocal hn c)
    (by linarith only [hr,abs_nonneg a,abs_nonneg b] : |c|+D ≤ 2*D)
  have hw' := local_mono hw.toLocal (by linarith only [hd'] : D ≤ 2*D)
  have hcost := four_cost hA hx' hy' hz' hw'
  rw [show 32*(2*D)=64*D by ring] at hcost
  exact (four_estimate hA hx hy hz hw hd' u a b c).capped
    (four_stability hn ha hc tx ty tz hw.symm hη hp hm)
    hn hb hu (by norm_num; exact he) hd (by norm_num) hr (by positivity)
    ((V_symmetric _ _ _).add (cross_symmetric hA z_axis hw.symm)) hcost

end Squeezing.GraphEnergy.Sharp
