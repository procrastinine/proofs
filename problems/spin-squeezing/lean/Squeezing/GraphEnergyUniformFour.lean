module

public import Squeezing.GraphEnergyUniformMode

@[expose] public section

/-!
# A pressure estimate below a supporting uniform coupling
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ : ℝ}

theorem flat_square (σ : Op N) (A : Single) :
    mean σ (row A (flat N ()))^2 = quad (uniform N) (mag σ A)/4 := by
  rw [mean_row,div_pow,sq,Finset.sum_mul,quad]
  have he (i : Fin N) :
      flat N () i * mag σ A i * (∑ j, flat N () j * mag σ A j) =
      ∑ j, uniform N i j * (mag σ A i * mag σ A j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [←flat_prod]; ring
  norm_num [he]

theorem axial_score (x y z W : Mat N) (A : Single) (κ τ : ℝ) :
    (fun σ => energy x y z W A σ + axialMean σ κ τ) =
      energy (x+κ • uniform N) (y+κ • uniform N) (z+τ • uniform N) W A := by
  funext σ
  simp only [energy,classicalValue,quad_add,quad_scale,axialMean,flat_square]
  ring

def directionalRemainder (x y z W : Mat N) (D b : ℝ) :=
  directionalCost D (64*D) 4 (expense x+expense y+expense z+expense W)
    (frob x+frob y+frob z+frob W) b

theorem four_directional {τ : ℝ} (hn : 0 < N) (ha : A = X ∨ A = Y) (hc : Support w J q)
    (hx : Centered x D) (hy : Centered y D) (hz : Centered z D) (hw : Centered W D)
    (hd : 1 ≤ D) (hr : |a|+|b|+|c| ≤ D)
    (tx : Stiff (a • uniform N + x + κ • uniform N) J δ)
    (ty : Stiff (b • uniform N + y + κ • uniform N) J δ)
    (tz : Stiff (c • uniform N + z + τ • uniform N) J δ)
    (hη : 0 ≤ η) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η))
    (hb : 0 < r) (hu : r ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1)
    (ht : 0 < τ) (ht' : τ ≤ 1) (he : r*5 ≤ δ-η/2) :
    Capped (V (a • uniform N + x) (b • uniform N + y) (c • uniform N + z) + cross A Z W)
      (N*q + directionalRemainder x y z W D r - Real.log κ - Real.log τ/2) := by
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
  apply (four_estimate hA hx hy hz hw hd' w a b c).directional (δ:=δ-η/2)
    _ hn hb hu (by norm_num; exact he) hd (by norm_num) hr (by positivity) hk hk' ht ht'
    ((V_symmetric _ _ _).add (cross_symmetric hA z_axis hw.symm)) hcost
  rw [axial_score]
  exact four_stability hn ha hc tx ty tz hw.symm hη hp hm

def fullRemainder (x y z W : Mat N) (D b κ : ℝ) :=
  fullOverhead D (64*D) 4 (expense x+expense y+expense z+expense W)
    (frob x+frob y+frob z+frob W) b κ

theorem four_uniform (hn : 0 < N) (ha : A = X ∨ A = Y) (hc : Support w J q)
    (hx : Centered x D) (hy : Centered y D) (hz : Centered z D) (hw : Centered W D)
    (hd : 1 ≤ D) (hr : |a|+|b|+|c| ≤ D)
    (tx : Stiff (a • uniform N + x + κ • uniform N) J δ)
    (ty : Stiff (b • uniform N + y + κ • uniform N) J δ)
    (tz : Stiff (c • uniform N + z + κ • uniform N) J δ)
    (hη : 0 ≤ η) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η))
    (hb : 0 < r) (hu : r ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1) (he : r*5 ≤ δ-η/2) :
    Capped (V (a • uniform N + x) (b • uniform N + y) (c • uniform N + z) + cross A Z W)
      (N*q + fullRemainder x y z W D r κ) := by
  have hh := four_directional hn ha hc hx hy hz hw hd hr tx ty tz hη hp hm hb hu hk hk'
    hk hk' he
  intro σ d
  have ht := hh σ d
  unfold directionalRemainder directionalCost at ht
  unfold fullRemainder fullOverhead
  linarith only [ht]

theorem full_remainder_le (hu : 0 < u) (hr : 1 ≤ r) (hk : -Real.log κ ≤ r)
    (hx : SizeBound x (sizeFactor u * r)) (hy : SizeBound y (sizeFactor u * r))
    (hz : SizeBound z (sizeFactor u * r)) (hw : SizeBound W (sizeFactor u * r))
    (b : ℝ) : fullRemainder x y z W (rowBound u) b κ ≤ multiplier u b * r := by
  have hf : frob x+frob y+frob z+frob W ≤ 4*sizeFactor u*r := by
    linarith only [hx.frob,hy.frob,hz.frob,hw.frob]
  have he : expense x+expense y+expense z+expense W ≤ 4*257*sizeFactor u*r := by
    linarith only [hx.expense_le,hy.expense_le,hz.expense_le,hw.expense_le]
  have hd : 0 ≤ modeCost (rowBound u) := by unfold modeCost rowBound; positivity
  have hm : 1+128^2*(frob x+frob y+frob z+frob W) ≤
      (1+128^2*(4*sizeFactor u))*r := by linarith only [hf,hr]
  have hl : -Real.log κ + 128^2*(frob x+frob y+frob z+frob W)*|Real.log b| ≤
      (1+128^2*(4*sizeFactor u)*|Real.log b|)*r := by
    linarith only [hk,mul_le_mul_of_nonneg_right hf (abs_nonneg (Real.log b))]
  change _ + modeCost (rowBound u) * _ + _ ≤ _
  rw [multiplier]
  linarith only [he,mul_le_mul_of_nonneg_left hm hd,hl]

end Squeezing.GraphEnergy.Sharp
