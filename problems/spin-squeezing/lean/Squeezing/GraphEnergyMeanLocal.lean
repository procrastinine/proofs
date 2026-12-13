module

public import Squeezing.GraphEnergyMeanSelection
public import Squeezing.GraphEnergyTorque

@[expose] public section

/-!
# Cost of measuring one site in a bounded interaction

Only bonds touching the measured site suffer any change. In particular,
the row sum bound suffices for the measurement estimate irrespective of
the geometry, the signs of the couplings or the three anisotropies.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {σ A B : Op N} {D U M : ℝ} {T x y z : Mat N}
  {a b : Single}

structure Local (T : Mat N) (M : ℝ) : Prop where
  symm : T.IsSymm
  row : ∀ i, (∑ j, |T i j|) ≤ M

theorem Stable.add (hA : Stable A D) (hB : Stable B U) : Stable (A+B) (D+U) := by
  intro σ d a ha i
  rw [mean_add,pinch_add,mean_add]
  linarith only [hA σ d a ha i,hB σ d a ha i]

theorem Stable.scale (hA : Stable A D) (h : 0 ≤ U) :
    Stable ((U:ℂ) • A) (U*D) := by
  intro σ d a ha i
  rw [mean_scale,pinch_scale,mean_scale,←mul_add]
  exact mul_le_mul_of_nonneg_left (hA σ d a ha i) h

theorem pinch_invariant (ha : A*A=1) (hc : Commute A B) :
    pinch (halfProject A) B B = B := by
  rw [pinch_same,hc.eq,mul_assoc,ha,mul_one]
  push_cast
  module

theorem change_le (d : Density σ) (ha : ‖A‖ ≤ 1) (B : Op N) :
    mean σ B ≤ mean σ (pinch (halfProject A) B B) + ‖B‖ := by
  have he : ‖A*B*A‖ ≤ ‖B‖ := by
    calc
      _ ≤ ‖A*B‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ ‖A‖*‖B‖*1 := mul_le_mul (norm_mul_le _ _) ha (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_left (norm_nonneg _) ha
  rw [pinch_same,mean_scale,mean_add]
  linarith only [(abs_le.mp (mean_norm d B)).2,(abs_le.mp ((mean_norm d _).trans he)).1]

def bond (a : Single) (i j : Fin N) (t : ℝ) : Op N :=
  (t:ℂ) • (site a i * site a j)

theorem bond_norm (ha : Axis a) (i j : Fin N) (t : ℝ) :
    ‖bond a i j t‖ ≤ |t|/4 := by
  rw [bond,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hh := (norm_mul_le (site a i) (site a j)).trans
    (mul_le_mul (ha.site_norm i) (ha.site_norm j) (norm_nonneg _) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg t)]

theorem bond_change (d : Density σ) (ha : Axis a) (hb : Axis b)
    (k i j : Fin N) (t : ℝ) :
    mean σ (bond a i j t) ≤ mean σ (pinch (halfProject (localOp b k))
      (bond a i j t) (bond a i j t)) +
        ((if k=i then |t| else 0)+(if k=j then |t| else 0))/4 := by
  have h := (change_le d (hb.norm k) (bond a i j t)).trans
    (add_le_add_right (bond_norm ha i j t) _)
  split_ifs with hi hj hj
  · linarith only [h,abs_nonneg t]
  · rwa [add_zero]
  · rwa [zero_add]
  have hc : Commute (localOp b k) (bond a i j t) :=
    commute_scale ((commute_scale (site_commute b a k i hi) (1/2:ℂ)).mul_right
      (commute_scale (site_commute b a k j hj) (1/2:ℂ))) _
  rw [pinch_invariant (hb.square k) hc,add_zero,zero_div,add_zero]

theorem Local.stable (h : Local T M) (ha : Axis a) : Stable (component a T) (M/2) := by
  intro σ d b hb k
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => bond_change d ha hb k i j (T i j)
  have hc : ∑ i, |T i k| ≤ M := by
    apply le_trans _ (h.row k)
    exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg abs (h.symm.apply k i))
  simp only [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true] at hs
  have hr : (∑ i, ∑ j, if k=i then |T i j| else 0) ≤ M := by
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using h.row k
  change mean σ (∑ i, ∑ j, bond a i j (T i j)) ≤
    mean σ (pinch _ (∑ i, ∑ j, bond a i j (T i j)) (∑ i, ∑ j, bond a i j (T i j))) + _
  simp only [pinch_sum,mean_sum]
  linarith only [hs,hr,hc]

theorem stable_V (hx : Local x M) (hy : Local y M) (hz : Local z M) :
    Stable (V x y z) (3*M/2) := by
  rw [show 3*M/2 = M/2+M/2+M/2 by ring]
  exact ((hx.stable x_axis).add (hy.stable y_axis)).add (hz.stable z_axis)

end Squeezing.GraphEnergy.MeanField
