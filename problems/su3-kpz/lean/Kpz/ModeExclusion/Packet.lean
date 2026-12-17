import Kpz.ModeExclusion.SpinLimit

/-!
# Correlations of traveling spatial averages

All observables are averaged over an interval of the same length d,
with normalization by its square root. Spatial and temporal stationarity
turn each pair of traveling averages into a single lag of the two-time
correlation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

def correlation (U : ℝ → H →ₗᵢ[ℝ] H) (A B : ℝ → H) : Kernel :=
  fun t x => ⟪U t (A x),U 0 (B 0)⟫

def Homogeneous (U : ℝ → H →ₗᵢ[ℝ] H) (A B : ℝ → H) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ x y,
    ⟪U (s+t) (A x),U s (B y)⟫ = correlation U A B t (x-y)

def packet (A : ℝ → H) (d x : ℝ) : H :=
  Real.sqrt d • flat.average A (d*x) d

lemma WhiteBlock.shift (h : WhiteBlock A r M) (V : H →ₗᵢ[ℝ] H) (a : ℝ) :
    WhiteBlock (fun x => V (A (a+x))) r M where
  continuous := V.continuous.comp (h.continuous.comp (by fun_prop))
  bound := fun x => by rw [V.norm_map]; exact h.bound _
  disjoint := fun x y hxy => by
    rw [V.inner_map_map]
    exact h.disjoint _ _ (by simpa only [add_sub_add_left_eq_sub] using hxy)

lemma WhiteBlock.bounded (ha : WhiteBlock A r M) (U : ℝ → H →ₗᵢ[ℝ] H) :
    BoundedSpin (correlation U A A) r M where
  measured := fun t _ =>
    ((U t).continuous.comp ha.continuous |>.inner continuous_const).measurable
  bound := fun t _ x => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    nlinarith [ha.bound x,ha.bound 0,sq_nonneg (‖A x‖-‖A 0‖)]
  outside := fun x hx => by
    rw [correlation,LinearIsometry.inner_map_map]
    exact ha.disjoint x 0 (by simpa using hx)

variable [CompleteSpace H]

lemma packet_bound (ha : WhiteBlock A r M) (hr : 0 < r)
    (d : ℝ) (hd : 0 < d) (x : ℝ) : ‖packet A d x‖^2 ≤ M * flat.K * r := by
  rw [packet,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hd.le]
  exact flat.average_variance ha hr _ hd

lemma packet_shift (U : H →ₗᵢ[ℝ] H) (A : ℝ → H) (d x : ℝ) :
    U (packet A d x) = Real.sqrt d • flat.average (fun y => U (A (d*x+y))) 0 d := by
  simp only [packet,Pulse.average,map_smul,zero_add]
  rw [← LinearIsometry.integral_comp_comm]

lemma packet_inner (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (hc : Homogeneous U A B) {d s t : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) :
    ⟪U (s+t) (packet A d x),U s (packet B d y)⟫ =
      flat.sample (d*(x-y)) d (correlation U A B t) := by
  rw [packet_shift,packet_shift,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,Real.mul_self_sqrt hd.le,
    ← flat.average_inner (ha.shift (U (s+t)) (d*x)) (hb.shift (U s) (d*y)),Pulse.sample]
  refine congrArg (d * ·) (integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only [Pulse.cross]
  rw [hc s t hs ht]
  congr 1
  ring

lemma packet_lag (ha : WhiteBlock A r M) (hc : Homogeneous U A A)
    (v d : ℝ) (hd : 0 < d) (i j : ℕ) :
    ⟪evolving U (packet A) v d (i+(j+1)),evolving U (packet A) v d i⟫ =
      flat.lag (correlation U A A) v d j := by
  rw [evolving,evolving,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,
    packet_inner ha ha hc hd (by positivity) (by positivity),Pulse.lag]
  congr 1
  ring

end Kpz.ModeExclusion
