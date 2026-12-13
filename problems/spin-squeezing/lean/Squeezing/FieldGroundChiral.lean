module

public import Squeezing.FieldGroundGauge

@[expose] public section

/-!
# Site rotations through opposite angles

The sign of each rotation is arbitrary. All sites have the same cosine,
so the part of the transformed field along X is uniform. Its remaining
component is a sum of local Y spins and commutes with the total Y spin.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture HybridCasimir
open scoped InnerProductSpace

variable {N : ℕ}

/-- A product of local rotations, written as one diagonal phase. -/
def angles (b : Fin N → Bool) (θ : ℝ) (x : Config N) : ℝ :=
  ∑ i, if x i then (if b i then θ else -θ) else 0

theorem local_y (i : Fin N) (v : Space N) (x : Config N) :
    transverseSite i 1 0 v x = z x i * (-Complex.I) * v (ChainOperators.flip i x) := by
  change z x i * (((0:ℝ):ℂ)*v x + (-((1:ℝ):ℂ)*Complex.I)*v (ChainOperators.flip i x)) = _
  push_cast
  ring

theorem commute_y (i j : Fin N) : Commute (transverseSite i 1 0) (transverseSite j 1 0) := by
  by_cases hij : i=j
  · subst j
    exact Commute.refl _
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  have hf : ChainOperators.flip i (ChainOperators.flip j x) =
      ChainOperators.flip j (ChainOperators.flip i x) := by
    funext k
    by_cases h : k=i
    · subst k
      simp [ChainOperators.flip,hij]
    · simp [ChainOperators.flip,h]
  have hz : z (ChainOperators.flip i x) j = z x j := by
    simp [z,ChainOperators.flip,Ne.symm hij]
  have hz' : z (ChainOperators.flip j x) i = z x i := by
    simp [z,ChainOperators.flip,hij]
  change transverseSite i 1 0 (transverseSite j 1 0 v) x =
    transverseSite j 1 0 (transverseSite i 1 0 v) x
  simp only [local_y,hf,hz,hz']
  ring

variable (b : Fin N → Bool) (θ : ℝ)

theorem angles_flip (i : Fin N) (x : Config N) :
    (-angles b θ) x - (-angles b θ) (ChainOperators.flip i x) =
      if x i then -(if b i then θ else -θ) else (if b i then θ else -θ) := by
  simp only [Pi.neg_apply,angles,neg_sub_neg,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · cases hx : x i <;> simp [ChainOperators.flip,hx]
  · intro j _ h
    simp [ChainOperators.flip,h]
  · simp

theorem angles_site (i : Fin N) :
    dressed (-angles b θ) (sx i) =
      (Real.cos θ:ℂ) • sx i +
        (Real.sin (if b i then θ else -θ):ℂ) • transverseSite i 1 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change dressed (-angles b θ) (sx i) v x =
    (Real.cos θ:ℂ) * (sx i v x) +
      (Real.sin (if b i then θ else -θ):ℂ) * transverseSite i 1 0 v x
  rw [dressed_sx,angles_flip,local_y]
  have hs : sx i v x = (1/2:ℂ)*v (ChainOperators.flip i x) := rfl
  rw [hs]
  have hp (t : ℝ) : phase t = Complex.cos (t:ℂ) + Complex.sin (t:ℂ)*Complex.I := by
    rw [phase,mul_comm,Complex.exp_mul_I]
  rw [hp]
  cases hb : b i <;> cases hx : x i <;> simp [z,hx] <;> ring

theorem angles_bracket :
    dressed (-angles b θ) (jx N)*jy N - jy N*dressed (-angles b θ) (jx N) =
      ((Real.cos θ:ℂ)*Complex.I) • jz N := by
  let Y := ∑ i : Fin N, (Real.sin (if b i then θ else -θ):ℂ) • transverseSite i 1 0
  have hc : Commute Y (jy N) := by
    unfold Y jy transverse
    apply Commute.sum_left
    intro i _
    apply HybridQuench.commute_scalar
    apply Commute.sum_right
    intro j _
    exact commute_y i j
  have he : dressed (-angles b θ) (jx N) = (Real.cos θ:ℂ) • jx N + Y := by
    rw [dressed_sum]
    simp only [angles_site,Finset.sum_add_distrib,jx,Finset.smul_sum,Y]
  have hb : jx N*jy N-jy N*jx N = Complex.I • jz N := (spin_algebra N).1
  rw [he, add_mul, mul_add, hc.eq, add_sub_add_right_eq_sub]
  apply ContinuousLinearMap.ext
  intro v
  have ht : jx N (jy N v) - jy N (jx N v) = Complex.I • jz N v :=
    congrArg (fun A : Op N => A v) hb
  change (Real.cos θ:ℂ) • jx N (jy N v) - jy N ((Real.cos θ:ℂ) • jx N v) =
    ((Real.cos θ:ℂ)*Complex.I) • jz N v
  rw [map_smul,←smul_sub,ht,smul_smul]

theorem angle_pattern : Pattern (dressed (-angles b θ) (jx N)) (Real.cos θ) (|θ|/2) := by
  refine ⟨dressed_hermitian _ (x_symmetric N), dressed_frequency _, angles_bracket b θ,
    dressed_x_norm _, dressed_close _ (abs_nonneg _) ?_, Real.cos_le_one _⟩
  intro i x
  rw [angles_flip]
  split <;> split <;> simp

variable {K : Op N} {a h E e m q : ℝ} {g ψ : Space N}

/-- In the laboratory basis the perturbing field and the spin readout
remain uniform. -/
def chiral (b : Fin N → Bool) (θ : ℝ) (K : Op N) (a : ℝ) : Op N :=
  dressed (angles b θ) (ChargeTorque.system K a)

theorem chiral_symmetric (hk : Rotational K) (a : ℝ) :
    (chiral b θ K a).toLinearMap.IsSymmetric :=
  dressed_hermitian _ (ChargeTorque.hermitian hk a)

theorem chiral_charge (hk : Rotational K) (a : ℝ) :
    Commute (chiral b θ K a) (jz N) :=
  dressed_charge _ (ChargeTorque.charge hk a)

theorem chiral_ground (hk : Rotational K) (a h : ℝ) :
    ∃ e ψ, Ground (field (chiral b θ K a) (jx N) h) e ψ :=
  ground_exists ((chiral_symmetric b θ hk a).sub
    (LinearMap.IsSymmetric.smul (Complex.conj_ofReal h) (x_symmetric N)))

def chiralCost (N : ℕ) (a h m : ℝ) : ℝ :=
  (1/(2*m)+1)^2/m^2 * ((ratio N a h + 3/N)/(4*m))

theorem chiral_witness {v : Space N} (hn : 0 < (N:ℝ)) (hm : 0 < m)
    (hv : ‖v‖ = 1) (hx : m*N ≤ expval (jx N) v)
    (hV : 4*m*‖jz N v‖^2 ≤ N*ratio N a h+3) :
    squeezeWitness v (chiralCost N a h m) := by
  let B := (N*ratio N a h+3)/(4*m)
  have ht : ‖jz N v‖^2 ≤ B := (le_div_iff₀' (by positivity : 0 < 4*m)).mpr hV
  have hb := (sq_nonneg _).trans ht
  have hu : tiltCost m (Real.sqrt B)/N = chiralCost N a h m := by
    unfold tiltCost chiralCost
    rw [show Real.sqrt B/(2*m)+Real.sqrt B = (1/(2*m)+1)*Real.sqrt B by ring,
      mul_pow,Real.sq_sqrt hb]
    unfold B
    field_simp
  rw [←hu]
  exact tilted_witness hn hm hv hx (Real.le_sqrt_of_sq_le ht)

/-- Arbitrary opposite angles of bounded magnitude may be applied to
the sites. The field can vary throughout the interval above the lower
threshold, with no spectral conditions on the exchange graph. -/
theorem chiral_response {d : ℝ} {v : Space N} (hk : Rotational K)
    (g₀ : Ground K E g) (gs : Ground (field (chiral b θ K a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hm : 0 < m)
    (hθ : |θ| ≤ m) (hm' : m ≤ 1/2)
    (hu : ‖v‖ = 1) (hv : expval (ChargeTorque.system K a) v - E ≤ d*a)
    (hx : 2*m*N ≤ expval (jx N) v) (hs : 2*d*a ≤ m*h*N) :
    m*N ≤ expval (jx N) ψ ∧ 4*m*‖jz N ψ‖^2 ≤ N*ratio N a h+3 ∧
      squeezeWitness ψ (chiralCost N a h m) := by
  have hc : m ≤ Real.cos θ := by
    have ht := (abs_le.mp (Real.abs_cos_sub_cos_le θ 0)).1
    rw [Real.cos_zero,sub_zero] at ht
    linarith only [ht,hθ,hm']
  have hg := dressed_pullback (angles b θ) gs
  obtain ⟨hM,hV⟩ := (angle_pattern b θ).response hk g₀ hg ha hh hm
    (by linarith only [hθ]) hc hu hv hx hs
  rw [dressed_magnetization] at hM
  rw [gauge_charge,gauge_norm] at hV
  exact ⟨hM,hV,chiral_witness hn hm gs.unit hM hV⟩

theorem chiral_central (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (field (chiral b θ K a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hm : 0 < m)
    (hθ : |θ| ≤ m) (hm' : m ≤ 1/2)
    (ho : (2*m*N)^2 ≤ ‖jx N g‖^2) (hs : 6*a ≤ m*h*N) :
    m*N ≤ expval (jx N) ψ ∧ 4*m*‖jz N ψ‖^2 ≤ N*ratio N a h+3 ∧
      squeezeWitness ψ (chiralCost N a h m) := by
  have hc : m ≤ Real.cos θ := by
    have ht := (abs_le.mp (Real.abs_cos_sub_cos_le θ 0)).1
    rw [Real.cos_zero,sub_zero] at ht
    linarith only [ht,hθ,hm']
  have hu := dressed_pullback (angles b θ) gs
  obtain ⟨hM,hV⟩ := (angle_pattern b θ).central hk g₀ hg hq hu hn ha hh hm
    (by linarith only [hθ]) hc ho hs
  rw [dressed_magnetization] at hM
  rw [gauge_charge,gauge_norm] at hV
  exact ⟨hM,hV,chiral_witness hn hm gs.unit hM hV⟩

end Squeezing.FieldGround
