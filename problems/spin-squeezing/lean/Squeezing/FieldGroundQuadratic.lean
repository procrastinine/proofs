module

public import Squeezing.FieldGroundRotational

@[expose] public section

/-!
# A field at the scale of a quadratic charge penalty

Given a rotationally invariant K and a positive coefficient a, apply the
field A a/N to K+aQ². Total-spin order within energy O(a) of the edge
of K determines whether this field can select a macroscopic polarization
with Heisenberg spin squeezing. The coefficient a may vary with volume.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert ChainOperators HybridGibbs HybridCasimir ChargeTorque Conjecture Filter

variable {N : ℕ} {K : Op N} {a E C r d A e m : ℝ} {v g ψ : Space N}

def scaledField (H : Op N) (a A : ℝ) : Op N := field H (jx N) (A*a/N)

theorem scaled_symmetric (hs : K.toLinearMap.IsSymmetric) (a A : ℝ) :
    (scaledField K a A).toLinearMap.IsSymmetric :=
  hs.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal (A*a/N)) (x_symmetric N))

theorem scaled_comparison (gs : Ground (scaledField (system K a) a A) e ψ)
    (hv : ‖v‖ = 1) (E : ℝ) :
    expval K ψ - E + a*‖jz N ψ‖^2 ≤ expval (system K a) v - E +
      A*a/N * (expval (jx N) ψ - expval (jx N) v) := by
  have h := gs.minimum v
  rw [hv, one_pow, mul_one, ←gs.mean, scaledField, field_form, field_form,
    system_energy K a ψ] at h
  linarith

theorem scaled_selection (g₀ : Ground K E g) (gs : Ground (scaledField (system K a) a A) e ψ)
    (hN : 0 < (N:ℝ)) (ha : 0 < a) (hA : 0 < A) (hm : 0 < m)
    (hv : ‖v‖ = 1) (he : expval (system K a) v - E ≤ C*a)
    (hx : m*N ≤ expval (jx N) v) (hstrong : 2*C ≤ A*m) :
    m/2*N ≤ expval (jx N) ψ ∧ ‖jz N ψ‖ ≤ Real.sqrt (C+A/2) ∧
    squeezeWitness ψ (tiltCost (m/2) (Real.sqrt (C+A/2))/N) := by
  have h := scaled_comparison gs hv E
  have hlow := g₀.minimum ψ
  rw [gs.unit, one_pow, mul_one] at hlow
  have h1 : m/2*N ≤ expval (jx N) ψ := by
    have hpos := mul_nonneg ha.le (sq_nonneg ‖jz N ψ‖)
    have ht : 0 ≤ C*a + A*a/N * (expval (jx N) ψ - expval (jx N) v) := by
      linarith only [h, hlow, he, hpos]
    field_simp at ht
    rw [zero_mul] at ht
    apply (mul_le_mul_iff_of_pos_left hA).mp
    linarith only [nonneg_of_mul_nonneg_right ht ha, mul_le_mul_of_nonneg_left hx hA.le,
      mul_le_mul_of_nonneg_left hstrong hN.le]
  have h2 : ‖jz N ψ‖ ≤ Real.sqrt (C+A/2) := by
    apply Real.le_sqrt_of_sq_le
    apply (mul_le_mul_iff_of_pos_left ha).mp
    have hm' : expval (jx N) ψ - expval (jx N) v ≤ N/2 := by
      linarith only [(abs_le.mp (mean_magnitude ψ gs.unit)).2, hx,
        mul_pos hm hN]
    have ht := mul_le_mul_of_nonneg_left hm' (show 0 ≤ A*a/N by positivity)
    rw [show A*a/N*(N/2) = A*a/2 by field_simp] at ht
    linarith only [h, hlow, he, ht]
  exact ⟨h1,h2,tilted_witness hN (by positivity) gs.unit h1 h2⟩

/-- The reverse implication needs only the contrast. In particular, the
field cannot polarize a family lacking total-spin order on the energy
scale of the axial penalty. -/
theorem scaled_order (hk : Rotational K) (g₀ : Ground K E g)
    (gs : Ground (scaledField (system K a) a A) e ψ)
    (hN : 0 < (N:ℝ)) (ha : 0 < a) (hA : 0 < A) (hm : 0 < m)
    (hx : m*N ≤ expval (jx N) ψ) :
    expval K ψ - E ≤ (1/4+A)*a ∧ m^2*(N:ℝ)^2 ≤ expval (casimir N) ψ := by
  obtain ⟨_,w,hw,hz,hq⟩ := central_trial hk g₀
  have ht := scaled_comparison gs hw.unit E
  rw [system_energy, hw.mean] at ht
  have hdiff : expval (jx N) ψ - expval (jx N) w ≤ N := by
    linarith only [(abs_le.mp (mean_magnitude ψ gs.unit)).2,
      (abs_le.mp (mean_magnitude w hw.unit)).1]
  have hbound := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ A*a/N by positivity)
  rw [div_mul_cancel₀ _ hN.ne'] at hbound
  constructor
  · linarith only [ht, hbound, mul_le_mul_of_nonneg_left (central_energy hz hw.unit hq) ha.le,
      mul_nonneg ha.le (sq_nonneg ‖jz N ψ‖)]
  · rw [casimir_form, ←mul_pow]
    have h := pow_le_pow_left₀ (mul_pos hm hN).le (hx.trans
      ((le_abs_self _).trans (mean_le_norm _ gs.unit))) 2
    linarith only [h, sq_nonneg ‖transverse N 1 0 ψ‖, sq_nonneg ‖jz N ψ‖]

variable {f : Family} {E₀ : ℕ → ℝ}

/-- The lower edges are those of K alone. -/
def RotationalEdges (D : Quadratic f) (E₀ : ℕ → ℝ) : Prop :=
  ∀ k, ∃ g, Ground (D.K k) (E₀ k) g

def TotalSpinOrder (D : Quadratic f) (E₀ : ℕ → ℝ) : Prop :=
  ∃ C r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∃ v : Space (f.sites k), ‖v‖ = 1 ∧
    expval (D.K k) v - E₀ k ≤ C*D.a k ∧
    r*(f.sites k : ℝ)^2 ≤ expval (casimir (f.sites k)) v

def QuadraticField (D : Quadratic f) : Prop :=
  ∃ A m B : ℝ, 0 < A ∧ 0 < m ∧ 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ (e : ℝ) (ψ : Space (f.sites k)),
    Ground (scaledField (f.H k) (D.a k) A) e ψ →
    m*f.sites k ≤ expval (jx (f.sites k)) ψ ∧ squeezeWitness ψ (B/f.sites k)

theorem large_order_size (f : Family) (hr : 0 < r) :
    ∀ᶠ k in atTop, 1 ≤ r*(f.sites k : ℝ)^2 := by
  have h : Tendsto (fun k => (f.sites k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp f.growing)
  exact (h.eventually (eventually_ge_atTop (1/r))).mono fun k hk =>
    (div_le_iff₀' hr).mp hk

/-- Arbitrary rotationally invariant interactions and arbitrary positive
quadratic coefficients, with the field and energy windows scaled to the
coefficient. -/
theorem rotational_iff (D : Quadratic f) (hE : RotationalEdges D E₀)
    (ha : ∀ᶠ k in atTop, 0 < D.a k) :
    TotalSpinOrder D E₀ ↔ QuadraticField D := by
  constructor
  · rintro ⟨C,r,hr,ho⟩
    let d := (2*|C|+1)/r
    let m := Real.sqrt (r/8)
    let A := 2*(d+3)/m
    have hd : 0 < d := by dsimp only [d]; positivity
    have hm : 0 < m := by dsimp only [m]; positivity
    have hA : 0 < A := by dsimp only [A]; positivity
    have hs : 2*C ≤ d*r := by
      unfold d
      rw [div_mul_cancel₀ _ hr.ne']
      linarith [le_abs_self C]
    have hstrong : 2*(d+3) ≤ A*m := (div_mul_cancel₀ _ hm.ne').symm.le
    refine ⟨A,m/2,tiltCost (m/2) (Real.sqrt (d+3+A/2)), hA, by positivity,
      by unfold tiltCost; positivity, ?_⟩
    filter_upwards [ha,ho,large_order_size f hr,family_nonempty f] with k hk h hN hn
    obtain ⟨v,hv,he,hv'⟩ := h
    obtain ⟨_,g₀⟩ := hE k
    obtain ⟨w,hw,hw',hx⟩ := rotational_trial (D.invariant k) g₀ hk hr hd hs hN hv he hv'
    intro e ψ g
    rw [D.hamiltonian] at g
    obtain ⟨h1,_,h3⟩ := scaled_selection g₀ g hn hk hA hm hw hw' hx hstrong
    exact ⟨h1,h3⟩
  · rintro ⟨A,m,B,hA,hm,_,hf⟩
    refine ⟨1/4+A,m^2,sq_pos_of_pos hm,?_⟩
    filter_upwards [ha,hf,family_nonempty f] with k hk h hn
    obtain ⟨e,ψ,g⟩ := ground_exists (scaled_symmetric (family_hermitian f k) (D.a k) A)
    obtain ⟨_,g₀⟩ := hE k
    have hx := (h e ψ g).1
    rw [D.hamiltonian] at g
    exact ⟨ψ,g.unit,scaled_order (D.invariant k) g₀ g hn hk hA hm hx⟩

end Squeezing.FieldGround
