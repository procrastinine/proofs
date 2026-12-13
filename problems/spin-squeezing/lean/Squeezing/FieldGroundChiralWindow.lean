module

public import Squeezing.FieldGroundDressed

@[expose] public section

/-!
# The full field window on phase-modified exchange graphs

At small fields the lower bound on the contrast depends on parity.
The two-sided cost estimate holds for every ground vector at all
fields giving nonvanishing contrast, including fields of arbitrarily
small positive strength on odd graphs.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture HybridCasimir
  HybridQuench ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {e E h a β L q : ℝ} {ψ : Space N}

theorem dressed_moment (f : Config N → ℝ)
    (hk : Rotational K) (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) :
    a*‖jz N ψ‖^2 ≤ a/4+h*N/2 := by
  obtain ⟨E,t,g,g₀,hg,hq⟩ := central_ground hk
  have ht : t^2 ≤ 1/4 := by nlinarith [sq_abs t, abs_nonneg t]
  linarith only [dressed_axial f g₀ hg gs,mul_le_mul_of_nonneg_left ht ha,
    mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude ψ gs.unit)).2 hh]

theorem dressed_contrast (f : Config N → ℝ) (hk : Rotational K)
    (g₀ : Ground K E (plusX N)) (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ)
    (hf : ‖dressed (-f) (jx N)-jx N‖ ≤ N/16)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : Odd N ∨ 2*β*a ≤ h*N) :
    β/20*N ≤ expval (jx N) ψ := by
  obtain ⟨q,g,hg,hq,ht,ho⟩ := aligned_central hk g₀ hn
  rcases hs with hN|hs
  · have hx := dressed_odd f hk hN hg hq ht gs hf hn ha hh ho
    linarith only [hx,hn,mul_le_mul_of_nonneg_right hb' hn.le]
  · linarith only [dressed_weak f hk hg hq ht gs hf hn ha hh ho hb hb' hs]

/-- General diagonal phases also allow Heisenberg scaling at a fixed
multiple of a/N, with arbitrary magnitudes and spatial supports subject
only to a bound on the change in the total transverse spin. -/
theorem dressed_squeezing {A : ℝ} (f : Config N → ℝ) (hk : Rotational K)
    (g₀ : Ground K E (plusX N)) (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ)
    (hf : ‖dressed (-f) (jx N)-jx N‖ ≤ N/16)
    (hn : 0 < (N:ℝ)) (ha : 0 < a) (hh : 0 < h)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : Odd N ∨ 2*β*a ≤ h*N) (hA : h*N ≤ A*a) :
    β/20*N ≤ expval (jx N) ψ ∧ ‖jz N ψ‖^2 ≤ 1/4+A/2 ∧
      squeezeWitness ψ (tiltCost (β/20) (Real.sqrt (1/4+A/2))/N) := by
  have hx := dressed_contrast f hk g₀ gs hf hn ha.le hh hb hb' hs
  have hv : ‖jz N ψ‖^2 ≤ 1/4+A/2 := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    linarith only [dressed_moment f hk gs ha.le hh.le,hA]
  exact ⟨hx,hv,tilted_witness hn (by positivity) gs.unit hx (Real.le_sqrt_of_sq_le hv)⟩

variable {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ)
  (b : Fin N → Bool) (θ : ℝ)

theorem chiral_close (hθ : |θ| ≤ 1/8) :
    ‖dressed (-angles b θ) (jx N)-jx N‖ ≤ N/16 := by
  have h := (angle_pattern b θ).close
  linarith only [h,mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg N)]

theorem chiral_all_fields (hJ : ∀ i, 0 ≤ J i)
    (gs : Ground (field (chiral b θ (exchange l r J) a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hθ : |θ| ≤ 1/8) :
    ‖jz N ψ‖^2 ≤ 2*N*ratio N a h + 25 := by
  rcases le_or_gt (48*a) (h*N) with hs|hs
  · linarith only [(chiral_exchange l r J b θ hJ gs hn ha hh hθ hs).2.1]
  · have ha' : 0 < a := by linarith only [hs, mul_pos hh hn]
    apply (mul_le_mul_iff_of_pos_left ha').mp
    linarith only [dressed_moment (angles b θ) (Rotational.exchange l r J) gs ha hh.le,
      hs,ha',mul_pos (mul_pos ha' hn) (ratio_pos N ha hh)]

def windowCost (N : ℕ) (a h m : ℝ) :=
  (1/(2*m)+1)^2 / m^2 * (2*ratio N a h+25/N)

theorem chiral_window (hJ : ∀ i, 0 ≤ J i)
    (gs : Ground (field (chiral b θ (exchange l r J) a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hθ : |θ| ≤ 1/8)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : Odd N ∨ 2*β*a ≤ h*N) :
    β/20*N ≤ expval (jx N) ψ ∧ squeezeWitness ψ (windowCost N a h (β/20)) := by
  have hx := dressed_contrast (angles b θ) (Rotational.exchange l r J)
    (exchange_aligned l r J hJ) gs (chiral_close b θ hθ) hn ha hh hb hb' hs
  let B := 2*N*ratio N a h + 25
  have ht : ‖jz N ψ‖^2 ≤ B := chiral_all_fields l r J b θ hJ gs hn ha hh hθ
  have hB := (sq_nonneg _).trans ht
  have hu : tiltCost (β/20) (Real.sqrt B)/N = windowCost N a h (β/20) := by
    unfold tiltCost windowCost
    rw [show Real.sqrt B/(2*(β/20))+Real.sqrt B =
      (1/(2*(β/20))+1)*Real.sqrt B by ring, mul_pow, Real.sq_sqrt hB]
    unfold B
    field_simp
  rw [←hu]
  exact ⟨hx,tilted_witness hn (by positivity) gs.unit hx (Real.le_sqrt_of_sq_le ht)⟩

theorem chiral_threshold {m : ℝ} (hJ : ∀ i, 0 ≤ J i)
    (gs : Ground (field (chiral b θ (exchange l r J) a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 < a) (hh : 0 < h) (hθ : |θ| ≤ 1/8)
    (hm : 0 < m) (hx : m*N ≤ expval (jx N) ψ)
    (hL : 0 ≤ L) (hb : ∑ i, |J i| ≤ L*a*(N:ℝ)^2)
    (hw : squeezeWitness ψ q) :
    (Odd N ∨ m*a ≤ h*N) ∧ 1 ≤ q*N ∧
      m^2*ratio N a h ≤ 3*(Real.sqrt (8*L+1+1)+27)*q := by
  constructor
  · rcases Nat.even_or_odd N with hN|hN
    · right
      apply (mul_le_mul_iff_of_pos_right hn).mp
      have hu := dressed_even (angles b θ) (Rotational.exchange l r J) hN gs ha hh.le
      linarith only [hu,mul_le_mul_of_nonneg_left hx ha.le]
    · exact Or.inl hN
  have hN : (1:ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (by exact_mod_cast hn))
  have hv := chiral_all_fields l r J b θ hJ gs hn ha.le hh hθ
  have hz : ‖jz N ψ‖^2 ≤ 27*N := by
    linarith only [hv,hN,mul_le_mul_of_nonneg_left (ratio_le_one N ha.le hh) hn.le]
  have hy := chiral_double l r J b θ ha.le hb gs.unit
  have hc := chiral_charge b θ (Rotational.exchange l r J) a
  exact scaled_floor gs hc hn ha.le hh (by positivity : 0 ≤ 8*L+1) hm hy hx hz hw

end Squeezing.FieldGround
