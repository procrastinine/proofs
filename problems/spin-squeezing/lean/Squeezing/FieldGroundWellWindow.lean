module

public import Squeezing.FieldGroundWellParity

@[expose] public section

/-!
# The full field interval for a prescribed squeezing target

The lower threshold depends on the parity of the size. At the upper
threshold both the quadratic and quartic parts can contribute, even
when their relative strength varies arbitrarily with size.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Axial
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {e h a c L p m b A B : ℝ} {ψ : Space N}

/-- A direct energy comparison with an ordered rotational reference
magnet suffices. A charge-conserving background whose ground space
contains the aligned product can also be removed exactly. -/
def EdgeWell (H : Op N) (a c L : ℝ) : Prop :=
  (∃ K, WellComparison H K a c L) ∨
  ∃ (K : Op N) (F : ℝ → ℝ) (E : ℝ), H = K + profile N F ∧
    Commute K (jz N) ∧ Ground K E (plusX N) ∧ Well F a c L

theorem EdgeWell.control (w : EdgeWell H a c L) :
    0 ≤ a ∧ 0 ≤ c ∧ 0 < a+c ∧ 1 ≤ L := by
  rcases w with ⟨_,hw⟩|⟨_,_,_,_,_,_,hw⟩
  · exact ⟨hw.quadratic,hw.quartic,hw.positive,hw.factor⟩
  exact ⟨hw.quadratic,hw.quartic,hw.positive,hw.factor⟩

theorem aligned_ordered {K : Op N} {E : ℝ} (hk : Rotational K)
    (g : Ground K E (plusX N)) (hL : 1 ≤ L) : CentralOrder K L := by
  intro hn
  obtain ⟨q,v,hv,hz,hq,hx⟩ := aligned_central hk g hn
  refine ⟨E,q,v,hv,hz,hq,le_trans ?_ hx⟩
  exact div_le_div_of_nonneg_left hn.le (by norm_num) (by linarith only [hL])

theorem EdgeWell.reduction (w : EdgeWell H a c L)
    (g : Ground (field H (jx N) h) e ψ) (hh : 0 ≤ h) :
    ∃ A K E, WellComparison A K a c L ∧ Ground (field A (jx N) h) E ψ := by
  rcases w with ⟨K,hw⟩|⟨K,F,E,rfl,hc,hk,hw⟩
  · exact ⟨H,K,e,hw,g⟩
  have h₀ := rotational_zero N
  refine ⟨0+profile N F,0,e-E,hw.comparison h₀ (aligned_ordered h₀ (zero_aligned N) hw.factor),?_⟩
  rw [zero_add]
  exact (edge_ground hc hk hh g).2

def ceiling (N : ℕ) (a c p : ℝ) : ℝ := a*N*p^2+c*(N:ℝ)^2*p^3

def wellContrast (L b : ℝ) : ℝ := min (1/(8*L)) (fraction ((1/(4*L))^2) b)

def wellFactor (m L A : ℝ) : ℝ := (1/(2*m)+1)^2/m^2 * (13*L*(1+A))

theorem wellContrast_pos (hL : 0 < L) (hb : 0 < b) : 0 < wellContrast L b :=
  lt_min (by positivity) (fraction_pos (by positivity) hb)

/-- An explicit upper bound in the entire field ground space. -/
theorem EdgeWell.upper (w : EdgeWell H a c L) (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hp : 1 ≤ N*p) (hb : 0 < b) (hA : 0 < A)
    (hl : Odd N ∨ b*L*(a+c) ≤ h*N) (hu : h ≤ A*ceiling N a c p) :
    wellContrast L b*N ≤ expval (jx N) ψ ∧
    squeezeWitness ψ (wellFactor (wellContrast L b) L A*p) := by
  obtain ⟨H',K,E,hw,g'⟩ := w.reduction g hh.le
  have hx := hw.magnet g' hn hh hb hl
  have hm := wellContrast_pos (zero_lt_one.trans_le hw.factor) hb
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hn.le
  let s := (1+A)*N*p
  have hs : 1 ≤ s := by
    unfold s
    linarith only [hp,(by positivity : 0 < A*N*p)]
  have hu' : h*N ≤ (a+c*s)*s^2 := by
    have h₂ : A ≤ (1+A)^2 := by nlinarith
    have h₃ : A ≤ (1+A)^3 := by nlinarith [mul_pos hA (sq_pos_of_pos hA)]
    have ha := hw.quadratic
    have hc := hw.quartic
    unfold ceiling at hu
    unfold s
    linarith only [mul_le_mul_of_nonneg_right hu hn.le,
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a*(N:ℝ)^2*p^2 by positivity),
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ c*(N:ℝ)^3*p^3 by positivity)]
  have hv := hw.axial g' hh hs hu'
  have hv' := Real.le_sqrt_of_sq_le hv
  have hu₀ : 0 ≤ 13*L*s := (sq_nonneg _).trans hv
  have hid : tiltCost (wellContrast L b) (Real.sqrt (13*L*s)) / N =
      wellFactor (wellContrast L b) L A*p := by
    unfold tiltCost wellFactor
    rw [show Real.sqrt (13*L*s)/(2*wellContrast L b)+Real.sqrt (13*L*s) =
      (1/(2*wellContrast L b)+1)*Real.sqrt (13*L*s) by ring,mul_pow,Real.sq_sqrt hu₀]
    unfold s
    field_simp
  rw [←hid]
  exact ⟨hx,tilted_witness hn hm g.unit hx hv'⟩

def necessaryFactor (m L B : ℝ) : ℝ := 1 + 100*B*L/m^2

/-- A single ground vector and any perpendicular readout suffice for
necessity. The small-target hypothesis only compares the target with
a fixed fraction of the square of the contrast. -/
theorem EdgeWell.lower (w : EdgeWell H a c L) (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hp : 1 ≤ N*p) (hm : 0 < m) (hB : 0 < B)
    (ht : 3*B*p ≤ m^2) (hx : m*N ≤ expval (jx N) ψ) (hsq : squeezeWitness ψ (B*p)) :
    (Odd N ∨ m*(a+c) ≤ h*N) ∧ h ≤ (necessaryFactor m L B)^3*ceiling N a c p := by
  obtain ⟨H',K,E,hw,g'⟩ := w.reduction g hh.le
  have ha := hw.quadratic
  have hc := hw.quartic
  have hL := zero_lt_one.trans_le hw.factor
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hn.le
  constructor
  · rcases Nat.even_or_odd N with hN|hN
    · right
      apply (mul_le_mul_iff_of_pos_right hn).mp
      linarith only [hw.even_threshold hN g' hn hh.le,
        mul_le_mul_of_nonneg_left hx hw.positive.le]
    exact Or.inl hN
  let D := necessaryFactor m L B
  have hD : 1 < D := by unfold D necessaryFactor; exact lt_add_of_pos_right _ (by positivity)
  have hDp := zero_lt_one.trans hD
  let s := D*N*p
  have hs : 1 ≤ s := by
    unfold s
    linarith only [hp,mul_le_mul_of_nonneg_right hD.le (show 0 ≤ N*p by positivity)]
  have hu : h*N < (a+c*s)*s^2 := by
    by_contra! hl
    have hf := hw.floor g' hn hh hs hl hm hx hsq
    have h₁ : m^2*D ≤ 3*B*(D*p/2+13*L) := by
      apply (mul_le_mul_iff_of_pos_right (show 0 < N*p by positivity)).mp
      unfold s at hf
      linarith only [hf]
    have h₂ : m^2*D = m^2+100*B*L := by unfold D necessaryFactor; field_simp
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht hDp.le,
      sq_pos_of_pos hm,mul_pos hB hL]
  have h₃ : D^2 ≤ D^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) hD.le
  apply (mul_le_mul_iff_of_pos_right hn).mp
  change h*N ≤ D^3*ceiling N a c p*N
  unfold ceiling
  unfold s at hu
  linarith only [hu,mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ a*(N:ℝ)^2*p^2 by positivity)]

end Squeezing.FieldGround
