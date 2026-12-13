module

public import Squeezing.FieldGroundThermodynamic
public import Squeezing.FieldGroundRobust

@[expose] public section

/-!
# Thermodynamic order and the existence of a squeezing field

For an inverse-volume charge penalty with the prescribed form
comparison, spontaneous transverse magnetization is equivalent to
the existence of a scalable squeezing field. Every successful field
sequence necessarily tends to zero. The comparison can have an
additive form error tending to zero at an arbitrary rate.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture Filter
open scoped InnerProductSpace Topology

section Finite
variable {N : ℕ} {H K : Op N} {a C b p m t e : ℝ} {ψ : Space N}

theorem FormControl.enlarge (hc : FormControl H K a C t) (ht : t ≤ p) :
    FormControl H K a C p := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
    (mul_nonneg (zero_le_one.trans hc.factor) hc.positive.le)
  exact ⟨hc.invariant,hc.positive,hc.factor,fun v hv => by linarith only [h,hc.lower v hv],
    fun v hv => by linarith only [h,hc.upper v hv]⟩

theorem FormControl.density_witness (hc : FormControl H K a C p)
    (hn : 0 < (N:ℝ)) (hb : 0 < b) (ha : b ≤ a*N)
    (hp : 1 ≤ N*p) (hm : 0 < m)
    (gs : Ground (field H (jx N) (b*p^2)) e ψ) (hx : m*N ≤ expval (jx N) ψ) :
    squeezeWitness ψ ((1/(2*m)+1)^2/m^2 * (6*C)*p) := by
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hn.le
  have hC := zero_lt_one.trans_le hc.factor
  have ha' := hc.positive
  have hs : Real.sqrt (a*(b*p^2)*N) ≤ a*(N*p) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by
      linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ a*N*p^2 by positivity)]⟩
  have hv : ‖jz N ψ‖^2 ≤ 6*C*(N*p) := by
    apply (mul_le_mul_iff_of_pos_left ha').mp
    linarith only [(hc.moments hp (by positivity) gs).1,mul_le_mul_of_nonneg_left hs hC.le]
  have ht := tilted_witness hn hm gs.unit hx (Real.le_sqrt_of_sq_le hv)
  have he : tiltCost m (Real.sqrt (6*C*(N*p)))/N = (1/(2*m)+1)^2/m^2 * (6*C)*p := by
    let R := Real.sqrt (6*C*(N*p))
    unfold tiltCost
    rw [show R/(2*m)+R = (1/(2*m)+1)*R by ring,mul_pow]
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rwa [he] at ht

end Finite

variable {f : Family} {K : (k : ℕ) → Op (f.sites k)} {a t p h E : ℕ → ℝ} {C b D : ℝ}

/-- Enlarge a successful target to absorb an independent vanishing
error in the comparison. -/
theorem ScalableAt.enlarge (hw : ScalableAt f h) (ht : Tendsto t atTop (𝓝 0)) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ (∀ᶠ k in atTop, 1 ≤ f.sites k*p k) ∧
      (∀ k, t k ≤ p k) ∧ FieldTarget f h p := by
  obtain ⟨q,hq,hN,m,B,hm,hB,hg⟩ := hw.target
  refine ⟨fun k => max (q k) (t k),by simpa using! hq.max ht,?_,
    fun k => le_max_right _ _,m,B,hm,hB,?_⟩
  · filter_upwards [hN] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  · filter_upwards [hg] with k hk
    obtain ⟨e,ψ,g,hx,hread⟩ := hk
    exact ⟨e,ψ,g,hx,loosen hread (mul_le_mul_of_nonneg_left (le_max_left _ _) hB.le)⟩

theorem ScalableAt.vanishing (hw : ScalableAt f h)
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (t k))
    (ht : Tendsto t atTop (𝓝 0)) (hh : ∀ᶠ k in atTop, 0 < h k)
    (ha : ∀ᶠ k in atTop, a k*f.sites k ≤ D) : Tendsto h atTop (𝓝 0) := by
  obtain ⟨p,hp,hN,hpt,m,B,hm,hB,hg⟩ := hw.enlarge ht
  have h₀ : Tendsto (fun k => 3*B*p k) atTop (𝓝 0) := by
    simpa using! hp.const_mul (3*B)
  have hs := h₀.eventually (gt_mem_nhds (sq_pos_of_pos hm))
  have hu : Tendsto (fun k => ceilingFactor C B m*D*(p k)^2) atTop (𝓝 0) := by
    simpa using! (hp.pow 2).const_mul (ceilingFactor C B m*D)
  refine squeeze_zero' (hh.mono fun _ hk => hk.le) ?_ hu
  filter_upwards [hc,hh,ha,hN,hg,hs,family_nonempty f] with k hk hkh hka hkn hkg hks hn
  obtain ⟨e,ψ,g,hx,hread⟩ := hkg
  have hupper := (hk.enlarge (hpt k)).ceiling g hn hkh hm hB hkn hx hread hks.le
  have hd : 0 ≤ ceilingFactor C B m*(p k)^2 := by unfold ceilingFactor; positivity
  change h k ≤ ceilingFactor C B m*D*(p k)^2
  linarith only [hupper,mul_le_mul_of_nonneg_right hka hd]

theorem Broken.weaklySelectable (hw : Broken f)
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (t k))
    (ht : Tendsto t atTop (𝓝 0)) (hb : 0 < b)
    (ha : ∀ᶠ k in atTop, b ≤ a k*f.sites k) : WeaklySelectable f := by
  obtain ⟨m,hm,hw⟩ := hw
  let P (k : ℕ) (p : ℝ) := 1 ≤ f.sites k*p ∧ t k ≤ p ∧
    ∀ e ψ, Ground (field (f.H k) (jx (f.sites k)) (b*p^2)) e ψ →
      m*f.sites k ≤ expval (jx (f.sites k)) ψ
  have hP (p : ℝ) (hp : 0 < p) : ∀ᶠ k in atTop, P k p := by
    filter_upwards [(inverse_volume f).eventually (gt_mem_nhds hp),
      ht.eventually (gt_mem_nhds hp),family_nonempty f,hw (b*p^2) (by positivity)]
      with k hk hkt hn hkw
    exact ⟨(div_le_iff₀' hn).mp (le_of_lt hk),le_of_lt hkt,hkw⟩
  obtain ⟨p,hp,hpos,hP'⟩ := vanishing_choice P hP
  let B := (1/(2*m)+1)^2/m^2 * (6*C)
  refine ⟨fun k => b*(p k)^2,by simpa using! (hp.pow 2).const_mul b,
    Eventually.of_forall (fun k => mul_pos hb (sq_pos_of_pos (hpos k))),m,fun k => B*p k,
    hm,by simpa using! hp.const_mul B,?_⟩
  filter_upwards [hc,ha,hP',family_nonempty f] with k hk hka hkp hn
  obtain ⟨e,ψ,g⟩ := field_ground_exists (family_hermitian f k) (b*(p k)^2)
  have hx := hkp.2.2 e ψ g
  exact ⟨e,ψ,g,hx,(hk.enlarge hkp.2.1).density_witness hn hb hka hkp.1 hm g hx⟩

theorem order_iff_weaklySelectable
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (t k))
    (ht : Tendsto t atTop (𝓝 0)) (hb : 0 < b)
    (ha : ∀ᶠ k in atTop, b ≤ a k*f.sites k) :
    Broken f ↔ WeaklySelectable f :=
  ⟨fun h => h.weaklySelectable hc ht hb ha,WeaklySelectable.broken⟩

theorem order_iff_selectable
    (hc : ∀ᶠ k in atTop, FormControl (f.H k) (K k) (a k) C (t k))
    (ht : Tendsto t atTop (𝓝 0)) (hb : 0 < b)
    (hlo : ∀ᶠ k in atTop, b ≤ a k*f.sites k)
    (hhi : ∀ᶠ k in atTop, a k*f.sites k ≤ D) :
    Broken f ↔ Selectable f := by
  refine ⟨fun h => (h.weaklySelectable hc ht hb hlo).selectable,?_⟩
  rintro ⟨h,hh,hw⟩
  exact WeaklySelectable.broken ⟨h,hw.vanishing hc ht hh hhi,hh,hw⟩

end Squeezing.FieldGround
