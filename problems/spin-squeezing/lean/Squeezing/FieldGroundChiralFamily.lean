module

public import Squeezing.FieldGroundChiralWindow
public import Squeezing.FieldGroundWindowScale

@[expose] public section

/-!
# The field window on growing exchange graphs

The field may depend arbitrarily on the volume. A fixed contrast and
a vanishing target are achievable in some ground vector exactly when
the field lies between the parity-dependent lower threshold and the
target-dependent upper threshold. The same conditions give uniform
bounds on the entire field ground space.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture HybridQuench Filter
open scoped InnerProductSpace Topology

/-- The number of edges and all graph data may vary with volume. -/
def PhaseExchange {N : ℕ} (H : Op N) (a L : ℝ) : Prop :=
  ∃ (s : ℕ) (l r : Fin s → Fin N) (J : Fin s → ℝ) (b : Fin N → Bool) (θ : ℝ),
    H = chiral b θ (exchange l r J) a ∧ (∀ i, 0 ≤ J i) ∧
    |θ| ≤ 1/8 ∧ ∑ i, |J i| ≤ L*a*(N:ℝ)^2

/-- One ground vector may be chosen at the given field. -/
def FieldTarget (f : Family) (h p : ℕ → ℝ) : Prop :=
  ∃ m B : ℝ, 0 < m ∧ 0 < B ∧ ∀ᶠ k in atTop, ∃ e ψ,
    Ground (field (f.H k) (jx (f.sites k)) (h k)) e ψ ∧
    m*f.sites k ≤ expval (jx (f.sites k)) ψ ∧ squeezeWitness ψ (B*p k)

/-- A volume-independent contrast and readout bound apply simultaneously
to every ground vector at the given field. -/
def EntireTarget (f : Family) (h p : ℕ → ℝ) : Prop :=
  ∃ m B : ℝ, 0 < m ∧ 0 < B ∧ ∀ᶠ k in atTop, ∀ e ψ,
    Ground (field (f.H k) (jx (f.sites k)) (h k)) e ψ →
    m*f.sites k ≤ expval (jx (f.sites k)) ψ ∧ squeezeWitness ψ (B*p k)

def FieldRange (f : Family) (a h p : ℕ → ℝ) : Prop :=
  ∃ β A : ℝ, 0 < β ∧ 0 < A ∧ ∀ᶠ k in atTop,
    (Odd (f.sites k) ∨ β*a k ≤ h k*f.sites k) ∧ h k ≤ A*a k*f.sites k*(p k)^2

variable {f : Family} {a h p : ℕ → ℝ} {L : ℝ}

theorem field_ground_exists {N : ℕ} {H : Op N}
    (hs : H.toLinearMap.IsSymmetric) (h : ℝ) :
    ∃ e ψ, Ground (field H (jx N) h) e ψ :=
  ground_exists (hs.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal h) (x_symmetric N)))

theorem EntireTarget.some (ht : EntireTarget f h p) : FieldTarget f h p := by
  obtain ⟨m,B,hm,hB,ht⟩ := ht
  refine ⟨m,B,hm,hB,?_⟩
  filter_upwards [ht] with k hk
  obtain ⟨e,ψ,g⟩ := field_ground_exists (family_hermitian f k) (h k)
  exact ⟨e,ψ,g,hk e ψ g⟩

theorem windowCost_le {N : ℕ} {a h m A p : ℝ}
    (hn : 0 < (N:ℝ)) (ha : 0 < a) (hh : 0 < h) (hm : 0 < m) (hA : 0 < A)
    (hp : 1 ≤ N*p) (hs : h ≤ A*a*N*p^2) :
    windowCost N a h m ≤ (1/(2*m)+1)^2/m^2 * (2*Real.sqrt A+25)*p := by
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hn.le
  have ht : ratio N a h ≤ Real.sqrt A*p := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hA.le]
    apply (mul_le_mul_iff_of_pos_left (show 0 < h+a*N by positivity)).mp
    rw [ratio_sq N ha.le hh]
    linarith only [hs,mul_nonneg hh.le (show 0 ≤ A*p^2 by positivity)]
  have hu : 25/(N:ℝ) ≤ 25*p := (div_le_iff₀ hn).mpr (by linarith only [hp])
  rw [windowCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [ht,hu]

theorem FieldRange.entire (hs : FieldRange f a h p)
    (hg : ∀ᶠ k in atTop, PhaseExchange (f.H k) (a k) L)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) : EntireTarget f h p := by
  obtain ⟨β,A,hβ,hA,hs⟩ := hs
  let b := min 1 (β/2)
  let m := b/20
  have hb : 0 < b := by unfold b; positivity
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,(1/(2*m)+1)^2/m^2 * (2*Real.sqrt A+25),hm,by positivity,?_⟩
  filter_upwards [hg,ha,hh,hp,hs,family_nonempty f] with k hk hka hkh hkp hks hn
  obtain ⟨s,l,r,J,u,θ,hH,hJ,hθ,_⟩ := hk
  intro e ψ g
  rw [hH] at g
  have hw : Odd (f.sites k) ∨ 2*b*a k ≤ h k*f.sites k := by
    rcases hks.1 with he|ht
    · exact Or.inl he
    · right
      have h : b ≤ β/2 := min_le_right _ _
      linarith only [ht,mul_le_mul_of_nonneg_right h hka.le]
  obtain ⟨hx,hread⟩ := chiral_window l r J u θ hJ g hn hka.le hkh hθ hb (min_le_left _ _) hw
  exact ⟨hx,loosen hread (windowCost_le hn hka hkh hm hA hkp hks.2)⟩

theorem FieldTarget.range (hw : FieldTarget f h p) (hL : 0 ≤ L)
    (hg : ∀ᶠ k in atTop, PhaseExchange (f.H k) (a k) L)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hh : ∀ᶠ k in atTop, 0 < h k)
    (ht : Tendsto p atTop (𝓝 0)) : FieldRange f a h p := by
  obtain ⟨m,B,hm,hB,hw⟩ := hw
  let D := 3*(Real.sqrt (8*L+1+1)+27)*B/m^2
  have hD : 0 < D := by unfold D; positivity
  have h₀ : Tendsto (fun k => (D*p k)^2) atTop (𝓝 0) := by
    simpa using! (ht.const_mul D).pow 2
  have hu : ∀ᶠ k in atTop, (D*p k)^2 < 1/2 := h₀.eventually (gt_mem_nhds (by norm_num))
  refine ⟨m,2*D^2,hm,by positivity,?_⟩
  filter_upwards [hg,ha,hh,hu,hw,family_nonempty f] with k hk hka hkh hku hkw hn
  obtain ⟨s,l,r,J,u,θ,hH,hJ,hθ,hbudget⟩ := hk
  obtain ⟨e,ψ,g,hx,hread⟩ := hkw
  rw [hH] at g
  obtain ⟨hlo,_,hhi⟩ := chiral_threshold l r J u θ hJ g hn hka hkh hθ hm hx hL hbudget hread
  refine ⟨hlo,?_⟩
  have hb : ratio (f.sites k) (a k) (h k) ≤ D*p k := by
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀' (sq_pos_of_pos hm)]
    linarith only [hhi]
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratio_pos _ hka.le hkh).le hb 2)
    (show 0 ≤ h k+a k*f.sites k by positivity)
  rw [ratio_sq _ hka.le hkh] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hku.le hkh.le]

theorem chiral_target_iff (hL : 0 ≤ L)
    (hg : ∀ᶠ k in atTop, PhaseExchange (f.H k) (a k) L)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    FieldTarget f h p ↔ FieldRange f a h p :=
  ⟨fun h => h.range hL hg ha hh ht, fun h => (h.entire hg ha hh hp).some⟩

theorem chiral_entire_iff (hL : 0 ≤ L)
    (hg : ∀ᶠ k in atTop, PhaseExchange (f.H k) (a k) L)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    FieldTarget f h p ↔ EntireTarget f h p :=
  ⟨fun h => (h.range hL hg ha hh ht).entire hg ha hh hp, EntireTarget.some⟩

/-- Scalable squeezing in a prescribed sequence of fields with a fixed
positive contrast and a cost that may vanish arbitrarily slowly. -/
def ScalableAt (f : Family) (h : ℕ → ℝ) : Prop :=
  ∃ (m : ℝ) (q : ℕ → ℝ), 0 < m ∧ Tendsto q atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, ∃ e ψ, Ground (field (f.H k) (jx (f.sites k)) (h k)) e ψ ∧
      m*f.sites k ≤ expval (jx (f.sites k)) ψ ∧ squeezeWitness ψ (q k)

theorem FieldTarget.scalable (hw : FieldTarget f h p) (ht : Tendsto p atTop (𝓝 0)) :
    ScalableAt f h := by
  obtain ⟨m,B,hm,_,hw⟩ := hw
  exact ⟨m,fun k => B*p k,hm,by simpa using! ht.const_mul B,hw⟩

theorem ScalableAt.target (hw : ScalableAt f h) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ (∀ᶠ k in atTop, 1 ≤ f.sites k*p k) ∧
      FieldTarget f h p := by
  obtain ⟨m,q,hm,hq,hw⟩ := hw
  refine ⟨q,hq,?_,m,1,hm,zero_lt_one,by simpa using! hw⟩
  filter_upwards [hw] with k hk
  obtain ⟨_,_,g,_,hs⟩ := hk
  rw [mul_comm]
  exact heisenberg g.unit hs

def fieldRatio (f : Family) (a h : ℕ → ℝ) (k : ℕ) : ℝ :=
  h k / (a k * f.sites k)

theorem fieldRatio_vanishes {A : ℝ}
    (ha : ∀ᶠ k in atTop, 0 < a k) (hh : ∀ᶠ k in atTop, 0 < h k)
    (ht : Tendsto p atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, h k ≤ A*a k*f.sites k*(p k)^2) :
    Tendsto (fieldRatio f a h) atTop (𝓝 0) := by
  have hu : Tendsto (fun k => A*(p k)^2) atTop (𝓝 0) := by
    simpa using! (ht.pow 2).const_mul A
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [ha,hh] with k ha' hh'
    unfold fieldRatio
    positivity
  · filter_upwards [ha,hb,family_nonempty f] with k ha' hb' hn
    change h k / (a k * f.sites k) ≤ A*(p k)^2
    rw [div_le_iff₀ (by positivity)]
    linarith only [hb']

theorem inverse_volume (f : Family) :
    Tendsto (fun k => 1/(f.sites k:ℝ)) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp f.growing).const_div_atTop _

theorem upper_target_of_vanishing (ha : ∀ᶠ k in atTop, 0 < a k)
    (hh : ∀ᶠ k in atTop, 0 < h k) (ht : Tendsto (fieldRatio f a h) atTop (𝓝 0)) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ (∀ᶠ k in atTop, 1 ≤ f.sites k*p k) ∧
      ∀ᶠ k in atTop, h k ≤ a k*f.sites k*(p k)^2 := by
  let p (k : ℕ) := Real.sqrt (fieldRatio f a h k) + 1/(f.sites k:ℝ)
  refine ⟨p,?_,?_,?_⟩
  · simpa [p] using! (ht.sqrt.add (inverse_volume f))
  · filter_upwards [family_nonempty f] with k hn
    have h : 1/(f.sites k:ℝ) ≤ p k := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    rw [div_le_iff₀ hn,mul_comm] at h
    exact h
  · filter_upwards [ha,hh,family_nonempty f] with k ha' hh' hn
    have hs : Real.sqrt (fieldRatio f a h k) ≤ p k := le_add_of_nonneg_right (by positivity)
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (by unfold fieldRatio; positivity),fieldRatio,
      div_le_iff₀ (by positivity),mul_comm] at ht
    exact ht

/-- The field must vanish compared with the macroscopic axial energy
scale. A positive lower field threshold applies only along even
volumes, and it can be arbitrarily small as a fixed multiple of a/N. -/
theorem chiral_scalable_iff (hL : 0 ≤ L)
    (hg : ∀ᶠ k in atTop, PhaseExchange (f.H k) (a k) L)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hh : ∀ᶠ k in atTop, 0 < h k) :
    ScalableAt f h ↔ Tendsto (fieldRatio f a h) atTop (𝓝 0) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ k in atTop, Odd (f.sites k) ∨ β*a k ≤ h k*f.sites k := by
  constructor
  · intro hw
    obtain ⟨p,ht,_,htarget⟩ := hw.target
    obtain ⟨β,A,hβ,_,hs⟩ := htarget.range hL hg ha hh ht
    exact ⟨fieldRatio_vanishes (A:=A) ha hh ht (hs.mono fun _ h => h.2),
      β,hβ,hs.mono fun _ h => h.1⟩
  · rintro ⟨hu,β,hβ,hl⟩
    obtain ⟨p,ht,hp,hs⟩ := upper_target_of_vanishing ha hh hu
    have hw : FieldRange f a h p := by
      refine ⟨β,1,hβ,zero_lt_one,?_⟩
      filter_upwards [hl,hs] with k h₁ h₂
      exact ⟨h₁,by simpa using! h₂⟩
    exact (hw.entire hg ha hh hp).some.scalable ht

end Squeezing.FieldGround
