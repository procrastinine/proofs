module

public import Squeezing.FieldGroundChiralFamily

@[expose] public section

/-!
# Spontaneous transverse magnetization at zero temperature

Take the thermodynamic limit before sending a uniform positive field
to zero. A lower bound on the limiting magnetization is equivalent to
macroscopic order in states arbitrarily close to the minimum energy
density. The proof needs charge symmetry and an extensive bound on one
double commutator. It does not assume stiffness or control of the
variance of the order parameter.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Conjecture Filter
open scoped InnerProductSpace Topology

/-- The positive contrast is fixed before choosing the field. The
volume threshold is allowed to depend on that field. -/
def Broken (f : Family) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ h : ℝ, 0 < h → ∀ᶠ k in atTop, ∀ e ψ,
    Ground (field (f.H k) (jx (f.sites k)) h) e ψ →
    m*f.sites k ≤ expval (jx (f.sites k)) ψ

/-- A symmetry-independent formulation of low-energy-density order.
The witnesses may be different for different energy tolerances. -/
def DensityOrder (f : Family) (E : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ v : Space (f.sites k),
    ‖v‖ = 1 ∧ expval (f.H k) v-E k ≤ ε*f.sites k ∧
    r*(f.sites k:ℝ)^2 ≤ ‖jx (f.sites k) v‖^2

/-- Whether some sequence of positive fields realizes a vanishing
readout cost at nonzero contrast. -/
def Selectable (f : Family) : Prop :=
  ∃ h : ℕ → ℝ, (∀ᶠ k in atTop, 0 < h k) ∧ ScalableAt f h

/-- Whether this is possible in fields tending to zero. -/
def WeaklySelectable (f : Family) : Prop :=
  ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ (∀ᶠ k in atTop, 0 < h k) ∧ ScalableAt f h

section Finite
variable {N : ℕ} {H : Op N} {e E h ε r : ℝ} {g v ψ : Space N}

/-- A trial with large second moment need not be an eigenvector. The
unwanted mixed energy cancels between opposite fields. -/
theorem paired_excess (hs : SignSymmetry H (jx N)) (g₀ : Ground H E g)
    (gs : Ground (field H (jx N) h) e ψ) (hv : ‖v‖ = 1) (s : ℝ) :
    2*h*s*‖jx N v‖^2 ≤ h*expval (jx N) ψ * (1+s^2*‖jx N v‖^2) +
      (expval H v-E) + s^2*(expval H (jx N v)-E*‖jx N v‖^2) := by
  let z := jx N v
  have ht := gs.minimum (trial v z s)
  have hu := hs.reverse gs (trial v z (-s))
  have h₀ := g₀.minimum ψ
  have h₁ := gs.mean
  rw [gs.unit,one_pow,mul_one] at h₀
  rw [field_form] at h₁
  have hb : E-e ≤ h*expval (jx N) ψ := by linarith only [h₀,h₁]
  unfold z at ht hu
  simp only [field_form,trial_form g₀.symmetric,trial_form (x_symmetric N),
    trial_norm,hv,norm_square] at ht hu
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+s^2*‖jx N v‖^2 by positivity)]

theorem density_magnetization (hc : Commute H (jz N)) (g₀ : Ground H E g)
    (gs : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 < h)
    (hr : 0 < r) (hv : ‖v‖ = 1) (he : expval H v-E ≤ ε*N)
    (ho : r*(N:ℝ)^2 ≤ ‖jx N v‖^2)
    (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ ε*(N:ℝ)^3)
    (hs : 4*ε ≤ r*h) :
    r/2*N ≤ expval (jx N) ψ := by
  have hx := filter_energy_sq g₀.symmetric g₀.minimum (x_symmetric N)
    (by positivity) (jx_norm N) v
  rw [hv,one_pow,mul_one,mul_one] at hx
  have h₁ := paired_excess (spin_sign hc) g₀ gs hv (1/N)
  field_simp at h₁
  have hX := pow_le_pow_left₀ (norm_nonneg _) (x_norm hv) 2
  have hM := (spin_sign hc).mean_nonneg gs hh
  apply (mul_le_mul_iff_of_pos_left (show 0 < h*(N:ℝ)^2 by positivity)).mp
  linarith only [h₁,hx,hd,mul_le_mul_of_nonneg_left he (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left ho (show 0 ≤ h*N by positivity),
    mul_le_mul_of_nonneg_left hX (mul_nonneg hh.le hM),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (N:ℝ)^3 by positivity),
    show 0 ≤ r*h*(N:ℝ)^3 by positivity]

end Finite

variable {f : Family} {E : ℕ → ℝ} {J : ℝ}

theorem Broken.density (hb : Broken f) (he : Edges f E) : DensityOrder f E := by
  obtain ⟨m,hm,hb⟩ := hb
  refine ⟨m^2,sq_pos_of_pos hm,?_⟩
  intro ε hε
  filter_upwards [hb ε hε] with k hk
  obtain ⟨v,g₀⟩ := he k
  obtain ⟨e,ψ,gs⟩ := field_ground_exists (family_hermitian f k) ε
  refine ⟨ψ,gs.unit,?_,?_⟩
  · have ht := gs.minimum v
    rw [g₀.unit,one_pow,mul_one,field_form,g₀.mean] at ht
    have hu := gs.mean
    rw [field_form] at hu
    have hl := (abs_le.mp (mean_magnitude v g₀.unit)).1
    have hr := (abs_le.mp (mean_magnitude ψ gs.unit)).2
    linarith only [ht,hu,mul_le_mul_of_nonneg_left hl hε.le,
      mul_le_mul_of_nonneg_left hr hε.le]
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((hk e ψ gs).trans ((le_abs_self _).trans (mean_le_norm _ gs.unit))) 2

theorem DensityOrder.broken (ho : DensityOrder f E) (hc : chargeInvariant f)
    (he : Edges f E) (hd : Extensive f J) : Broken f := by
  obtain ⟨r,hr,ho⟩ := ho
  refine ⟨r/2,by positivity,?_⟩
  intro h hh
  let ε := r*h/4
  have hε : 0 < ε := by unfold ε; positivity
  have hN : Tendsto (fun k => (f.sites k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp f.growing)
  filter_upwards [ho ε hε,hd,family_nonempty f,hN.eventually (eventually_ge_atTop (J/ε))]
    with k hk hkd hn hkN
  obtain ⟨v,hv,hE,hX⟩ := hk
  obtain ⟨_,g₀⟩ := he k
  intro e ψ gs
  refine density_magnetization (hc k) g₀ gs hn hh hr hv hE hX (hkd.trans ?_) ?_
  · change J/ε ≤ (f.sites k:ℝ)^2 at hkN
    rw [div_le_iff₀ hε] at hkN
    linarith only [mul_le_mul_of_nonneg_right hkN hn.le]
  · unfold ε
    linarith

theorem density_iff_broken (hc : chargeInvariant f) (he : Edges f E)
    (hd : Extensive f J) : DensityOrder f E ↔ Broken f :=
  ⟨fun ho => ho.broken hc he hd,fun hb => hb.density he⟩

/-- The reverse implication from a vanishing polarizing field uses
only the variational principle. -/
theorem WeaklySelectable.broken (hs : WeaklySelectable f) : Broken f := by
  obtain ⟨h,ht,_,m,q,hm,_,hs⟩ := hs
  refine ⟨m,hm,?_⟩
  intro t ht'
  filter_upwards [hs,ht.eventually (gt_mem_nhds ht')] with k hk hkt
  obtain ⟨_,_,gs,hx,_⟩ := hk
  intro e ψ g
  exact hx.trans (ground_monotone gs g hkt)

theorem WeaklySelectable.selectable (hs : WeaklySelectable f) : Selectable f := by
  obtain ⟨h,_,hh,hs⟩ := hs
  exact ⟨h,hh,hs⟩

/-- A diagonal choice preserving every sufficiently large volume. -/
theorem vanishing_choice (P : ℕ → ℝ → Prop) (h : ∀ p, 0 < p → ∀ᶠ k in atTop, P k p) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ (∀ k, 0 < p k) ∧ ∀ᶠ k in atTop, P k (p k) := by
  classical
  let t (j : ℕ) : ℝ := 1/(j+1:ℝ)
  let n (k : ℕ) := Nat.findGreatest (fun j => P k (t j)) k
  have ht (j : ℕ) : 0 < t j := by unfold t; positivity
  have hs : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j,h (t j) (ht j)] with k hk hPk
    exact Nat.le_findGreatest hk hPk
  refine ⟨fun k => t (n k),tendsto_one_div_add_atTop_nhds_zero_nat.comp hs,
    fun k => ht (n k),?_⟩
  filter_upwards [h (t 0) (ht 0)] with k hk
  exact Nat.findGreatest_spec (P:=fun j => P k (t j)) (Nat.zero_le k) hk

end Squeezing.FieldGround
