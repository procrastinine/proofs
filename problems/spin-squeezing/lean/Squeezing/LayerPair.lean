module

public import Squeezing.LayerTrace
public import Squeezing.LayerOptimal

@[expose] public section

/-!
# Two explicit fixed-strength magnets

One magnet separates the charges of the two layers. In the other,
a conserved hidden charge contributes to the angular velocity of the
measured spins. Their reduced Gibbs densities converge in trace norm
at their own exact positive-temperature matches. Their polarized
quenches have different squeezing behavior.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open ChainOperators Exchange GuardHilbert Conjecture Filter
open scoped Topology

variable {n : ℕ} {J κ β m b τ : ℝ}

def tuned (b κ β : ℝ) :=
  2*b-4*β*b^2*Dimer.nu κ β/(1+4*β*b*Dimer.nu κ β)

theorem tuned_bounds (hb : 0 < b) (κ : ℝ) (hβ : 0 < β) :
    b < tuned b κ β ∧ tuned b κ β < 2*b := by
  have := Dimer.nu_pos κ β
  rw [tuned]
  refine ⟨?_,sub_lt_self _ (by positivity)⟩
  field_simp
  linarith

def uncoupled (hb : 0 < b) (κ : ℝ) (hβ : 0 < β) : Form where
  a := tuned b κ β
  b := 0
  d := 6*b - tuned b κ β
  ha := hb.trans (tuned_bounds hb κ hβ).1
  hd := by linarith [(tuned_bounds hb κ hβ).2]
  det := by
    have hu := hb.trans (tuned_bounds hb κ hβ).1
    have hv : 0 < 6*b-tuned b κ β := by linarith [(tuned_bounds hb κ hβ).2]
    simpa using mul_pos hu hv

def coupled (hb : 0 < b) : Form where
  a := 2*b
  b := 2*b
  d := 4*b
  ha := by positivity
  hd := by positivity
  det := by nlinarith [sq_pos_of_pos hb]

theorem same_trace (hb : 0 < b) (κ : ℝ) (hβ : 0 < β) :
    (uncoupled hb κ hβ).a+(uncoupled hb κ hβ).d = (coupled hb).a+(coupled hb).d := by
  simp only [uncoupled,coupled]
  ring

theorem effective_plus (hb : 0 < b) (κ : ℝ) (hβ : 0 < β) :
    (uncoupled hb κ hβ).effective κ β = tuned b κ β := by
  simp [Form.effective,uncoupled]

theorem effective_minus (hb : 0 < b) (κ β : ℝ) :
    (coupled hb).effective κ β = tuned b κ β := by
  simp only [Form.effective,coupled,tuned]
  ring_nf

theorem same_effective (hb : 0 < b) (κ : ℝ) (hβ : 0 < β) :
    (uncoupled hb κ hβ).effective κ β = (coupled hb).effective κ β :=
  (effective_plus hb κ hβ).trans (effective_minus hb κ β).symm

def plus (n : ℕ) (J κ β b : ℝ) :=
  good (magnet n J) (2*n) (tuned b κ β) b + hidden (Dimer.energy κ)

def minus (n : ℕ) (J κ b : ℝ) :=
  bad (magnet n J) (2*n) b + hidden (Dimer.energy κ)

theorem plus_eq (n : ℕ) (J κ : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    plus n J κ β b = (uncoupled hb κ hβ).H n J κ := by
  rw [plus,good_eq,Form.H]
  congr 1
  funext x
  simp only [goodBlock,uncoupled,volume_cast,zero_mul,zero_div]

theorem minus_eq (n : ℕ) (J κ : ℝ) (hb : 0 < b) :
    minus n J κ b = (coupled hb).H n J κ := by
  rw [minus,bad_eq,Form.H]
  congr 1
  funext x
  simp only [badBlock,coupled,volume_cast,charge,div_eq_mul_inv,mul_inv]
  congr 1 <;> ring

theorem same_initial (n : ℕ) (J κ β b : ℝ) :
    expval (plus n J κ β b) (plusX (2*n+2*n)) =
      expval (minus n J κ b) (plusX (2*n+2*n)) :=
  equal_energy _ _ _ _

def Matched {N : ℕ} (H : Op N) (α : ℝ) :=
  0 < α ∧ gibbs H H α = expval H (plusX N) ∧
    ∀ γ, gibbs H H γ = expval H (plusX N) → γ = α

def Reduced {N M : ℕ} (H : Op (N+M)) (α : ℝ) (ρ : Op N) :=
  ∀ A, Mixed.mean ρ A = gibbs H (Layer.measured M A) α

theorem thermal_pair (p : Calibration J κ β m) (hb : 0 < b) :
    ∃ (A B : ℕ → ℝ) (ρ σ : (n : ℕ) → Op (2*n)),
      Tendsto A atTop (𝓝 β) ∧ Tendsto B atTop (𝓝 β) ∧
      (∀ᶠ n in atTop, Matched (plus n J κ β b) (A n) ∧ Matched (minus n J κ b) (B n)) ∧
      (∀ n, Reduced (M:=2*n) (plus n J κ β b) (A n) (ρ n) ∧
        Reduced (M:=2*n) (minus n J κ b) (B n) (σ n)) ∧
      Tendsto (fun n => traceNorm (ρ n - σ n)) atTop (𝓝 0) := by
  let F := uncoupled hb κ p.temperature
  let G := coupled hb
  refine ⟨fun n => F.matchedTemperature n J κ,fun n => G.matchedTemperature n J κ,
    fun n => F.reduced n J κ (F.matchedTemperature n J κ),
    fun n => G.reduced n J κ (G.matchedTemperature n J κ),
    F.matchedTemperature_limit p,G.matchedTemperature_limit p,?_,?_,
    F.trace_matched G p (same_trace hb κ p.temperature) (same_effective hb κ p.temperature)⟩
  · filter_upwards [F.unique_physical p,G.unique_physical p] with n hf hg
    rw [plus_eq n _ _ p.temperature hb,minus_eq n _ _ hb]
    exact ⟨hf,hg⟩
  intro n
  rw [plus_eq n _ _ p.temperature hb,minus_eq n _ _ hb]
  exact ⟨F.reduced_gibbs _ _ _,G.reduced_gibbs _ _ _⟩

theorem fixed_pair (J κ : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    ∃ ρ σ : (n : ℕ) → Op (2*n),
      (∀ n, Reduced (M:=2*n) (plus n J κ β b) β (ρ n) ∧
        Reduced (M:=2*n) (minus n J κ b) β (σ n)) ∧
      Tendsto (fun n => traceNorm (ρ n - σ n)) atTop (𝓝 0) := by
  let F := uncoupled hb κ hβ
  let G := coupled hb
  refine ⟨fun n => F.reduced n J κ β,fun n => G.reduced n J κ β,?_,
    F.trace_common G J hβ tendsto_const_nhds (same_effective hb κ hβ)⟩
  intro n
  rw [plus_eq n _ _ hβ hb,minus_eq n _ _ hb]
  exact ⟨F.reduced_gibbs _ _ _,G.reduced_gibbs _ _ _⟩

theorem equal_layers_of_two {N : ℕ} (hN : 2 ≤ N) {K : Op N} (hK : Rotational K)
    (V : Config N → ℝ) (t x : ℝ)
    (hw : Mixed.Witness (Layer.reduced N (bad K N b + hidden V) t) x) : 1/2 < x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact equal_layers hK V t hw

theorem floor_minus (J κ b : ℝ) (n : ℕ) (t x : ℝ)
    (hw : Mixed.Witness (Layer.reduced (2*(n+1)) (minus (n+1) J κ b) t) x) :
    1/2 < x :=
  equal_layers_of_two (N:=2*(n+1)) (b:=b) (by omega) (magnet_rotational (n+1) J)
    (Dimer.energy κ) t x hw

theorem good_plus (J κ : ℝ) (hβ : 0 < β) (hb : 0 < b) (hτ : 0 < τ) :
    ∀ᶠ n in atTop,
      let ρ := Layer.reduced (2*(n+1)) (plus (n+1) J κ β b) (goodTime (tuned b κ β) τ (2*n))
      volume (n+1)/4 ≤ Mixed.mean ρ (jx (2*(n+1))) ∧
      Mixed.Witness ρ (2*Mixed.coefficient 1 τ / volume (n+1)^(2/3:ℝ)) := by
  have hn : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have hu := good_readout hn (M:=fun n => 2*(n+1)) (fun n => magnet_rotational (n+1) J)
    (hb.trans (tuned_bounds hb κ hβ).1) b hτ (fun _ => Dimer.energy κ)
  filter_upwards [hu] with n hh
  rw [show volume (n+1) = OAT.particles (2*n) by simp [volume,OAT.particles]; ring]
  exact ⟨hh.1,hh.2.1⟩

end Squeezing.Layer.Thermal
