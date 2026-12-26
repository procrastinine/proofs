import Kpz.ThermalCorrected.StateView
import Kpz.ThermalCorrected.PairErasure

/-!
# A criterion for the uniform upper bound in finite matrices

Only integrated spin and current sizes are tested. The matrices may
depend on momentum as well as the size parameter. The constants at
the two ends need only be uniform for each fixed exponent loss.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}

/-- A primitive and a residual current on a physical wave. All
norms in the transport equation are operator norms. Sizes are
ordinary Gibbs moments, separately at the two momenta. -/
def SmallWave (η : Bond d) (q : One d) (β B C ε k : ℝ) (r N : ℕ) (field : Option (One d) := none) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι) (H K W : M ι)
      (X Z : Bool → M ι),
    StateView η q B r N k H K W field ∧
    (∀ b, ‖spinDeriv H (X b) - (Z b-side W b)‖ * r ≤ C*Real.sqrt N) ∧
    (∀ b, (gibbs K β ((X b)ᴴ * X b)).re ≤ N*(C*(r:ℝ)^(2/3+ε))^2) ∧
    ∀ b, (gibbs K β ((Z b)ᴴ * Z b)).re ≤ N*(C*(r:ℝ)^(-1/3+ε))^2

def SmallWaves (η : Bond d) (q : One d) (β : ℝ) (field : Option (One d) := none) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B C : ℝ) (a : ℕ), 0 < C ∧ 4 ≤ a ∧
    ∀ᶠ r : ℕ in atTop, ∀ k : ℝ, SmallWave η q β B C ε k r (r^a) field

private theorem rescale_size {T S u p χ C D : ℝ} (hp : 0 < χ) (hc : 0 < C)
    (hu : u ≤ p) (hs : 1 ≤ S) (ht : 1 ≤ T)
    (hl : T ≤ r) (hr : (r:ℝ) ≤ (S+1)*T) (hn : 0 < N)
    (hd : C/Real.sqrt χ * (S+1)^|u| ≤ D) :
    (N:ℝ)*(C*(r:ℝ)^u)^2 / (N*χ) ≤ (D*T^p)^2 := by
  have hs₀ : 0 < S := by linarith
  have ht₀ : 0 < T := by linarith
  have hu₀ : 1 ≤ S + 1 := by linarith
  have hr₀ : 0 < (r:ℝ) := ht₀.trans_le hl
  have hn' : (N:ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hn',← Real.sq_sqrt hp.le,← div_pow,mul_div_right_comm]
  have he : (r:ℝ)^u ≤ (S+1)^|u| * T^p := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
      refine (Real.rpow_le_rpow hr₀.le hr h).trans ?_
      rw [Real.mul_rpow (by positivity) ht₀.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hu) (by positivity)
    · exact (Real.rpow_le_rpow_of_nonpos ht₀ hl h).trans
        ((Real.rpow_le_rpow_of_exponent_le ht hu).trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hu₀ (abs_nonneg _))))
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ C / Real.sqrt χ)).trans (by rw [← mul_assoc]; gcongr)) _

private theorem rescale_error {T y χ C D : ℝ} (hp : 0 < χ)
    (ht : 0 < T) (hl : T ≤ r) (hd : C/Real.sqrt χ ≤ D)
    (hy : 0 ≤ y) (he : y*r ≤ C*Real.sqrt N) :
    y ≤ D/T*Real.sqrt (N*χ) := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ (N:ℝ)),div_mul_eq_mul_div,le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_left hl hy).trans (he.trans ?_)
  rw [mul_comm (Real.sqrt N),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hd) (by positivity)

theorem SmallWaves.erasure_of_tracks {p : One d} {b : ℝ} {field : Option (One d)}
    (h : SmallWaves η q β field) (G : GibbsLimit η b p)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (track : Tracks η q β field (G.charge q hc hp).spectrum.symm (G.susceptibility q)) :
    FiniteErasure (G.charge q hc hp).spectrum.symm := by
  intro ε hε
  obtain ⟨B,C,a,hC,ha,hb⟩ := h ε hε
  obtain ⟨S,D,hs,hd,hv⟩ := track B
  let A := C/Real.sqrt (G.susceptibility q)
  let b := fun u : ℝ => A * (S+1)^|u|
  let M := max (max D A) (max (b (2/3+ε)) (b (-1/3+ε)))
  have hs₀ : 0 < S := by linarith
  have hd' : D ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hm := hd.trans_le hd'
  refine ⟨M,hm,?_⟩
  have ht : Tendsto (fun T : ℝ => ⌈S*T⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hs₀)
  filter_upwards [ht.eventually hb,ht.eventually (hv a ha),eventually_ge_atTop (1:ℝ)]
    with T ht₁ ht₂ ht₃
  intro k
  let r := ⌈S*T⌉₊
  have ht₀ : 0 < T := by linarith
  have hl : S*T ≤ r := Nat.le_ceil _
  have hl' := (le_mul_of_one_le_left ht₀.le hs).trans hl
  have hr : (r:ℝ) ≤ (S+1)*T := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ S*T)).le.trans ?_
    linarith
  have hn : 0 < r^a := pow_pos (Nat.cast_pos.mp (ht₀.trans_le hl')) a
  obtain ⟨ι,_,_,_,H,K,W,X,Z,hw,he,hx,hz⟩ := ht₁ k
  have hi := (ht₂ hw ht₀ hl).mono ht₀ hd.le hd'
  refine ⟨realized G hc hp k, erasure_pair (realized G hc hp k) ε hm.le hw.physical.herm hw.herm
    hw.stationary (by positivity) hi X Z
    (fun b => rescale_error hp ht₀ hl' ((le_max_right ..).trans (le_max_left ..))
      (norm_nonneg _) (he b)) ?_ ?_ ht₀⟩
  · intro b
    exact (div_le_div_of_nonneg_right (hx b) (by positivity)).trans
      (rescale_size hp hC le_rfl hs ht₃ hl' hr hn ((le_max_left ..).trans (le_max_right ..)))
  · intro b
    exact (div_le_div_of_nonneg_right (hz b) (by positivity)).trans
      (rescale_size hp hC le_rfl hs ht₃ hl' hr hn ((le_max_right ..).trans (le_max_right ..)))

theorem SmallWaves.erasure (h : SmallWaves η q β) (G : GibbsLimit η β)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    FiniteErasure (G.charge q hc hp).spectrum.symm :=
  h.erasure_of_tracks G hc hp (tracks_thermal G hc hp hq)

end Kpz.ThermalTransport.FiniteRow
