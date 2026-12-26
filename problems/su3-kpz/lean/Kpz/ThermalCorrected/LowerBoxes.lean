import Kpz.ThermalCorrected.UpperBoxes

/-!
# Lower bounds from a single row of finite matrices

A row of spin parameter s may be tested on s¹⁶ bonds with error
at most s⁻⁴⁰. This fixed polynomial accuracy suffices independently
of how close the final exponent is to two thirds.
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

/-- The two end interactions may be different. The plane wave of
the physical current must be common to the two descriptions. -/
def LargeWave (η : Bond d) (q : One d) (β B C A k : ℝ) (s r N : ℕ) (field : Option (One d) := none) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (H K D E W X Y : M ι) (U : unitary (M ι)),
    StateView η q B r N k H D W field ∧ StateView η q B r N k K E W field ∧
    ((D = H ∧ E = K) ∨ D = conjugate U⁻¹ E) ∧
    spinDeriv H X = -W ∧ spinDeriv K Y = -W ∧
    ‖Y‖ ≤ C*(N:ℝ)^2 ∧ ‖(U:M ι)*H-K*U‖ * (s:ℝ)^40 ≤ 1 ∧
    (symPair D β (carried U X Y) (carried U X Y)).re ≤ N*(C*(s:ℝ)^2)^2 ∧
    A*s*N ≤ |(symPair D β W (carried U X Y)).re|

def LargeWaves (η : Bond d) (q : One d) (β : ℝ) (field : Option (One d) := none) : Prop :=
  ∃ B C A w : ℝ, 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ᶠ s : ℕ in atTop,
    ∀ k : ℝ, |k| *(s:ℝ)^2 ≤ w → LargeWave η q β B C A k s (s^4) ((s^4)^4) field

private theorem train_cost {s T e u χ y : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ T) (ht' : T ≤ s^3)
    (he : 0 ≤ e) (he' : e*s^40 ≤ 1)
    (hc : 2*(|β|+1)*u^2/χ ≤ s) (hp : 0 < χ)
    (hy : 0 ≤ y) (hm : y ≤ (s^4)^4*u) :
    2*(|β|+T)*e*y^2*T^2 ≤ (s^4)^4*χ := by
  have hs' : 0 < s := by linarith
  have ht₀ : 0 < T := by linarith
  have hβ : |β|+T ≤ (|β|+1)*s^3 := by
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hs)) ht'
  calc
    _ ≤ 2*((|β|+1)*s^3)*e*((s^4)^4*u)^2*(s^3)^2 := by gcongr
    _ = (e*s^40)*(2*(|β|+1)*u^2)*s := by ring
    _ ≤ 1*(s*χ)*s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul he' ((div_le_iff₀ hp).mp hc)
        (by positivity) zero_le_one) hs'.le
    _ = s^2*χ := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide)) hp.le

private theorem derivative_cost {s T e D χ y : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ T) (ht' : T ≤ s^3)
    (he : 0 ≤ e) (he' : e*s^40 ≤ 1) (hD : 0 ≤ D)
    (hC : 0 < C) (hc : 2*C/Real.sqrt χ ≤ s) (hp : 0 < χ)
    (hm : y ≤ C*((s^4)^4)^2) :
    2*e*y ≤ (D+1)/T * Real.sqrt ((s^4)^4*χ) := by
  have hs' : 0 < s := by linarith
  have ht₀ : 0 < T := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ ht₀]
  calc
    _ ≤ 2*e*(C*((s^4)^4)^2)*s^3 := by gcongr
    _ = (e*s^35)*(2*C) := by ring
    _ ≤ 1*(s*Real.sqrt χ) := by
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs
        (by decide : 35 ≤ 40)) he).trans he') ((div_le_iff₀ (by positivity)).mp hc)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity),← pow_mul]
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ hs (by decide))

theorem LargeWaves.response_of_tracks {p : One d} {b : ℝ} {field : Option (One d)}
    (h : LargeWaves η q β field) (G : GibbsLimit η b p)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (track : Tracks η q β field (G.charge q hc hp).spectrum.symm (G.susceptibility q)) :
    FiniteResponse (G.charge q hc hp).spectrum.symm := by
  obtain ⟨B,C,A,w,hC,hA,hw,hb⟩ := h
  obtain ⟨S,D,hs,hd,hv⟩ := track B
  let χ := G.susceptibility q
  have hx : 0 < χ := hp
  let u := ‖η.jcur2 q‖
  have ht : Tendsto (fun s : ℕ => s^4) atTop atTop :=
    tendsto_pow_atTop (by decide)
  have hw' : Tendsto (fun s : ℕ => (s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨A/χ,C/Real.sqrt χ,D+1,w,by positivity,by positivity,by positivity,hw,?_⟩
  filter_upwards [hb,ht.eventually (hv 4 le_rfl),hw'.eventually (eventually_ge_atTop S),
    hw'.eventually (eventually_ge_atTop (2*(|β|+1)*u^2/χ)),
    hw'.eventually (eventually_ge_atTop (2*C/Real.sqrt χ))]
    with s hb' hv' hs' hu hy
  intro T hT hT' k hk
  have h₀ : (1:ℝ) ≤ s := hs.trans hs'
  have h₁ : 0 < (s:ℝ) := by linarith
  have hT₀ : 0 < T := by linarith
  let N := (s^4)^4
  have hn : 0 < (N:ℝ) := by
    unfold N
    push_cast
    positivity
  have hl : 0 < (N:ℝ)*χ := by positivity
  have htr : S*T ≤ (↑(s^4):ℝ) := by
    push_cast
    rw [pow_succ']
    exact mul_le_mul hs' hT' hT₀.le h₁.le
  obtain ⟨ι,_,_,_,H,K,D₀,E,W,X,Y,U,hi,ho,hslide,ha,hb,hm,he,hb₀,hl₀⟩ := hb' k hk
  have h₁' := (hv' hi hT₀ htr).mono hT₀ hd.le (le_add_of_nonneg_right zero_le_one)
  have h₂' := (hv' ho hT₀ htr).train U hi.herm hi.stationary hslide hi.physical.herm ho.physical.herm hl hT₀ hd.le (by
    have hu' := hi.physical.bound
    push_cast at hu' ⊢
    exact train_cost h₀ hT hT' (norm_nonneg _) he hu hx (norm_nonneg _) hu')
  let F := realized G hc hp k
  refine ⟨F, FiniteRow.response F (by positivity) hi.physical.herm hi.herm hi.stationary hl
    U X Y K ha hb ?_ h₁' h₂' ?_ ?_⟩
  · unfold N
    push_cast at hm ⊢
    exact derivative_cost h₀ hT hT' (norm_nonneg _) he hd.le hC hy hx hm
  · refine (div_le_div_of_nonneg_right hb₀ hl.le).trans_eq ?_
    rw [mul_div_mul_left _ _ hn.ne',div_mul_eq_mul_div,mul_pow,div_pow,
      Real.sq_sqrt hx.le,mul_pow]
  · rw [abs_div,abs_of_pos hl,le_div_iff₀ hl]
    refine le_trans (b:=A*s*N) ?_ hl₀
    field_simp
    exact le_rfl

theorem LargeWaves.response (h : LargeWaves η q β) (G : GibbsLimit η β)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    FiniteResponse (G.charge q hc hp).spectrum.symm :=
  h.response_of_tracks G hc hp (tracks_thermal G hc hp hq)

end Kpz.ThermalTransport.FiniteRow
