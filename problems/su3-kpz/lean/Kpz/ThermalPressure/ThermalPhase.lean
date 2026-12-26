import Kpz.ThermalPressure.CutFamily
import Kpz.ThermalPressure.KernelBallPhase
import Kpz.ThermalPressure.PhaseRate
import Kpz.ThermalPressure.ProfileScale

/-!
# The phase of the thermal dynamics on the scale of the profile

On a chain of rectangular sites and at any finite inverse temperature, the averaged
cosine of the physical phase `t N³ ω - x N² k` has the limit of the exchange
chain in the trace state, with the space and the time multiplied by the two
factors of the leading weights. Here `k` is the site momentum and `ω` is the
frequency of the time evolution, and the error is a power of `N`.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open Kpz.ThermalPressure.Ball
open scoped Topology ComplexConjugate

namespace Kpz.ThermalPressure

section Bounds
variable {d : ℕ} {M A B : ℝ} {r : ℕ} {f g : RowIndex d × ℝ → ℝ}

lemma BandBound.mono (h : BandBound M A r f) (hM : 0 < M) (hA : A ≤ B) : BandBound M B r f :=
  ⟨h.measurable,h.support,fun z => (h.decay z).trans
    (div_le_div_of_nonneg_right hA (by positivity))⟩

/-- A band function close to an enveloped one has the same envelope. -/
lemma BandBound.reference (h : BandBound M A r f) (h' : BandBound M (A/M) r (fun z => f z - g z))
    (hM : 1 ≤ M) (hA : 0 ≤ A) : BandBound M (2*A) r g := by
  have hg : g = fun z => f z - (f z - g z) := funext fun z => by ring
  refine ⟨by rw [hg]; exact h.measurable.sub h'.measurable,fun z hz => ?_,fun z => ?_⟩
  · have h₁ := h.support z hz
    have h₂ := h'.support z hz
    linarith
  · have h₁ := h.decay z
    have h₂ := h'.decay z
    have h₃ : A/M/(M+|z.2|)^(4+r) ≤ A/(M+|z.2|)^(4+r) :=
      div_le_div_of_nonneg_right (div_le_self hA hM) (by positivity)
    have h₄ : 2*A/(M+|z.2|)^(4+r) = A/(M+|z.2|)^(4+r) + A/(M+|z.2|)^(4+r) := by ring
    rw [h₄]
    calc |g z| = |f z - (f z - g z)| := by congr 1; ring
      _ ≤ |f z| + |f z - g z| := abs_sub _ _
      _ ≤ _ := add_le_add h₁ (h₂.trans h₃)

lemma BallBound.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Ω → ℝ}
    {G : RowIndex d → Ω → ℂ → ℂ} (h : BallBound μ n G A) (hA : A ≤ B) : BallBound μ n G B := by
  refine ⟨h.pos.trans_le hA,h.unit,h.measurable,h.radius,fun i u r hr h₁ =>
    (h.increment i u hr h₁).trans ?_⟩
  have := scaleLog_one hr (by linarith)
  gcongr

end Bounds

namespace Kernel
open Joint Joint.RowFamily HalfLine

section Envelope
variable {d : ℕ} {P W : Family d} {J : ℝ}

/-- The leading part and the remainder of the density of a weight law with a real factor. -/
lemma reference_envelope {j : Fin 2} (h : WeightLaw P W j.val (J:ℂ)) (C : Cutoff) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 2 ≤ M →
      BandBound M (2*D) j.val (fun z : RowIndex d × ℝ => J*Cut.density C j M z) ∧
      BandBound M (D/M) j.val (fun z : RowIndex d × ℝ => bandDensity P W j.val C M z - J*Cut.density C j M z) := by
  obtain ⟨D,hD,hb⟩ := h.envelope C
  refine ⟨D,hD,fun M hM => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb M hM
  have he : (fun z : RowIndex d × ℝ => bandDensity P W j.val C M z -
      ((J:ℂ) * bandWeight priorWeight greenFamily j.val C M z.1 z.2).re) =
      fun z => bandDensity P W j.val C M z - J*Cut.density C j M z := by
    funext z
    rw [tracial_band j C hM,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [he] at h₂
  exact ⟨h₁.reference h₂ (by linarith) hD.le,h₂⟩

end Envelope

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The factor of the space coordinate. -/
abbrev siteSpace (hS : IsDefiningSU S)
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) (hc : Periodic.width c + 1 ≤ m)
    (h₁ : Periodic.width unitFlow + 1 ≤ m) : ℝ :=
  flowFactor site D hS hc h₁

omit [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma delta_angle {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H} {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (A : Model E R ρ) (w : Ω) : ‖A.delta w‖ = ‖1 - fourier 1 (A.angle w)‖ := by
  rw [Model.delta,← A.fourier_angle (-1) w,_root_.fourier_neg,← Complex.norm_conj,map_sub,map_one,
    Complex.conj_conj]

/-- **The thermal rows satisfy the estimates of the comparison**, with one constant for all
scales. -/
theorem phase_model (hF : Canonical hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1)
    (C : Cutoff) :
    ∃ K : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {M r₀ : ℝ}, 2 ≤ M → Fusion.width site ≤ M →
      0 < r₀ → r₀ ≤ 1/4 →
      2*m*r₀ ≤ 1 → M ≤ 1/(2*r₀) → ∀ k ω : Ω → ℝ, Measurable ω →
      (∀ w, k w = -A.rowArg (site,0) w) →
      IsFrequency hS D Dt κ ω →
      PhaseModel (cyclicLaw ρ (cellCharge hS D hc g v)) (fun w => ‖A.angle w‖)
        (fun w => ‖A.delta w‖) (rowPhase A Dt)
        (fun z : RowIndex d × ℝ => siteSpace hS D hc h₁*Cut.density C 0 M z)
        (fun z : RowIndex d × ℝ => ϑ.J*Cut.density C 1 M z)
        (bandDensity (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M)
        (bandDensity (Rows.tiltWeight F T hc)
          ϑ.W 1 C M)
        k ω K M r₀ := by
  obtain ⟨C₁,hball⟩ := ball_bound (ρ := ρ) X hv hR he
  obtain ⟨C₂,hC₂,hstatic⟩ := ball_static (ρ := ρ) hF hT X hv h₁ hR he C
  obtain ⟨C₃,hC₃,htime⟩ := ball_time (ρ := ρ) hF hT hκ ϑ X hv hR he C
  obtain ⟨D₀,hD₀,henv₀⟩ := reference_envelope (j := 0) (flow_chart
    (hc := hc) hF hT h₁).2 C
  obtain ⟨D₁,hD₁,henv₁⟩ := reference_envelope (j := 1) ϑ.law C
  obtain ⟨V,hV⟩ : ∃ V, V = 2 + 16*waveMass g.equilibrium (cellCharge hS D hc g v) := ⟨_,rfl⟩
  have hV₀ : 0 ≤ V := by
    rw [hV]; linarith [waveMass_nonneg g.equilibrium (cellCharge hS D hc g v)]
  obtain ⟨K,hK⟩ : ∃ K, K = 1 + |C₁| + C₂ + C₃ + 2*D₀ + 2*D₁ + V := ⟨_,rfl⟩
  have hC₁ := le_abs_self C₁
  have hC₁' := abs_nonneg C₁
  refine ⟨K,fun A Dt M r₀ hM hwidth hr₀ hr₀' hmr hMr k ω hωm hk hω => ?_⟩
  have hM₀ : 0 < M := by linarith
  have hsmall {r : ℝ} (hr : 0 < r) (h : r ≤ r₀) : 0 ≤ r^3*scaleLog r^14 := by
    have := scaleLog_one hr (by linarith)
    positivity
  have hcore : cellCharge hS D hc g v ∈ g.equilibrium.core := g.embed_local _
  refine ⟨by linarith,hM,hr₀,hr₀',(hball A Dt).mono (by linarith),fun r hr => ?_,?_,fun w => ?_,
    A.delta_measurable.norm,?_,hωm,((henv₀ M hM).1).mono hM₀ (by linarith),
    ((henv₁ M hM).1).mono hM₀ (by linarith),((henv₀ M hM).2).mono hM₀ ?_,
    ((henv₁ M hM).2).mono hM₀ ?_,fun r hr hr' => ?_,fun r hr hr' => ?_⟩
  · refine (A.ball_mass he hcore hr).trans (mul_le_mul_of_nonneg_right ?_ hr.le)
    rw [← hV]; linarith
  · filter_upwards [A.momentum_null Dt he hcore] with w hw
    refine lt_of_le_of_ne (norm_nonneg _) fun h => hw ?_
    have h₂ := delta_angle A w
    rw [norm_eq_zero.mp h.symm] at h₂
    simpa using h₂
  · rw [delta_angle A w]; exact chord_lower _
  · have : k = fun w => -A.rowArg (site,0) w := funext hk
    rw [this]; exact (A.rowArg_measurable _).neg
  · exact div_le_div_of_nonneg_right (by linarith) hM₀.le
  · exact div_le_div_of_nonneg_right (by linarith) hM₀.le
  · have hmr' : 2*m*r ≤ 1 :=
      (mul_le_mul_of_nonneg_left hr' (by positivity)).trans hmr
    have hMr' : M ≤ 1/(2*r) :=
      hMr.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    obtain ⟨hi,hb⟩ := hstatic A Dt hM hwidth hr (hr'.trans hr₀') hmr' hMr' k hk
    refine ⟨hi,hb.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (show C₂*M^2 ≤ K*M^2 by gcongr; linarith) (hsmall hr hr')
    linarith
  · have hMr' : M ≤ 1/(2*r) :=
      hMr.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    obtain ⟨hi,hb⟩ := htime A Dt hM hwidth hr (hr'.trans hr₀') hMr' ω hω
    refine ⟨hi,hb.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (show C₃*M ≤ K*M by gcongr; linarith) (hsmall hr hr')
    linarith

omit [NeZero d] [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] in
lemma jointPhase_reference (G : RowIndex d → Ω → ℂ → ℂ) (C : Cutoff) (M N x t a b : ℝ) (w : Ω) :
    RowSum.jointPhase G C M N (a*x) (b*t) w =
      PhaseModel.refPhase G (fun z => a*Cut.density C 0 M z) (fun z => b*Cut.density C 1 M z)
        (x*N^2) (t*N^3) w := by
  unfold RowSum.jointPhase PhaseModel.refPhase
  congr 1
  funext z
  change a*x*N^2*Cut.density C 0 M z + b*t*N^3*Cut.density C 1 M z = _
  ring

omit [NeZero d] [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] in
lemma jointLoss_reference (G : RowIndex d → Ω → ℂ → ℂ) (C : Cutoff) (M N x t a b : ℝ) (w : Ω) :
    RowSum.jointLoss G C M N (a*x) (b*t) w =
      PhaseModel.refLoss G (fun z => a*Cut.density C 0 M z) (fun z => b*Cut.density C 1 M z)
        (x*N^2) (t*N^3) w := by
  unfold RowSum.jointLoss PhaseModel.refLoss
  congr 1
  funext z
  change |a*x*N^2*Cut.density C 0 M z + b*t*N^3*Cut.density C 1 M z| = _
  congr 1
  ring

/-- The sum of the three errors. -/
lemma phase_sum {I₁ I₂ P Φ χ U J K₁ K₂ K₄ z e₁ e₂ e₃ : ℝ} {a₁ m₂ : ℕ} (hU : 1 ≤ U) (hJ : 1 ≤ J)
    (hχ : 0 < χ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hz : 0 < z)
    (h₁ : |I₁ - I₂| ≤ K₄*e₁) (he₁ : e₁ ≤ 30*U^2*z) (he₀ : 0 ≤ e₁)
    (h₂ : |I₂ - χ*P| ≤ K₁*e₂) (he₂ : e₂ ≤ (J*U)^a₁*z)
    (h₃ : |P - Φ| ≤ K₂*(J*U)^m₂*e₃) (he₃ : e₃ ≤ 2*z) :
    |I₁ - χ*Φ| ≤ (30*|K₄| + K₁*J^a₁ + 2*χ*K₂*J^m₂)*U^(2+a₁+m₂)*z := by
  have hU₀ : 0 < U := by linarith
  have hJ₀ : 0 < J := by linarith
  have p₁ : U^2 ≤ U^(2+a₁+m₂) := pow_le_pow_right₀ hU (by omega)
  have p₂ : U^a₁ ≤ U^(2+a₁+m₂) := pow_le_pow_right₀ hU (by omega)
  have p₃ : U^m₂ ≤ U^(2+a₁+m₂) := pow_le_pow_right₀ hU (by omega)
  have i₁ : |I₁ - I₂| ≤ 30*|K₄| * U^(2+a₁+m₂)*z := by
    calc _ ≤ |K₄| * (30*U^2*z) := h₁.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) he₀).trans
          (mul_le_mul_of_nonneg_left he₁ (abs_nonneg _)))
      _ = 30*|K₄| * U^2*z := by ring
      _ ≤ _ := by gcongr
  have i₂ : |I₂ - χ*P| ≤ K₁*J^a₁*U^(2+a₁+m₂)*z := by
    calc _ ≤ K₁*((J*U)^a₁*z) := h₂.trans (mul_le_mul_of_nonneg_left he₂ hK₁.le)
      _ = K₁*J^a₁*U^a₁*z := by ring
      _ ≤ _ := by gcongr
  have i₃ : |χ*P - χ*Φ| ≤ 2*χ*K₂*J^m₂*U^(2+a₁+m₂)*z := by
    rw [← mul_sub,abs_mul,abs_of_pos hχ]
    calc _ ≤ χ*(K₂*(J*U)^m₂*(2*z)) := mul_le_mul_of_nonneg_left
          (h₃.trans (mul_le_mul_of_nonneg_left he₃ (by positivity))) hχ.le
      _ = 2*χ*K₂*J^m₂*U^m₂*z := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ |I₁ - I₂| + |I₂ - χ*P| + |χ*P - χ*Φ| :=
        (abs_sub_le _ (χ*P) _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add i₁ i₂) i₃).trans (le_of_eq (by ring))

/-- **The phase of the thermal dynamics on the scale of the profile.** The spectral average of
`1 - cos (t N³ ω - x N² k)`, divided by the square of the momentum, has the limit of the exchange
chain in the trace state at the coordinates `J₀ x` and `J₁ t`. Here `J₀` and `J₁` are the factors
of the space and of the time coordinate, and the error is uniform in `x` and `t` up to a
polynomial factor. -/
theorem thermal_phase [NeZero (d-1)] (hd₂ : 2 ≤ d)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0)
    (hqt : trace q = 0)
    (hF : Canonical hS D F)
    (hE : IsExterior hS D F) (hT : F.spectrum T)
    (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ (a : ℕ) (δ K : ℝ), 0 < δ ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ x t : ℝ,
      ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
        (Dt : Transform ρ (cellCharge hS D hc g v)) (k ω : Ω → ℝ), Measurable ω →
      (∀ w, k w = -A.rowArg (site,0) w) →
      IsFrequency hS D Dt κ ω →
      Integrable (fun w => (1 - Real.cos (t*N^3*ω w - x*N^2*k w))/‖A.delta w‖^2)
        (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      |(∫ w, (1 - Real.cos (t*N^3*ω w - x*N^2*k w))/‖A.delta w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v))/N^2 -
        chi (S.V.act (Real.sqrt 2 • v)) * ((|siteSpace hS D hc h₁*x| +
          scaledGamma Γ (ϑ.J*t) (siteSpace hS D hc h₁*x))/2)| ≤
        K*(1+|x|+|t|)^a*N^(-δ) := by
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := cyclicLaw_probability _ _ he
  obtain ⟨C⟩ : Nonempty Cutoff := ⟨smoothCutoff⟩
  obtain ⟨Q,hQ⟩ : ∃ Q, Q = S.V.act (Real.sqrt 2 • v) := ⟨_,rfl⟩
  have hv₂ : Real.sqrt 2 • v ≠ 0 := smul_ne_zero (by positivity) hv
  have hQh : Qᴴ = Q := by rw [hQ]; exact S.V.act_herm _
  have hQ₀ : Q ≠ 0 := by rw [hQ]; exact S.V.act_ne_zero S.cV_pos _ hv₂
  have hQt : trace Q = 0 := by rw [hQ]; exact S.V.trace_act _
  have hχ := chi_pos hQh hQ₀
  have hub := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  obtain ⟨Y,hY⟩ := exterior_rows hE X
  have hop : (Y.family hv).operators = (X.family hv).operators := by
    funext i
    change (Y.rows.cut i.1 i.2).T = (X.cut i.1 i.2).T
    rw [hY]
  obtain ⟨a₁,δ₁,K₁,hδ₁,hK₁,hav⟩ := averaged_cost (Ω := Ω) hS D hc hub v hv
  obtain ⟨m₂,b₂,K₂,hb₂,hK₂,_,hcl⟩ :=
    (hΓ.of_charge hd₂ hq hq₀ hqt hQh hQ₀ hQt).classical_phase hd₂ hQh hQ₀ hQt C
  obtain ⟨K₃,hmodel⟩ := phase_model (ρ := ρ) hF hT hκ ϑ X hv h₁ hR he C
  obtain ⟨J₀,hJ₀⟩ : ∃ J, J = siteSpace hS D hc h₁ := ⟨_,rfl⟩
  obtain ⟨J₁,hJ₁⟩ : ∃ J, J = ϑ.J := ⟨_,rfl⟩
  obtain ⟨J,hJ⟩ : ∃ J, J = 1+|J₀|+|J₁| := ⟨_,rfl⟩
  have hJ' : 1 ≤ J := by rw [hJ]; linarith [abs_nonneg J₀,abs_nonneg J₁]
  have hJp : 0 < J := by linarith
  obtain ⟨K₄,hK₄⟩ : ∃ K, K = Real.pi^2*(shellSum 14*PhaseModel.compareConstant d K₃ + 2*K₃) :=
    ⟨_,rfl⟩
  obtain ⟨s,hs⟩ : ∃ s : ℝ, s = min (1/10) (min δ₁ (δ₁/(4*(a₁+1)))) := ⟨_,rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hs₁ : s ≤ 1/10 := by rw [hs]; exact min_le_left _ _
  have hs₂ : s ≤ δ₁ := by rw [hs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs₃ : a₁*s ≤ δ₁/4 := by
    have h₂ : s ≤ δ₁/(4*(a₁+1)) := by rw [hs]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith
  have hm₀ : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hr₁ : (0:ℝ) < min (1/4:ℝ) (1/(2*m)) := by
    have h₂ : (0:ℝ) < 1/(2*m) := one_div_pos.mpr (mul_pos two_pos hm₀)
    exact lt_min (by norm_num) h₂
  have hto : Tendsto (fun N : ℝ => 4*N^(-s)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(eventually_gt_atTop 0).mono fun N hN => ?_⟩
    · simpa using (tendsto_rpow_neg_atTop hs₀).const_mul 4
    · change (0:ℝ) < 4*N^(-s)
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)
  refine ⟨2+a₁+m₂,s/4,30*|K₄| + K₁*J^a₁ + 2*chi Q*K₂*J^m₂,by positivity,by positivity,?_⟩
  have hgrow : Tendsto (fun N : ℝ => 4*N^(-s)*N) atTop atTop := by
    have h₂ : Tendsto (fun N : ℝ => 4*N^(1-s)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1-s)).const_mul_atTop (by norm_num)
    refine h₂.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
    simp only
    rw [show (1:ℝ)-s = -s+1 by ring,Real.rpow_add hN,Real.rpow_one,mul_assoc]
  filter_upwards [hav,hto.eventually hcl,phase_scales hs₀ hs₁ hs₂ hr₁,
    hgrow.eventually_ge_atTop (Fusion.width site)] with N hav hcl hsc hwidth
  intro x t A Dt k ω hωm hk hω
  have hN : 0 < N := by linarith [hsc.one]
  obtain ⟨A',hs',hG⟩ := model_transport hop A (rowPhase_model A Dt)
  have hδ' : A'.delta = A.delta := by unfold Model.delta; rw [hs']
  obtain ⟨hi,hb₁⟩ := hav (4*N^(-s)) hsc.pos hsc.small hsc.slab (J₀*x) (J₁*t) g Y A' Dt hG he
  have hP := hmodel A Dt (M := 4*N^(-s)*N) (r₀ := N^(s/2)/N^2) (by linarith [hsc.cutoff])
    hwidth hsc.radius (hsc.bound.trans (min_le_left _ _))
    (by
      have := hsc.bound.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith) hsc.resolution k ω hωm hk hω
  rw [← hJ₀,← hJ₁] at hP ⊢
  simp only [jointPhase_reference,jointLoss_reference,hδ'] at hi hb₁
  obtain ⟨hi₂,hb₂⟩ := hP.compare (X₀ := x*N^2) (X₁ := t*N^3) hi
  obtain ⟨I,hI⟩ : ∃ I : ℝ, I = ∫ w, (1 - Real.exp (-PhaseModel.refLoss (rowPhase A Dt)
      (fun z : RowIndex d × ℝ => J₀*Cut.density C 0 (4*N^(-s)*N) z)
      (fun z => J₁*Cut.density C 1 (4*N^(-s)*N) z) (x*N^2) (t*N^3) w) *
      Real.cos (PhaseModel.refPhase (rowPhase A Dt)
        (fun z : RowIndex d × ℝ => J₀*Cut.density C 0 (4*N^(-s)*N) z)
        (fun z => J₁*Cut.density C 1 (4*N^(-s)*N) z) (x*N^2) (t*N^3) w))/‖A.delta w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v) := ⟨_,rfl⟩
  rw [← hI] at hb₁ hb₂
  refine ⟨hi₂,?_⟩
  rw [← hQ] at hb₁ ⊢
  rw [profile_normalized hQh hQ₀] at hb₁
  have hcl := hcl (J₀*x) (J₁*t)
  have hU : 1 ≤ 1+|x|+|t| := by linarith [abs_nonneg x,abs_nonneg t]
  have hJU : 1+|J₀*x|+|J₁*t| ≤ J*(1+|x|+|t|) := by
    rw [abs_mul,abs_mul,hJ]
    nlinarith [abs_nonneg x,abs_nonneg t,abs_nonneg J₀,abs_nonneg J₁,
      mul_nonneg (abs_nonneg J₀) (abs_nonneg t),mul_nonneg (abs_nonneg J₁) (abs_nonneg x)]
  have hJU₁ : 1 ≤ J*(1+|x|+|t|) := one_le_mul_of_one_le_of_one_le hJ' hU
  have hz : 0 < N^(-(s/4)) := Real.rpow_pos_of_pos hN _
  have hεp := hsc.pos
  refine phase_sum (I₂ := I/N^2) (P := Cell.profile (Cut.normalizedProbe Q) C hub.one (4*N^(-s)) (J₀*x) (J₁*t))
    (e₁ := (PhaseModel.errorSize (4*N^(-s)*N) (x*N^2) (t*N^3)*(N^(s/2)/N^2)*
      scaleLog (N^(s/2)/N^2)^14 + 1/(N^(s/2)/N^2))/N^2)
    (e₂ := (J*(1+|x|+|t|)/(4*N^(-s)))^a₁*N^(-(δ₁/2))) (e₃ := (4*N^(-s))^(1/4:ℝ))
    hU hJ' hχ hK₁ hK₂ hz ?_ (phase_error hsc hs₀ hs₁) ?_ ?_ (average_error hsc hJU₁ hs₃ hs₂) ?_ ?_
  · rw [← sub_div,abs_div,abs_of_pos (pow_pos hN 2),← mul_div_assoc,hK₄]
    exact div_le_div_of_nonneg_right hb₂ (by positivity)
  · have := PhaseModel.errorSize_nonneg (X₀ := x*N^2) (X₁ := t*N^3)
      (show 0 < 4*N^(-s)*N by positivity)
    have := hsc.radius
    positivity
  · refine hb₁.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hK₁.le
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hJU hεp.le) _
  · refine hcl.trans ?_
    gcongr
  · rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hN.le]
    have h₂ : (4:ℝ)^(1/4:ℝ) ≤ 2 := by
      calc (4:ℝ)^(1/4:ℝ) ≤ 4^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
          rw [← Real.sqrt_eq_rpow,show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    have h₃ : -s*(1/4) = -(s/4) := by ring
    rw [h₃]
    exact mul_le_mul_of_nonneg_right h₂ hz.le

end Kernel
end Kpz.ThermalPressure
