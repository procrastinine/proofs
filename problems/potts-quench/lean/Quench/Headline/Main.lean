module

public import Quench.Headline.Experiment
public import Quench.Headline.Second
public import Quench.Three.Point.Uniform
public import Quench.Three.Response.Regular
public import Quench.Headline.Network
public import Quench.Headline.Twist
public import Quench.Three.Revival
public import Quench.Headline.Four

/-!
# Potts energy levels and quenches

Each theorem is stated using only the definitions from `Quench.Headline.Defs`.
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open Set

/-- Both minima are attained, and the ground eigenspace has complex dimension one. -/
theorem energy_levels (n : ℕ) (hn : 0 < n) :
    IsLeast {E | isEnergy n E} (groundEnergy n) ∧
      IsLeast {E | groundEnergy n < E ∧ isEnergy n E} (firstEnergy n) ∧
      multiplicityAt n (groundEnergy n) = 1 := by
  exact ⟨ground_eq n ▸ least n,first_spec hn,ground_simple n⟩

/-- The ground energy density has a limit. Its first finite-size correction is explicit. -/
theorem ground_energy :
    Tendsto (fun n : ℕ => groundEnergy n / n) atTop (𝓝 bulkEnergy) ∧
    Tendsto (fun n : ℕ => n * (n * bulkEnergy - groundEnergy n)) atTop (𝓝 (π*√3/5)) := by
  simp only [ground_eq,bulk_eq]
  exact ⟨Potts.Vacuum.energy_limit (Potts.ringVacuum (Fin 3)),Potts.Three.ground_energy⟩

/-- The gap to the first distinct energy on rings of either parity. -/
theorem gap :
    Tendsto (fun n : ℕ => n * (firstEnergy n - groundEnergy n)) atTop (𝓝 (2*π*√3/5)) := by
  simp only [first_eq,ground_eq]
  exact Potts.Three.gap

/-- On every nonempty ring, the lowest two distinct values are eigenvalues and the first excited space has dimension q−1. -/
theorem periodic_levels (q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    let A := periodicRing q n
    IsLeast {E | energyOf A E} (ringGround q n) ∧
      IsLeast {E | ringGround q n < E ∧ energyOf A E} (ringExcited q n) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (A.map Complex.ofReal).toLin' (ringExcited q n:ℂ)) = q - 1 := by
  exact ring_levels q n hq hn

/-- Every nonempty three-state ring has a twofold first excited energy. -/
theorem multiplicity (n : ℕ) (hn : 0 < n) :
    multiplicityAt n (firstEnergy n) = 2 := by
  exact (periodic_levels 3 n (by decide) hn).2.2

/-- On a connected ferromagnet the first level has dimension q−1, with an explicit further separation for excited states invariant under simultaneous shifts of the colours. -/
theorem network_spectrum (q n m : ℕ) (hq : 2 ≤ q) (hn : 0 < n)
    (edge : Fin m → Fin n × Fin n) (J : Fin m → ℝ) (h : Fin n → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 < h i) (hc : connected edge J) :
    let H := networkHamiltonian q edge J h
    ∃ E₀ E₁ : ℝ, IsLeast {e | energyOf H e} E₀ ∧
      IsLeast {e | E₀ < e ∧ energyOf H e} E₁ ∧
      Module.finrank ℂ (Module.End.eigenspace (H.map Complex.ofReal).toLin' (E₁:ℂ)) = q - 1 ∧
      ∀ (e : ℝ) (ψ : (Fin n → Fin q) → ℂ), E₀ < e → ψ ≠ 0 →
        H.map Complex.ofReal *ᵥ ψ = (e : ℂ) • ψ →
        (∀ a c, ψ (fun i => a i + c) = ψ a) →
        exp (E₁-e) ≤ 1 - (∏ i, exp (-(q * h i))) *
          ∏ k, if 0 < J k then 1 - exp (-J k) else 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  let P : FK.Network (Fin n) (Fin m) := ⟨edge,J,h,hJ,fun i => (hh i).le⟩
  have hp : ∀ i, 0 < P.field i := hh
  have he := FK.Network.Fourier.finite_alphabet (graph_connected P hc) hp q hq
  have hx : networkHamiltonian q edge J h = P.H (Fin q) := graph_eq P q
  dsimp only
  rw [hx]
  simp only [FK.Network.Slab.reset,Potts.q,Fintype.card_fin] at he
  exact he

/-- The ground energy with a nonzero net change of colour along the ring is the first excited energy of the periodic ring. -/
theorem twisted_gap (q n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : 0 < n) :
    let H := twistedRing (0 : Fin n → Fin q)
    ∃ E₀ E₁ : ℝ, IsLeast {e | energyOf H e} E₀ ∧
      IsLeast {e | E₀ < e ∧ energyOf H e} E₁ ∧
      ∀ k : Fin n → Fin q, IsLeast {e | energyOf (twistedRing k) e}
        (if ∑ j, k j = 0 then E₀ else E₁) := by
  let : NeZero n := ⟨hn.ne'⟩
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨a,b,ha,hb,h⟩ := FK.Network.Fourier.twisted_energies (n := n) hq
    dsimp only
    have h0 : twistedRing (0 : Fin n → Fin (q+1)) =
        Potts.H (C := ZMod (q+1)) (finRotate n) :=
      (twisted_bridge _).trans (FK.Network.Fourier.twisted_zero _)
    rw [h0]
    refine ⟨a,b,ha,hb,fun k => ?_⟩
    rw [twisted_bridge]
    exact h k

/-- The four-colour ring has a closed bulk energy and a finite-size correction of order one over the circumference. -/
theorem four_ground_energy :
    Tendsto (fun n : ℕ => ringGround 4 n / n) atTop (𝓝 (2 - 8*log 2)) ∧
    Tendsto (fun n : ℕ => n * (n * (2 - 8*log 2) - ringGround 4 n)) atTop (𝓝 (π^2/6)) := by
  have h := Bethe.Pairings.four_energies
  simp only [ringGround_eq]
  refine ⟨?_,h.2.1⟩
  rw [← h.1]
  exact Potts.Vacuum.energy_limit (Potts.ringVacuum (Fin 4))

/-- The four-colour spin gap in energy units at unit coupling. -/
theorem four_gap :
    Tendsto (fun n : ℕ => n * (ringExcited 4 n - ringGround 4 n)) atTop (𝓝 (π^2/4)) := by
  simp only [ringGround_eq,ringExcited_eq]
  exact Bethe.Pairings.four_energies.2.2

/-- The next distinct level is simple and has a colour- and translation-invariant eigenvector. The limiting gap ratio is six. -/
theorem second_energy :
    (∀ᶠ n : ℕ in atTop,
      IsLeast {E | firstEnergy n < E ∧ isEnergy n E} (secondEnergy n) ∧
      multiplicityAt n (secondEnergy n) = 1 ∧
      (∀ E : ℝ, groundEnergy n < E → ∀ ψ : Config n → ℂ, ψ ≠ 0 →
        (hamiltonian n).map Complex.ofReal *ᵥ ψ = (E : ℂ) • ψ →
        (∀ a, ψ (fun i => a i + 1) = ψ a) → secondEnergy n ≤ E) ∧
      ∃ ψ : Config n → ℂ, ψ ≠ 0 ∧
        (hamiltonian n).map Complex.ofReal *ᵥ ψ = (secondEnergy n : ℂ) • ψ ∧
        ∀ a, ψ (fun i => a i + 1) = ψ a ∧ ψ (a ∘ finRotate n) = ψ a) ∧
    Tendsto (fun n : ℕ => n * (secondEnergy n - groundEnergy n))
      atTop (𝓝 (12*π*√3/5)) ∧
    Tendsto (fun n : ℕ => (secondEnergy n - groundEnergy n) / (firstEnergy n - groundEnergy n))
      atTop (𝓝 6) := by
  simp only [above_eq]
  simp only [second_eq,ground_eq,first_eq,multiplicity_eq,hamiltonian_eq]
  refine ⟨?_,Potts.Three.Second.gap,Potts.Three.Second.ratio⟩
  filter_upwards [Potts.Three.Second.identified,Potts.Three.Second.neutral,
    Potts.Three.Second.first_neutral] with n h hn hl
  obtain ⟨L,he,hc,hp⟩ := hn
  refine ⟨h.1,h.2.1,hl,L.v,L.ne,?_,neutral_vector L hc hp⟩
  rw [← he]
  exact L.H_action

/-- At time 15 n / v every unit state of bounded scaled energy returns, up to the phase of the ground state. -/
theorem state_return (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ψ : Config n → ℂ, (∑ a, ‖ψ a‖^2) = 1 →
      (n:ℝ) / velocity * ((star ψ ⬝ᵥ ((hamiltonian n).map Complex.ofReal *ᵥ ψ)).re -
        groundEnergy n) ≤ D →
      let t := 15 * (n:ℝ) / velocity
      ∑ a, ‖(evolution n t *ᵥ ψ) a - Complex.exp (-Complex.I * t * groundEnergy n) * ψ a‖^2 < ε := by
  simp only [velocity_eq,hamiltonian_eq,ground_eq,evolution_eq]
  exact Potts.Three.Revival.state_return hD hε

/-- The slope with respect to the preparing field exists. At release it is strictly positive at every allowed momentum. -/
theorem linear_response (n : ℕ) (hn : 0 < n) (β p t : ℝ) (hβ : 0 < β)
    (hp : ∃ k : ℤ, p*n = 2*π*k) (f : Fin 3 → ℝ) (hf : unitSpin f) :
    HasDerivAt (observedSpin n β p t f) (linearResponse n β p t f) 0 ∧
      0 < linearResponse n β p 0 f := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [observed_eq,response_eq,response_eq]
  refine ⟨(Potts.Kubo.release_deriv (n := n) β p t hf.1).differentiableAt.hasDerivAt,
    Potts.Kubo.initial_deriv_pos hf.1 ?_ hp hβ⟩
  rintro rfl
  simpa using hf.2

/-- The spin release curve for simultaneous low temperature and large volume. Both momentum and time may vary. -/
theorem joint_quench (f : Fin 3 → ℝ) (hf : unitSpin f)
    (L : ℕ → ℕ) (β p t : ℕ → ℝ) (κ T : ℝ)
    (hβ : Tendsto β atTop atTop)
    (hL : Tendsto (fun i => (L i:ℝ)/(velocity * β i)) atTop atTop)
    (hmode : ∀ᶠ i in atTop, ∃ k : ℤ, p i * L i = 2*π*k)
    (hp : Tendsto (fun i => p i * (velocity * β i)) atTop (𝓝 (2*π*κ)))
    (ht : Tendsto (fun i => 2*π*t i/β i) atTop (𝓝 T)) :
    Tendsto (fun i => linearResponse (L i) (β i) (p i) (t i) f /
      linearResponse (L i) (β i) 0 0 f) atTop (𝓝 (curve (2/15) κ T)) := by
  rw [velocity_eq] at hL hp
  rw [curve_eq]
  simp only [response_eq]
  refine (Potts.Three.Magnetic.joint_quench hf.1 (variance hf) hβ hL hp hmode ht).congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
  rw [show β i * (2*π*t i/β i) / (2*π) = t i by field_simp]

/-- Release of a field on a single site. The distance to the detector and the observation time may vary together. -/
theorem point_quench (f : Fin 3 → ℝ) (hf : unitSpin f)
    (L j : ℕ → ℕ) (β t : ℕ → ℝ) (r T : ℝ)
    (hβ : Tendsto β atTop atTop)
    (hL : Tendsto (fun i => (L i:ℝ)/(velocity * β i)) atTop atTop)
    (hj : Tendsto (fun i => 2*π*j i/(velocity * β i)) atTop (𝓝 r))
    (ht : Tendsto (fun i => 2*π*t i/β i) atTop (𝓝 T)) :
    (∀ n k : ℕ, ∀ b u : ℝ, HasDerivAt (pointSignal n k b u f) (pointResponse n k b u f) 0) ∧
    Tendsto (fun i => velocity * β i / (2*π) * pointResponse (L i) (j i) (β i) (t i) f /
      linearResponse (L i) (β i) 0 0 f) atTop (𝓝 (pointCurve (2/15) r T)) := by
  rw [velocity_eq] at hL hj
  simp only [pointResponse,point_eq,response_eq,velocity_eq]
  constructor
  · intro n k b u
    apply DifferentiableAt.hasDerivAt
    unfold Potts.Kubo.localized
    by_cases hn : n = 0
    · simp only [dite_eq_left hn]
      exact differentiableAt_const _
    let : NeZero n := ⟨hn⟩
    simp only [dite_eq_right hn]
    exact (Potts.Kubo.field_deriv b u f _).differentiableAt
  refine (Potts.Three.Magnetic.spot_quench hf.1 (variance hf) hβ hL hj ht).congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
  rw [show β i * (2*π*t i/β i) / (2*π) = t i by field_simp]

/-- At any convergent scaled times the limiting profile is uniform over the entire ring. -/
theorem point_uniform (f : Fin 3 → ℝ) (hf : unitSpin f)
    (L : ℕ → ℕ) (β t : ℕ → ℝ) (T : ℝ)
    (hβ : Tendsto β atTop atTop)
    (hL : Tendsto (fun i => (L i:ℝ)/(velocity * β i)) atTop atTop)
    (ht : Tendsto (fun i => 2*π*t i/β i) atTop (𝓝 T)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j : Fin (L i),
      |velocity * β i / (2*π) * pointResponse (L i) j.val (β i) (t i) f /
        linearResponse (L i) (β i) 0 0 f - pointCurve (2/15) (scaledSite (β i) j) T| ≤ ε := by
  intro ε hε
  rw [velocity_eq] at hL
  filter_upwards [Potts.Three.Magnetic.spot_uniform hf.1 (variance hf) hβ hL ht hε,
    hβ.eventually (eventually_gt_atTop 0)] with i hi h₀
  intro j
  specialize hi j
  rw [show β i * (2*π*t i/β i) / (2*π) = t i by field_simp] at hi
  simp only [pointResponse,point_eq,response_eq,scaledSite,velocity_eq]
  exact hi

/-- The thermodynamic limit is independent of the approximating momenta and times. The static response is positive at low temperature, and the line has the same limiting curve as long rings. -/
theorem line_quench (f : Fin 3 → ℝ) (hf : unitSpin f) :
    (∀ b k s : ℝ, 0 < b → ∀ (L : ℕ → ℕ) (p t : ℕ → ℝ),
      Tendsto L atTop atTop → Tendsto p atTop (𝓝 k) → Tendsto t atTop (𝓝 s) →
      (∀ᶠ i in atTop, ∃ m : ℤ, p i * L i = 2*π*m) →
      Tendsto (fun i => linearResponse (L i) b (p i) (t i) f) atTop
        (𝓝 (lineResponse b k s f))) ∧
    (∀ (β : ℕ → ℝ), Tendsto β atTop atTop → ∀ᶠ i in atTop, 0 < lineResponse (β i) 0 0 f) ∧
    (∀ (β p t : ℕ → ℝ) (κ T : ℝ), Tendsto β atTop atTop →
      Tendsto (fun i => p i * (velocity * β i)) atTop (𝓝 (2*π*κ)) →
      Tendsto (fun i => 2*π*t i/β i) atTop (𝓝 T) →
      Tendsto (fun i => lineResponse (β i) (p i) (t i) f / lineResponse (β i) 0 0 f)
        atTop (𝓝 (curve (2/15) κ T))) := by
  refine ⟨?_,?_,?_⟩
  · intro b k s hb L p t hL hp ht hmode
    rw [line_physical hf hb]
    simp only [response_eq]
    refine (Potts.Kubo.thermodynamic hb.le hf.1 hL hp hmode
      ((ht.const_mul (2*π)).div_const b)).congr ?_
    intro i
    rw [show b * (2*π*t i/b) / (2*π) = t i by field_simp]
  · intro β hβ
    filter_upwards [hβ.eventually (eventually_gt_atTop 0),
      Potts.Three.Magnetic.scale_pos hf.1 (variance hf) hβ,
      (Potts.Three.Magnetic.susceptibility_limit hf.1 (variance hf) hβ).eventually
        (lt_mem_nhds zero_lt_one)] with i hi h₁ h₂
    rw [line_physical hf hi,mul_zero,zero_div]
    exact (div_pos_iff_of_pos_right h₁).mp h₂
  · intro β p t κ T hβ hp ht
    rw [velocity_eq] at hp
    rw [curve_eq]
    refine (Potts.Three.Magnetic.line_quench hf.1 (variance hf) hβ hp ht).congr' ?_
    filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
    rw [line_physical hf hi,line_physical hf hi,mul_zero,zero_div]
    rfl

/-- A ratio of static susceptibilities at two low temperatures fixes the exponent without fixing the amplitude. -/
theorem susceptibility (f : Fin 3 → ℝ) (hf : unitSpin f)
    (β b : ℕ → ℝ) (ρ : ℝ) (hβ : Tendsto β atTop atTop) (hρ : 0 < ρ)
    (hr : Tendsto (fun i => b i / β i) atTop (𝓝 ρ)) :
    Tendsto (fun i => lineResponse (b i) 0 0 f / lineResponse (β i) 0 0 f)
      atTop (𝓝 (ρ ^ (26/15:ℝ))) := by
  have hb := Potts.Three.Magnetic.colder hβ hρ hr
  refine (Potts.Three.Magnetic.susceptibility_regular hf.1 (variance hf) hβ hρ hr).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0),
    hβ.eventually (eventually_gt_atTop 0)] with i hi hj
  rw [line_physical hf hi,line_physical hf hj,mul_zero,zero_div,zero_div]
  rfl

/-- The limiting curve has a strictly positive initial loss coefficient and a linear prefactor in its uniform tail. -/
theorem curve_asymptotics :
    curve (2/15) 0 0 = 1 ∧
    (∃ A : ℝ, 0 < A ∧ ∀ κ : ℝ,
      Tendsto (fun T : ℝ => (curve (2/15) κ 0 - curve (2/15) κ T) / T^(26/15:ℝ))
        (𝓝[>] 0) (𝓝 A)) ∧
    (∃ B : ℝ, 0 < B ∧ Tendsto (fun T : ℝ => curve (2/15) 0 T / (T * exp (-(2/15)*T)))
      atTop (𝓝 B)) := by
  simp only [curve_eq]
  exact ⟨Thermal.profile_origin (by norm_num) (by norm_num),⟨_,
    (Potts.Three.Magnetic.initial_loss 0).1,fun κ => (Potts.Three.Magnetic.initial_loss κ).2⟩,
    ⟨_,Potts.Three.Magnetic.uniform_tail⟩⟩

end Quench.Headline
end
