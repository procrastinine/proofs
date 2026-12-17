import Kpz.ThermalCorrected.PlaneWave

/-!
# A thermal spectral test on a central interval

In the anticommutator the waves with opposite wave numbers
supply the two terms of the symmetrized spectrum. A central
interval therefore gives a test at every momentum, with
constants independent of any register attached at either end.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted

theorem Signal.of_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure ℝ} {T D L : ℝ} {H J : M ι} (hh : Hᴴ = H) (hl : 0 < L)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ T →
      |(symPair H β J (evo H t J)).re / L - (charFun μ t).re| ≤ (D/T)^2) :
    Signal μ T D L β H H J := by
  intro t ht
  rcases le_total 0 t with he|he
  · exact h t he ((le_abs_self _).trans ht)
  rw [abs_of_nonpos he] at ht
  specialize h (-t) (neg_nonneg.mpr he) ht
  rw [charFun_neg,Complex.conj_re,← wave_inner hh β hl,← wave_evo hh (Commute.refl _),
    ← ContinuousLinearMap.adjoint_inner_left,(wave_group hh).adj,neg_neg,
    ← inner_conj_symm,Complex.conj_re,wave_evo hh (Commute.refl _),
    wave_inner hh β hl] at h
  exact h

omit [Nonempty α] in
theorem packet_real (X : Joint α d (edges n+1)) (J : Two d)
    (hj : Jᴴ = J) (i : ℕ → Fin (edges n)) (N : ℕ) (k t χ : ℝ)
    (hh : (free η α (edges n)+X)ᴴ = free η α (edges n)+X) :
    let H := free η α (edges n)+X
    let W := plane k N (indexOp α J i)
    (symPair H β W (evo H t W)).re / (N*χ) =
      ((packetTrace η X J i N k t β).re + (packetTrace η X J i N (-k) t β).re) / 2 / χ := by
  intro H W
  have he := gibbs_star H (evo H t W * Wᴴ) β hh
  rw [conjTranspose_mul,conjTranspose_conjTranspose,evo_conjTranspose hh] at he
  have h₁ : Wᴴ = plane (-k) N (indexOp α J i) := plane_adjoint _ (index_star J hj i) k N
  simp only [packetTrace,← h₁,conjTranspose_conjTranspose,symPair,Complex.div_ofNat_re,
    Complex.add_re]
  rw [← he]
  simp only [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.conj_re]
  unfold H W
  ring

theorem measured_real (G : GibbsLimit η β) {q : One d}
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    {J : Two d} (hj : toCfg J = η.jcur2 q) (k t : ℝ) :
    let ϕ := fun a => G.equilibrium.phi (G.form.embed (bondDensity J))
      (G.form.embed (bondDensity J)) a t
    (charFun ((G.charge q hc hp).spectrum.symm.I k) t).re =
      ((ϕ k).re+(ϕ (-k)).re)/2/G.susceptibility q := by
  intro ϕ
  have hu : (G.charge q hc hp).j = G.form.embed (bondDensity J) := by
    change G.form.embed (spinCurrent η q) = _
    apply congrArg _
    apply Subtype.ext
    change emb 0 2 (η.jcur2 q) = emb 0 2 (toCfg J)
    rw [hj]
  rw [Spectrum.symm,charFun_symmetrize,Charge.spectral_current,Charge.spectral_current,
    hu,G.charge_susceptibility,Complex.div_ofNat_re,Complex.add_re,Complex.conj_re,
    Complex.div_ofReal_re,Complex.div_ofReal_re]
  unfold ϕ
  ring

private theorem packet_scalar {x y a b : ℂ} {χ D : ℝ}
    (hp : 0 < χ) (hx : ‖x-a‖ ≤ D) (hy : ‖y-b‖ ≤ D) :
    |(x.re+y.re)/2/χ - (a.re+b.re)/2/χ| ≤ D/χ := by
  rw [← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm (x-a)).trans hx)
  have h₂ := abs_le.mp ((Complex.abs_re_le_norm (y-b)).trans hy)
  rw [Complex.sub_re] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

private theorem packet_factor {a : ℕ} {χ T : ℝ} (hp : 0 < χ) (hc : 0 < C)
    (ha : 4 ≤ a) (hT : 0 < T) (ht : T ≤ r)
    (he : (r:ℝ)^(a+2)*ρ^r ≤ 1) :
    C*((r:ℝ)^2/↑(r^a)+(↑(r^a):ℝ)*ρ^r)/χ ≤ (Real.sqrt (2*C/χ)/T)^2 := by
  have hr : 0 < (r:ℝ) := hT.trans_le ht
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hr)
  push_cast
  rw [div_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (b:=(2*C/χ)/(r:ℝ)^2) ?_ (by gcongr)
  rw [div_right_comm (2*C),mul_comm 2, mul_div_assoc C 2]
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ hr' ha
  · rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact he

theorem plane_signal (G : GibbsLimit η β) {q : One d}
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    {J : Two d} (hj : toCfg J = η.jcur2 q) (hh : Jᴴ = J) (B : ℝ) :
    ∃ S D : ℝ, 1 ≤ S ∧ 0 < D ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop,
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {n : ℕ} {b : Bool} {X : Joint α d (edges n+1)} {i : ℕ → Fin (edges n)},
      Perturbation (endSite b (edges n)) X B → CentralBlock i (r^a) r →
      ∀ k T : ℝ, 0 < T → S*T ≤ r →
      Signal ((G.charge q hc hp).spectrum.symm.I k) T D (↑(r^a)*G.susceptibility q)
        β (free η α (edges n)+X) (free η α (edges n)+X)
        (plane k (r^a) (indexOp α J i)) := by
  obtain ⟨S,C,ρ,hs,hC,hρ,he,h⟩ := packet_control G J hh (current_neutral hc hj β) B
  refine ⟨max 1 S, Real.sqrt (2*C/G.susceptibility q), le_max_left ..,
    by positivity, fun a ha => ?_⟩
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (a+2) hρ.le he
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds zero_lt_one)] with r hr hel
  intro α _ _ _ n b X i hx hi k T hT htr
  have ht₁ := (mul_le_mul_of_nonneg_right (le_max_left 1 S) hT.le).trans htr
  rw [one_mul] at ht₁
  have hN : 0 < r^a := pow_pos hr a
  apply Signal.of_nonneg (hx.hermitian η) (by positivity)
  intro t ht htl
  have ht₂ := (mul_le_mul_of_nonneg_left htl hs.le).trans
    ((mul_le_mul_of_nonneg_right (le_max_right 1 S) hT.le).trans htr)
  rw [packet_real X J hh _ _ _ _ _ (hx.hermitian η),measured_real G hc hp hj]
  exact (packet_scalar hp (h hx hi hN hr k t ht ht₂)
    (h hx hi hN hr (-k) t ht ht₂)).trans (packet_factor hp hC ha hT ht₁ (le_of_lt hel))

end Kpz.ThermalTransport.FiniteRow

