module

public import Squeezing.FieldGroundGraph
public import Squeezing.FieldGroundScale

@[expose] public section

/-!
# Parity and the smallest polarizing field

With an even number of qubits the neutral state imposes a lower scale
on fields giving nonzero contrast. With an odd number the two central
charge sectors are adjacent. Their superposition can already have a
macroscopic mean without paying any energy.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert HybridQuench TowerIdentity ChainOperators Exchange HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {E e a h q r : ℝ} {ψ g : Space N}

theorem contrast_from_charge (hu : ‖ψ‖ = 1) (ha : 0 < a) (hh : 0 ≤ h)
    (hv : a*‖jz N ψ‖^2 ≤ h*expval (jx N) ψ) :
    a*expval (jx N) ψ ≤ h*(N:ℝ)^2 := by
  have hq := SpinLimit.uncertainty (jy N) (jz N) (jx N) (y_symmetric N)
    (z_symmetric N) 1 (by simpa using! (spin_algebra N).2.1) ψ
  have hy : ‖jy N ψ‖ ≤ N/2 := by
    simpa [hu] using! ((jy N).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right (transverse_norm N 1 0 (by norm_num)) (norm_nonneg ψ))
  have h₂ : (expval (jx N) ψ)^2 ≤ (N:ℝ)^2*‖jz N ψ‖^2 := by
    linarith only [hq,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (norm_nonneg _) hy 2) (sq_nonneg ‖jz N ψ‖)]
  rcases eq_or_ne (expval (jx N) ψ) 0 with hx|hx
  · rw [hx,mul_zero]; positivity
  have hp : 0 < h*expval (jx N) ψ := by
    have hpos : 0 < ‖jz N ψ‖^2 := pos_of_mul_pos_right
      ((sq_pos_of_ne_zero hx).trans_le h₂) (sq_nonneg _)
    exact (mul_pos ha hpos).trans_le hv
  apply (mul_le_mul_iff_of_pos_right (pos_of_mul_pos_right hp hh)).mp
  linarith only [mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_left hv (sq_nonneg (N:ℝ))]

theorem even_contrast (hk : Rotational K) (hN : Even N)
    (gs : Ground (field (system K a) (jx N) h) e ψ) (ha : 0 < a) (hh : 0 ≤ h) :
    a*expval (jx N) ψ ≤ h*(N:ℝ)^2 := by
  obtain ⟨E,q,g,g₀,hg,hq⟩ := central_ground hk
  have hq0 : q = 0 := by
    have hp := central_parity hg g₀.unit hq
    rw [parityCost,ite_eq_left hN] at hp
    nlinarith
  have hg0 : expval (jx N) g = 0 := congrArg Complex.re
    (charge_orthogonal hg (Commute.one_left _))
  have ht := gs.minimum g
  rw [g₀.unit, one_pow, mul_one, field_form, system_energy, g₀.mean, hg, hq0,
    Complex.ofReal_zero, zero_smul, norm_zero, hg0] at ht
  have he := gs.mean
  rw [field_form, system_energy] at he
  have hb := g₀.minimum ψ
  rw [gs.unit,one_pow,mul_one] at hb
  have hv : a*‖jz N ψ‖^2 ≤ h*expval (jx N) ψ := by linarith only [ht,he,hb]
  exact contrast_from_charge gs.unit ha hh hv

theorem odd_charge (hN : Odd N) (hg : jz N g = (q:ℂ) • g) (hu : ‖g‖=1)
    (hq : |q| ≤ 1/2) : q = -1/2 ∨ q = 1/2 := by
  obtain ⟨k,hk⟩ := hN
  obtain ⟨x,hx⟩ := actual_charge hg hu
  obtain ⟨n,hn⟩ := charge_difference x (HybridMatch.spins N k)
  have hy : SpinBath.bathCharge (HybridMatch.spins N k) = 1 := by
    change (∑ i, if HybridMatch.spins N k i then (1:ℝ) else -1) = 1
    rw [HybridMatch.spin_sum (by omega)]
    have hsize : (N:ℝ) = 2*k+1 := by exact_mod_cast hk
    linarith
  rw [hx,hy] at hn
  obtain ⟨hl,hr⟩ := abs_le.mp hq
  have h₁ : n ≤ 0 := by exact_mod_cast (show (n:ℝ) ≤ 0 by linarith)
  have h₂ : -1 ≤ n := by exact_mod_cast (show (-1:ℝ) ≤ n by linarith)
  rcases show n = -1 ∨ n = 0 by omega with h|h
  · left
    rw [h] at hn
    norm_num at hn
    linarith
  · right
    rw [h,Int.cast_zero] at hn
    linarith

theorem doublet (hk : Rotational K) (hN : Odd N)
    (g₀ : Ground K E g) (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2) :
    ∃ u : Space N, K u = (E:ℂ) • u ∧ jz N u = ((-q:ℝ):ℂ) • u ∧
      ‖u‖^2 = 2*‖jx N g‖^2 + 1/2 ∧ 2*(inner ℂ u (jx N g)).re = ‖u‖^2 := by
  let R := jx N + Complex.I • jy N
  let D := jx N - Complex.I • jy N
  have l : Axial.Ladder (jz N) R D := Axial.spin_ladder N
  have hkR : Commute K R := hk.x.add_right (HybridQuench.commute_scalar hk.y.symm _).symm
  have hkD := l.commute_lower hk.symmetric hkR
  have hr : jz N (R g) = ((q+1:ℝ):ℂ) • R g := by
    rw [l.raise_apply, hg, map_smul, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  have hd : jz N (D g) = ((q-1:ℝ):ℂ) • D g := by
    have he : jz N (D g) = D (jz N g) - D g := by
      apply ext_inner_left ℂ
      intro v
      rw [← l.symmetric', inner_sub_right, ← l.adjoint, ← l.adjoint, ← l.adjoint,
        ←l.symmetric' (R v) g, l.raise_apply, inner_add_left]
      abel
    rw [he, hg, map_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have ho : inner ℂ (R g) (D g) = 0 :=
    eigen_orthogonal (z_symmetric N) hr hd (by linarith)
  have ho' : inner ℂ (D g) (R g) = 0 := by rw [←inner_conj_symm, ho, map_zero]
  have hx : R g + D g = jx N g + jx N g := by
    change jx N g + Complex.I • jy N g + (jx N g - Complex.I • jy N g) = _
    abel
  have hR : 2*(inner ℂ (R g) (jx N g)).re = ‖R g‖^2 := by
    have h := congrArg (fun v => (inner ℂ (R g) v).re) hx
    rw [inner_add_right,inner_add_right,ho,add_zero,norm_square,Complex.add_re] at h
    linarith
  have hD : 2*(inner ℂ (D g) (jx N g)).re = ‖D g‖^2 := by
    have h := congrArg (fun v => (inner ℂ (D g) v).re) hx
    rw [inner_add_right,inner_add_right,ho',zero_add,norm_square,Complex.add_re] at h
    linarith
  have hsum : ‖R g‖^2 + ‖D g‖^2 = 4*‖jx N g‖^2 := by
    have h := congrArg (fun v => (inner ℂ v (jx N g)).re) hx
    rw [inner_add_left, inner_add_left, Complex.add_re, Complex.add_re,norm_square] at h
    linarith
  have hdiff : ‖D g‖^2 = ‖R g‖^2 + 2*q := by
    have h := congrArg (fun v => (inner ℂ g v).re) (l.bracket_apply g)
    rw [inner_add_right, inner_add_right, ←l.adjoint' g (D g), ←l.adjoint g (R g), Complex.add_re, Complex.add_re,
      norm_square,norm_square,hg,inner_smul_right,Complex.re_ofReal_mul,norm_square,g₀.unit] at h
    linarith
  rcases odd_charge hN hg g₀.unit hq with hq'|hq'
  · refine ⟨R g,?_,?_,by linarith,hR⟩
    · have h : K (R g) = R (K g) := congrArg (fun A : Op N => A g) hkR.eq
      rw [h,g₀.eigen,map_smul]
    · rw [hr, show q+1 = -q by linarith]
  · refine ⟨D g,?_,?_,by linarith,hD⟩
    · have h : K (D g) = D (K g) := congrArg (fun A : Op N => A g) hkD.eq
      rw [h,g₀.eigen,map_smul]
    · rw [hd, show q-1 = -q by linarith]

/-- An explicit pure ground state of the penalized Hamiltonian, including
its charge variance and exact contrast. The spin length of the input
central vector need not be sharp. -/
theorem odd_superposition (hk : Rotational K) (hN : Odd N)
    (g₀ : Ground K E g) (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (ha : 0 ≤ a) :
    ∃ v, Ground (system K a) (E + a/4) v ∧ expval (jz N) v = 0 ∧
      variance (jz N) v = 1/4 ∧ 0 < expval (jx N) v ∧
      2*(expval (jx N) v)^2 = ‖jx N g‖^2 + 1/4 := by
  obtain ⟨u,hku,hqu,hu,hu'⟩ := doublet hk hN g₀ hg hq
  have hp : 0 < ‖u‖ := by nlinarith [norm_nonneg u, sq_nonneg ‖jx N g‖]
  have hpq := odd_charge hN hg g₀.unit hq
  have hs : q^2 = 1/4 := by rcases hpq with h|h <;> rw [h] <;> norm_num
  have ho := eigen_orthogonal (z_symmetric N) hg hqu
    (show q ≠ -q by rcases hpq with h|h <;> linarith)
  have ho' : inner ℂ u g = 0 := by rw [←inner_conj_symm,ho,map_zero]
  let w := ((1/Real.sqrt 2:ℝ):ℂ) • trial g u (1/‖u‖)
  have hw : ‖w‖ = 1 := by
    have ht : ‖w‖^2 = 1 := by
      unfold w
      rw [rsmul_norm_sq,sqrt_factor,trial_norm,g₀.unit,ho,Complex.zero_re]
      field_simp
      ring
    nlinarith [norm_nonneg w]
  have hz : expval (jz N) w = 0 := by
    unfold w
    rw [scaled_form,trial_form (z_symmetric N)]
    simp only [expval, hg, hqu, inner_smul_right, Complex.re_ofReal_mul,
      norm_square, g₀.unit, ho', Complex.zero_re]
    field_simp
    ring
  have hx : expval (jx N) w = ‖u‖/2 := by
    have hxg : expval (jx N) g = 0 := congrArg Complex.re
      (charge_orthogonal hg (Commute.one_left _))
    have hxu : expval (jx N) u = 0 := congrArg Complex.re
      (charge_orthogonal hqu (Commute.one_left _))
    unfold w
    rw [scaled_form,sqrt_factor,trial_form (x_symmetric N),hxg,hxu]
    field_simp
    linarith only [congrArg (‖u‖*·) hu']
  have hkw : K w = (E:ℂ) • w := by
    simp only [w, trial, map_smul, map_add, g₀.eigen, hku, smul_add]
    module
  have hzw : jz N (jz N w) = ((1/4:ℝ):ℂ) • w := by
    rw [← hs]
    simp only [w, trial, map_smul, map_add, hg, hqu, smul_add, Complex.ofReal_pow,
      Complex.ofReal_neg]
    module
  have hw' : Ground (system K a) (E + a/4) w := by
    refine ⟨ChargeTorque.hermitian hk a,hw,?_,?_⟩
    · change K w + (a:ℂ) • jz N (jz N w) = _
      rw [hkw,hzw]
      push_cast
      module
    · intro v
      simpa only [hs, mul_one_div] using (central_hamiltonian hk g₀ hg hq ha).minimum v
  refine ⟨w,hw',hz,?_,by rw [hx]; positivity,by rw [hx]; linarith only [hu]⟩
  rw [variance,hz, expval]
  change (inner ℂ w (jz N (jz N w))).re - 0 ^ 2 = _
  rw [hzw,inner_smul_right,Complex.re_ofReal_mul, norm_square, hw]
  norm_num

/-- The polarization is monotone even across a crossing. The two
ground vectors may be chosen independently. -/
theorem ground_monotone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {H X : V →L[ℂ] V} {s t : ℝ} {u v : V}
    (gu : Ground (field H X s) E u) (gv : Ground (field H X t) e v)
    (hst : s < t) : expval X u ≤ expval X v := by
  have h := gu.minimum v
  have k := gv.minimum u
  have h₁ := gu.mean
  have h₂ := gv.mean
  rw [gv.unit,one_pow,mul_one,field_form] at h
  rw [gu.unit,one_pow,mul_one,field_form] at k
  rw [field_form] at h₁ h₂
  apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr hst)).mp
  linarith only [h,k,h₁,h₂]

theorem odd_selection (hk : Rotational K) (hN : Odd N)
    (g₀ : Ground K E g) (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (ha : 0 ≤ a) (hn : 0 < (N:ℝ)) (hr : 0 < r)
    (ho : r*(N:ℝ)^2 ≤ ‖jx N g‖^2) :
    (∃ v, Ground (system K a) (E + a/4) v ∧ Real.sqrt (r/2)*N ≤ expval (jx N) v ∧
      squeezeWitness v ((1/(2*r))/N)) ∧
    (∀ h > 0, ∀ e ψ, Ground (field (system K a) (jx N) h) e ψ →
      Real.sqrt (r/2)*N ≤ expval (jx N) ψ ∧
        squeezeWitness ψ (crossoverCost N a h (Real.sqrt (r/2)))) := by
  obtain ⟨v,hv,hz,hw,hx,hx'⟩ := odd_superposition hk hN g₀ hg hq ha
  have hmx : Real.sqrt (r/2)*N ≤ expval (jx N) v := by
    apply le_of_sq_le_sq _ hx.le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [ho,hx']
  constructor
  · refine ⟨v,hv,hmx,axial_witness (by positivity) hx hz ?_⟩
    rw [hw]
    field_simp
    linarith only [ho,hx']
  · intro h hh e ψ gs
    have hv' : Ground (field (system K a) (jx N) 0) (E + a/4) v := by
      simpa [field] using hv
    have hm := hmx.trans (ground_monotone hv' gs hh)
    exact ⟨hm,crossover_upper hk gs ha hh hn (by positivity) hm⟩

/-- For a signed exchange graph with a collective easy plane, odd volumes
already admit a Heisenberg-scale witness at zero field. The contrast
bound persists for every strictly positive field. -/
theorem odd_magnet {Edge : Type*} [Fintype Edge] (l s : Edge → Fin N)
    (J : Edge → ℝ) {κ : ℝ} (hN : Odd N) (hn : 0 < (N:ℝ)) (hk : 0 < κ)
    (hmass : Polarized.negativeMass J ≤ κ*N/16) :
    (∃ E v, Ground (Polarized.magnet l s J κ) E v ∧ Real.sqrt (1/32)*N ≤ expval (jx N) v ∧
        squeezeWitness v (8/N)) ∧
    (∀ h > 0, ∀ e ψ, Ground (field (Polarized.magnet l s J κ) (jx N) h) e ψ →
      Real.sqrt (1/32)*N ≤ expval (jx N) ψ ∧
        squeezeWitness ψ (crossoverCost N (κ/N) h (Real.sqrt (1/32)))) := by
  let K := reward (exchange l s J) (κ/N)
  have hK : Rotational K := reward_rotational (Rotational.exchange l s J) _
  obtain ⟨E,q,g,g₀,hg,hq⟩ := central_ground hK
  have ho := magnet_order l s J hn hk hmass g₀ hg hq
  have ht := odd_selection hK hN g₀ hg hq (div_pos hk hn).le hn (by norm_num : (0:ℝ)<1/16) ho
  rw [magnet_system]
  norm_num only [show (1:ℝ)/16/2 = 1/32 by norm_num,
    show (1:ℝ)/(2*(1/16)) = 8 by norm_num] at ht
  exact ⟨⟨_,ht.1⟩,ht.2⟩

end Squeezing.FieldGround
