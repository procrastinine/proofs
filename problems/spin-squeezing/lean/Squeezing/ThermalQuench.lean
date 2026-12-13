module

public import Squeezing.OAT
public import Squeezing.ThermalMatch

@[expose] public section


/-! # OAT with an arbitrary product of +x and -x eigenstates

A minus sign of the initial x polarization amounts to applying a local Pauli Z
to the all-plus input. These local Z operators commute with twisting. The
signed one- and two-site traces below conjugate the measured Pauli operators
on precisely those sites. The final bound is uniform in the arrangement of the
signs, at fixed polarization imbalance p>0. -/
namespace Squeezing.ThermalQuench
open Squeezing.OAT
open scoped BigOperators
noncomputable section

def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Relative computational-basis amplitude of a signed x-spin, with an
irrelevant overall phase chosen so that the "true" component is positive. -/
def basisPhase (b i : Bool) : ℂ := if i then 1 else (sgn b : ℂ)

def conjugated (b : Bool) (A : Bool → Bool → ℂ) (i j : Bool) : ℂ :=
  star (basisPhase b i) * A i j * basisPhase b j

theorem signed_X (b i j : Bool) :
    conjugated b X i j = (sgn b : ℂ) * X i j := by
  cases b <;> cases i <;> cases j <;> norm_num [conjugated,basisPhase,sgn,X]

theorem signed_Y (b i j : Bool) :
    conjugated b Y i j = (sgn b : ℂ) * Y i j := by
  cases b <;> cases i <;> cases j <;> norm_num [conjugated,basisPhase,sgn,Y,sign]

theorem signed_Z (b i j : Bool) : conjugated b Z i j = Z i j := by
  cases b <;> cases i <;> cases j <;> norm_num [conjugated,basisPhase,sgn,Z,sign]

theorem signed_one_X (n : ℕ) (μ : ℂ) (b : Bool) :
    oneTrace n μ (conjugated b X) = (sgn b : ℂ) * oneX n μ := by
  rw [← trace_X]
  simp only [oneTrace, signed_X, Fintype.sum_bool]
  ring

theorem signed_readout (b : Bool) (g : ℂ) (i j : Bool) :
    conjugated b (readout g) i j = (sgn b : ℂ)* Y i j - g * Z i j := by
  calc
    _ = conjugated b Y i j - g * conjugated b Z i j := by unfold conjugated readout; ring
    _ = _ := by rw [signed_Y,signed_Z]

theorem signed_readout_mean (n : ℕ) (μ g : ℂ) (a : Bool) :
    oneTrace n μ (conjugated a (readout g)) = 0 := by
  calc
    _ = (sgn a : ℂ) * oneTrace n μ Y - g*oneTrace n μ Z := by
      simp only [oneTrace, signed_readout, Fintype.sum_bool]; ring
    _ = 0 := by rw [trace_Y,trace_Z]; ring

theorem signed_readout_same (n : ℕ) (μ g : ℂ) (a : Bool) :
    oneTrace n μ (conjugated a (readoutSq g)) = 1+g^2 := by
  rw [←readout_same n μ g]
  congr 1
  funext i j
  cases a <;> cases i <;> cases j <;>
    simp [conjugated, basisPhase, sgn, readout_square]

theorem signed_readout_distinct (n : ℕ) (μ g : ℂ) (a b : Bool) :
    twoTrace n μ (conjugated a (readout g)) (conjugated b (readout g)) =
      (sgn a:ℂ)*(sgn b:ℂ)*twoYY n μ -
        g*((sgn a:ℂ)+(sgn b:ℂ))*twoYZ n μ := by
  calc
    _ = (sgn a:ℂ)*(sgn b:ℂ)*twoTrace n μ Y Y - g*(sgn a:ℂ)*twoTrace n μ Y Z -
          g*(sgn b:ℂ)*twoTrace n μ Z Y + g^2*twoTrace n μ Z Z := by
      simp only [twoTrace, signed_readout, Fintype.sum_bool]
      ring
    _ = _ := by rw [trace_YY,trace_YZ,trace_ZY,trace_ZZ]; ring

private theorem sum_signed_pairs {N : ℕ} (v : Fin N → ℝ) (hv : ∀ i, v i*v i=1)
    (d Y U : ℝ) : (∑ i, ∑ j, if i=j then d else v i*v j*Y-(v i+v j)*U) =
      (N:ℝ)*d + ((∑ i, v i)^2-N)*Y - 2*((N:ℝ)-1)*(∑ i, v i)*U := by
  classical
  let f (i j : Fin N) := v i*v j*Y-(v i+v j)*U
  have split (i j : Fin N) : (if i=j then d else v i*v j*Y-(v i+v j)*U) =
      f i j + (if i=j then d - f i i else 0) := by
    by_cases h : i=j <;> simp [h,f]
  have fsum : (∑ i, ∑ j, f i j) =
      (∑ i, v i)^2*Y - 2*(N:ℝ)*(∑ i, v i)*U := by
    simp only [f, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib,
      ←Finset.sum_mul, Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [←Finset.mul_sum, ←Finset.sum_mul]
    ring
  have diag : (∑ i, f i i) = (N:ℝ)*Y-2*(∑ i, v i)*U := by
    simp only [f,hv,one_mul,Finset.sum_sub_distrib, ←Finset.sum_mul, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [split, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, fsum, diag]
  ring

def signedRaw (n : ℕ) (μ p : ℝ) : ℝ :=
  1 + (p*gain n (Real.sin μ))^2 + (p^2*particles n-1)*(twoYY n μ).re -
    2*p^2*gain n (Real.sin μ)*(particles n-1)*(twoYZ n μ).re

/-- Site-pair trace, using the vanishing transverse first moment just proved. -/
def signedTraceRaw (n : ℕ) (μ p : ℝ) (b : Fin (n+2) → Bool) : ℝ :=
  let g := p*gain n (Real.sin μ)
  (∑ i, ∑ j, if i=j then (oneTrace (n+1) μ (conjugated (b i) (readoutSq g))).re
    else (twoTrace n μ (conjugated (b i) (readout g)) (conjugated (b j) (readout g))).re)
    / particles n

theorem aggregate_variance (n : ℕ) (μ p : ℝ) (b : Fin (n+2) → Bool)
    (hp : (∑ i, sgn (b i)) = p*particles n) : signedTraceRaw n μ p b = signedRaw n μ p := by
  let g := p*gain n (Real.sin μ)
  have hv (i : Fin (n+2)) : sgn (b i)*sgn (b i)=1 := by cases b i <;> norm_num [sgn]
  have h := sum_signed_pairs (fun i => sgn (b i)) hv (1+g^2) (twoYY n μ).re (g*(twoYZ n μ).re)
  have hi (i j : Fin (n+2)) :
      (twoTrace n (μ:ℂ) (conjugated (b i) (readout (g:ℂ)))
        (conjugated (b j) (readout (g:ℂ)))).re =
        sgn (b i)*sgn (b j)*(twoYY n μ).re-(sgn (b i)+sgn (b j))*(g*(twoYZ n μ).re) := by
    rw [signed_readout_distinct]
    simp only [←Complex.ofReal_mul,←Complex.ofReal_add,Complex.sub_re,Complex.re_ofReal_mul]
    ring
  have hsame (i : Fin (n+2)) : (oneTrace (n+1) μ (conjugated (b i) (readoutSq (g:ℂ)))).re =
      1+g^2 := by rw [signed_readout_same]; norm_cast
  change (∑ i, ∑ j, if i=j then
    (oneTrace (n+1) μ (conjugated (b i) (readoutSq (g:ℂ)))).re else
    (twoTrace n μ (conjugated (b i) (readout (g:ℂ))) (conjugated (b j) (readout (g:ℂ)))).re) /
      particles n = _
  simp_rw [hi,hsame]
  rw [h,hp]
  have hn : particles n ≠ 0 := by unfold particles; positivity
  apply (div_eq_iff hn).2
  dsimp [g,signedRaw,particles]
  push_cast
  ring

theorem split_variance (n : ℕ) (μ p : ℝ) :
    signedRaw n μ p = p^2*raw n (Real.sin μ) (Real.cos μ) +
      (1-p^2)*(1-(twoYY n μ).re) := by
  rw [←pauli_raw_eq]
  unfold signedRaw pauliRaw particles
  ring

def signedTraceContrast (n : ℕ) (μ : ℝ) (b : Fin (n+2) → Bool) : ℝ :=
  ((∑ i, (oneTrace (n+1) μ (conjugated (b i) X)).re) / particles n)^2

theorem aggregate_contrast (n : ℕ) (μ p : ℝ) (b : Fin (n+2) → Bool)
    (hp : (∑ i, sgn (b i)) = p*particles n) :
    signedTraceContrast n μ b = p^2*contrast n (Real.sin μ) := by
  simp only [signedTraceContrast,signed_one_X,Complex.re_ofReal_mul,←Finset.sum_mul,hp,
    ←pauli_contrast_eq]
  have hN : particles n ≠ 0 := by unfold particles; positivity
  field_simp

def witnessXiSq (n : ℕ) (μ p : ℝ) (b : Fin (n+2) → Bool) : ℝ :=
  signedTraceRaw n μ p b / ((1+(p*gain n (Real.sin μ))^2) * signedTraceContrast n μ b)

theorem twoYY_re_nonneg (n : ℕ) (μ : ℝ) : 0 ≤ (twoYY n μ).re := by
  have h : twoYY n μ = (((1 - Real.cos (2*μ)^n)/2 : ℝ) : ℂ) := by
    rw [twoYY_exact]
    push_cast
    rfl
  rw [h,Complex.ofReal_re]
  have hle : Real.cos (2*μ)^n ≤ 1 := by
    calc
      _ ≤ |Real.cos (2*μ)^n| := le_abs_self _
      _ = |Real.cos (2*μ)|^n := abs_pow _ _
      _ ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  linarith

/-- At signed polarization p, the explicit OAT angle gives a power-law bound
with a constant uniform over every sign pattern with this imbalance. -/
theorem signed_scalable (n : ℕ) (hn : 2 ≤ n) (b : Fin (n+2) → Bool)
    (p : ℝ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hsum : (∑ i, sgn (b i)) = p*particles n) :
    ∃ μ : ℝ, 0 ≤ μ ∧ particles n * μ ≤ (Real.pi/2)*Real.sqrt (Real.sqrt (particles n)) ∧
      p^2/2 ≤ signedTraceContrast n μ b ∧
      witnessXiSq n μ p b ≤ 24/(p^4*Real.sqrt (particles n)) := by
  let N := particles n
  let q := Real.sqrt (Real.sqrt N)
  have hN : 4 ≤ N := by dsimp [N, particles]; exact_mod_cast (show 4 ≤ n+2 by omega)
  have hq : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hqs : q^2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsize : particles n = q^4 := by
    change N = q^4
    rw [show q^4 = (q^2)^2 by ring,hqs,Real.sq_sqrt (by linarith)]
  have hq2 : 2 ≤ q^2 := by
    by_contra! h
    have ha := mul_self_lt_mul_self (sq_nonneg q) h
    dsimp [N] at hN
    nlinarith [hsize]
  have hq1 : 1 ≤ q := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self hq.le h]
  let s := 1/q^3
  let μ := Real.arcsin s
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < q^3)).2
    simpa using! (one_le_pow₀ hq1 : 1 ≤ q^3)
  have hsin : Real.sin μ = s := Real.sin_arcsin (by linarith) hs1
  have hcos : Real.cos μ = Real.sqrt (1-s^2) := Real.cos_arcsin _
  have hns : particles n*s = q := by rw [hsize]; dsimp [s]; field_simp
  have htime : particles n * μ ≤ (Real.pi/2)*q := by
    have h := Real.mul_le_sin (Real.arcsin_nonneg.mpr hs0) (Real.arcsin_le_pi_div_two s)
    change (2/Real.pi)*μ ≤ Real.sin μ at h
    rw [hsin] at h
    have hp := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    have hcancel : Real.pi*(2/Real.pi*μ)=2*μ := by field_simp
    rw [hcancel] at hp
    have hn₀ : 0 ≤ particles n := by unfold particles; positivity
    calc
      _ ≤ particles n * (Real.pi/2*s) := mul_le_mul_of_nonneg_left (by linarith) hn₀
      _ = _ := by rw [←hns]; ring
  have hw := witness n q hq hq2 hsize
  change 1/2 ≤ contrast n s ∧ 0 < denominator n s ∧
    q^2*raw n s (Real.sqrt (1-s^2)) ≤ 24*denominator n s at hw
  have hg : q/2 ≤ gain n s := by
    unfold particles at hns
    unfold gain
    nlinarith only [hns, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs0]
  have hg2 := mul_self_le_mul_self (by positivity : 0 ≤ q/2) hg
  have hD8 : q^2 ≤ 8*denominator n s := by
    have hmul := mul_le_mul_of_nonneg_left hw.1 (by positivity : 0 ≤ 1+(gain n s)^2)
    unfold denominator
    nlinarith only [hmul, hg2]
  have hp2 : p^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hp₀.le hp₁]
  have hC : 0 ≤ contrast n s := by linarith [hw.1]
  have hRaw : q^2*signedRaw n μ p ≤ 24*denominator n s := by
    rw [split_variance,hsin,hcos]
    have hdiff := mul_nonneg (sub_nonneg.mpr hp2) (twoYY_re_nonneg n μ)
    have ha := mul_le_mul_of_nonneg_left hw.2.2 (sq_nonneg p)
    have hb := mul_le_mul_of_nonneg_left hD8 (sub_nonneg.mpr hp2)
    have hc := mul_nonneg (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hp2)) (twoYY_re_nonneg n μ)
    have hd := mul_nonneg (sub_nonneg.mpr hp2) hw.2.1.le
    nlinarith only [ha,hb,hc,hd]
  have hDom : p^4 * denominator n s ≤ (1+(p*gain n s)^2)*(p^2*contrast n s) := by
    unfold denominator
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp2)) hC]
  refine ⟨μ, Real.arcsin_nonneg.mpr hs0, htime, ?_, ?_⟩
  · rw [aggregate_contrast n μ p b hsum,hsin]
    linarith only [mul_le_mul_of_nonneg_left hw.1 (sq_nonneg p)]
  · unfold witnessXiSq
    rw [aggregate_variance n μ p b hsum, aggregate_contrast n μ p b hsum, hsin, ←hqs]
    have hcpos : 0 < contrast n s := by linarith only [hw.1]
    apply (div_le_div_iff₀ (by positivity : 0 < (1+(p*gain n s)^2)*(p^2*contrast n s))
      (by positivity : 0 < p^4*q^2)).2
    have ht := mul_le_mul_of_nonneg_left hRaw (show 0 ≤ p^4 by positivity)
    nlinarith only [hDom, ht]

/-- For each *fixed* inverse temperature-coupling product a=βχ in the ordered
range and each N=n+2≥4, one polarized on-site product simultaneously matches
the canonical energy density to χ/N and squeezes in physical time
t=N μ/χ ≤ π N^(1/4)/(2χ). The parameter productOrder is Q/N² with Q=Jx²+Jy²,
so for H=-χ Q/N multiply the displayed energy mismatch by χ. -/
theorem finite_temperature_quench (n : ℕ) (hn : 2 ≤ n) (a : ℝ)
    (ha : 8*Real.log 2 ≤ a) :
    ∃ (b : Fin (n+2) → Bool) (p μ : ℝ),
      1/2 ≤ p ∧ p ≤ 1 ∧ (∑ i, sgn (b i)) = p*particles n ∧
      |ThermalMatch.productOrder b - OATOrder.xyOrder (n+2) a| ≤ 1/particles n ∧
      0 ≤ μ ∧ particles n * μ ≤ (Real.pi/2)*Real.sqrt (Real.sqrt (particles n)) ∧
      1/8 ≤ signedTraceContrast n μ b ∧
      witnessXiSq n μ p b ≤ 384/Real.sqrt (particles n) := by
  obtain ⟨b,p,hp,hp₁,hs,he⟩ := ThermalMatch.thermal_product (n+2) (by omega) a ha
  have hp₀ : 0 < p := by linarith
  have hs' : (∑ i, sgn (b i)) = p*particles n := by simpa [sgn,particles] using! hs
  obtain ⟨μ,hμ,ht,hc,hξ⟩ := signed_scalable n hn b p hp₀ hp₁ hs'
  have hp2 : (1/2:ℝ)^2 ≤ p^2 := sq_le_sq' (by linarith) hp
  have hp4 : (1/16:ℝ) ≤ p^4 := by
    have h := mul_self_le_mul_self (sq_nonneg (1/2:ℝ)) hp2
    nlinarith only [h]
  refine ⟨b,p,μ,hp,hp₁,hs',?_,hμ,ht,by linarith only [hp2,hc],hξ.trans ?_⟩
  · simpa [particles] using! he
  · have hN : 0 < particles n := by dsimp [particles]; positivity
    apply (div_le_div_iff₀ (by positivity : 0 < p^4*Real.sqrt (particles n))
      (Real.sqrt_pos.2 hN)).2
    nlinarith only [mul_le_mul_of_nonneg_right hp4 (Real.sqrt_nonneg (particles n))]

end
end Squeezing.ThermalQuench
