import Kpz.Profile.ScatterGaugePacket
import Kpz.Profile.ScatterCdfHolder

/-!
# Fourier decay from tubes of travelling packets

The derivatives are measured at scale R, the square root of the
spatial test length. Taking R just smaller than the tested momentum
gives a decay exponent arbitrarily close to two. A fixed order of
differentiation suffices at any given exponent.
-/

noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile.Gauge

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {P B L R C δ η : ℝ} {m : ℕ}

/-- A smooth approximation before taking the small-spin limit.
The constants may depend on the order of differentiation. -/
def Moving (G : ℝ → ℝ) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, Integrable (fun z => z^2) (ν : Measure ℝ) ∧
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ P R : ℝ, 1 ≤ P → 1 ≤ R → R ≤ P →
      ∃ b : ℕ → ℝ → ℝ, (∀ᶠ j in atTop, Controlled R C (Icc 0 1) m (b j)) ∧
        ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun j => b j s) atTop
          (𝓝 (packet ν (response G) P (R^2) s))

lemma scales (hp : 1 ≤ P) (he : 0 < η) (he' : η ≤ 1)
    (hδ : 8*η/3 ≤ δ) (hm : 2 ≤ η*m) :
    let R := P^(1-η)
    1 ≤ R ∧ R ≤ P ∧
    P^(2/3:ℝ) / (R^2)^(4/3:ℝ) ≤ P^(-2+δ) ∧
    (spacing P*R)^m + spacing P/R ≤ 2*P^(-2+δ) := by
  intro R
  have hp' := zero_lt_one.trans_le hp
  have hr : 1 ≤ R := Real.one_le_rpow hp (by linarith)
  have hr' : R ≤ P := (Real.rpow_le_rpow_of_exponent_le hp
    (show 1-η ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  refine ⟨hr,hr',?_,?_⟩
  · unfold R
    rw [←Real.rpow_mul_natCast hp'.le,←Real.rpow_mul hp'.le,←Real.rpow_sub hp']
    exact Real.rpow_le_rpow_of_exponent_le hp (by push_cast;linarith)
  have h₁ : (spacing P*R)^m ≤ P^(-2+δ) := by
    have ha := spacing_pos hp
    have hr'' := zero_lt_one.trans_le hr
    refine (pow_le_pow_left₀ (mul_nonneg ha.le hr''.le)
      (mul_le_mul_of_nonneg_right (spacing_le hp) hr''.le) _).trans ?_
    unfold R
    rw [←Real.rpow_neg_one,←Real.rpow_add hp',←Real.rpow_mul_natCast hp'.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have h₂ : spacing P/R ≤ P^(-2+δ) := by
    refine (div_le_div_of_nonneg_right (spacing_le hp) (zero_le_one.trans hr)).trans ?_
    unfold R
    rw [←Real.rpow_neg_one,←Real.rpow_sub hp']
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  linarith

theorem Moving.decay (h : Moving G) (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ P : ℝ, 1 ≤ P → |response G P| ≤ A*P^(-2+δ) := by
  obtain ⟨ν,hν,h⟩ := h
  obtain ⟨B,hb,hB⟩ := hg.bounded hd hq h₀ ht
  let η := min 1 (3*δ/8)
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  have h₁ : η ≤ 1 := min_le_left _ _
  have h₂ : 8*η/3 ≤ δ := by linarith [show η ≤ 3*δ/8 from min_le_right _ _]
  obtain ⟨m,hm⟩ := exists_nat_ge (2/η)
  have hm' : 2 ≤ η*m := by rw [mul_comm];exact (div_le_iff₀ he).mp hm
  obtain ⟨C,hc,hC⟩ := h m
  let K := (32*B+8)*windowMass ν
  have hK : 0 ≤ K := mul_nonneg (by linarith) (windowMass_nonneg _)
  refine ⟨1+m^2+(K+2*C),by positivity,fun P hp => ?_⟩
  have hp' := zero_lt_one.trans_le hp
  rcases le_total (m:ℝ) P with hmp|hmp
  · obtain ⟨hr,hr',hs,hd'⟩ := scales hp he h₁ h₂ hm'
    let R := P^(1-η)
    have hr'' := zero_lt_one.trans_le hr
    have ha := spacing_pos hp
    have hmP : m*spacing P ≤ 1 := by
      apply (mul_le_mul hmp (spacing_le hp) ha.le hp'.le).trans
      rw [mul_inv_cancel₀ hp'.ne']
    have haR : spacing P*R ≤ 1 := by
      apply (mul_le_mul (spacing_le hp) hr' hr''.le (by positivity)).trans
      rw [inv_mul_cancel₀ hp'.ne']
    obtain ⟨b,hb',hconv⟩ := hC P R hp hr hr'
    have he' := signal_bound hc hr'' ha haR hmP hb' hconv
      (fun i hi => packet_error hg hd hq h₀ ht hb hB hp (one_le_pow₀ hr) hν
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ m) ha.le).trans hmP))
    apply he'.trans
    rw [show (32*B+8)*P^(2/3:ℝ) / (R^2)^(4/3:ℝ) * windowMass ν =
      K * (P^(2/3:ℝ) / (R^2)^(4/3:ℝ)) by unfold K;ring]
    apply (add_le_add (mul_le_mul_of_nonneg_left hs hK)
      (mul_le_mul_of_nonneg_left hd' hc)).trans
    linarith only [show 0 ≤ (1+(m:ℝ)^2)*P^(-2+δ) by positivity]
  · apply (hg.response_bounds hd hq h₀ ht P).trans
    calc
      (1:ℝ) = P^2*P^(-2:ℝ) := by rw [Real.rpow_neg hp'.le,Real.rpow_two,
        mul_inv_cancel₀ (sq_pos_of_pos hp').ne']
      _ ≤ _ := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hp (by linarith))
          (by positivity) (by positivity)
        nlinarith [pow_le_pow_left₀ hp'.le hmp 2]

theorem Moving.integrable (h : Moving G) (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    IntegrableOn (frequencyResponse G) (Ioi 0) := by
  obtain ⟨A,_,hA⟩ := h.decay hg hd hq h₀ ht (show (0:ℝ)<1/4 by norm_num)
  rw [← Cosine.weighted_iff]
  exact Cosine.weighted_decay hg.response_continuous (C := A) (by
    rw [show (-2+1/4:ℝ) = -7/4 by norm_num] at hA;exact hA)

end Kpz.Profile.Gauge
