module

public import Squeezing.QuarticThermalSusceptibility

@[expose] public section

/-!
# The static time scale selected by order

In an ordered Gibbs family, the charge second moment per spin sets a
time scale. For a growing observation window $T$ no larger than a
constant times $\sqrt N$, this scale is negligible compared with $T$
exactly when the quadratic coefficient times $T$ diverges.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open Axial ChainOperators HybridGibbs Conjecture Filter
open scoped Topology

variable {N : ℕ} {K : Op N}

/-- A finite-volume constraint on the normalized charge width. -/
theorem window_lower_of_growth (hN : 0 < N) (hK : Rotational K)
    {b β p T : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hT : 0 < T)
    {F : ℝ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hg : Growth F ((N:ℝ)*Real.sqrt N) (A*(2*b/N+4/((N:ℝ)*Real.sqrt N))))
    (horder : p*(N:ℝ)^2 ≤ gibbs (K + profile N F) (planar N) β) :
    let S := gibbs (K + profile N F) ((jz N)^2) β
    p ≤ (5+16*(β*A)) * (b*T + T/Real.sqrt N) * (1/((N:ℝ)*T) + S/((N:ℝ)*T)) := by
  intro S
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hq : (N:ℝ) / Real.sqrt N = Real.sqrt N := by
    rw [div_eq_iff hs.ne',←sq,Real.sq_sqrt hn.le]
  apply (mul_le_mul_iff_left₀ (pow_pos hn 2)).mp
  apply (horder.trans (susceptibility_of_growth hN hK hb hβ ha hg)).trans
  change (5+16*(β*A))*(Real.sqrt N + (N:ℝ)*b)*(1+S) ≤ _
  have he : (N:ℝ)*(b*T + T/Real.sqrt N) = ((N:ℝ)*b+Real.sqrt N)*T := by
    rw [mul_add,←mul_div_assoc,mul_comm (N:ℝ) T,mul_div_assoc,hq]
    ring
  apply le_of_eq
  calc
    _ = (5+16*(β*A)) * (((N:ℝ)*b+Real.sqrt N)*T) * ((1+S)/T) := by field_simp; ring
    _ = _ := by rw [←he]; field_simp

theorem window_lower (hN : 0 < N) (hK : Rotational K)
    {b β p T : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hT : 0 < T)
    (horder : p*(N:ℝ)^2 ≤ gibbs (K + profile N (potential N b)) (planar N) β) :
    let S := gibbs (K + profile N (potential N b)) ((jz N)^2) β
    p ≤ (5+16*β) * (b*T + T/Real.sqrt N) * (1/((N:ℝ)*T) + S/((N:ℝ)*T)) := by
  simpa only [mul_one] using window_lower_of_growth hN hK hb hβ hT zero_le_one
    (by rw [one_mul]; exact potential_growth hN hb) horder

/-- Once the quadratic term is present, an inverse power of $bT$
controls the normalized fluctuations. -/
theorem window_upper_of_confining (hN : 0 < N) (hK : Rotational K)
    {b β c T : ℝ} (hb : 0 < b) (hc : 0 < c) (hβ : c ≤ β) (hT : 0 < T)
    {F : ℝ → ℝ} (hf : Confining F (b/N)) :
    gibbs (K + profile N F) ((jz N)^2) β / ((N:ℝ)*T) ≤
      (1/(2*c))/(b*T) + (1/4)/((N:ℝ)*T) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht := hc.trans_le hβ
  have hq : gibbs (K + profile N F) ((jz N)^2) β ≤ (N:ℝ)/(2*(β*b)) + 1/4 := by
    apply (confining_bound K hK.symmetric hK.x hK.y hK.z _ _ β (div_pos hb hn) ht hf).trans
    exact le_of_eq (by field_simp)
  apply (div_le_div_of_nonneg_right hq
    (mul_pos hn hT).le).trans
  rw [add_div]
  apply add_le_add_left
  calc
    _ = (1/(2*β))/(b*T) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hβ (by norm_num))) (by positivity)

theorem window_upper (hN : 0 < N) (hK : Rotational K)
    {b β c T : ℝ} (hb : 0 < b) (hc : 0 < c) (hβ : c ≤ β) (hT : 0 < T) :
    gibbs (K + profile N (potential N b)) ((jz N)^2) β / ((N:ℝ)*T) ≤
      (1/(2*c))/(b*T) + (1/4)/((N:ℝ)*T) := by
  exact window_upper_of_confining hN hK hb hc hβ hT (potential_confining N b)

/-- The upper estimate requires no prior thermal order. -/
theorem window_vanish (f : Family) (K : (k : ℕ) → Op (f.sites k)) (b β T : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) {c : ℝ}
    (hconf : ∀ᶠ k in atTop, Confining (F k) (b k/(f.sites k)))
    (hK : ∀ k, Rotational (K k))
    (hf : ∀ k, f.H k = K k + profile (f.sites k) (F k))
    (hc : 0 < c) (hβ : ∀ᶠ k in atTop, c ≤ β k)
    (hT : Tendsto T atTop atTop) (hv : Tendsto (fun k => b k*T k) atTop atTop) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) (β k) / ((f.sites k:ℝ)*T k))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  have hNT := hN.atTop_mul_atTop₀ hT
  have hn : ∀ᶠ k in atTop, 0 < f.sites k := f.growing.eventually (eventually_gt_atTop _)
  have ht : ∀ᶠ k in atTop, 0 < T k := hT.eventually (eventually_gt_atTop _)
  have hsmall := (hv.const_div_atTop (1/(2*c))).add (hNT.const_div_atTop (1/4))
  rw [zero_add] at hsmall
  refine squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [ht] with k htk
    rw [hf k]
    exact div_nonneg (charge_nonneg (hK k) _ _) (by positivity)
  · filter_upwards [hn,ht,hβ,hconf,hv.eventually (eventually_gt_atTop 0)]
      with k hnk htk hβk hck hvk
    have hbk : 0 < b k := pos_of_mul_pos_left hvk htk.le
    rw [hf k]
    exact window_upper_of_confining hnk (hK k) hbk hc hβk htk hck

/-- No assumptions are made on how the spectrum or eigenvectors of the
rotationally invariant Hamiltonian change along the sequence. -/
theorem window_iff_of_growth (f : Family) (K : (k : ℕ) → Op (f.sites k)) (b β T : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) {A p c C L : ℝ}
    (ha : 0 ≤ A)
    (hg : ∀ᶠ k in atTop, Growth (F k) ((f.sites k:ℝ)*Real.sqrt (f.sites k))
      (A*(2*b k/(f.sites k)+4/((f.sites k:ℝ)*Real.sqrt (f.sites k)))))
    (hconf : ∀ᶠ k in atTop, Confining (F k) (b k/(f.sites k)))
    (hK : ∀ k, Rotational (K k))
    (hf : ∀ k, f.H k = K k + profile (f.sites k) (F k))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k) (hp : 0 < p) (hc : 0 < c)
    (hβ : ∀ᶠ k in atTop, β k ∈ Set.Icc c C)
    (horder : ∀ᶠ k in atTop, p * (f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) (β k))
    (hT : Tendsto T atTop atTop)
    (hL : ∀ᶠ k in atTop, T k ≤ L*Real.sqrt (f.sites k)) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) (β k) / ((f.sites k:ℝ)*T k))
      atTop (𝓝 0) ↔ Tendsto (fun k => b k*T k) atTop atTop := by
  have hN : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  have hNT := hN.atTop_mul_atTop₀ hT
  have hn : ∀ᶠ k in atTop, 0 < f.sites k := f.growing.eventually (eventually_gt_atTop _)
  have ht : ∀ᶠ k in atTop, 0 < T k := hT.eventually (eventually_gt_atTop _)
  constructor
  · intro hv
    apply tendsto_atTop.2
    intro M
    have hsmall := ((hNT.const_div_atTop 1).add hv).const_mul ((5+16*(C*A))*(M+L))
    rw [zero_add,mul_zero] at hsmall
    filter_upwards [hn,ht,hb,hβ,horder,hL,hg,hsmall.eventually (eventually_lt_nhds hp)]
      with k hnk htk hbk hβk hok hLk hgk hsk
    by_contra! hM
    rw [hf k] at hok hsk
    have hpk := hc.trans_le hβk.1
    have hlow := window_lower_of_growth hnk (hK k) hbk hpk.le htk ha hgk hok
    have hsn : 0 < Real.sqrt (f.sites k) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hnk)
    have hd : T k / Real.sqrt (f.sites k) ≤ L := (div_le_iff₀ hsn).mpr hLk
    have hbc := mul_le_mul_of_nonneg_right hβk.2 ha
    have hz := mul_nonneg hpk.le ha
    have he : (5+16*(β k*A)) * (b k*T k + T k/Real.sqrt (f.sites k)) ≤
        (5+16*(C*A)) * (M+L) :=
      mul_le_mul (by linarith only [hbc,hz]) (add_le_add hM.le hd)
        (by positivity) (by linarith only [hbc,hz])
    apply (not_le.mpr hsk)
    apply hlow.trans
    exact mul_le_mul_of_nonneg_right he (add_nonneg (by positivity)
      (div_nonneg (charge_nonneg (hK k) _ _) (by positivity)))
  · exact window_vanish f K b β T F hconf hK hf hc (hβ.mono fun _ hk => hk.1) hT

theorem window_iff (f : Family) (K : (k : ℕ) → Op (f.sites k)) (b β T : ℕ → ℝ)
    {p c C L : ℝ}
    (hK : ∀ k, Rotational (K k))
    (hf : ∀ k, f.H k = K k + profile (f.sites k) (potential (f.sites k) (b k)))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k) (hp : 0 < p) (hc : 0 < c)
    (hβ : ∀ᶠ k in atTop, β k ∈ Set.Icc c C)
    (horder : ∀ᶠ k in atTop, p * (f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) (β k))
    (hT : Tendsto T atTop atTop)
    (hL : ∀ᶠ k in atTop, T k ≤ L*Real.sqrt (f.sites k)) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) (β k) / ((f.sites k:ℝ)*T k))
      atTop (𝓝 0) ↔ Tendsto (fun k => b k*T k) atTop atTop := by
  refine window_iff_of_growth f K b β T (fun k => potential (f.sites k) (b k))
    zero_le_one ?_ (Eventually.of_forall fun k => potential_confining _ _) hK hf hb hp hc
    hβ horder hT hL
  filter_upwards [hb,f.growing.eventually (eventually_gt_atTop 0)] with k hbk hn
  rw [one_mul]
  exact potential_growth hn hbk

end Squeezing.QuarticThermal
