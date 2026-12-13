import Gacs.CoherentScale

/-!
# The two costs at each scale

For each gate of cost `b` use coefficients `bR` and `b² + b/R`. The
product is exactly the quantity required by the local quadratic comparison.
Here `R` is the radius of the cover at the gate's scale.
-/

open Real Gacs.Toom Gacs.Smooth Gacs.Hybrid.Power

noncomputable section

namespace Gacs.Hybrid.Coherent

variable {Ω : Type*} {r : RecordBound Pt Ω} {p ρ : ℝ} {B K J L j : ℕ}

def down (h : Tail r p ρ) (B K J o : ℕ) : ℝ :=
  r.b o * radius B K (layer B J (h.size o))

def up (h : Tail r p ρ) (B K J o : ℕ) : ℝ :=
  r.b o ^ 2 + r.b o / radius B K (layer B J (h.size o))

theorem weights (h : Tail r p ρ) (hK : 1 ≤ K) (B J o : ℕ) :
    0 ≤ down h B K J o ∧ 0 ≤ up h B K J o ∧
    r.b o ^ 2 * (1+down h B K J o) = up h B K J o * down h B K J o := by
  unfold up down
  have hh := r.nonneg o
  have hr : (0:ℝ) < radius B K (layer B J (h.size o)) := by
    exact_mod_cast (show 0 < radius B K (layer B J (h.size o)) from radius_pos B hK _)
  exact ⟨by positivity, by positivity, by field_simp; ring⟩

theorem exp_factor (hB : 2 ≤ B) (j : ℕ) :
    exp (slope B (j+1) * ((B^j:ℕ):ℝ)) ≤ 4 * (4:ℝ)^j := by
  rw [Power.slope, Nat.cast_pow, div_mul_cancel₀ _ (by positivity), Real.exp_add,
    ← mul_one (j:ℝ), Real.exp_nat_mul, mul_comm]
  have := Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 4)
  exact mul_le_mul this (pow_le_pow_left₀ (exp_pos _).le this j)
    (pow_nonneg (exp_pos _).le j) (by norm_num)

theorem small_gate (h : Tail r p ρ) (hB : 2 ≤ B) (hb : growth B ≤ (B:ℝ)^p)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (_hK : 1 ≤ K) (hc : K*ρ*growth B ≤ 1)
    {o : ℕ} (ho : o ∈ group h B J j) {V : Finset Pt} (hv : 0 < r.degree V o) :
    r.b o * radius B K j ≤ 1 := by
  obtain ⟨a,_,ha⟩ := r.degree_pos.mp hv
  have he := (Finset.single_le_sum (f := r.b) (fun i _ => r.nonneg i)
    (Finset.mem_filter.mpr ⟨ho, ha⟩)).trans (near_sum h hB hb hp hρ J j a)
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (radius B K j))).trans ?_
  have hg := growth_pos B
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  unfold radius
  push_cast
  calc
    _ = (K * ρ * growth B) * (B+1:ℝ)^j := by ring
    _ ≤ 1 * (growth B)^j := mul_le_mul hc
      (pow_le_pow_left₀ (by positivity) (by unfold growth; linarith [Nat.cast_nonneg (α := ℝ) B]) j)
      (by positivity) (by norm_num)
    _ = _ := one_mul _

theorem toll_point (h : Tail r p ρ) (hB : 2 ≤ B) (hb : growth B ≤ (B:ℝ)^p)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (hK : 1 ≤ K) (hc : K*ρ*growth B ≤ 1)
    (hJ : L+1 ≤ B^J) (x : Pt) {T : Finset Pt} (ht : T ∈ reach L x)
    {o : ℕ} (ho : o ∈ group h B J j) :
    Scores.toll (cover h hB hK hJ x) (down h B K J) (up h B K J) o T ≤
      radius B K j * ((r.degree T o:ℝ)*r.b o) +
      (16*4^j/(radius B K j:ℝ)) *
        ((r.degree (pick L x (radius_pos B hK j) T) o:ℝ)*r.b o) := by
  let V := pick L x (radius_pos B hK j) T
  have he : layer B J (h.size o) = j := (Finset.mem_filter.mp ho).2
  have hh : (r.degree T o:ℝ) ≤ r.degree V o :=
    Nat.cast_le.mpr (r.degree_mono (pick_sub (radius_pos B hK j) ht) o)
  have hr : (0:ℝ) < radius B K j := by exact_mod_cast (show 0 < radius B K j from radius_pos B hK j)
  have hn := r.nonneg o
  simp only [Scores.toll, payment, Pi.add_apply, Pi.smul_apply, smul_eq_mul, down, up,
    Cover.charge, cover, he]
  rw [show r.b o * (radius B K j:ℝ) * r.degree T o =
    (radius B K j:ℝ) * (r.degree T o * r.b o) by ring]
  apply add_le_add_right
  change (r.b o^2 + r.b o/(radius B K j:ℝ)) *
    ((r.degree T o:ℝ) + exp (slope B (j+1) * ((B^j:ℕ):ℝ)) * r.degree V o) ≤
    (16*4^j/(radius B K j:ℝ)) * ((r.degree V o:ℝ)*r.b o)
  by_cases hv : 0 < r.degree V o
  case neg =>
    have h₀ : r.degree V o = 0 := by omega
    have h₁ : r.degree T o = 0 := Nat.eq_zero_of_le_zero
      ((Nat.cast_le (α := ℝ)).mp hh |>.trans h₀.le)
    simp [h₀,h₁]
  have h₂ : r.b o^2 + r.b o/(radius B K j:ℝ) ≤ 2*r.b o/(radius B K j:ℝ) := by
    have h₃ := mul_le_mul_of_nonneg_left (small_gate h hB hb hp hρ hK hc ho hv) hn
    rw [le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    nlinarith
  have h₃ : (r.degree T o:ℝ) + exp (slope B (j+1) * ((B^j:ℕ):ℝ)) * r.degree V o ≤
      (8*4^j:ℝ)*r.degree V o := by
    have hh' := mul_le_mul_of_nonneg_right (exp_factor hB j) (Nat.cast_nonneg (r.degree V o))
    have hh'' := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j))
      (Nat.cast_nonneg (r.degree V o))
    linarith [Nat.cast_nonneg (α := ℝ) (r.degree V o)]
  exact (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans_eq (by ring)


theorem bin_algebra (hK : 1 ≤ K) (hρ : 0 ≤ ρ) (B L j : ℕ) :
    let R := (radius B K j:ℝ)
    let E := ρ * growth B / growth B ^ j
    R*(2*L*E) + (16*4^j/R)*(54*L*R^2*E) ≤
      866 * L * (K*ρ*growth B) * ((1:ℝ)/2)^j := by
  intro R E
  have hr : 0 < R := by unfold R; exact_mod_cast (show 0 < radius B K j from radius_pos B hK j)
  have hg := growth_pos B
  have he : 0 ≤ E := by unfold E; positivity
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j))
    (show 0 ≤ R*(2*L*E) by positivity)
  refine (add_le_add_left (by simpa only [one_mul] using h :
    R*(2*L*E) ≤ (4:ℝ)^j * (R*(2*L*E))) _).trans_eq ?_
  unfold R E radius growth
  push_cast
  rw [mul_pow (8:ℝ), div_pow, one_pow, show (8:ℝ) = 4*2 by norm_num, mul_pow]
  field_simp
  ring

theorem bin_total (h : Tail r p ρ) (hB : 2 ≤ B) (hb : growth B ≤ (B:ℝ)^p)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (hK : 1 ≤ K) (hc : K*ρ*growth B ≤ 1)
    (hL : 1 ≤ L) (hJ : L+1 ≤ B^J) (x : Pt) (j : ℕ) {T : Finset Pt} (ht : T ∈ reach L x) :
    (∑ o ∈ group h B J j, Scores.toll (cover h hB hK hJ x) (down h B K J) (up h B K J) o T) ≤
      866 * L * (K*ρ*growth B) * ((1:ℝ)/2)^j := by
  refine (Finset.sum_le_sum fun _ ho => toll_point h hB hb hp hρ hK hc hJ x ht ho).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  let V := pick L x (radius_pos B hK j) T
  have ht' : (T.card:ℝ) ≤ 2*L := by
    exact_mod_cast (show T.card ≤ 2*L from (card_le_of_mem_reach ht).trans (by omega))
  have hv : (V.card:ℝ) ≤ 54*L*(radius B K j:ℝ)^2 := by
    exact_mod_cast walkCover_size hL (radius_pos B hK j) x (pick_mem L x (radius_pos B hK j) T)
  have hg := growth_pos B
  have ht₁ := (volume h hB hb hp hρ J j T).trans (mul_le_mul_of_nonneg_right ht' (by positivity))
  have ht₂ := (volume h hB hb hp hρ J j V).trans (mul_le_mul_of_nonneg_right hv (by positivity))
  exact (add_le_add (mul_le_mul_of_nonneg_left ht₁ (by positivity : (0:ℝ) ≤ radius B K j))
    (mul_le_mul_of_nonneg_left ht₂ (by positivity : (0:ℝ) ≤ 16*4^j/radius B K j))).trans
    (bin_algebra hK hρ B L j)

theorem total (h : Tail r p ρ) (hB : 2 ≤ B) (hb : growth B ≤ (B:ℝ)^p)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (hK : 1 ≤ K) (hc : K*ρ*growth B ≤ 1)
    (hL : 1 ≤ L) (hJ : L+1 ≤ B^J) (x : Pt) {T : Finset Pt} (ht : T ∈ reach L x) :
    (∑ o ∈ r.gates, Scores.toll (cover h hB hK hJ x) (down h B K J) (up h B K J) o T) ≤
      1732 * L * (K*ρ*growth B) := by
  let f := fun o => Scores.toll (cover h hB hK hJ x) (down h B K J) (up h B K J) o T
  have hsum : ∑ o ∈ r.gates, f o = ∑ j ∈ Finset.range (J+1), ∑ o ∈ group h B J j, f o := by
    unfold group
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le (layer_le B J (h.size i)))]
  rw [hsum]
  refine (Finset.sum_le_sum fun j _ => bin_total h hB hb hp hρ hK hc hL hJ x j ht).trans ?_
  rw [← Finset.mul_sum]
  have hh := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).sum_le_tsum (Finset.range (J+1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
  have hg := growth_pos B
  exact (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ (866:ℝ) * L * (K*ρ*growth B))).trans_eq (by ring)

end Gacs.Hybrid.Coherent
