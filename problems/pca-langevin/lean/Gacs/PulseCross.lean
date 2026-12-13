import Gacs.PulsePlan
import Gacs.BurstCross
import Gacs.CoherentThreshold

/-!
# The converse for coherent power tails

At radius `r` there are `r` time slots. In each slot use the `r` crosses
centred at distinct points of the diagonal. A fixed spin lies on at most
two such crosses. Their squared angles, summed over a whole scale, stay
bounded below even at the critical power. Any single successful pulse
forces the origin to be wrong at the chosen readout time.
-/

open Real Gacs.Toom Gacs.Bursts.Cross
open Gacs.Hybrid.Power (SiteTail NECInputs)

noncomputable section

namespace Gacs.Hybrid.Coherent

namespace Crosses

abbrev Key := Σ _ : ℕ, ℕ × ℕ

def keys (J : ℕ) : Finset Key :=
  (Finset.range J).sigma fun j => Finset.range (radius j) ×ˢ Finset.range (radius j)

def tick (J : ℕ) (u : Key) : ℕ := slot J u.1 u.2.1

def index (J : ℕ) (u : Key) : ℕ := tick J u * (radius J + 1) + (u.2.2 + 1)

variable {J : ℕ} {u v : Key} {i : ℕ}

theorem valid (h : u ∈ keys J) :
    u.1 < J ∧ u.2.1 < radius u.1 ∧ u.2.2 < radius u.1 := by
  simpa [keys] using h

theorem in_slot (h : u ∈ keys J) :
    tick J u < horizon J ∧ tick J u * (radius J + 1) < index J u ∧
      index J u < (tick J u + 1) * (radius J + 1) := by
  obtain ⟨hj,hs,ha⟩ := valid h
  have hr : radius u.1 ≤ radius J := Nat.pow_le_pow_right (by decide) hj.le
  have hh : tick J u + 1 + (2*radius u.1+u.2.1) = horizon J := slot_eq hj hs
  unfold index
  rw [Nat.add_mul, one_mul]
  omega

theorem equal_tick (hu : u ∈ keys J) (hv : v ∈ keys J) (ht : tick J u = tick J v) :
    u.1 = v.1 ∧ u.2.1 = v.2.1 :=
  slot_inj (valid hu).1 (valid hv).1 (valid hu).2.1 (valid hv).2.1 ht

theorem equal_key (hu : u ∈ keys J) (hv : v ∈ keys J) (ht : tick J u = tick J v)
    (ha : u.2.2 = v.2.2) : u = v := by
  obtain ⟨he,hs⟩ := equal_tick hu hv ht
  rcases u with ⟨j,s,a⟩
  rcases v with ⟨l,t,b⟩
  change j = l at he
  change s = t at hs
  change a = b at ha
  rw [he,hs,ha]

theorem before (hu : u ∈ keys J) (hv : v ∈ keys J) (ht : tick J u < tick J v) :
    index J u < index J v :=
  ((in_slot hu).2.2.trans_le (Nat.mul_le_mul_right _ ht)).trans (in_slot hv).2.1

theorem inj (J : ℕ) : Set.InjOn (index J) ↑(keys J) := by
  intro u hu v hv he
  rcases lt_trichotomy (tick J u) (tick J v) with h|h|h
  · exact ((before hu hv h).ne he).elim
  · apply equal_key hu hv h
    unfold index at he
    rw [h] at he
    omega
  · exact ((before hv hu h).ne he.symm).elim

def key (J i : ℕ) : Key := Function.invFunOn (index J) ↑(keys J) i

theorem lookup (h : u ∈ keys J) : key J (index J u) = u := (inj J).leftInvOn_invFunOn h

def trials (J : ℕ) := (keys J).image (index J)

theorem recover (hi : i ∈ trials J) : key J i ∈ keys J ∧ index J (key J i) = i := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
  rw [lookup hw]
  exact ⟨hw,rfl⟩

def support (J : ℕ) (u : Key) :=
  (arms (tick J u) (radius u.1) u.2.2 u.2.2).image Prod.snd

theorem support_size (J : ℕ) (u : Key) : (support J u).card ≤ 8 * radius u.1 :=
  Finset.card_image_le.trans (arms_size _ _ _ _ (radius_pos _))

theorem hit {x : ℤ × ℤ} (hx : x ∈ support J u) :
    x.1.toNat = u.2.2 ∨ x.2.toNat = u.2.2 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact (arms_point hv).2

def plan (J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (h₁ : θ ≤ 1) : PulsePlan where
  H := horizon J
  width := radius J + 1
  wide := Nat.succ_pos _
  G := trials J
  sine i := if i ∈ trials J then θ / (32 * (radius (key J i).1 : ℝ)) else 0
  pos := by intro i; split <;> positivity
  small := by
    intro i
    split
    · have hr : 1 ≤ (radius (key J i).1 : ℝ) := by exact_mod_cast radius_pos _
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · norm_num
  idle := by intro i hi; simp [hi]
  time i := tick J (key J i)
  body i := support J (key J i)
  schedule := by
    intro i hi
    have hh := in_slot (recover hi).1
    rw [(recover hi).2] at hh
    exact hh

variable {θ : ℝ} {hθ : 0 ≤ θ} {h₁ : θ ≤ 1}

theorem sine (hi : i ∈ trials J) :
    (plan J θ hθ h₁).sine i = θ / (32 * (radius (key J i).1 : ℝ)) := by
  simp [plan,hi]

theorem total (J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (∑ i ∈ (plan J θ hθ h₁).G, (plan J θ hθ h₁).sine i ^ 2) = J * (θ/32)^2 := by
  change (∑ i ∈ (keys J).image (index J), _) = _
  rw [Finset.sum_image (inj J)]
  have h (u : Key) (hu : u ∈ keys J) :
      (plan J θ hθ h₁).sine (index J u) ^ 2 = (θ / (32 * (radius u.1:ℝ))) ^ 2 := by
    rw [sine (Finset.mem_image_of_mem _ hu), lookup hu]
  rw [Finset.sum_congr rfl h, keys, Finset.sum_sigma]
  have hh (j : ℕ) :
      (∑ _ ∈ Finset.range (radius j) ×ˢ Finset.range (radius j),
        (θ / (32*(radius j:ℝ)))^2) = (θ/32)^2 := by
    have hr : 1 ≤ (radius j:ℝ) := by exact_mod_cast radius_pos j
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range, Nat.cast_mul]
    field_simp
  simp only [hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]


theorem meet_spec {t k : ℕ} {x : ℤ × ℤ} (h : i ∈ (plan J θ hθ h₁).meet t x k) :
    i ∈ trials J ∧ key J i ∈ keys J ∧ tick J (key J i) = t ∧
      (x.1.toNat = (key J i).2.2 ∨ x.2.toNat = (key J i).2.2) ∧
      k ≤ 8 * radius (key J i).1 := by
  obtain ⟨hi,ht,hx,hk⟩ := Finset.mem_filter.mp h
  exact ⟨hi,(recover hi).1,ht,hit hx,hk.trans (support_size J (key J i))⟩

theorem meet_two (t : ℕ) (x : ℤ × ℤ) (k : ℕ) :
    ((plan J θ hθ h₁).meet t x k).card ≤ 2 := by
  let S := (plan J θ hθ h₁).meet t x k
  let f := fun i => (key J i).2.2
  have hf : Set.InjOn f ↑S := by
    intro i hi j hj he
    obtain ⟨ha,hb,hc,_⟩ := meet_spec (show i ∈ S from hi)
    obtain ⟨hd,he',hg,_⟩ := meet_spec (show j ∈ S from hj)
    have hk := equal_key hb he' (hc.trans hg.symm) he
    exact (recover ha).2.symm.trans ((congrArg (index J) hk).trans (recover hd).2)
  have hu : S.image f ⊆ {x.1.toNat, x.2.toNat} := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rcases (meet_spec hi).2.2.2.1 with hh|hh <;> simp [f,hh]
  rw [← Finset.card_image_of_injOn hf]
  exact (Finset.card_le_card hu).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem tail {p ρ : ℝ} (hp : p ≤ 1) (hρ : θ ≤ ρ) :
    SiteTail (plan J θ hθ h₁).experiment p ρ := by
  apply PulsePlan.tail
  intro t x k hk
  let S := (plan J θ hθ h₁).meet t x k
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hr := hθ.trans hρ
  have he (i : ℕ) (hi : i ∈ S) :
      2 * (plan J θ hθ h₁).sine i ≤ ρ / (2 * (k:ℝ)^p) := by
    obtain ⟨ha,_,_,_,hb⟩ := meet_spec hi
    have hn : 1 ≤ (radius (key J i).1:ℝ) := by exact_mod_cast radius_pos _
    have hc : (k:ℝ)^p ≤ 8 * radius (key J i).1 := by
      refine (Real.rpow_le_rpow_of_exponent_le hk' hp).trans ?_
      rw [Real.rpow_one]
      exact_mod_cast hb
    rw [sine ha]
    calc
      _ = θ / (2 * (8 * (radius (key J i).1:ℝ))) := by field_simp; ring
      _ ≤ ρ / (2 * (k:ℝ)^p) := by gcongr
  calc
    _ ≤ ∑ _i ∈ S, ρ / (2 * (k:ℝ)^p) := Finset.sum_le_sum he
    _ = (S.card:ℝ) * (ρ / (2 * (k:ℝ)^p)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (ρ / (2 * (k:ℝ)^p)) := by
      have hs : (S.card:ℝ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 from meet_two t x k)
      gcongr
    _ = ρ / (k:ℝ)^p := by ring

theorem forced (i : ↥(plan J θ hθ h₁).G) :
    (plan J θ hθ h₁).spin (horizon J) (0,0) (some i) = false := by
  let u := key J i.val
  obtain ⟨hj,hs,ha⟩ := valid (show u ∈ keys J from (recover i.property).1)
  let E := (plan J θ hθ h₁).faults (some i)
  have he : ∀ v ∈ arms (tick J u) (radius u.1) u.2.2 u.2.2, v ∈ E := by
    intro v hv
    exact ⟨(arms_point hv).1,Finset.mem_image_of_mem Prod.snd hv⟩
  change lowHistory necStep E (horizon J) (0,0) = false
  rw [← slot_eq hj hs]
  simpa only [tick, Nat.cast_zero] using triangle he (2*radius u.1+u.2.1) 0 0
    (by omega) (by omega) (by omega)

theorem failure (J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    let q := plan J θ hθ h₁
    1 - exp (-(J * (θ/32)^2)) ≤
      ‖select {a | q.wiring.record (horizon J - 1) (0,0) a = false} q.experiment.output‖ ^ 2 := by
  dsimp only
  rw [← total J θ hθ h₁]
  apply PulsePlan.failure
  have hh : 1 ≤ horizon J := by unfold horizon; have := radius_pos J; omega
  rw [Nat.sub_add_cancel hh]
  exact forced

end Crosses

/-- At power one or below, even for a finite schedule, the probability
of an incorrect single-site readout can be made arbitrarily close to one. -/
theorem unstable {p ρ δ : ℝ} (hp : p ≤ 1) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (q : PulsePlan) (t : ℕ), q.wiring.active t (0,0) ∧ SiteTail q.experiment p ρ ∧
      1 - δ < ‖select {a | q.wiring.record t (0,0) a = false} q.experiment.output‖ ^ 2 := by
  let θ := min ρ 1
  have ht : 0 < θ := lt_min hρ one_pos
  have hx : θ ≤ 1 := min_le_right _ _
  obtain ⟨J,hj⟩ := exists_nat_gt (-Real.log δ/(θ/32)^2)
  have he : exp (-(J * (θ/32)^2)) < δ := by
    rw [← Real.exp_log hδ, Real.exp_lt_exp]
    linarith [(div_lt_iff₀ (by positivity : 0 < (θ/32)^2)).mp hj]
  refine ⟨Crosses.plan J θ ht.le hx, horizon J - 1, ?_,
    Crosses.tail hp (min_le_left _ _), (sub_lt_sub_left he 1).trans_le (Crosses.failure J θ ht.le hx)⟩
  change (Crosses.plan J θ ht.le hx).active (horizon J - 1) (0,0)
  have hh : 1 ≤ horizon J := by unfold horizon; have := radius_pos J; omega
  simp only [PulsePlan.active, Crosses.plan]
  omega

/-- Uniform stability for the entire class of finite coherent experiments. -/
def Stable (p : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
    (w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep))
    (e : Experiment w (fun _ => true)), NECInputs w → SiteTail e p ρ →
    ∀ t x, w.active t x → ‖select {a | w.record t x a = false} e.output‖ ^ 2 ≤ δ

/-- Sharp power threshold for the coherent gate norm, in physical coordinates. -/
theorem stable_iff (p : ℝ) : Stable p ↔ 1 < p := by
  refine ⟨?_, fun h _ hδ => site_threshold h hδ⟩
  intro h
  by_contra! hp
  obtain ⟨ρ,hρ,hb⟩ := h (1/2) (by norm_num)
  obtain ⟨q,t,ha,ht,he⟩ := unstable hp hρ (δ := 1/2) (by norm_num)
  linarith [hb q.Label q.wiring q.experiment q.inputs ht t (0,0) ha]

end Gacs.Hybrid.Coherent
