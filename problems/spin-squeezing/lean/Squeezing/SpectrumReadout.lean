module

public import Squeezing.SpectrumCost

@[expose] public section

/-!
# From thermal transition power to a physical spin measurement
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology


open Mixed

/-- With the time scale of Readout, the spin entries have the limits
a,b → v = 4χ/β and c = v S + o(1), where S is the normalized transition
power. These conditions concern the measured spin density matrices. -/
structure Entries (w : ℕ → Readout) (S : ℕ → ℝ) (p v : ℝ) : Prop where
  signal : 0 < p
  variance : 0 < v
  mean : Tendsto (fun n => (w n).p) atTop (𝓝 p)
  charge : Tendsto (fun n => (w n).a) atTop (𝓝 v)
  shear : Tendsto (fun n => (w n).b) atTop (𝓝 v)
  time : Tendsto (fun n => (w n).s) atTop (𝓝 0)
  response : Tendsto (fun n => (w n).c - v*S n) atTop (𝓝 0)

def Gain (w : ℕ → Readout) := ∃ q : ℕ → ℝ,
  Tendsto q atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Witness (w n).state (q n)

/-- A specified limit with an attainable cost sequence and matching bounds on
all transverse measurements. -/
def LimitCost (w : ℕ → Readout) (L : ℝ) := ∃ l u : ℕ → ℝ,
  Tendsto l atTop (𝓝 L) ∧ Tendsto u atTop (𝓝 L) ∧
  ∀ᶠ n in atTop, Witness (w n).state (u n) ∧
     ∀ q, Witness (w n).state q → l n ≤ q

namespace Entries

variable {w : ℕ → Readout} {S : ℕ → ℝ} {p v : ℝ}

theorem limit_cost (h : Entries w S p v) {a : ℝ} (ha : 0 < a)
    (hs : Tendsto S atTop (𝓝 a)) : LimitCost w (v/p^2*(1-1/a)) := by
  have hp := h.signal
  have hv := h.variance
  have hc : Tendsto (fun n => (w n).c) atTop (𝓝 (v*a)) := by
    simpa using h.response.add (hs.const_mul v)
  have hd : Tendsto (fun n => (w n).determinant) atTop (𝓝 (v*(v*a)-v^2)) :=
    (h.charge.mul hc).sub (h.shear.pow 2)
  refine ⟨fun n => (w n).bound, fun n => (w n).trial, ?_,?_,?_⟩
  · have hh := hd.div ((hc.add ((h.time.pow 2).mul h.charge)).mul (h.mean.pow 2))
      (by positivity)
    convert hh using 2
    · rfl
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    field_simp
  · have hh := (hc.mul hd).div (((hc.pow 2).add ((h.time.mul h.shear).pow 2)).mul
      (h.mean.pow 2)) (by positivity)
    convert hh using 2
    · rfl
    simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
    field_simp
  filter_upwards [h.mean.eventually_const_lt hp,hc.eventually_const_lt
      (mul_pos hv ha)] with n hn hc'
  exact ⟨(w n).upper hn.ne' hc',fun _ => (w n).lower hc'⟩

theorem sufficient (h : Entries w S p v) (hs : Tendsto S atTop (𝓝 1)) : Gain w := by
  obtain ⟨_,u,_,hu,hb⟩ := h.limit_cost zero_lt_one hs
  exact ⟨u,by simpa using hu,hb.mono fun _ hn => hn.1⟩

theorem necessary (h : Entries w S p v) (hg : Gain w) : Upper S 1 := by
  obtain ⟨q,hq,hw⟩ := hg
  have hv := h.variance
  have hd := h.charge.sub (hq.mul (h.mean.pow 2))
  have hp : 0 < v-0*p^2 := by simpa using hv
  have ht := ((h.shear.pow 2).add (((h.time.pow 2).mul h.charge).mul
    (hq.mul (h.mean.pow 2)))).div hd hp.ne'
  have hz : Tendsto (fun n =>
      (((w n).b^2+(w n).s^2*(w n).a*(q n*(w n).p^2)) /
      ((w n).a-q n*(w n).p^2) - ((w n).c - v*S n))/v)
      atTop (𝓝 1) := by
    convert (ht.sub h.response).div_const v using 2
    field_simp
    ring
  intro ε he
  filter_upwards [hw,hd.eventually_const_lt hp,
    hz.eventually_lt_const (lt_add_of_pos_right _ he)] with n hn hn' hh
  apply le_trans _ hh.le
  rw [le_div_iff₀ hv,le_sub_iff_add_le,le_div_iff₀ hn']
  have h₀ := (w n).estimate hn
  unfold Readout.determinant at h₀
  linarith only [h₀]

end Entries

variable {d : Scale} {r p v : ℝ} {g : ∀ n, Gibbs r (d.step n)}

/-- The connection between the spectral criterion and true spin witnesses.
The transfer of the thermal moments to the prepared state is made explicit
as the Entries hypothesis. -/
theorem Ordered.witness_iff (h : Ordered d g) (w : (ℕ → ℝ) → ℕ → Readout)
    (hw : ∀ u, Window d u →
       Entries (w u) (fun n => (g n).law.power (u n)) p v) :
    (∃ u, Window d u ∧ Gain (w u)) ↔
       Tendsto (fun n => (g n).law.joint) atTop (𝓝 (jointNormal r)) := by
  rw [← h.joint_iff]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  exact ⟨fun hg => (h.control.power_limit hu).mpr ((hw u hu).necessary hg),
    (hw u hu).sufficient⟩

theorem Ordered.all_witnesses_iff (h : Ordered d g) (w : (ℕ → ℝ) → ℕ → Readout)
    (hw : ∀ u, Window d u →
       Entries (w u) (fun n => (g n).law.power (u n)) p v) :
    (∀ u, Window d u → Gain (w u)) ↔ Low d (fun n => (g n).law) 1 := by
  rw [← h.every_iff]
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  exact ⟨fun hg => (h.control.power_limit hu).mpr ((hw u hu).necessary hg),
    (hw u hu).sufficient⟩

end Squeezing.RotationSpectrum
