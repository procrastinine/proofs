module

public import Squeezing.SpectrumTimes

@[expose] public section

/-!
# Distance from a single charge-dependent transition energy
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology


/-- The charge coordinate has already been divided by susceptibility.
The target line in these units is gap = charge. -/
def clip (k x : ℝ) : ℝ := min k (max (-k) x)

theorem abs_clip {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |clip k x| ≤ k := by
  unfold clip
  rw [abs_le]
  exact ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩

theorem clip_id {x k : ℝ} (h : |x| ≤ k) : clip k x = x := by
  simp only [clip,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

theorem clip_le (x k : ℝ) (hk : 0 ≤ k) : |clip k x| ≤ |x| := by
  rcases le_total |x| k with h|h
  · rw [clip_id h]
  exact (abs_clip hk x).trans h

theorem clip_sq {k x : ℝ} (hk : 0 ≤ k) (hx : k ≤ |x|) : (clip k x)^2 = k^2 := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h] at hx
    rw [clip,max_eq_left (by linarith : x ≤ -k),min_eq_right (by linarith),neg_sq]
  rw [abs_of_nonneg h] at hx
  rw [clip,min_eq_left (hx.trans (le_max_right ..))]

def loss (x : ℝ) : ℝ := min 1 (x^2)

namespace Law

variable (s : Law)

def mass := s.avg (fun _ => 1)
def capped (k : ℝ) := s.avg fun i => clip k (s.charge i)^2
def cross (k : ℝ) := s.avg fun i => s.gap i * clip k (s.charge i)
def error := s.avg fun i => loss (s.gap i-s.charge i)

theorem error_nonneg : 0 ≤ s.error :=
  s.avg_nonneg fun _ => le_min zero_le_one (sq_nonneg _)

theorem capped_nonneg (k : ℝ) : 0 ≤ s.capped k :=
  s.avg_nonneg fun _ => sq_nonneg _

private theorem pointwise {z q b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    loss (z-q) + 2*(z*clip k q) ≤
      (if |z| ≤ b then z^2 else 0) + (clip k q)^2 +
      (1/k^2)*(clip k q)^2 + (1/b^2+2*k/b)*z^2 := by
  have hn : 0 ≤ (1/b^2+2*k/b)*z^2 := by positivity
  have hp : 0 ≤ (1/k^2)*(clip k q)^2 := by positivity
  have hl : loss (z-q) ≤ 1 := min_le_left ..
  split
  next hz =>
    rcases le_total |q| k with hq|hq
    · rw [clip_id hq] at *
      linarith only [hp,hn,show loss (z-q) ≤ (z-q)^2 from min_le_right ..]
    have hsq : (1/k^2)*(clip k q)^2 = 1 := by
      rw [clip_sq hk.le hq]; field_simp
    linarith only [hsq,hl,hn,sq_nonneg (z-clip k q)]
  next hz =>
    have hz' := le_of_not_ge hz
    have ha : 1 ≤ 1/b^2*z^2 := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul,←sq_abs z]
      gcongr
    have hd : z*clip k q ≤ k/b*z^2 := by
      apply (le_abs_self _).trans
      rw [abs_mul,←sq_abs z]
      apply (mul_le_mul_of_nonneg_left (abs_clip hk.le _) (abs_nonneg z)).trans
      rw [div_mul_eq_mul_div,le_div_iff₀ hb]
      linear_combination k * |z| * hz'
    linear_combination hl + ha + 2*hd + hp + sq_nonneg (clip k q)

theorem line_bound {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    s.error + 2*s.cross k ≤
      s.band b + s.capped k + (1/k^2)*s.capped k + (1/b^2+2*k/b)*s.total := by
  unfold error cross band capped total
  rw [←avg_mul,←avg_add,←avg_add,←avg_mul,←avg_add,←avg_mul,←avg_add]
  exact s.avg_mono (fun _ => pointwise hb hk)

private theorem pointwise_rev {q z b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    (if |z| ≤ b then z^2 else 0) ≤
    (clip b q)^2 + ε*1 + (b^2+b^2/ε)*loss (z-q) := by
  have hl : 0 ≤ loss (z-q) := le_min zero_le_one (sq_nonneg _)
  have h : 0 ≤ (b^2+b^2/ε)*loss (z-q) := by positivity
  split
  next hz =>
    have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hz'
    rcases le_total b |q| with hq|hq
    · rw [clip_sq hb.le hq]
      linarith
    rw [clip_id hq,loss]
    rcases le_total 1 ((z-q)^2) with ht|ht
    · rw [min_eq_left ht]
      linarith only [hz',he,sq_nonneg q,show 0 ≤ b^2/ε by positivity]
    rw [min_eq_right ht]
    have hx : 2*z*(z-q) ≤ ε + b^2/ε*(z-q)^2 := by
      field_simp
      linear_combination sq_nonneg (ε-z*(z-q)) + (z-q)^2*hz'
    linarith only [hx,sq_nonneg (z-q),mul_nonneg (sq_nonneg b) (sq_nonneg (z-q))]
  next => positivity

theorem band_bound {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    s.band b ≤ s.capped b + ε*s.mass + (b^2+b^2/ε)*s.error := by
  unfold band capped mass error
  rw [←avg_mul,←avg_add,←avg_mul,←avg_add]
  exact s.avg_mono (fun _ => pointwise_rev hb he)

end Law

/-- Bounded continuous loss is equivalent to convergence to the line in measure. -/
def Line (s : ℕ → Law) := Tendsto (fun n => (s n).error) atTop (𝓝 0)

/-- The squared gaps, total mass, truncated axial susceptibility and a
one-charge response tested against clipped linear functions. -/
structure Control (s : ℕ → Law) : Prop where
  total : Bounded s
  mass : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (s n).mass ≤ C
  capped : ∀ k : ℝ, 0 < k → Upper (fun n => (s n).capped k) 1
  response : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k →
    ∀ᶠ n in atTop, 1-C/k ≤ (s n).cross k


variable {s : ℕ → Law} {d : Scale} {u : ℕ → ℝ}

theorem Control.deficit (h : Control s) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, (s n).error+1 ≤ (s n).band b + ε := by
  obtain ⟨C,hc0,hC⟩ := h.total
  obtain ⟨D,hd0,hD⟩ := h.response
  let k : ℝ := max 1 ((4+3*C+2*D)/ε) + 1
  have hk : 1 ≤ k := by unfold k; linarith only [le_max_left 1 ((4+3*C+2*D)/ε)]
  have hkp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hk' : (4+3*C+2*D)/k < ε := by
    rw [div_lt_iff₀ hkp,mul_comm ε k,←div_lt_iff₀ he]
    unfold k
    linarith only [le_max_right 1 ((4+3*C+2*D)/ε)]
  have hu : 0 < 1/k := by positivity
  refine ⟨k^2,by positivity,?_⟩
  filter_upwards [hC,hD k hk,h.capped k hkp _ hu] with n htc hcr hs
  have h1 : 1/k ≤ 1 := (div_le_one hkp).mpr hk
  have h2 : 1/k^2 ≤ 1/k := by gcongr; nlinarith
  have h3 : 1/(k^2)^2 + 2*k/k^2 ≤ 3/k := by
    rw [show 2*k/k^2 = 2/k by field_simp,show 3/k = 1/k+2/k by ring]
    gcongr
    exact le_trans (by nlinarith : k ≤ k^2) (by nlinarith [one_le_pow₀ hk (n:=2)])
  have hb' : 1/k^2 * (s n).capped k ≤ 2/k := calc
    _ ≤ 1/k * 2 := mul_le_mul h2 (by linarith) ((s n).capped_nonneg k) hu.le
    _ = _ := by ring
  have ht : (1/(k^2)^2 + 2*k/k^2) * (s n).total ≤ 3*C/k := calc
    _ ≤ 3/k*C := mul_le_mul h3 htc (s n).total_nonneg (by positivity)
    _ = _ := by ring
  have he' : (3+3*C+2*D)/k < ε := by
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hkp.le) hk'
  have hh : (s n).error + 1 ≤ (s n).band (k^2) + (3+3*C+2*D)/k := by
    linear_combination (s n).line_bound (pow_pos hkp 2) hkp + 2*hcr + hs + hb' + ht
  linarith only [hh,he']

theorem Control.line (h : Control s) (hc : Central s 1) : Line s := by
  rw [Line,Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨b,hb,hb'⟩ := h.deficit he'
  filter_upwards [hb',hc b hb _ he'] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (s n).error_nonneg]
  linarith

theorem Control.power_limit (h : Control s) (hu : Window d u) :
    Tendsto (fun n => (s n).power (u n)) atTop (𝓝 1) ↔
      Upper (fun n => (s n).power (u n)) 1 := by
  constructor
  · exact fun ht ε he => (ht.eventually_lt_const (lt_add_of_pos_right _ he)).mono
      fun _ hn => hn.le
  intro hg
  obtain ⟨C,_,hC⟩ := h.total
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨b,hb,hb'⟩ := h.deficit he'
  have hl : Tendsto (fun n => (u n*b/2)^2*C) atTop (𝓝 0) := by
    simpa using (((hu.small.mul_const b).div_const 2).pow 2).mul_const C
  filter_upwards [hb',hg _ he',hC,hl.eventually_lt_const he'] with n hn hh hc' hl'
  have hd := (s n).band_power (hu.pos n).le b
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hh,hn,hl',hd,(s n).error_nonneg,
    mul_le_mul_of_nonneg_left hc' (sq_nonneg (u n*b/2))]

theorem Control.central (h : Control s) (hs : Line s) : Central s 1 := by
  obtain ⟨C,hC,hm⟩ := h.mass
  intro b hb ε he
  have hl : Tendsto (fun n => (b^2+b^2/(ε/3/C))*(s n).error) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun n => (s n).error) atTop (𝓝 0) from hs).const_mul
      (b^2+b^2/(ε/3/C))
  have he' : 0 < ε/3 := by positivity
  filter_upwards [h.capped b hb _ he',hm,hl.eventually_lt_const he'] with n hn hn' hsmall
  have hm' := mul_le_mul_of_nonneg_left hn' (show 0 ≤ ε/3/C by positivity)
  rw [div_mul_cancel₀ _ hC.ne'] at hm'
  linarith only [(s n).band_bound hb (show 0 < ε/3/C by positivity),hn,hm',hsmall]

theorem Control.line_iff (h : Control s) (d : Scale) :
    (∃ u : ℕ → ℝ, Window d u ∧ Upper (fun n => (s n).power (u n)) 1) ↔ Line s :=
  (some_window_iff h.total d).trans ⟨h.line,h.central⟩

end Squeezing.RotationSpectrum
