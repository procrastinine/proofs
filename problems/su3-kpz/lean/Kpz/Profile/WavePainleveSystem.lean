module

public import Kpz.Profile.WavePainleveNormalize

/-!
# A posteriori tests for the reference integrals

The variables H,F determine the weight. The auxiliary variable T is a
backward primitive of F and J integrates TUV. For exact equations the
derivative of I + TG − J vanishes. This avoids solving an additional
initial value problem for the primitive G of the product.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

structure Six (α : Type) where
  h : α
  f : α
  t : α
  u : α
  v : α
  j : α
  deriving DecidableEq

def Six.map {α β : Type} (g : α → β) (p : Six α) : Six β :=
  ⟨g p.h,g p.f,g p.t,g p.u,g p.v,g p.j⟩

structure Row (α : Type) where
  x : Six α
  d : Six α
  deriving DecidableEq

def Row.map {α β : Type} (g : α → β) (p : Row α) : Row β :=
  ⟨p.x.map g,p.d.map g⟩

noncomputable section

open Set

structure Valid (b y Q : ℝ) (p : Row ℝ) : Prop where
  bf : |p.x.f| ≤ 2
  bt : |p.x.t| ≤ 100
  bu : |p.x.u| ≤ 10^20
  bv : |p.x.v| ≤ 10
  dh : |p.d.h + b*Q^2| ≤ 1/10^30
  df : |p.d.f - p.x.h*p.x.f| ≤ 1/10^30
  dt : |p.d.t + p.x.f| ≤ 1/10^30
  du : |p.d.u - (y*p.x.u/2 + Q*p.x.v)| ≤ 1/10^48
  dv : |p.d.v - (Q*p.x.u - y*p.x.v/2)| ≤ 1/10^48
  dj : |p.d.j - p.x.t*p.x.u*p.x.v| ≤ 1/10^30

structure Solution (b y : ℝ) (f : ℝ → State) (p : ℝ → Row ℝ) (l r : ℝ) : Prop where
  h : DerivOn l r p (fun z => z.x.h) (fun z => z.d.h)
  f' : DerivOn l r p (fun z => z.x.f) (fun z => z.d.f)
  t : DerivOn l r p (fun z => z.x.t) (fun z => z.d.t)
  u : DerivOn l r p (fun z => z.x.u) (fun z => z.d.u)
  v : DerivOn l r p (fun z => z.x.v) (fun z => z.d.v)
  j : DerivOn l r p (fun z => z.x.j) (fun z => z.d.j)
  valid : ∀ s ∈ Icc l r, Valid b y (f s).q (p s)

structure Terminal (p : Six ℝ) : Prop where
  h : p.h = 0
  f : p.f = 1
  t : p.t = 0
  u : 0 ≤ p.u
  product : |p.u*p.v-1| ≤ 1/10^20

structure Test (b y : ℝ) (f : ℝ → State) (p : ℝ → Row ℝ) : Prop
    extends Solution b y f p (-52) 36 where
  terminal : Terminal (p 36).x
  left : (p (-52)).x.v = 0
  initial : (p (-52)).x.j = 0

lemma larger {s : ℝ} (hs : s ∈ window) : s ∈ Icc (-52:ℝ) 48 :=
  ⟨hs.1,by linarith only [hs.2]⟩

namespace Test

variable {q v : ℝ → ℝ} {b y : ℝ} {f : ℝ → State} {p : ℝ → Row ℝ}
    (h : Test b y f p) (ha : Approximation f) (hq : HastingsMcLeod q v)

include h ha hq

lemma pair : Trial q y (fun s => (p s).x.u) (fun s => (p s).x.v)
    (fun s => (p s).d.u) (fun s => (p s).d.v) := by
  refine ⟨h.u,h.v,h.left,h.terminal.u,h.terminal.product,fun s hs => (h.valid s hs).bu,?_,?_⟩
  · intro s hs
    have hx := h.valid s hs
    have he := abs_le.mp (prod_bound (ha.enclosure hq (larger hs)) hx.bv)
    have hh := abs_le.mp hx.du
    exact abs_le.mpr ⟨by linarith only [he.2,hh.1],by linarith only [he.1,hh.2]⟩
  intro s hs
  have hx := h.valid s hs
  have he := abs_le.mp (prod_bound (ha.enclosure hq (larger hs)) hx.bu)
  have hh := abs_le.mp hx.dv
  exact abs_le.mpr ⟨by linarith only [he.2,hh.1],by linarith only [he.1,hh.2]⟩

variable {H F : ℝ → ℝ} (hw : Weight q b H F)

include hw

lemma log_error {s : ℝ} (hs : s ∈ window) :
    |H s - (p s).x.h| ≤ 1/10^27 := by
  have hg : Smooth H (fun z => -b*q z^2) := fun z _ => (hw.first z).hasDerivWithinAt
  have hp : Smooth (fun z => (p z).x.h) (fun z => (p z).d.h) := h.h
  have he : ∀ z ∈ window, |(-b*q z^2)-(p z).d.h| ≤ 2/10^30 := by
    intro z hz
    have h₁ := ha.safe z ⟨by linarith only [hz.1],(larger hz).2⟩
    have h₂ := ha.bounded hq (larger hz)
    have h₃ : |q z + (f z).q| ≤ 20 := abs_le.mpr
      ⟨by linarith only [hq.positive z,h₁.lower],by linarith only [h₂,h₁.upper]⟩
    have h₄ : |b| ≤ 1 := by rw [abs_of_nonneg hw.range.1];exact hw.range.2
    have h₅ := abs_le.mp (prod_bound h₄ (prod_bound (ha.enclosure hq (larger hz)) h₃))
    have h₆ := abs_le.mp (h.valid z hz).dh
    exact abs_le.mpr ⟨by linarith only [h₅.2,h₆.2],by linarith only [h₅.1,h₆.1]⟩
  have ht := hw.tail_H hq ha (le_refl 36)
  rw [tailExp,sub_self,mul_zero,neg_zero,Real.exp_zero] at ht
  have hd := abs_le.mp ((hg.sub hp).integrate (by norm_num) he stop hs)
  exact abs_le.mpr ⟨by linarith only [hd.1,h.terminal.h,hw.positive 36],
    by linarith only [hd.2,h.terminal.h,ht]⟩

lemma weight_error {s : ℝ} (hs : s ∈ window) :
    |F s - (p s).x.f| ≤ 1/10^24 := by
  have hg : Smooth F (fun z => H z*F z) := fun z _ => (hw.second z).hasDerivWithinAt
  have hp : Smooth (fun z => (p z).x.f) (fun z => (p z).d.f) := h.f'
  apply le_trans (backward (by norm_num : (0:ℝ) ≤ 3/10^27) (hg.sub hp) _ _ hs)
  · norm_num
  · have ht := hw.tail_F hq ha (le_refl 36)
    rw [tailExp,sub_self,mul_zero,neg_zero,Real.exp_zero] at ht
    exact abs_le.mpr ⟨by linarith only [h.terminal.f,ht],by linarith only [h.terminal.f,hw.unit 36]⟩
  intro z hz
  have he := abs_le.mp (prod_bound (h.log_error ha hq hw hz) (h.valid z hz).bf)
  have hh := abs_le.mp (h.valid z hz).df
  exact ⟨_,hw.positive z,abs_le.mpr
    ⟨by linarith only [he.1,hh.2],by linarith only [he.2,hh.1]⟩⟩

end Test

end

end Kpz.Profile.Painleve
