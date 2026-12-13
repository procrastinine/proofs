module

public import Kpz.Profile.WavePainleveSystem

/-!
# A finite certificate for each of the two improper integrals

The calculation uses a product rule for I + TG − J. All primitive
and normalization errors, including both tails, are included in
the final absolute error.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

variable {q v H F U V G I : ℝ → ℝ} {b y a : ℝ}
    {f : ℝ → State} {p : ℝ → Row ℝ}

lemma Smooth.add (hu : Smooth U H) (hv : Smooth V F) :
    Smooth (fun x => U x + V x) (fun x => H x + F x) :=
  fun x hx => (hu x hx).add (hv x hx)

namespace Test

variable (h : Test b y f p) (ha : Approximation f) (hq : HastingsMcLeod q v)
    (hp : Lax q y U V) (hg : Cumulative U V y G) (hw : Weight q b H F)
    (hi : Height F G y I a) (hy : y ∈ Icc (0:ℝ) 2.31)

include h ha hq hp hg hw hy

lemma derivative {s : ℝ} (hs : s ∈ window) :
    |F s*G s + ((p s).d.t*G s + (p s).x.t*(U s*V s)) - (p s).d.j| ≤ 2/10^16 := by
  have hx := h.valid s hs
  have h₁ := abs_le.mp (h.weight_error ha hq hw hs)
  have h₂ := abs_le.mp hx.dt
  have h₃ : |F s+(p s).d.t| ≤ 2/10^24 :=
    abs_le.mpr ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩
  have h₄ : |G s| ≤ 37 := by
    rw [abs_of_nonneg (hg.nonneg hp _)]
    exact hg.bounded hp hq ha hy hs.2
  have h₅ := abs_le.mp (prod_bound h₃ h₄)
  have h₆ := abs_le.mp (prod_bound hx.bt ((h.pair ha hq).stable hp hq ha hy hs))
  have h₇ := abs_le.mp hx.dj
  exact abs_le.mpr ⟨by linarith only [h₅.1,h₆.1,h₇.2],by linarith only [h₅.2,h₆.2,h₇.1]⟩

include hi

theorem integral :
    |a - ((p 36).x.j - (36-y^2)^2/2)| ≤ 1/10^13 := by
  have hi' : Smooth I (fun s => F s*G s) := fun s _ => (hi.first s).hasDerivWithinAt
  have hg' : Smooth G (fun s => U s*V s) := fun s _ => (hg.first s).hasDerivWithinAt
  have ht : Smooth (fun s => (p s).x.t) (fun s => (p s).d.t) := h.t
  have hj : Smooth (fun s => (p s).x.j) (fun s => (p s).d.j) := h.j
  have he := ((hi'.add (ht.mul hg')).sub hj).integrate (by norm_num : (0:ℝ) ≤ 2/10^16)
    (fun _ hs => h.derivative ha hq hp hg hw hy hs) start stop
  rw [h.terminal.t, zero_mul,add_zero,h.initial,sub_zero] at he
  have h₁ := abs_le.mp he
  have h₂ := abs_le.mp (hi.truncate hp hg hw hq ha hy)
  have h₃ : |G (-52)| ≤ 1/10^100 := by
    rw [abs_of_nonneg (hg.nonneg hp _)]
    exact (hg.before hp hq (by norm_num)).trans (hp.left_product hq ha)
  have h₄ := abs_le.mp (prod_bound (h.valid _ start).bt h₃)
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₄.1],by linarith only [h₁.2,h₂.2,h₄.2]⟩

end Test

/-- Either integral at a single spatial argument, specified by real
differential equations and their boundary conditions at infinity. -/
def ReferenceIntegral (b y a : ℝ) : Prop :=
  ∃ q v H F U V G I, HastingsMcLeod q v ∧ Weight q b H F ∧
    Lax q y U V ∧ Cumulative U V y G ∧ Height F G y I a

theorem ReferenceIntegral.certify (hr : ReferenceIntegral b y a)
    (hy : y ∈ Icc (0:ℝ) 2.31) (ha : Approximation f) (ht : Test b y f p) :
    |a - ((p 36).x.j - (36-y^2)^2/2)| ≤ 1/10^13 := by
  obtain ⟨q,v,H,F,U,V,G,I,hq,hw,hp,hg,hi⟩ := hr
  exact ht.integral ha hq hp hg hw hi hy

end Kpz.Profile.Painleve
