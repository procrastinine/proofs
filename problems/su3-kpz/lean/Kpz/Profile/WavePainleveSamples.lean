module

public import Kpz.Profile.WavePainleveCertificate
public import Kpz.Profile.WavePainleveColourZero
public import Kpz.Profile.WavePainleveColourInner
public import Kpz.Profile.WavePainleveKpzZero
public import Kpz.Profile.WavePainleveKpzInner
public import Kpz.Profile.WavePainleveKpzOuter

/-!
# Certified heights at rational arguments

Each estimate includes truncation of both tails and all approximation
errors in the scalar equation, the Lax system and the primitives.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

namespace ColourZero

theorem height {a : ℝ} (h : ReferenceIntegral 0 0 a) :
    |a - 622385469231433/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end ColourZero

namespace ColourInner

theorem height {a : ℝ} (h : ReferenceIntegral 0 (871339656924003 / 1000000000000000) a) :
    |a - 969225808098106/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end ColourInner

namespace KpzZero

theorem height {a : ℝ} (h : ReferenceIntegral 1 0 a) :
    |a - 575197239129735/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end KpzZero

namespace KpzInner

theorem height {a : ℝ} (h : ReferenceIntegral 1 (805276134781629 / 1000000000000000) a) :
    |a - 897243046270976/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end KpzInner

namespace KpzOuter

theorem height {a : ℝ} (h : ReferenceIntegral 1 (2300788956518941 / 1000000000000000) a) :
    |a - 2300871163342917/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end KpzOuter

end Kpz.Profile.Painleve
