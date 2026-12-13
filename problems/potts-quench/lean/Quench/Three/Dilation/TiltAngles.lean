module

public import Quench.Potts.Rectangles.TiltMirror
public import Quench.Thermal.Corner.Angles

/-!
# Oriented geometry of a marked displacement

In chiral coordinates a displacement of time $t$ and space $s$ is
$t e^{iθ}+i s$. After reflection and exchange it is rotated by
$-θ-π/2$ if $s$ is positive, and by $-θ+π/2$ if $s$ is negative.
Both images are in the right half-plane.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

open Complex (I)
open scoped ComplexConjugate
open Quench.Thermal.Corner (cis cis_add cis_re cis_norm)

variable {P Q δ ρ θ φ : ℝ} {Z : ℂ}

def angles := Set.Ioo (-(π/2)) (π/2)

def point (ρ φ : ℝ) : ℂ := ρ * cis φ

def radial (w : Weights) (P : ℝ) (Z : ℂ) (δ φ : ℝ) :=
  pairAt w Z (conj Z) (point (δ/P) φ) (conj (point (δ/P) φ))

theorem cos_pos (h : θ ∈ angles) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1],h.2⟩

theorem cis_conj (θ : ℝ) : conj (cis θ) = cis (-θ) := by
  simp [cis,← Complex.exp_conj]

theorem point_re (ρ φ : ℝ) : (point ρ φ).re = ρ * cos φ := by
  rw [point,Complex.re_ofReal_mul,cis_re]

theorem point_conj (ρ φ : ℝ) : conj (point ρ φ) = point ρ (-φ) := by
  rw [point,point,map_mul,Complex.conj_ofReal,cis_conj]

theorem point_inv (P Q θ : ℝ) : (point (Q/P) θ)⁻¹ = point (P/Q) (-θ) := by
  rw [point,point,mul_inv,← Complex.ofReal_inv,inv_div]
  simp only [cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem point_mul (a b x y : ℝ) : point a x * point b y = point (a*b) (x+y) := by
  rw [point,point,point,Complex.ofReal_mul,← cis_add]
  ring

def space (δ φ θ : ℝ) := δ*sin (φ-θ)/cos θ
def time (δ φ θ : ℝ) := δ*cos φ/cos θ

theorem displacement (hθ : θ ∈ angles) (δ φ : ℝ) :
    point δ φ = point (time δ φ θ) θ + (space δ φ θ : ℂ)*I := by
  have hp := cos_pos hθ
  apply Complex.ext
  · rw [point_re,Complex.add_re,point_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,
      add_zero,time,div_mul_cancel₀ _ hp.ne']
  have hi (a b : ℝ) : (point a b).im = a * sin b := by
    rw [point,Complex.im_ofReal_mul,cis,Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
  rw [hi,Complex.add_im,hi,Complex.im_ofReal_mul,Complex.I_im,mul_one,space,time,sin_sub]
  field_simp
  ring

theorem exchange_pos (hθ : θ ∈ angles) (δ φ : ℝ) :
    point δ (φ-θ-π/2) = point (space δ φ θ) (-θ) + (-(time δ φ θ):ℝ)*I := by
  have hc : cis (-(π/2)) = -I := by
    rw [cis,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,neg_mul,
      Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  have ht : cis θ * cis (-θ) = 1 := by rw [cis_add,add_neg_cancel];simp [cis]
  have h : point δ (φ-θ-π/2) = point δ φ * cis (-θ) * (-I) := by
    rw [← hc,point,point,mul_assoc _ (cis φ),cis_add,mul_assoc,cis_add,sub_eq_add_neg,
      sub_eq_add_neg]
  rw [h,displacement hθ,point,point,add_mul,mul_assoc,ht,mul_one,Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem exchange_neg (hθ : θ ∈ angles) (δ φ : ℝ) :
    point δ (φ-θ+π/2) = point (-space δ φ θ) (-θ) + (time δ φ θ:ℂ)*I := by
  have h : point δ (φ-θ+π/2) = -point δ (φ-θ-π/2) := by
    rw [show φ-θ+π/2 = (φ-θ-π/2) + π by ring,point,point,← cis_add,
      show cis π = -1 by rw [cis,Complex.exp_pi_mul_I]]
    ring
  rw [h,exchange_pos hθ,point,point,Complex.ofReal_neg,Complex.ofReal_neg]
  ring

theorem time_open (hθ : θ ∈ angles) (hφ : φ ∈ angles) (hd : 0 < δ)
    (h : δ < Q * cos θ) : time δ φ θ ∈ Set.Ioo 0 Q :=
  ⟨div_pos (mul_pos hd (cos_pos hφ)) (cos_pos hθ), (div_lt_iff₀ (cos_pos hθ)).mpr
    ((mul_le_of_le_one_right hd.le (cos_le_one _)).trans_lt h)⟩

theorem space_open (hθ : θ ∈ angles) (hφ : φ ∈ angles) (hd : 0 < δ)
    (h : δ < P * cos θ) (hs : θ < φ) : space δ φ θ ∈ Set.Ioo 0 P :=
  ⟨div_pos (mul_pos hd (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs)
    (by linarith [hθ.1,hφ.2]))) (cos_pos hθ), (div_lt_iff₀ (cos_pos hθ)).mpr
    ((mul_le_of_le_one_right hd.le (sin_le_one _)).trans_lt h)⟩

theorem space_negative (hθ : θ ∈ angles) (hφ : φ ∈ angles) (hd : 0 < δ)
    (h : δ < P * cos θ) (hs : φ < θ) : space δ φ θ ∈ Set.Ioo (-P) 0 := by
  have he : space δ φ θ = -space δ (-φ) (-θ) := by
    rw [space,space,cos_neg,show -φ- -θ = -(φ-θ) by ring,sin_neg]
    ring
  have hh := space_open (θ := -θ) (φ := -φ)
    ⟨by linarith [hθ.2],by linarith [hθ.1]⟩ ⟨by linarith [hφ.2],by linarith [hφ.1]⟩
    hd (P := P) (by rwa [cos_neg]) (neg_lt_neg hs)
  rw [he]
  exact ⟨neg_lt_neg hh.2,neg_neg_of_pos hh.1⟩

theorem angled_point (w : Weights) (P Q θ : ℝ) {δ φ s t : ℝ}
    (h : point δ φ = point t θ + s*I) :
    angled w P Q s t (θ*I) = radial w P (point (Q/P) θ) δ φ := by
  have hd : point (δ/P) φ = point (t/P) θ + (s/P:ℝ)*I := by
    simp only [point,Complex.ofReal_div] at h ⊢
    linear_combination (norm := ring) (P:ℂ)⁻¹ * h
  rw [angled,radial,hd]
  simp only [point,cis,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_conj,
    mul_neg,← sub_eq_add_neg]

def shifted (θ φ : ℝ) := if θ < φ then φ-θ-π/2 else φ-θ+π/2

variable {a : ℝ} {w w' : Weights} [∀ i, NeZero (M i)] {S : ∀ i, RowSpectrum Colour (M i)}
  [∀ i, NeZero (T i)] {S' : ∀ i, RowSpectrum Colour (T i)}

theorem Scale.radial_exchange (h : Scale v N S f r w a)
    (h' : Scale v N S' f b w' c) (hθ : θ ∈ angles) (hφ : φ ∈ angles)
    (hne : φ ≠ θ) (hd : 0 < δ) (hp : δ < exp r * cos θ) (hq : δ < exp b * cos θ) :
    (a:ℂ) * radial w (exp r) (point (exp b/exp r) θ) δ φ =
      (c:ℂ) * radial w' (exp b) (point (exp r/exp b) (-θ)) δ (shifted θ φ) := by
  have ht := time_open hθ hφ hd hq
  have hu : |((θ:ℂ)*I).im| < π/2 := by
    rw [Complex.mul_I_im,Complex.ofReal_re]
    exact abs_lt.mpr hθ
  have hv : |((↑(-θ:ℝ):ℂ)*I).im| < π/2 := by
    rw [Complex.mul_I_im,Complex.ofReal_re,abs_neg]
    exact abs_lt.mpr hθ
  rw [← angled_point _ _ _ _ (displacement hθ δ φ),shifted]
  split
  · rename_i hpos
    have hs := space_open hθ hφ hd hp hpos
    rw [h.complex_exchange h' hs ht hu,h'.mirror h.aspect ht hs hu,
      ← angled_point _ _ _ _ (exchange_pos hθ δ φ),Complex.ofReal_neg,neg_mul]
  rename_i hneg
  have hs := space_negative hθ hφ hd hp (lt_of_le_of_ne (le_of_not_gt hneg) hne)
  rw [h.negative_exchange h' hs ht hu,← angled_point _ _ _ _ (exchange_neg hθ δ φ)]
  have hs' : -space δ φ θ ∈ Set.Ioo 0 (exp r) :=
    ⟨neg_pos.mpr hs.2, by linarith [hs.1]⟩
  rw [h'.mirror h.aspect ht hs' hv,Complex.ofReal_neg,neg_mul,neg_neg]

end Quench.Potts.Three.Magnetic.Dilation
