module

public import Kpz.Profile.WaveSphereTaylor
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville

/-!
# Conserved potential of the reflection scheme

The derivative of a normalized link at zero is a skew Hermitian
matrix. With opposite signs for the two directions the edge currents
have zero circulation around every square, including the antipodal
case. Their integral is the derivative of the spectral product.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

open Steps

variable {n i j : ℕ} {u v : Vec n} {r : ℝ} (C : Clifford n)

def Clifford.current (u v : Vec n) := (1/2:ℂ) • skew C u v

theorem Clifford.current_star (u v : Vec n) : (C.current u v)ᴴ = -C.current u v := by
  rw [current,skew,conjTranspose_smul,conjTranspose_smul,conjTranspose_sub,
    C.edge_adjoint,C.edge_adjoint]
  simp
  module

theorem Clifford.current_trace (u v : Vec n) : trace (C.current u v) = 0 := by
  rw [current,skew,trace_smul,trace_smul,trace_sub,edge,edge,trace_mul_comm (C.G v)]
  simp

theorem Clifford.current_balance (u v w : Vec n) :
    C.current u v + C.current u w =
      C.current w (reflect u v w) + C.current v (reflect u v w) := by
  have he := C.square_sum u v w
  have hf := congrArg Matrix.conjTranspose he
  simp only [conjTranspose_add,C.edge_adjoint] at hf
  simp only [current,skew,← smul_add]
  rw [sub_add_sub_comm,sub_add_sub_comm (C.edge w _),he,hf]

private lemma d_radicand (u v : Vec n) :
    HasDerivAt (radicand u v) (-((dist u v:ℂ)^2)/2) 0 := by
  have ha := (hasDerivAt_id' (0:ℂ)).div_const 2
  have hb := ((((ha.const_sub 1).mul ha).mul_const ((dist u v:ℂ)^2)).const_sub 1)
  convert hb using 1
  · rfl
  norm_num
  ring

private lemma d_inverse (u v : Vec n) :
    HasDerivAt (fun q => (Complex.sqrt (radicand u v q))⁻¹)
      ((dist u v:ℂ)^2/4) 0 := by
  have hs : radicand u v 0 = 1 := by simp [radicand]
  have hh := (Complex.hasDerivAt_sqrt
    (show radicand u v 0 ∈ Complex.slitPlane by rw [hs]; exact Complex.one_mem_slitPlane)).comp 0
    (d_radicand u v)
  have hx := hh.inv (by simp [hs])
  convert hx using 1
  · rfl
  simp [hs]
  ring

private lemma d_affine (A : Mat C.I) :
    HasDerivAt (affine A) ((1/2:ℂ) • (A-1)) 0 := by
  have ha := (hasDerivAt_id' (0:ℂ)).div_const 2
  have hb := ((ha.const_sub 1).smul (hasDerivAt_const (0:ℂ) (1:Mat C.I))).add
    (ha.smul (hasDerivAt_const (0:ℂ) A))
  convert hb using 1
  · rfl
  simp
  module

theorem Clifford.link_derivative (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    HasDerivAt (C.link u v) (C.current u v) 0 := by
  have hh := (d_inverse u v).smul (d_affine C (C.edge u v))
  convert hh using 1
  · rfl
  rw [current,skew_eq C hu hv,delta]
  simp [affine,radicand]
  module

namespace Track

variable (a : Track n)

def flow (i : ℕ) := ∑ l ∈ Finset.range i, C.current (a.x l) (a.x (l+1))

lemma flow_zero : a.flow C 0 = 0 := by simp [flow]

lemma flow_next (i : ℕ) :
    a.flow C (i+1) = a.flow C i + C.current (a.x i) (a.x (i+1)) :=
  Finset.sum_range_succ _ _

lemma flow_star (i : ℕ) : (a.flow C i)ᴴ = -a.flow C i := by
  induction i with
  | zero => simp [flow_zero]
  | succ i ih =>
    rw [flow_next,conjTranspose_add,ih,C.current_star]
    abel

lemma flow_trace (i : ℕ) : trace (a.flow C i) = 0 := by
  induction i with
  | zero => simp [flow_zero]
  | succ i ih => rw [flow_next,trace_add,ih,C.current_trace,add_zero]

theorem walk_derivative (ha : a.ShortTo r i) :
    HasDerivAt (a.walk C i ha).val (a.flow C i) 0 := by
  induction i with
  | zero =>
    rw [flow_zero]
    exact hasDerivAt_const _ _
  | succ i ih =>
    have hh := (C.link_derivative (a.unit i) (a.unit (i+1))).mul (ih ha.prev)
    rw [(a.walk C i ha.prev).base,C.link_zero,mul_one,one_mul,add_comm (C.current _ _),← flow_next] at hh
    exact hh

end Track

namespace Boundary

variable (D : Boundary n)

/-- Integrate first along the horizontal input, then along the
vertical output, with opposite orientation on the two axes. -/
def potential (i j : ℕ) := D.a.flow C i - (D.col i).flow C j

private lemma sum_balance (i j : ℕ) :
    (D.row j).flow C i + C.current (D.grid 0 j) (D.grid 0 (j+1)) =
    (D.row (j+1)).flow C i + C.current (D.grid i j) (D.grid i (j+1)) := by
  induction i with
  | zero => simp [Track.flow_zero]
  | succ i ih =>
    have he : C.current ((D.row j).x i) ((D.row j).x (i+1)) +
        C.current (D.grid i j) (D.grid i (j+1)) =
        C.current ((D.row (j+1)).x i) ((D.row (j+1)).x (i+1)) +
        C.current (D.grid (i+1) j) (D.grid (i+1) (j+1)) := by
      simp only [row,grid_step]
      exact C.current_balance _ _ _
    rw [Track.flow_next,Track.flow_next,add_right_comm,ih,
      add_assoc,add_comm (C.current (D.grid i j) _),he,← add_assoc]

theorem potential_reverse (i j : ℕ) :
    D.potential C i j = (D.row j).flow C i - D.b.flow C j := by
  unfold potential
  induction j with
  | zero =>
    rw [Track.flow_zero,Track.flow_zero,show D.row 0=D.a from Track.ext (funext D.grid_bottom)]
  | succ j ih =>
    rw [Track.flow_next,Track.flow_next,← sub_sub,ih,← sub_sub]
    have he := D.sum_balance C i j
    rw [D.grid_left,D.grid_left] at he
    have hz : (D.row j).flow C i - C.current ((D.col i).x j) ((D.col i).x (j+1)) =
        (D.row (j+1)).flow C i - C.current (D.b.x j) (D.b.x (j+1)) := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact he
    rw [sub_right_comm,hz,sub_right_comm]

lemma potential_vertical (i j : ℕ) :
    D.potential C i (j+1)-D.potential C i j =
      -C.current (D.grid i j) (D.grid i (j+1)) := by
  rw [potential,potential,Track.flow_next,col]
  abel

lemma potential_horizontal (i j : ℕ) :
    D.potential C (i+1) j-D.potential C i j =
      C.current (D.grid i j) (D.grid (i+1) j) := by
  rw [D.potential_reverse C,D.potential_reverse C,Track.flow_next,row]
  abel

lemma potential_star (i j : ℕ) :
    (D.potential C i j)ᴴ = -D.potential C i j := by
  rw [potential,conjTranspose_sub,Track.flow_star,Track.flow_star]
  abel

lemma potential_trace (i j : ℕ) : trace (D.potential C i j) = 0 := by
  rw [potential,trace_sub,Track.flow_trace,Track.flow_trace,sub_zero]

end Boundary

namespace Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {P Q R S : Frame ι r}

/-- Change from the horizontal spectral coordinate to the vertical one. -/
def dual (q : ℂ) := q/(q-1)

lemma dual_zero : dual 0 = 0 := by simp [dual]

lemma dual_mul {q : ℂ} (hq : q ≠ 1) : q * dual q = q + dual q := by
  unfold dual
  have h := sub_ne_zero.mpr hq
  field_simp
  ring

lemma dual_derivative : HasDerivAt dual (-1) 0 := by
  have h := hasDerivAt_id' (0:ℂ)
  have k := h.div (h.sub_const 1) (by norm_num)
  convert k using 1
  · rfl
  norm_num

def spectral (P R : Frame ι r) (q : ℂ) := R.val (dual q) * P.val q

def potential (P R : Frame ι r) := deriv P.val 0 - deriv R.val 0

theorem potential_derivative (P R : Frame ι r) (hr : 1 < r) :
    HasDerivAt (P.spectral R) (P.potential R) 0 := by
  have hd := (R.hol (dual 0) (by rw [dual_zero]; exact zero_mem_disk hr)).hasDerivAt
  have hx := (hd.scomp 0 dual_derivative).mul (P.hol 0 (zero_mem_disk hr)).hasDerivAt
  rw [Function.comp_apply,dual_zero,P.base,R.base,mul_one,one_mul,neg_smul,one_smul,
    add_comm,← sub_eq_add_neg] at hx
  exact hx

theorem Exchange.potential_reverse (h : Exchange P Q R S) (hr : 1 < r) :
    P.potential R = S.potential Q := by
  have hz : ∀ᶠ q : ℂ in 𝓝 0, dual q ∈ disk r :=
    dual_derivative.continuousAt.eventually (Metric.isOpen_ball.mem_nhds
      (show dual 0 ∈ disk r by rw [dual_zero]; exact zero_mem_disk hr))
  have he : P.spectral R =ᶠ[𝓝 0] fun q => S.val q * Q.val (dual q) := by
    filter_upwards [hz,Metric.isOpen_ball.mem_nhds (zero_mem_disk hr),
      eventually_ne_nhds (show (0:ℂ) ≠ 1 by norm_num)] with q hq hq' hq''
    exact h q _ hq' hq (dual_mul hq'')
  have hd := (Q.hol (dual 0) (by rw [dual_zero]; exact zero_mem_disk hr)).hasDerivAt
  have hx := (S.hol 0 (zero_mem_disk hr)).hasDerivAt.mul (hd.scomp 0 dual_derivative)
  rw [Function.comp_apply,dual_zero,S.base,Q.base,mul_one,one_mul,neg_smul,one_smul,
    ← sub_eq_add_neg] at hx
  exact (P.potential_derivative R hr).unique (hx.congr_of_eventuallyEq he)

end Frame

theorem Boundary.potential_eq (D : Boundary n)
    (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j) :
    (D.a.walk C i ha).potential (D.right C i hb) = D.potential C i j := by
  rw [Frame.potential,right,(D.a.walk_derivative C ha).deriv,
    ((D.col i).walk_derivative C (D.col_short _ hb)).deriv,potential]

end Kpz.Profile.Sphere
