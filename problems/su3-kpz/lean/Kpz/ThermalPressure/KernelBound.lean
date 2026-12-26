import Kpz.ThermalPressure.KernelPhase
import Kpz.Profile.ScatterCrossBound

/-!
# A polynomial bound at conjugate rapidities

The exchange of two equal registers gives a positive metric for the
product of the two gates at `u + iy` and `u - iy`, and its inverse gives
one for the opposite order. In this metric the register operator that
represents the overlap of two transported spins grows at most like a
power of the width divided by the distance to the edge of the strip.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure.Kernel

section
variable {N : ℕ} {G : LieAlg N} {α γ J : Type} [Fintype α] [DecidableEq α] [Fintype γ]
  [DecidableEq γ] [Fintype J] {A : LaxFamily.Rep G α} {B : LaxFamily.Rep G γ}

/-- A spectral operator is bounded by its largest eigenvalue. -/
lemma spectral_norm (S : PairSpectrum A B J) {f : J → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, ‖f j‖ ≤ b) : ‖S.op f‖ ≤ b := by
  have hd (j : J) : 0 ≤ b^2 - ‖f j‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
  let g : J → ℂ := fun j => (Real.sqrt (b^2 - ‖f j‖^2) : ℂ)
  have hg : (S.op f)ᴴ * S.op f + (S.op g)ᴴ * S.op g = ((b^2:ℝ):ℂ) • 1 := by
    rw [S.op_star,S.op_star,S.op_mul,S.op_mul,← S.op_const]
    simp only [PairSpectrum.op,← sum_add_distrib,← add_smul]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    have h₁ : star (f j) * f j = ((‖f j‖^2:ℝ):ℂ) := by
      rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    have h₂ : star (g j) * g j = ((b^2 - ‖f j‖^2:ℝ):ℂ) := by
      simp only [g,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
        Real.mul_self_sqrt (hd j)]
    rw [h₁,h₂,← Complex.ofReal_add]
    congr 1
    ring
  have hn : (0 : PairM α γ) ≤ (S.op g)ᴴ * S.op g :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have hp : (0 : PairM α γ) ≤ (S.op f)ᴴ * S.op f :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have hs : ‖(S.op f)ᴴ * S.op f‖ ≤ b^2 := by
    refine norm_of_upper hp (sq_nonneg b) ?_
    rw [← Complex.coe_smul,← hg]
    exact le_add_of_nonneg_right hn
  rw [← star_eq_conjTranspose,CStarRing.norm_star_mul_self] at hs
  exact abs_le_of_sq_le_sq' (by nlinarith) hb |>.2

end

private lemma metric_reverse {K : Type} [Fintype K] [DecidableEq K] {W W' T T' : Matrix K K ℂ}
    (h : Wᴴ * T * W = T) (hw : W'ᴴ * W = 1) (ht : T * T' = 1) : W'ᴴ * T' * W' = T' := by
  have h₁ : W * W'ᴴ = 1 := mul_eq_one_comm.mp hw
  have h₂ : Wᴴ * W' = 1 := by
    have := congrArg conjTranspose hw
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one] at this
  have h₃ : T' * T = 1 := mul_eq_one_comm.mp ht
  have h₄ : (W'ᴴ * T' * W') * T = 1 := by
    calc
      _ = W'ᴴ * T' * W' * (Wᴴ * T * W) := by rw [h]
      _ = W'ᴴ * T' * (W' * Wᴴ) * T * W := by simp only [Matrix.mul_assoc]
      _ = W'ᴴ * (T' * T) * W := by
        rw [mul_eq_one_comm.mp h₂,Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₃,Matrix.mul_one,hw]
  calc
    _ = (W'ᴴ * T' * W') * (T * T') := by rw [ht,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,h₄,Matrix.one_mul]

section
variable {d N : ℕ} [NeZero d] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  (Q : RationalSquare V)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : LaxFamily.Rep G ι}
  {J I J' I' : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I']
  {P : PairSpectrum A V J} {C : Coordinates J I}
  {S : PairSpectrum A A J'} {C' : Coordinates J' I'} {s : ℕ} {y : ℝ}

/-- The square root of the exchange weights, and its inverse. -/
def rootOp (S : PairSpectrum A A J') (C' : Coordinates J' I') (y : ℝ) :=
  S.op (fun j => (Real.sqrt (weightAt C' y j) : ℂ))
def rootInv (S : PairSpectrum A A J') (C' : Coordinates J' I') (y : ℝ) :=
  S.op (fun j => ((Real.sqrt (weightAt C' y j))⁻¹ : ℂ))

variable (w : Wide C' s) (hy : 0 ≤ y) (hy' : y < 1/2)
include w hy hy'

omit [NeZero d] [Nonempty ι] in
lemma root_inverse : rootOp S C' y * rootInv S C' y = 1 ∧ rootInv S C' y * rootOp S C' y = 1 := by
  have h (j) : (Real.sqrt (weightAt C' y j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_bounds w hy hy' j).1).ne'
  constructor
  · rw [rootOp,rootInv,S.op_mul]
    simp only [mul_inv_cancel₀ (h _),S.op_const,one_smul]
  · rw [rootOp,rootInv,S.op_mul]
    simp only [inv_mul_cancel₀ (h _),S.op_const,one_smul]

omit [NeZero d] [Nonempty ι] in
lemma root_square (hz : spectralGate S C' 0 = swapM) :
    (rootOp S C' y)ᴴ * rootOp S C' y = swapM * spectralGate S C' (2*(y*Complex.I)) := by
  rw [← hz,spectralGate,spectralGate,rootOp,S.op_star,S.op_mul,S.op_mul]
  congr 1
  funext j
  obtain ⟨h₁,_,h₃⟩ := raw_values w hy hy' j
  have hs : (signAt C' j : ℂ) * signAt C' j = 1 := by exact_mod_cast sign_square C' j
  rw [h₁,h₃,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (weight_bounds w hy hy' j).1.le,← mul_assoc,hs,one_mul]

omit [NeZero d] [Nonempty ι] w hy hy' in
lemma root_star : (rootOp S C' y)ᴴ = rootOp S C' y ∧ (rootInv S C' y)ᴴ = rootInv S C' y := by
  constructor
  · rw [rootOp,S.op_star]; simp
  · rw [rootInv,S.op_star]; simp

/-- The exchange at zero difference is a metric for `u + iy`, `u - iy`. -/
theorem upper_metric (h : C.Matches P) (hp : Phases C) (hs : C'.Matches S) (hc : Phases C')
    (hz : spectralGate S C' 0 = swapM) (u : ℝ) :
    Metric (Channel.row Q h hp) (Channel.row Q h hp) ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I)
      (rootOp S C' y) (rootInv S C' y) := by
  have hi : ((y:ℂ)*Complex.I).im ∈ Set.Icc 0 (1/2) := by simpa using And.intro hy hy'.le
  refine ⟨(Channel.side u hi).1,(Channel.side u hi).2,(root_inverse w hy hy').1,
    (root_inverse w hy hy').2,fun t => ?_⟩
  have he := Channel.conservation h hp hs hc (u-t) y hy hy'.le
  dsimp only at he
  rw [← root_square w hy hy' hz,Complex.ofReal_sub,
    show (u:ℂ)-t+y*Complex.I = u+y*Complex.I-t by ring,
    show (u:ℂ)-t-y*Complex.I = u-y*Complex.I-t by ring] at he
  exact he

/-- The inverse exchange is a metric for the opposite order. -/
theorem lower_metric (h : C.Matches P) (hp : Phases C) (hs : C'.Matches S) (hc : Phases C')
    (hz : spectralGate S C' 0 = swapM) (u : ℝ) :
    Metric (Channel.row Q h hp) (Channel.row Q h hp) ((u:ℂ)-y*Complex.I) ((u:ℂ)+y*Complex.I)
      (rootInv S C' y) (rootOp S C' y) := by
  have hi : ((y:ℂ)*Complex.I).im ∈ Set.Icc 0 (1/2) := by simpa using And.intro hy hy'.le
  have hr := root_inverse (S:=S) w hy hy'
  refine ⟨(Channel.side u hi).2,(Channel.side u hi).1,hr.2,hr.1,fun t => ?_⟩
  have he := (upper_metric Q w hy hy' h hp hs hc hz u).preserve t
  have ht : Jet.Strip.inside ((u:ℂ)+y*Complex.I-t) ∧ Jet.Strip.inside ((u:ℂ)-y*Complex.I-t) := by
    have hh := Channel.side (u-t) hi
    rw [Complex.ofReal_sub,show (u:ℂ)-t+y*Complex.I = u+y*Complex.I-t by ring,
      show (u:ℂ)-t-y*Complex.I = u-y*Complex.I-t by ring] at hh
    exact hh
  have hf := Channel.reflected_product P hp ht.2 ht.1 (by simp [sub_eq_add_neg])
  set T := auxHom (ι × ι) (Fin d) ((rootOp S C' y)ᴴ * rootOp S C' y)
  set T' := auxHom (ι × ι) (Fin d) ((rootInv S C' y)ᴴ * rootInv S C' y)
  have hT : T * T' = 1 := by
    rw [← map_mul,(root_star (S:=S)).1,(root_star (S:=S)).2,Matrix.mul_assoc,
      ← Matrix.mul_assoc (rootOp S C' y) (rootInv S C' y),hr.1,Matrix.one_mul,hr.1,map_one]
  exact metric_reverse he hf hT

omit [NeZero d] [Nonempty ι] in
lemma exchange_parts : exchange S C' (2*(y*Complex.I)) =
      S.op (fun j => (signAt C' j : ℂ) * (weightAt C' y j : ℝ)) ∧
    exchangeInv S C' (2*(y*Complex.I)) =
      S.op (fun j => (signAt C' j : ℂ) * ((weightAt C' y j)⁻¹ : ℝ)) ∧
    exchange S C' (-(2*(y*Complex.I))) =
      S.op (fun j => (signAt C' j : ℂ) * ((weightAt C' y j)⁻¹ : ℝ)) ∧
    exchangeInv S C' (-(2*(y*Complex.I))) =
      S.op (fun j => (signAt C' j : ℂ) * (weightAt C' y j : ℝ)) := by
  have hs (j) : (signAt C' j : ℂ)⁻¹ = signAt C' j := by
    exact (eq_inv_of_mul_eq_one_left (by exact_mod_cast sign_square C' j)).symm
  have hv := raw_values w hy hy'
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg S.op (funext fun j => (hv j).1)
  · exact congrArg S.op (funext fun j => by rw [(hv j).1,mul_inv,hs,Complex.ofReal_inv])
  · exact congrArg S.op (funext fun j => (hv j).2.1)
  · exact congrArg S.op (funext fun j => by
      rw [(hv j).2.1,mul_inv,hs,Complex.ofReal_inv,inv_inv])

omit [NeZero d] in
/-- The overlap operator in the metric basis. -/
lemma exchanged_norm (M M' : Matrix ι ι ℂ) :
    (∀ z z' : ℂ, z - z' = 2*(y*Complex.I) →
      ‖rootOp S C' y * exchanged S C' M M' z z' * rootInv S C' y‖ ≤
        spread s (Fintype.card I') y * (‖M‖*‖M'‖)) ∧
    (∀ z z' : ℂ, z - z' = -(2*(y*Complex.I)) →
      ‖rootInv S C' y * exchanged S C' M M' z z' * rootOp S C' y‖ ≤
        spread s (Fintype.card I') y * (‖M‖*‖M'‖)) := by
  set b := spread s (Fintype.card I') y
  have hw := weight_bounds w hy hy'
  have hb₀ : 1 ≤ b := by
    refine one_le_pow₀ ?_
    have : 0 ≤ (s:ℝ)*(s+1)/(1-2*y) := div_nonneg (by positivity) (by linarith)
    linarith
  have hsign (j) : ‖(signAt C' j : ℂ)‖ = 1 := by
    have h := sign_square C' j
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_eq zero_le_one).mpr (mul_self_eq_one_iff.mp h)
  have hroot (j) : 0 < Real.sqrt (weightAt C' y j) ∧ Real.sqrt (weightAt C' y j) ≤ 1 ∧
      (Real.sqrt (weightAt C' y j))⁻¹ ≤ Real.sqrt b := by
    refine ⟨Real.sqrt_pos.mpr (hw j).1,Real.sqrt_le_one.mpr (hw j).2.1,?_⟩
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (hw j).2.2
  have hop : ‖rootOp S C' y‖ ≤ 1 := spectral_norm S zero_le_one fun j => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hroot j).1]; exact (hroot j).2.1
  have hinv : ‖rootInv S C' y‖ ≤ Real.sqrt b := spectral_norm S (Real.sqrt_nonneg _) fun j => by
    rw [← Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hroot j).1)]
    exact (hroot j).2.2
  have hM : ‖auxHom ι ι M‖ ≤ ‖M‖ := Kpz.Profile.Scatter.aux_norm_le M
  have hM' : ‖siteHom ι ι M'‖ ≤ ‖M'‖ := Kpz.Profile.Scatter.site_norm_le M'
  have hc (X₁ X₂ X₃ : Matrix (ι × ι) (ι × ι) ℂ) (b₁ b₂ b₃ : ℝ) (h₁ : ‖X₁‖ ≤ b₁) (h₂ : ‖X₂‖ ≤ b₂)
      (h₃ : ‖X₃‖ ≤ b₃) (h : b₁*b₂*b₃ = b) :
      ‖X₁ * auxHom ι ι M * X₂ * siteHom ι ι M' * X₃‖ ≤ b * (‖M‖*‖M'‖) := by
    have k₁ := (norm_nonneg _).trans h₁
    have k₂ := (norm_nonneg _).trans h₂
    have k₃ := (norm_nonneg _).trans h₃
    calc
      _ ≤ b₁ * ‖M‖ * b₂ * ‖M'‖ * b₃ := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ h₃ (norm_nonneg _) (by positivity))
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ hM' (norm_nonneg _) (by positivity))
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ h₂ (norm_nonneg _) (by positivity))
        exact (norm_mul_le _ _).trans (mul_le_mul h₁ hM (norm_nonneg _) k₁)
      _ = (b₁*b₂*b₃) * (‖M‖*‖M'‖) := by ring
      _ = _ := by rw [h]
  obtain ⟨e₁,e₂,e₃,e₄⟩ := exchange_parts (S:=S) w hy hy'
  have hq (j) : Real.sqrt (weightAt C' y j) * Real.sqrt (weightAt C' y j) = weightAt C' y j :=
    Real.mul_self_sqrt (hw j).1.le
  constructor <;> intro z z' hz
  · rw [exchanged,hz,e₁,e₂]
    have ha : ‖rootOp S C' y * S.op (fun j => (signAt C' j : ℂ) * ((weightAt C' y j)⁻¹ : ℝ))‖ ≤
        Real.sqrt b := by
      rw [rootOp,S.op_mul]
      refine spectral_norm S (Real.sqrt_nonneg _) fun j => ?_
      rw [norm_mul,norm_mul,hsign,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos (hroot j).1,abs_of_pos (inv_pos.mpr (hw j).1)]
      have : Real.sqrt (weightAt C' y j) * (weightAt C' y j)⁻¹ =
          (Real.sqrt (weightAt C' y j))⁻¹ := by
        have h₀ := (hroot j).1.ne'
        nth_rw 2 [← hq j]
        rw [_root_.mul_inv,← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
      rw [this]
      exact (hroot j).2.2
    have hm : ‖S.op (fun j => (signAt C' j : ℂ) * (weightAt C' y j : ℝ))‖ ≤ 1 :=
      spectral_norm S zero_le_one fun j => by
        rw [norm_mul,hsign,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw j).1]
        exact (hw j).2.1
    have := hc _ _ _ _ _ _ ha hm hinv
      (by rw [mul_one,Real.mul_self_sqrt (zero_le_one.trans hb₀)])
    simpa only [Matrix.mul_assoc] using this
  · rw [exchanged,hz,e₃,e₄]
    have ha : ‖rootInv S C' y * S.op (fun j => (signAt C' j : ℂ) * (weightAt C' y j : ℝ))‖ ≤ 1 := by
      rw [rootInv,S.op_mul]
      refine spectral_norm S zero_le_one fun j => ?_
      rw [norm_mul,norm_mul,hsign,one_mul,← Complex.ofReal_inv,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hroot j).1),abs_of_pos (hw j).1]
      have : (Real.sqrt (weightAt C' y j))⁻¹ * weightAt C' y j = Real.sqrt (weightAt C' y j) := by
        nth_rw 2 [← hq j]
        rw [← mul_assoc,inv_mul_cancel₀ (hroot j).1.ne',one_mul]
      rw [this]
      exact (hroot j).2.1
    have hm : ‖S.op (fun j => (signAt C' j : ℂ) * ((weightAt C' y j)⁻¹ : ℝ))‖ ≤ b :=
      spectral_norm S (zero_le_one.trans hb₀) fun j => by
        rw [norm_mul,hsign,one_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hw j).1)]
        exact (hw j).2.2
    have := hc _ _ _ _ _ _ ha hm hop (by rw [one_mul,mul_one])
    simpa only [Matrix.mul_assoc] using this

end

section
open scoped InnerProductSpace ComplexConjugate

variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : LaxFamily.Rep G ι}
  {J I J' I' : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I']
  {P : PairSpectrum A V J} {C : Coordinates J I}
  {S : PairSpectrum A A J'} {C' : Coordinates J' I'} {s : ℕ}

/-- The kernel of two transported spins of one row at conjugate rapidities. -/
theorem spin_bound (h : C.Matches P) (hp : Phases C) (e : C'.Matches S) (ep : Phases C')
    (hz : spectralGate S C' 0 = swapM) (hw : Wide C' s)
    (hr : Reflective (Channel.row Q h hp))
    (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) 1)
    {v w : Fin N → ℝ} (hv₀ : V.act v ≠ 0) (hw₀ : V.act w ≠ 0)
    {X : ℝ → g.PhysicalCut (cellSpin (V.act v) m)}
    {Y : ℝ → g.PhysicalCut (cellSpin (V.act w) m)}
    (hx : ∀ u, Realizes (cellGate (Channel.gate P C u) m) (A.act v) (X u))
    (hy : ∀ u, Realizes (cellGate (Channel.gate P C u) m) (A.act w) (Y u))
    (F : StripKernel (fun x y => ⟪(X x).transported,(Y y).transported⟫_ℂ))
    {z : ℂ} (hs : z ∈ strip) :
    ‖F.K (conj z) z‖ ≤ spread s (Fintype.card I') |z.im| * (‖A.act v‖*‖A.act w‖) := by
  have hzi : |z.im| < 1/2 := hs
  have hs' : conj z ∈ strip := by
    change |(conj z).im| < 1/2
    rwa [Complex.conj_im,abs_neg]
  have hk {L D : Matrix (ι × ι) (ι × ι) ℂ}
      (hm : Metric (Channel.row Q h hp) (Channel.row Q h hp) (conj z) z L D)
      (hb : ‖L * exchanged S C' (A.act v) (A.act w) (conj z) z * D‖ ≤
        spread s (Fintype.card I') |z.im| * (‖A.act v‖*‖A.act w‖)) :=
    kernel_bound hr hr hc (Observables.register (exchanged_field ep (A.act v) (A.act w)))
      (spin_limit h hp h hp e ep hn ha ha hv hc g hv₀ hw₀ hx hy) F hs' hs hm (fun n => by
        have he := (aux_norm (n:=edges n+1) (d:=d^m)
          (L * exchanged S C' (A.act v) (A.act w) (conj z) z * D)).trans hb
        rwa [map_mul,map_mul] at he)
  have hre := Complex.re_add_im z
  have hcz : conj z = (z.re:ℂ) - z.im*Complex.I := by
    apply Complex.ext <;> simp
  rcases le_total 0 z.im with h₀|h₀
  · rw [abs_of_nonneg h₀] at hzi hk ⊢
    have hm := lower_metric Q hw h₀ hzi h hp e ep hz z.re
    rw [hre,← hcz] at hm
    exact hk hm ((exchanged_norm (S:=S) hw h₀ hzi _ _).2 _ _ (by
      apply Complex.ext <;> simp; ring))
  · rw [abs_of_nonpos h₀] at hzi hk ⊢
    have hm := upper_metric Q hw (neg_nonneg.mpr h₀) hzi h hp e ep hz z.re
    have h₁ : (z.re:ℂ) + ((-z.im:ℝ):ℂ)*Complex.I = conj z := by rw [hcz]; push_cast; ring
    have h₂ : (z.re:ℂ) - ((-z.im:ℝ):ℂ)*Complex.I = z := by
      apply Complex.ext <;> simp
    rw [h₁,h₂] at hm
    exact hk hm ((exchanged_norm (S:=S) hw (neg_nonneg.mpr h₀) hzi _ _).1 _ _ (by
      apply Complex.ext <;> simp; ring))

end

end Kpz.ThermalPressure.Kernel
