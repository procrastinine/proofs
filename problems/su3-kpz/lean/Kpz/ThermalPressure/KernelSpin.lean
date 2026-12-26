import Kpz.ThermalPressure.KernelPair
import Kpz.ThermalDefect.ChannelPair

/-!
# Holomorphic kernels of transported spins

The overlap of two transported spins is the expectation of a register
operator, which contains the exchange of the two registers. The exchange
depends on the difference of the rapidities. Its poles and zeros have
imaginary part at least one, so they do not meet the bistrip.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace

namespace Kpz.ThermalPressure.Kernel

def wide : Set ℂ := {z | |z.im| < 1}

lemma wide_sub {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) : w - z ∈ wide := by
  have h₁ := abs_lt.mp (show |w.im| < 1/2 from hw)
  have h₂ := abs_lt.mp (show |z.im| < 1/2 from hz)
  change |(w-z).im| < 1
  rw [Complex.sub_im,abs_lt]
  constructor <;> linarith

lemma wide_nonzero {z : ℂ} (hz : z ∈ wide) {k : ℤ} (hk : 2 ≤ k) :
    z - tip*k ≠ 0 ∧ z + tip*k ≠ 0 := by
  have he : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hl,hr⟩ := abs_lt.mp (show |z.im| < 1 from hz)
  constructor <;> intro h <;> have him := congrArg Complex.im h <;>
    simp [tip] at him <;> linarith

section
variable {J I : Type*} [Fintype J] [Fintype I] {C : Coordinates J I}

lemma wide_phase {z : ℂ} (hz : z ∈ wide) {k : ℤ} (hk : 2 ≤ k) :
    rationalPhase (-(k:ℝ)) z ≠ 0 ∧ AnalyticAt ℂ (rationalPhase (-(k:ℝ))) z := by
  obtain ⟨hl,hr⟩ := wide_nonzero hz hk
  rw [phase_negative]
  have h₁ : AnalyticAt ℂ (fun w => w-tip*k) z := analyticAt_id.sub analyticAt_const
  have h₂ : AnalyticAt ℂ (fun w => w+tip*k) z := analyticAt_id.add analyticAt_const
  exact ⟨div_ne_zero hl hr,h₁.div h₂ hr⟩

omit [Fintype J] in
lemma wide_label (h : Phases C) {z : ℂ} (hz : z ∈ wide) (j : J) :
    rawComplex C z j ≠ 0 ∧ AnalyticAt ℂ (fun w => rawComplex C w j) z := by
  have hp (i : I) (n : ℕ) (hn : n ∈ range (C.pos j i)) :
      rationalPhase (C.diff i n) z ≠ 0 ∧ AnalyticAt ℂ (rationalPhase (C.diff i n)) z := by
    obtain ⟨k,hk,he⟩ := h j i n (mem_range.mp hn)
    rw [he]
    exact wide_phase hz hk
  unfold rawComplex
  exact ⟨prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun n hn => (hp i n hn).1,
    Finset.analyticAt_fun_prod _ fun i _ => Finset.analyticAt_fun_prod _ fun n hn => (hp i n hn).2⟩

variable {N : ℕ} {G : LieAlg N} {α γ : Type} [Fintype α] [DecidableEq α]
  [Fintype γ] [DecidableEq γ] {A : LaxFamily.Rep G α} {B : LaxFamily.Rep G γ}
  (E : PairSpectrum A B J)

/-- The exchange of two registers and its inverse at a complex difference. -/
def exchange (C : Coordinates J I) (z : ℂ) := E.op (rawComplex C z)
def exchangeInv (C : Coordinates J I) (z : ℂ) := E.op (fun j => (rawComplex C z j)⁻¹)

lemma exchange_differentiable (h : Phases C) : DifferentiableOn ℂ (exchange E C) wide ∧
    DifferentiableOn ℂ (exchangeInv E C) wide := by
  constructor <;> intro z hz <;> refine DifferentiableAt.differentiableWithinAt ?_
  · unfold exchange PairSpectrum.op
    exact DifferentiableAt.fun_sum fun j _ => (wide_label h hz j).2.differentiableAt.smul_const _
  · unfold exchangeInv PairSpectrum.op
    exact DifferentiableAt.fun_sum fun j _ =>
      ((wide_label h hz j).2.inv (wide_label h hz j).1).differentiableAt.smul_const _

lemma exchange_star (C : Coordinates J I) (u : ℝ) :
    exchangeInv E C u = (E.op (C.raw u))ᴴ := by
  rw [exchangeInv,E.op_star]
  congr 1
  funext j
  exact (eq_inv_of_mul_eq_one_left (Channel.unit C u j)).symm

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma StripField.difference {f : ℂ → E} (h : DifferentiableOn ℂ f wide) :
    StripField (fun w z => f (w-z)) :=
  ⟨fun _ hz => h.comp (differentiableOn_id.sub_const _) fun _ hw => wide_sub hw hz,
    fun _ hw => h.comp (differentiableOn_id.const_sub _) fun _ hz => wide_sub hw hz,
    h.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn
      fun _ hp => wide_sub hp.1 hp.2⟩

end

variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {A : LaxFamily.Rep G ι} {B : LaxFamily.Rep G κ}
  {J I J' I' K L : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I']
  [Fintype K] [Fintype L]
  {P : PairSpectrum A V J} {C : Coordinates J I}
  {P' : PairSpectrum B V J'} {C' : Coordinates J' I'}
  {E : PairSpectrum A B K} {D : Coordinates K L}

/-- The register operator whose expectation is the overlap of two spins. -/
def exchanged (E : PairSpectrum A B K) (D : Coordinates K L) (M : Matrix ι ι ℂ)
    (N : Matrix κ κ ℂ) (w z : ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  exchangeInv E D (w-z) * auxHom ι κ M * exchange E D (w-z) * siteHom ι κ N

omit [Nonempty ι] [Nonempty κ] in
lemma exchanged_field (ep : Phases D) (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) :
    StripField (exchanged E D M N) :=
  (((StripField.difference (exchange_differentiable E ep).2).mul (StripField.const _)).mul
    (StripField.difference (exchange_differentiable E ep).1)).mul (StripField.const _)

lemma spin_limit (h : C.Matches P) (hp : Phases C)
    (h' : C'.Matches P') (hp' : Phases C') (e : D.Matches E) (ep : Phases D)
    (hn : 0 < N) (ha : 0 < A.cT) (hb : 0 < B.cT) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) 1)
    {v w : Fin N → ℝ} (hv₀ : V.act v ≠ 0) (hw₀ : V.act w ≠ 0)
    {X : ℝ → g.PhysicalCut (cellSpin (V.act v) m)}
    {Y : ℝ → g.PhysicalCut (cellSpin (V.act w) m)}
    (hx : ∀ u, Realizes (cellGate (Channel.gate P C u) m) (A.act v) (X u))
    (hy : ∀ u, Realizes (cellGate (Channel.gate P' C' u) m) (B.act w) (Y u)) (x y : ℝ) :
    Tendsto (fun n => gibbs
      ((pairTrain (Channel.row Q h hp) (Channel.row Q h' hp') hc x y).centre n) 1
      (auxHom (ι × κ) _ (exchanged E D (A.act v) (B.act w) x y))) atTop
      (𝓝 ⟪(X x).transported,(Y y).transported⟫_ℂ) := by
  have hh := Channel.pair h hp h' hp' e ep hn ha hb hv hc g hv₀ hw₀ x y (hx x) (hy y)
    (pairTrain (Channel.row Q h hp) (Channel.row Q h' hp') hc x y)
  refine hh.congr fun n => ?_
  have he : exchanged E D (A.act v) (B.act w) x y =
      turnBy (E.op (D.raw (x-y)))ᴴ (auxHom ι κ (A.act v)) * siteHom ι κ (B.act w) := by
    rw [exchanged,← Complex.ofReal_sub,exchange_star,exchange,raw_real,turnBy,
      conjTranspose_conjTranspose]
  rw [he]
  rfl

theorem spin_kernel (h : C.Matches P) (hp : Phases C)
    (h' : C'.Matches P') (hp' : Phases C') (e : D.Matches E) (ep : Phases D)
    (hr : Reflective (Channel.row Q h hp)) (hs : Reflective (Channel.row Q h' hp'))
    (hn : 0 < N) (ha : 0 < A.cT) (hb : 0 < B.cT) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) 1)
    {v w : Fin N → ℝ} (hv₀ : V.act v ≠ 0) (hw₀ : V.act w ≠ 0)
    {X : ℝ → g.PhysicalCut (cellSpin (V.act v) m)}
    {Y : ℝ → g.PhysicalCut (cellSpin (V.act w) m)}
    (hx : ∀ u, Realizes (cellGate (Channel.gate P C u) m) (A.act v) (X u))
    (hy : ∀ u, Realizes (cellGate (Channel.gate P' C' u) m) (B.act w) (Y u)) :
    ∃ F : StripKernel (fun x y => ⟪(X x).transported,(Y y).transported⟫_ℂ),
      ∀ w' ∈ strip, ∀ z ∈ strip, Tendsto (fun n =>
        raw (Q.cellEnergy hc) 1
          ((pairField (Channel.row Q h hp) (Channel.row Q h' hp') m c).energy
            (Q.cellEnergy hc) n w' z)
          (auxHom (ι × κ) _ (exchanged E D (A.act v) (B.act w) w' z)) /
          (ratio (Channel.row Q h hp) hc w' * ratio (Channel.row Q h' hp') hc z))
        atTop (𝓝 (F.K w' z)) := by
  exact pair_kernel (Channel.row Q h hp) (Channel.row Q h' hp') hc hr hs
    (Observables.register (exchanged_field ep (A.act v) (B.act w)))
    (spin_limit h hp h' hp' e ep hn ha hb hv hc g hv₀ hw₀ hx hy)

end Kpz.ThermalPressure.Kernel
