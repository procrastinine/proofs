import Kpz.Fluctuation.FieldWave

/-!
# Interval charges as derivatives of characters

The fourth moment bound on a block controls the linearization
uniformly in the lattice scale. After taking the fluctuation limit
the difference quotients converge in L².
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

def linearField (ht : trace q = 0) : Space d := (strong_field hb hL ht).vec

namespace Pulse

def linear (p : Pulse d L) : Space d :=
  linearField hb ⟨p.length,p.scales⟩ (trace_zero p.centered)

lemma difference_bound (p : Pulse d L) {B : ℝ} (hB : ∀ᶠ N in atTop, scale p.M N ≤ B)
    {t : ℝ} (ht : 0 < t) :
    ‖linear hb p - ((t:ℂ)*Complex.I)⁻¹ •
      (realize d (spinTest hb hL p t) - unitVec d)‖ ≤ t*B*momentBound p.q := by
  let hx := strong_field hb (L:=p.M) ⟨_,p.scales⟩ (trace_zero p.centered)
  let hy := ((istest (spinTest hb hL p t)).strong.sub test_one.strong).smul
    ((t:ℂ)*Complex.I)⁻¹
  have hd := hx.vec_distance hy
  rw [show hy.vec = ((t:ℂ)*Complex.I)⁻¹ • (realize d (spinTest hb hL p t) - unitVec d)
    from by
      have hz := (istest (spinTest hb hL p t)).strong
      exact ((hz.sub test_one.strong).vec_smul _).trans
        (congrArg (fun v : Space d => ((t:ℂ)*Complex.I)⁻¹ • v) (hz.vec_sub test_one.strong))] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [hB] with N hn
  change ‖field p.q b p.M N - ((t:ℂ)*Complex.I)⁻¹ •
    ((spinTest hb hL p t).val N - Kpz.Setting.one)‖ ≤ _
  rw [field,← block_embedding (b N) (p.fits N),spinTest_val,
    ← Kpz.TraceState.setting_emb_one (b N) (L N),← emb_sub,← emb_smul,← emb_smul,
    ← emb_sub,norm_emb]
  exact (linear_size _ p.herm p.centered ht N).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn ht.le) (Real.sqrt_nonneg _))

theorem slope (p : Pulse d L) :
    Tendsto (fun n : ℕ => (n:ℂ) •
      (realize d (spinTest hb hL p (1/n)) - unitVec d)) atTop (𝓝 (Complex.I • linear hb p)) := by
  obtain ⟨B,_,hB⟩ := Sized.bounded (L:=p.M) ⟨_,p.scales⟩
  have ht : Tendsto (fun n : ℕ => (1/(n:ℝ))*B*momentBound p.q) atTop (𝓝 0) := by
    simpa only [one_div,zero_mul,Pi.inv_apply] using
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul_const B).mul_const
        (momentBound p.q))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : Complex.I * ((((1/(n:ℝ)):ℝ):ℂ)*Complex.I)⁻¹ = n := by
    push_cast
    field_simp
  have h := difference_bound hb hL p hB (show 0 < (1/(n:ℝ)) by positivity)
  rw [dist_comm,dist_eq_norm,← he,← smul_smul,← smul_sub,norm_smul,Complex.norm_I,one_mul]
  exact h

end Pulse

end Kpz.Fluctuation
