import Kpz.Fluctuation.Convergence
import Kpz.TraceState.BlockCLT

/-!
# Changing the window of a spin measurement

Any two measurements with converging rescaled endpoints fit in a
common interval with the same property. Enlarging the interval
expresses a prefix as the difference of two new prefixes. Their
exponentials commute because the spin direction is unchanged.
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

variable {m o : ℕ} {b c : ℕ → ℤ}

lemma pad_exp (h : o+k ≤ n) (b : ℤ) (H : ChainOp d k) (t : ℝ) :
    padL d b n o k (expI H t) = expI (padL d b n o k H) t := by
  let f := (padStar (d:=d) h b).toAlgHom
  have hm (A : ChainOp d k) := NormedSpace.map_exp_of_mem_ball (𝕂:=ℂ) f
    f.toLinearMap.continuous_of_finiteDimensional A
    ((NormedSpace.expSeries_radius_eq_top ℂ (ChainOp d k)).symm ▸ edist_lt_top _ _)
  change f (expI H t) = expI (f H) t
  simp only [expI,← Complex.coe_smul,hm,map_smul]

lemma pad_prefix (h : o+k ≤ n) (b : ℤ) (e : m ≤ k) (q : Mat (Fin d)) :
    padL d b n o k (spinSum e q) =
      spinSum (show o+m ≤ n by omega) q - spinSum (show o ≤ n by omega) q := by
  rw [spinSum,spinSum,Fin.sum_univ_add,spinSum,map_sum]
  erw [add_sub_cancel_left]
  exact sum_congr rfl fun i _ => padL_loc h b _ _ rfl q

omit [NeZero d] in
lemma commute_prefix (e : k ≤ n) (f : m ≤ n) (q : Mat (Fin d)) :
    Commute (spinSum e q) (spinSum f q) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  by_cases h : Fin.castLE e i = Fin.castLE f j
  · rw [h]; exact Commute.refl _
  exact loc_comm h _ _

lemma pad_wave (h : o+k ≤ n) (b : ℤ) (e : m ≤ k) (q : Mat (Fin d)) (t : ℝ) :
    padL d b n o k (wave e q t) =
      wave (show o+m ≤ n by omega) q t * wave (show o ≤ n by omega) q (-t) := by
  rw [wave,pad_exp h,pad_prefix h,sub_eq_add_neg,
    Kpz.TraceState.expI_add_matrix (commute_prefix _ _ _).neg_right,Kpz.Singlet.expI_neg_matrix]
  rfl

lemma Basic.include_window {M : ℕ → ℕ} {F : Window d L} (hF : Basic F)
    (b : ℕ → ℤ) (h : ∀ N, M N + L N ≤ R N) (hM : Sized M) :
    Basic (L:=R) (fun N => padL d (b N) (R N) (M N) (L N) (F N)) := by
  induction hF with
  | one => simp only [pad_identity (h _)]; exact .one
  | spin e he hq h₀ t =>
    simp only [pad_wave (h _),← neg_div]
    exact (Basic.spin _ (hM.add he) hq h₀ t).mul (Basic.spin _ hM hq h₀ (-t))
  | smul c _ ih => simp only [map_smul]; exact ih.smul c
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | mul _ _ ih ik => simp only [padL_mul (h _)]; exact ih.mul ik
  | adj _ ih => simp only [pad_adjoint]; exact ih.adj

lemma Located.minimum (hb : Located b) (hc : Located c) : Located (fun N => min (b N) (c N)) := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨y,hy⟩ := hc
  refine ⟨min x y,(hx.min hy).congr fun N => ?_⟩
  rw [position,position,position,Int.cast_min,min_div_div_right (sq_nonneg _)]

lemma Located.offset (hb : Located b) (hc : Located c) (h : ∀ N, b N ≤ c N) :
    Sized (fun N => (c N-b N).toNat) := by
  obtain ⟨x,hx⟩ := hc.sub hb
  exact ⟨x,hx.congr fun N => by
    rw [position,scale,← Int.cast_natCast (R:=ℝ) (c N-b N).toNat,Int.toNat_of_nonneg (sub_nonneg.mpr (h N))]⟩

lemma expand_window {F : Window d L} (hF : Basic F) (hb : Located b) (hc : Located c)
    (h : ∀ N, b N ≤ c N) (hR : ∀ N, (c N-b N).toNat + L N ≤ R N) :
    ∃ X : Window d R, Basic X ∧ ∀ N, emb (b N) (R N) (X N) = emb (c N) (L N) (F N) := by
  refine ⟨_,hF.include_window b hR (hb.offset hc h),fun N => ?_⟩
  rw [emb_padL (hR N),Int.toNat_of_nonneg (sub_nonneg.mpr (h N)),add_sub_cancel]

lemma common_window {F : Window d L} {Z : Window d R}
    (hb : Located b) (hL : Sized L) (hF : Basic F) (hc : Located c) (hR : Sized R) (hZ : Basic Z) :
    ∃ (a : ℕ → ℤ) (K : ℕ → ℕ) (X Y : Window d K),
      Located a ∧ Sized K ∧ Basic X ∧ Basic Y ∧
      (∀ N, emb (a N) (K N) (X N) = emb (b N) (L N) (F N)) ∧
      (∀ N, emb (a N) (K N) (Y N) = emb (c N) (R N) (Z N)) := by
  let a := fun N => min (b N) (c N)
  have ha : Located a := hb.minimum hc
  have h₁ (N : ℕ) : a N ≤ b N := min_le_left _ _
  have h₂ (N : ℕ) : a N ≤ c N := min_le_right _ _
  let K := fun N => ((b N-a N).toNat+L N)+((c N-a N).toNat+R N)
  have hK : Sized K := ((ha.offset hb h₁).add hL).add ((ha.offset hc h₂).add hR)
  obtain ⟨X,hX,hX'⟩ := expand_window (R:=K) hF ha hb h₁ (fun _ => Nat.le_add_right _ _)
  obtain ⟨Y,hY,hY'⟩ := expand_window (R:=K) hZ ha hc h₂ (fun _ => Nat.le_add_left _ _)
  exact ⟨a,K,X,Y,ha,hK,hX,hY,hX',hY'⟩


end Kpz.Fluctuation
