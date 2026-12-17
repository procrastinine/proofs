import Kpz.YangianRange.Ends

/-!
# A trace test for a local divergence of any range

A traceless density is a difference of translates precisely when
the squared trace norm of its sum has zero lower limit per site.
The criterion is unchanged by fixed corrections at either end of
the open chain. If the test fails, the square grows at least linearly
at every sufficiently large length.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A T : Obs d (m+1)} {Y : ∀ L, Obs d L}

lemma left_orthogonal (ht : (siteMU (0:Fin (m+1))).ptr T = 0)
    (hi : o + (m+1) ≤ L) (hj : o < r) :
    ntr ((padL d 0 L o (m+1) T)ᴴ * padL d 0 L r (m+1) T) = 0 := by
  let i : Fin L := ⟨o,by omega⟩
  refine ntr_orth (j:=i) ?_ ((pad_after T) _ hj)
  rw [ptr_pad hi (0:Fin (m+1)) _ rfl,ht,map_zero]

theorem translate_ms (ht : (siteMU (0:Fin (m+1))).ptr T = 0) (L : ℕ) :
    ms (interval T L) = ((L-m:ℕ):ℝ) * ms T := by
  rw [interval,ms_sum]
  · rw [sum_congr rfl (g:=fun _ => ms T) (fun i hi => ms_pad
      (by have := mem_range.mp hi; omega) _),sum_const,card_range,nsmul_eq_mul]
  intro i hi j hj hij
  have := mem_range.mp hi
  have := mem_range.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact left_orthogonal ht (by omega) h
  rw [← conjTranspose_conjTranspose (padL d 0 L j (m+1) T),← conjTranspose_mul,
    ntr_conjTranspose,left_orthogonal ht (by omega) h,star_zero]

theorem linear_growth (ht : (siteMU (0:Fin (m+1))).ptr T = 0)
    (he : Ends (fun L => Y L - interval T L)) (hn : T ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop, a * (L:ℝ) ≤ ms (Y L) := by
  obtain ⟨C,hC⟩ := he.eventually_fixed
  have hp := ms_pos hn
  refine ⟨ms T / 4,by positivity,?_⟩
  have hg : Tendsto (fun L : ℕ => (L:ℝ) * ms T) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hp
  filter_upwards [hC,eventually_ge_atTop m,
    hg.eventually (eventually_ge_atTop (2*(m:ℝ)*ms T + 4*C))] with L hl hm hL
  have h := ms_sub_le (Y L) (Y L - interval T L)
  rw [sub_sub_cancel,translate_ms ht,Nat.cast_sub hm,hl] at h
  linarith

def Difference (A : Obs d (m+1)) : Prop := ∃ B, ntr B = 0 ∧ A = coboundary d m B

lemma Difference.ends (ha : Difference A) : Ends (interval A) := by
  obtain ⟨B,_,rfl⟩ := ha
  exact coboundary_ends B

lemma normalized_ends (he : Ends (fun L => Y L - interval A L)) (B : Obs d m) :
    Ends (fun L => Y L - interval (A - coboundary d m B) L) := by
  apply (he.add (coboundary_ends B)).congr
  exact Eventually.of_forall fun L => by rw [interval_sub]; abel

theorem failure_growth (ha : ntr A = 0)
    (he : Ends (fun L => Y L - interval A L)) (hn : ¬ Difference A) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop, a * (L:ℝ) ≤ ms (Y L) := by
  obtain ⟨B,hb,ht⟩ := normalize A ha
  exact linear_growth ht (normalized_ends he B) fun e => hn ⟨B,hb,sub_eq_zero.mp e⟩

theorem small_iff_difference (ha : ntr A = 0) (he : Ends (fun L => Y L - interval A L)) :
    Small (fun L => ms (Y L)) ↔ Difference A := by
  constructor
  · intro hs
    by_contra hn
    obtain ⟨a,hp,h⟩ := failure_growth ha he hn
    exact hp.not_ge (hs.not_linear h)
  intro hd
  exact ((he.add hd.ends).congr (Z:=Y) (Eventually.of_forall fun L =>
    sub_add_cancel (Y L) (interval A L))).small

theorem interval_test (ha : ntr A = 0) :
    Small (fun L => ms (interval A L)) ↔ Difference A :=
  small_iff_difference ha (Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm))

theorem small_iff_ends (ha : ntr A = 0) (he : Ends (fun L => Y L - interval A L)) :
    Small (fun L => ms (Y L)) ↔ Ends Y := by
  refine ⟨fun h => ?_,Ends.small⟩
  exact (he.add ((small_iff_difference ha he).mp h).ends).congr
    (Eventually.of_forall fun L => sub_add_cancel (Y L) (interval A L))

end Kpz.Yangian.Range
