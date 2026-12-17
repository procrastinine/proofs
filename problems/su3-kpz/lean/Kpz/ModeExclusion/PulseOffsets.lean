import Kpz.ModeExclusion.PulseRamp

/-!
# Opening the two averages over adjacent intervals
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

lemma cutMean_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℕ → E} {k : ℕ} (h : ∀ i < k, f i = g i) : cutMean k f = cutMean k g := by
  unfold cutMean
  rw [sum_congr rfl (fun i hi => h i (mem_range.mp hi))]

def shifted (A : Fin n → Hs d) (z : ℕ) : Fin n → Hs d := fun i => Sh z (A i)

lemma field_eq (A : Fin n → Hs d) (k : ℕ) (c : ℂ) :
    field k c A = c • cutMean k (shifted A) := by
  funext i
  simp only [field,spread,shifted,cutMean,Pi.smul_apply,Finset.sum_apply]

lemma edgePair_average (A B : Fin n → Hs d) (k m L : ℕ) (c e : ℂ) :
    edgePair k m L (field k c A) (field k e B) =
      cutMean k (fun z => cutMean k (fun q =>
        (c*e) • edgePair k m L (shifted A q) (shifted B z))) := by
  rw [field_eq,field_eq,LinearMap.map_smul₂,map_smul,smul_smul,map_cutMean,←cutMean_smul]
  apply cutMean_congr
  intro z _
  rw [cutMean_smul]
  exact congrArg ((c*e) • ·) (map_cutMean ((edgePair k m L).flip (shifted B z)) k (shifted A))

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {a b s t : ℕ}
  (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
  (G : Gate ι d) (H : Gate κ d)

def spins (S : Kpz.LaxFamily.Setting n d) (R : RectangleModule ι d a s) (G : Gate ι d) :=
  fun i => G.bn (R.action (S.V.T i)) 0

lemma planes_dot (S : Kpz.LaxFamily.Setting n d) (hu : Regular H.Trow)
    {z q k : ℕ} (hq : q < k) (i : ℤ) :
    dotAt k i (shifted (fun u => H.Trow (spins S R G u)) q) (shifted (spins S W H) z) =
      observe d (Sh (i+z) (planes S R W G H (k+z-q))) := by
  rw [dotAt_eq,planes,map_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [pair_shift (delayed_pair G H _ _ hu _)]
  simp only [shifted,spins,bn_translate G _ (-_),H.Trow_Sh,Sh_add]
  rw [show i-(k:ℤ)+q = i+z + -((k+z-q:ℕ):ℤ) by omega]

lemma planes_edge (S : Kpz.LaxFamily.Setting n d) (hu : Regular H.Trow)
    (hn : (n:ℂ) ≠ 0) {z q k : ℕ} (hq : q < k) (m L : ℕ) (r : ℝ) :
    ((n:ℂ)/r * (2*((n:ℂ)/r))) • edgePair k m L
      (shifted (fun u => H.Trow (spins S R G u)) q) (shifted (spins S W H) z) =
      ends m L (Sh z (((r^2:ℝ):ℂ)⁻¹ • planes S R W G H (k+z-q))) := by
  rw [edgePair_eq,map_smul,ends_smul,ends_eq,smul_smul,smul_smul]
  rw [show (n:ℂ)/r * (2*((n:ℂ)/r)) * (4*(n:ℂ)^2)⁻¹ =
      ((r^2:ℝ):ℂ)⁻¹ * (2:ℂ)⁻¹ by push_cast; field_simp; ring]
  congr 1
  refine cutMean_congr fun i _ => ?_
  rw [planes_dot R W G H S hu hq,planes_dot R W G H S hu hq,Sh_add,Sh_add]

end Kpz.ModeExclusion.Quantum
