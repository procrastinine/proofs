import Kpz.Profile.WaveSquareResample
import Kpz.Profile.WaveSquareReality
import Kpz.Profile.WaveUniformRotated

/-!
# Recentering an incoming product at a unitary argument

At the initial point the factors are unitary, so computing the
increment conjugates each line by the still unobserved tail. For a
fixed tail the first line remains Haar. Induction therefore replaces
the increment by an ordinary product of differences of the arguments.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.OrbitWord

variable {n m : ℕ} {ι : Type} {L : List ι} {i : ι}
  {a : ι → Fin m → ℂ} {b : ι → ℂ}

def run (L : List ι) (b : ι → ℂ) (p : ι → Plane (Fin n)) :=
  (L.map fun i => patch (p i).val (b i)).prod

def shift (a : ι → Fin m → ℂ) (b : ι → ℂ) (i : ι) (k : Fin m) := a i k - b i

def path (L : List ι) (a : ι → Fin m → ℂ) (p : ι → Plane (Fin n)) (k : Fin m) :=
  run L (fun i => a i k) p

def inc (L : List ι) (a : ι → Fin m → ℂ) (b : ι → ℂ) (p : ι → Plane (Fin n))
    (k : Fin m) := (run L b p)ᴴ * path L a p k

lemma continuous_patch (z : ℂ) :
    Continuous (fun P : Plane (Fin n) => patch P.val z) := by
  unfold patch
  fun_prop

lemma continuous_run : Continuous (run (n := n) L b) :=
  Word.passage_continuous (A := fun i P => patch P.val (b i))
    (fun _ => continuous_patch _) L

lemma local_run (p q : ι → Plane (Fin n)) (hp : ∀ i ∈ L, p i = q i) :
    run L b p = run L b q :=
  congrArg List.prod (List.map_congr_left fun i hi => by rw [hp i hi])

lemma unit (hb : ∀ i ∈ L, conj (b i) = -b i) {p : ι → Plane (Fin n)}
    (hp : ∀ i, IsLine (p i)) : (run L b p)ᴴ * run L b p = 1 := by
  induction L with
  | nil => simp [run]
  | cons i L ih =>
    change (patch _ _ * run L b p)ᴴ * (patch _ _ * run L b p) = _
    rw [conjTranspose_mul,Rail.patch_star,hb i (by simp),Matrix.mul_assoc,
      ← Matrix.mul_assoc (patch _ _),(hp i).patch_add,neg_add_cancel,
      show patch (p i).val 0 = 1 by simp [patch],Matrix.one_mul]
    exact ih fun j hj => hb j (List.mem_cons_of_mem _ hj)

variable [NeZero n] [Fintype ι]

def first (L : List ι) (i : ι) (a : ι → Fin m → ℂ) (b : ι → ℂ)
    (P : Plane (Fin n)) (p : ι → Plane (Fin n)) (k : Fin m) :=
  (patch P.val (b i) * run L b p)ᴴ * (patch P.val (a i k) * path L a p k)

def next (i : ι) (a : ι → Fin m → ℂ) (P : Plane (Fin n)) (Y : Fin m → SquareMatrix n)
    (k : Fin m) := patch P.val (a i k) * Y k

omit [Fintype ι] in
lemma rotate (hb : ∀ j ∈ i::L, conj (b j) = -b j) {p : ι → Plane (Fin n)}
    (hp : ∀ j, IsLine (p j)) :
    ∃ U : unitaryGroup (Fin n) ℂ, ∀ᵐ P ∂lineLaw n,
      first L i a b P p = next i (shift a b) (rotatePlane U P) (inc L a b p) := by
  have hu := unit (L := L) (b := b) (fun j hj => hb j (List.mem_cons_of_mem i hj)) hp
  let U : unitaryGroup (Fin n) ℂ := ⟨(run L b p)ᴴ,Matrix.mem_unitaryGroup_iff.mpr (by
      change _ * ((run L b p)ᴴ)ᴴ = _
      rwa [conjTranspose_conjTranspose])⟩
  refine ⟨U,?_⟩
  filter_upwards [lineLaw_line] with P hP
  funext k
  rw [next,patch_rotate]
  change _ = ((run L b p)ᴴ * patch P.val (a i k - b i) * ((run L b p)ᴴ)ᴴ) *
    ((run L b p)ᴴ * path L a p k)
  rw [first,conjTranspose_mul,Rail.patch_star,hb i (by simp),Matrix.mul_assoc,
    ← Matrix.mul_assoc (patch _ _),hP.patch_add,← sub_eq_neg_add,
    conjTranspose_conjTranspose,Matrix.mul_assoc _ (run L b p),← Matrix.mul_assoc (run L b p),
    mul_eq_one_comm.mp hu,Matrix.one_mul,Matrix.mul_assoc]

theorem left (hl : L.Nodup) (hb : ∀ j ∈ L, conj (b j) = -b j)
    (F : (Fin m → SquareMatrix n) → ℂ) (hc : Continuous F) :
    (∫ p, F (inc L a b p) ∂ArrayLaw n ι) =
      ∫ p, F (path L (shift a b) p) ∂ArrayLaw n ι := by
  have := plane_countable n
  induction L generalizing F with
  | nil =>
    apply integral_congr_ae
    filter_upwards with p
    apply congrArg F
    funext k
    simp [inc,path,run]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let c := shift a b
    let G := fun P p => F (first L i a b P p)
    let H := fun P p => F (next i c P (inc L a b p))
    let K := fun P p => F (next i c P (path L c p))
    have hG : Continuous (Function.uncurry G) := by
      refine hc.comp (continuous_pi fun k => ?_)
      exact (((continuous_patch _).comp continuous_fst).matrix_mul
        (continuous_run.comp continuous_snd)).matrix_conjTranspose.matrix_mul
        (((continuous_patch _).comp continuous_fst).matrix_mul
        (continuous_run.comp continuous_snd))
    have hH : Continuous (Function.uncurry H) := by
      refine hc.comp (continuous_pi fun k => ?_)
      exact ((continuous_patch _).comp continuous_fst).matrix_mul
        ((continuous_run.comp continuous_snd).matrix_conjTranspose.matrix_mul
          (continuous_run.comp continuous_snd))
    have hK : Continuous (Function.uncurry K) := by
      refine hc.comp (continuous_pi fun k => ?_)
      exact ((continuous_patch _).comp continuous_fst).matrix_mul
        (continuous_run.comp continuous_snd)
    have hG' (P p q) (hp : ∀ j ∈ L, p j = q j) : G P p = G P q := by
      unfold G first path
      simp_rw [local_run p q hp]
    have hK' (P p q) (hp : ∀ j ∈ L, p j = q j) : K P p = K P q := by
      unfold K next path
      simp_rw [local_run p q hp]
    have ht : ∀ᵐ p ∂ArrayLaw n ι, ∃ U : unitaryGroup (Fin n) ℂ,
        ∀ᵐ P ∂lineLaw n, G P p = H (rotatePlane U P) p := by
      filter_upwards [array_lines] with p hp
      obtain ⟨U,hU⟩ := rotate (a := a) hb hp
      exact ⟨U,hU.mono fun P hP => congrArg F hP⟩
    change (∫ p, G (p i) p ∂ArrayLaw n ι) = ∫ p, K (p i) p ∂ArrayLaw n ι
    rw [resample_rotated hi G H hG hH hG' ht,resample hi K hK hK',
      ← integral_integral_swap (Coherent.integrable_cont hK)]
    apply integral_congr_ae
    filter_upwards with P
    exact ih hl (fun j hj => hb j (List.mem_cons_of_mem _ hj)) (fun Y => F (next i c P Y))
      (hc.comp (continuous_pi fun k => continuous_const.matrix_mul (continuous_apply k)))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.OrbitWord
