import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- Yuanhongde Wang. Ordinary coefficients; the omitted coordinate is x. -/
namespace Sextic

abbrev Triple := ℕ × ℕ × ℕ
def weight : Triple → ℕ := fun (a,b,c) => a+b+c

def table : Triple → ℕ
  | (0,0,0) => 1228
  | (1,0,0) => 18750
  | (1,1,0) => 294154
  | (1,1,1) => 4479343
  | (2,0,0) => 46585
  | (2,1,0) => 640612
  | (2,1,1) => 10285805
  | (2,2,0) => 1144390
  | (2,2,1) => 19934548
  | (2,2,2) => 35461607
  | (3,0,0) => 21113
  | (3,1,0) => 243795
  | (3,1,1) => 2143831
  | (3,2,0) => 318053
  | (3,2,1) => 2038074
  | (3,3,0) => 32224
  | (4,0,0) => 3725
  | (4,1,0) => 32691
  | (4,1,1) => 126812
  | (4,2,0) => 17956
  | (5,0,0) => 303
  | (5,1,0) => 1374
  | (6,0,0) => 9
  | _ => 0

def coefficient : Triple → ℕ := fun (i,j,k) =>
  let lo := min i j
  let hi := max i j
  table (max k hi, max lo (min k hi), min lo k)

def indices (n : ℕ) : List Triple :=
  (List.range (n+1)).flatMap fun i =>
  (List.range (n+1-i)).flatMap fun j =>
  (List.range (n+1-i-j)).map fun k => (i,j,k)

theorem enumerates (n : ℕ) (s : Triple) : s ∈ indices n ↔ weight s ≤ n := by
  rcases s with ⟨i,j,k⟩
  simp [indices,weight]
  omega

def x0 : Triple := (0,0,0)
def ea : Triple := (1,0,0)
def eb : Triple := (0,1,0)
def ec : Triple := (0,0,1)

def value (p : Triple) : ℤ :=
  Int.ofNat ((6-weight p).factorial * p.1.factorial * p.2.1.factorial *
    p.2.2.factorial * coefficient p)

def H (s i j : Triple) : ℤ := value (s+i+j)
def G (s i j : Triple) : ℤ := H s x0 i * H s x0 j - H s x0 x0 * H s i j
def minor (s i j : Triple) : ℤ := G s ea ea * G s i j - G s ea i * G s ea j

-- Two successive scalar eliminations, without division.
def pivots (s : Triple) : Bool :=
  decide (0 < H s x0 x0 ∧ 0 < G s ea ea ∧ 0 < minor s eb eb ∧
    minor s eb ec ^ 2 < minor s eb eb * minor s ec ec)

set_option maxHeartbeats 5000000 in
theorem support (p : Triple) (hp : weight p ≤ 6) : 0 < coefficient p := by
  have h : (indices 6).all (fun t => decide (0 < coefficient t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p ((enumerates 6 p).mpr hp))

set_option maxHeartbeats 5000000 in
theorem pivotsOK (s : Triple) (hs : weight s ≤ 4) : pivots s = true := by
  have h : (indices 4).all pivots = true := by decide +kernel
  exact List.all_eq_true.mp h s ((enumerates 4 s).mpr hs)

def Q (a b c d e f u v w : ℝ) :=
  a*u^2 + b*v^2 + c*w^2 + 2*(d*u*v + e*u*w + f*v*w)

theorem twoPivots (a b c d e f u v w : ℝ)
    (ha : 0 < a) (hp : 0 < a*b-d*d)
    (hd : (a*f-d*e)^2 < (a*b-d*d)*(a*c-e*e))
    (nz : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : 0 < Q a b c d e f u v w := by
  let p := a*b-d*d
  let q := a*f-d*e
  let r := a*c-e*e
  have hp' : 0 < p := hp
  have det : 0 < p*r-q^2 := sub_pos.mpr hd
  have cert : p*a*Q a b c d e f u v w =
      p*(a*u+d*v+e*w)^2 + (p*v+q*w)^2 + (p*r-q^2)*w^2 := by
    unfold Q
    dsimp [p,q,r]
    ring
  apply pos_of_mul_pos_right _ (mul_pos hp' ha).le
  rw [cert]
  by_cases hw : w = 0
  · subst w
    by_cases hv : v = 0
    · subst v
      have hu : u ≠ 0 := by simpa using nz
      simp only [mul_zero,add_zero]
      positivity
    · simp only [mul_zero,add_zero]
      positivity
  · positivity

noncomputable def schur (s : Triple) :=
  Q (G s ea ea) (G s eb eb) (G s ec ec) (G s ea eb) (G s ea ec) (G s eb ec)

theorem negativePart (s : Triple) (hs : weight s ≤ 4) (u v w : ℝ)
    (nz : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : 0 < schur s u v w := by
  have h := pivotsOK s hs
  simp only [pivots, decide_eq_true_eq] at h
  unfold minor at h
  unfold schur
  apply twoPivots
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2.1
  · exact_mod_cast h.2.2.2
  · exact nz

noncomputable def linear (s : Triple) (t u v w : ℝ) :=
  (H s x0 x0 : ℝ)*t + H s x0 ea*u + H s x0 eb*v + H s x0 ec*w
noncomputable def form (s : Triple) (t u v w : ℝ) :=
  (H s x0 x0 : ℝ)*t^2 + 2*t*(H s x0 ea*u + H s x0 eb*v + H s x0 ec*w) +
  Q (H s ea ea) (H s eb eb) (H s ec ec) (H s ea eb) (H s ea ec) (H s eb ec) u v w

theorem factorization (s : Triple) (t u v w : ℝ) :
    (H s x0 x0 : ℝ)*form s t u v w =
      (linear s t u v w)^2 - schur s u v w := by
  unfold form linear schur Q G
  push_cast
  ring

theorem signatureTest (s : Triple) (hs : weight s ≤ 4) :
    0 < form s 1 0 0 0 ∧ ∀ t u v w : ℝ, linear s t u v w = 0 →
    (t ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) → form s t u v w < 0 := by
  have h := pivotsOK s hs
  simp only [pivots, decide_eq_true_eq] at h
  have hh : (0:ℝ) < H s x0 x0 := by exact_mod_cast h.1
  refine ⟨by simpa [form,Q] using hh, ?_⟩
  intro t u v w z nz
  have hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨rfl,rfl,rfl⟩
    have ht : t = 0 := by simpa [linear,hh.ne'] using z
    simp [ht] at nz
  apply neg_of_mul_neg_right _ hh.le
  rw [factorization,z]
  simpa using neg_neg_of_pos (negativePart s hs u v w hn)

-- A subcollection of the three pair-unions with constant multiplicity is trivial.
theorem indecomposable (i j k r : ℕ) (a : i ≤ 1) (_b : j ≤ 1) (_c : k ≤ 1)
    (h1 : i+j = r) (h2 : i+k = r) (h3 : j+k = r) :
    (i = 0 ∧ j = 0 ∧ k = 0 ∧ r = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1 ∧ r = 2) := by
  omega

abbrev Data := Triple → ℝ
noncomputable def witness : Data := fun s => coefficient s
noncomputable def gap (c : Data) :=
  c (2,2,2)^2 * c x0 - c (2,2,0)*c (2,0,2)*c (0,2,2)
noncomputable def L (c : Data) := (8*c (2,2,2))^2 * c x0
noncomputable def R (c : Data) := (4*c (2,2,0))*(4*c (2,0,2))*(4*c (0,2,2))

theorem scaling (c : Data) : L c - R c = 64 * gap c := by
  unfold L R gap
  ring

theorem arithmetic : gap witness = 45515674029048372 ∧
    L witness = 98831449677796311808 ∧ R witness = 95918446539937216000 := by
  norm_num [L,R,gap,x0,witness,coefficient,table,max_def,min_def]

theorem closedTest : IsClosed {c : Data | gap c ≤ 0} := by
  unfold gap
  apply isClosed_le <;> continuity

theorem exclusions {ι : Type*} (V : ι → Set Data)
    (cover : ∀ i, ∀ c ∈ V i, L c ≤ R c) :
    witness ∉ closure (⋃ i, V i) ∧ (∀ i, witness ∉ closure (V i)) ∧
    witness ∉ (⋃ i, V i) ∧ (∀ i, witness ∉ V i) := by
  have sub : ∀ i, V i ⊆ {c : Data | gap c ≤ 0} := by
    intro i c hc
    change gap c ≤ 0
    linarith only [cover i c hc, scaling c]
  have all := Set.iUnion_subset sub
  have bad : witness ∉ {c : Data | gap c ≤ 0} := by
    change ¬ gap witness ≤ 0
    rw [arithmetic.1]
    norm_num
  exact ⟨fun h => bad (closure_minimal all closedTest h),
    fun i h => bad (closure_minimal (sub i) closedTest h),
    fun h => bad (all h), fun i h => bad (sub i h)⟩

theorem growth (n : ℕ) (hn : n ≠ 0) :
    (103/100 : ℝ)^n < (L witness / R witness)^n := by
  rw [arithmetic.2.1, arithmetic.2.2]
  apply pow_lt_pow_left₀ _ _ hn <;> norm_num

#print axioms enumerates
#print axioms support
#print axioms pivotsOK
#print axioms twoPivots
#print axioms negativePart
#print axioms factorization
#print axioms signatureTest
#print axioms indecomposable
#print axioms scaling
#print axioms arithmetic
#print axioms closedTest
#print axioms exclusions
#print axioms growth
end Sextic
