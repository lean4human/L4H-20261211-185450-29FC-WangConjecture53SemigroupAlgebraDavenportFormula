import Mathlib

/-! Guoqing Wang, arXiv:2509.18724v1, Conjecture 5.3.
Definitions follow the fixed TrureTuring formalization of the conjecture. -/

/-- Index n denotes the positive multiple (n+1)a. -/
def WangSemigroupFormula.positiveMultiple {S : Type*} [Add S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => WangSemigroupFormula.positiveMultiple a n + a

/-- The subsemigroup of all positive multiples. -/
def WangSemigroupFormula.cyclic {S : Type*} [Add S] (a : S) : Set S :=
  Set.range (WangSemigroupFormula.positiveMultiple a)

/-- The source's cyclic idempotent specification. -/
def WangSemigroupFormula.IsCyclicIdempotent {S : Type*} [Add S] (a e : S) : Prop :=
  e ∈ WangSemigroupFormula.cyclic a ∧ e + e = e

/-- Choose the cyclic idempotent when it exists. In a finite semigroup it always exists. -/
noncomputable def WangSemigroupFormula.cyclicIdempotent {S : Type*} [Add S] (a : S) : S := by
  classical
  exact if h : ∃ e, WangSemigroupFormula.IsCyclicIdempotent a e then h.choose else a

/-- Being a group with an identity in the positive cyclic subsemigroup itself. -/
def WangSemigroupFormula.CyclicIsGroup {S : Type*} [Add S] (a : S) : Prop :=
  ∃ e ∈ WangSemigroupFormula.cyclic a, (∀ x ∈ WangSemigroupFormula.cyclic a, e + x = x) ∧
    ∀ x ∈ WangSemigroupFormula.cyclic a, ∃ y ∈ WangSemigroupFormula.cyclic a, x + y = e

/-- Least positive eventual shift of the positive multiples: the cyclic period. -/
noncomputable def WangSemigroupFormula.period {S : Type*} [Add S] (a : S) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ k, ∀ m, k ≤ m →
    WangSemigroupFormula.positiveMultiple a (m + n) = WangSemigroupFormula.positiveMultiple a m}

/-- LCM of cyclic periods. -/
noncomputable def WangSemigroupFormula.semigroupExponent (S : Type*) [Add S] [Finite S] : ℕ := by
  letI := Fintype.ofFinite S
  exact Finset.univ.lcm (WangSemigroupFormula.period (S := S))

/-- The paper defines splitting by the cardinality of the root set. -/
def WangSemigroupFormula.Splitting (S K : Type*) [Add S] [Finite S] [Field K] : Prop :=
  {z : K | z ^ WangSemigroupFormula.semigroupExponent S = 1}.encard = WangSemigroupFormula.semigroupExponent S

/-- The splitting field condition and the prime-characteristic alternative. -/
def WangSemigroupFormula.Admissible (S K : Type*) [Add S] [Finite S] [Field K] : Prop :=
  WangSemigroupFormula.Splitting S K ∨
    ∃ p k : ℕ, p.Prime ∧ CharP K p ∧ WangSemigroupFormula.semigroupExponent S = p ^ k

/-- The factor in the ordinary semigroup algebra, with one basis vector for each label. -/
noncomputable def WangSemigroupFormula.factor {S K : Type*} [AddCommSemigroup S] [Field K] (s : S) (a : K) :
    AddMonoidAlgebra K S :=
  AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single (WangSemigroupFormula.cyclicIdempotent s) a

/-- The recursion multiplies the factors at all occupied positions. It assigns zero
to the empty list so that only positive lengths can affect the supremum. -/
noncomputable def WangSemigroupFormula.factorProduct {S K : Type*} [AddCommSemigroup S] [Field K] :
    List S → (ℕ → K) → AddMonoidAlgebra K S
  | [], _ => 0
  | [s], c => WangSemigroupFormula.factor s (c 0)
  | s :: t :: l, c =>
      WangSemigroupFormula.factor s (c 0) *
        WangSemigroupFormula.factorProduct (t :: l) (fun i => c (i+1))

/-- Independently nonzero coefficients at exactly the positions of the sequence.
Only the values at occupied positions enter the product. -/
def WangSemigroupFormula.GoodSequence {S K : Type*} [AddCommSemigroup S] [Field K] (l : List S) : Prop :=
  ∀ c : ℕ → K, (∀ i, i < l.length → c i ≠ 0) → WangSemigroupFormula.factorProduct l c ≠ 0

/-- Supremum of admissible finite lengths in ENat. Infinity corresponds to
unbounded admissible finite lengths. -/
noncomputable def WangSemigroupFormula.algebraicD (S K : Type*) [AddCommSemigroup S] [Field K] : ℕ∞ :=
  ⨆ (l : List S) (_ : WangSemigroupFormula.GoodSequence (K := K) l), (l.length : ℕ∞)

/-- Principal ideal membership, with the element itself even without an identity. -/
def WangSemigroupFormula.Below {S : Type*} [Add S] (x a : S) : Prop := x = a ∨ ∃ c, x = a + c

/-- Green H is equality of principal ideals. -/
def WangSemigroupFormula.Green {S : Type*} [Add S] (a b : S) : Prop :=
  ∀ x, WangSemigroupFormula.Below x a ↔ WangSemigroupFormula.Below x b

private theorem WangSemigroupFormula.below_trans {S : Type*} [AddSemigroup S] {x a b : S}
    (h : WangSemigroupFormula.Below x a) (g : WangSemigroupFormula.Below a b) : WangSemigroupFormula.Below x b := by
  rcases h with rfl | ⟨c, rfl⟩
  · exact g
  · rcases g with rfl | ⟨d, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
    · exact Or.inr ⟨d+c, add_assoc _ _ _⟩

private theorem WangSemigroupFormula.green_add_right {S : Type*} [AddCommSemigroup S] {a b : S}
    (h : WangSemigroupFormula.Green a b) (c : S) : WangSemigroupFormula.Green (a+c) (b+c) := by
  have hab : WangSemigroupFormula.Below a b := (h a).mp (Or.inl rfl)
  have hba : WangSemigroupFormula.Below b a := (h b).mpr (Or.inl rfl)
  have step {x y : S} (hxy : WangSemigroupFormula.Below x y) : WangSemigroupFormula.Below (x+c) (y+c) := by
    rcases hxy with rfl | ⟨d, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨d, by ac_rfl⟩
  intro x
  exact ⟨fun hx => WangSemigroupFormula.below_trans hx (step hab),
    fun hx => WangSemigroupFormula.below_trans hx (step hba)⟩

/-- The Green congruence of equal principal ideals. -/
def WangSemigroupFormula.greenCon (S : Type*) [AddCommSemigroup S] : AddCon S where
  r := WangSemigroupFormula.Green
  iseqv := ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm,
    fun h g x => (h x).trans (g x)⟩
  add' := by
    intro a b c d hab hcd
    have h₁ := WangSemigroupFormula.green_add_right hab c
    have h₂ : WangSemigroupFormula.Green (b+c) (b+d) := by
      simpa only [add_comm] using WangSemigroupFormula.green_add_right hcd b
    simpa only [add_comm c b, add_comm d b] using
      (show WangSemigroupFormula.Green (a+c) (b+d) from fun x => (h₁ x).trans (h₂ x))

/-- A sequence sum with the source's empty-sum convention: the empty sequence
sums to an identity only when that identity already exists in the semigroup. -/
def WangSemigroupFormula.SequenceSum {S : Type*} [AddSemigroup S] : List S → S → Prop
  | [], a => ∀ x : S, a + x = x ∧ x + a = x
  | x :: l, a => l.foldl (· + ·) x = a

/-- Proper subsequences include the empty one. Enumerating unordered sequences
as lists preserves all submultisets and their sums in a commutative semigroup. -/
def WangSemigroupFormula.IrreducibleAt {S : Type*} [AddSemigroup S] (l : List S) (a : S) : Prop :=
  WangSemigroupFormula.SequenceSum l a ∧
    ∀ u, u.Sublist l → u.length < l.length → ¬ WangSemigroupFormula.SequenceSum u a

/-- Relative Davenport invariant: supremum of irreducible lengths at the given sum. -/
noncomputable def WangSemigroupFormula.relativeD {S : Type*} [AddSemigroup S] (a : S) : ℕ∞ :=
  ⨆ (l : List S) (_ : WangSemigroupFormula.IrreducibleAt l a), (l.length : ℕ∞)

/-- The H-class as a subtype of the actual carrier. -/
def WangSemigroupFormula.HClass {S : Type*} [Add S] (a : S) := {x : S // WangSemigroupFormula.Green x a}

/-- Translations on H_a realized by elements of S. Equal functions are identified.
The carrier can be empty. -/
def WangSemigroupFormula.Gamma {S : Type*} [Add S] (a : S) :=
  {f : WangSemigroupFormula.HClass a → WangSemigroupFormula.HClass a // ∃ c : S, ∀ x, (f x).val = c + x.val}

instance WangSemigroupFormula.gammaAdd {S : Type*} [AddCommSemigroup S] (a : S) : Add (WangSemigroupFormula.Gamma a) where
  add f g := ⟨f.val ∘ g.val, by
    rcases f.property with ⟨c, hc⟩
    rcases g.property with ⟨d, hd⟩
    exact ⟨c+d, fun x => by simp only [Function.comp_apply, hc, hd, add_assoc]⟩⟩

instance WangSemigroupFormula.gammaAddCommSemigroup {S : Type*} [AddCommSemigroup S] (a : S) :
    AddCommSemigroup (WangSemigroupFormula.Gamma a) where
  add_assoc f g h := by apply Subtype.ext; rfl
  add_comm f g := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rcases f.property with ⟨c, hc⟩
    rcases g.property with ⟨d, hd⟩
    change (f.val (g.val x)).val = (g.val (f.val x)).val
    rw [hc, hd, hd, hc]
    ac_rfl

/-- Epsilon is zero precisely when the positive cyclic subsemigroup is a group. -/
noncomputable def WangSemigroupFormula.epsilon {S : Type*} [Add S] (a : S) : ℕ∞ := by
  classical
  exact if WangSemigroupFormula.CyclicIsGroup a then 0 else 1

/-- The exact source right side, with the actual quotient and translation semigroup. -/
noncomputable def WangSemigroupFormula.rightSide (S K : Type*) [AddCommSemigroup S] [Field K] : ℕ∞ :=
  ⨆ a : S,
    WangSemigroupFormula.epsilon a *
        WangSemigroupFormula.relativeD ((WangSemigroupFormula.greenCon S).toQuotient a) +
      WangSemigroupFormula.algebraicD (WangSemigroupFormula.Gamma a) K

/-- The universal equality from Conjecture 5.3. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type) [AddCommSemigroup S] [Finite S] (K : Type) [Field K],
    WangSemigroupFormula.Admissible S K →
      WangSemigroupFormula.algebraicD S K = WangSemigroupFormula.rightSide S K
