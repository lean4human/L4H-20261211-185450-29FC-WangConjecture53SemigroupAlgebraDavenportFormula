-- trureturing-ref: bda2acaaabf47b40931c5d74ee54970ff96f9d8f
import Target
import D5.S0.Certificates.Algebra.WangConjecture53Refutation

open D5.S0.Certificates.Algebra.WangConjecture53Refutation

private theorem positive_bridge {S : Type*} [Add S] (a : S) (n : ℕ) :
    WangSemigroupFormula.positiveMultiple a n = positiveMultiple a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [WangSemigroupFormula.positiveMultiple, positiveMultiple, ih]

private theorem cyclic_bridge {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.cyclic a = cyclic a := by
  unfold WangSemigroupFormula.cyclic cyclic
  exact congrArg Set.range (funext fun n => positive_bridge a n)

private theorem idempotent_bridge {S : Type*} [Add S] (a e : S) :
    WangSemigroupFormula.IsCyclicIdempotent a e ↔ IsCyclicIdempotent a e := by
  simp only [WangSemigroupFormula.IsCyclicIdempotent, IsCyclicIdempotent, cyclic_bridge]

private theorem choice_bridge {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.cyclicIdempotent a = cyclicIdempotent a := by
  have hp : WangSemigroupFormula.IsCyclicIdempotent a = IsCyclicIdempotent a := by
    funext e
    exact propext (idempotent_bridge a e)
  unfold WangSemigroupFormula.cyclicIdempotent cyclicIdempotent
  rw [hp]

private theorem group_bridge {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.CyclicIsGroup a ↔ CyclicIsGroup a := by
  simp only [WangSemigroupFormula.CyclicIsGroup, CyclicIsGroup, cyclic_bridge]

private theorem period_bridge {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.period a = period a := by
  unfold WangSemigroupFormula.period period
  simp only [positive_bridge]

private theorem exponent_bridge (S : Type*) [Add S] [Finite S] :
    WangSemigroupFormula.semigroupExponent S = semigroupExponent S := by
  letI := Fintype.ofFinite S
  change (Finset.univ : Finset S).lcm WangSemigroupFormula.period =
    (Finset.univ : Finset S).lcm period
  congr 1
  funext a
  exact period_bridge a

private theorem admissible_bridge (S K : Type*) [Add S] [Finite S] [Field K] :
    WangSemigroupFormula.Admissible S K ↔ Admissible S K := by
  simp only [WangSemigroupFormula.Admissible, Admissible,
    WangSemigroupFormula.Splitting, Splitting, exponent_bridge]

private theorem factor_bridge {S K : Type*} [AddCommSemigroup S] [Field K]
    (s : S) (a : K) : WangSemigroupFormula.factor s a = factor s a := by
  simp only [WangSemigroupFormula.factor, factor, choice_bridge]

private theorem product_bridge {S K : Type*} [AddCommSemigroup S] [Field K]
    (l : List S) : ∀ c : ℕ → K,
    WangSemigroupFormula.factorProduct l c = factorProduct l c := by
  induction l with
  | nil => intro c; rfl
  | cons s l ih =>
    cases l with
    | nil => intro c; simpa only [WangSemigroupFormula.factorProduct, factorProduct] using factor_bridge s (c 0)
    | cons t l =>
      intro c
      change WangSemigroupFormula.factor s (c 0) *
          WangSemigroupFormula.factorProduct (t :: l) (fun i => c (i + 1)) =
        factor s (c 0) * factorProduct (t :: l) (fun i => c (i + 1))
      rw [factor_bridge, ih]

private theorem good_bridge {S K : Type*} [AddCommSemigroup S] [Field K]
    (l : List S) : WangSemigroupFormula.GoodSequence (K := K) l ↔ GoodSequence (K := K) l := by
  simp only [WangSemigroupFormula.GoodSequence, GoodSequence, product_bridge]

private theorem algebraic_bridge (S K : Type*) [AddCommSemigroup S] [Field K] :
    WangSemigroupFormula.algebraicD S K = algebraicD S K := by
  simp only [WangSemigroupFormula.algebraicD, algebraicD, good_bridge]

private theorem epsilon_bridge {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.epsilon a = epsilon a := by
  classical
  change (if WangSemigroupFormula.CyclicIsGroup a then 0 else 1) =
    if CyclicIsGroup a then 0 else 1
  rw [propext (group_bridge a)]

private theorem right_bridge (S K : Type*) [AddCommSemigroup S] [Field K] :
    WangSemigroupFormula.rightSide S K = rightSide S K := by
  unfold WangSemigroupFormula.rightSide rightSide
  congr 1
  funext a
  rw [epsilon_bridge a]
  have hr : WangSemigroupFormula.relativeD
      ((WangSemigroupFormula.greenCon S).toQuotient a) =
      relativeD ((greenCon S).toQuotient a) := by rfl
  rw [hr]
  exact congrArg (fun n : ℕ∞ => epsilon a * relativeD ((greenCon S).toQuotient a) + n)
    (algebraic_bridge (WangSemigroupFormula.Gamma a) K)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  apply result
  intro S hS fS K hK hadm
  have h' : WangSemigroupFormula.Admissible S K :=
    (admissible_bridge S K).mpr hadm
  have heq := htarget S K h'
  simpa only [algebraic_bridge, right_bridge] using heq
