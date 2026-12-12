-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S0.Certificates.Algebra.WangConjecture53Refutation

section

open D5.S0.Certificates.Algebra.WangConjecture53Refutation

private theorem positiveMultiple_eq {S : Type*} [Add S] (a : S) (n : ℕ) :
    WangSemigroupFormula.positiveMultiple a n = positiveMultiple a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [WangSemigroupFormula.positiveMultiple, positiveMultiple, ih]

private theorem cyclic_eq {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.cyclic a = cyclic a := by
  exact congrArg Set.range (funext (positiveMultiple_eq a))

private theorem cyclicIdempotent_eq {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.cyclicIdempotent a = cyclicIdempotent a := by
  classical
  have hspec : WangSemigroupFormula.IsCyclicIdempotent a = IsCyclicIdempotent a := by
    funext e
    simp only [WangSemigroupFormula.IsCyclicIdempotent, IsCyclicIdempotent, cyclic_eq]
  exact congrArg (fun P : S → Prop => if h : ∃ e, P e then h.choose else a) hspec

private theorem period_eq {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.period a = period a := by
  simp only [WangSemigroupFormula.period, period, positiveMultiple_eq]

private theorem semigroupExponent_eq (S : Type*) [Add S] [Finite S] :
    WangSemigroupFormula.semigroupExponent S = semigroupExponent S := by
  have hperiod : (WangSemigroupFormula.period (S := S)) = period := funext period_eq
  letI := Fintype.ofFinite S
  exact congrArg (fun f : S → ℕ => Finset.univ.lcm f) hperiod

private theorem admissible_eq (S K : Type*) [Add S] [Finite S] [Field K] :
    WangSemigroupFormula.Admissible S K = Admissible S K := by
  simp only [WangSemigroupFormula.Admissible, Admissible, WangSemigroupFormula.Splitting,
    Splitting, semigroupExponent_eq]

private theorem factor_eq {S K : Type*} [AddCommSemigroup S] [Field K] (s : S) (c : K) :
    WangSemigroupFormula.factor s c = factor s c := by
  simp only [WangSemigroupFormula.factor, factor, cyclicIdempotent_eq]

private theorem factorProduct_eq {S K : Type*} [AddCommSemigroup S] [Field K]
    (l : List S) (c : ℕ → K) :
    WangSemigroupFormula.factorProduct l c = factorProduct l c := by
  induction l generalizing c with
  | nil => simp only [WangSemigroupFormula.factorProduct, factorProduct]
  | cons s l ih =>
    cases l with
    | nil => simp only [WangSemigroupFormula.factorProduct, factorProduct, factor_eq]
    | cons t rest =>
      simp only [WangSemigroupFormula.factorProduct, factorProduct, factor_eq, ih]

private theorem algebraicD_eq (S K : Type*) [AddCommSemigroup S] [Field K] :
    WangSemigroupFormula.algebraicD S K = algebraicD S K := by
  have hgood :
      WangSemigroupFormula.GoodSequence (S := S) (K := K) =
        GoodSequence (S := S) (K := K) := by
    funext l
    simp only [WangSemigroupFormula.GoodSequence, GoodSequence, factorProduct_eq]
  exact congrArg (fun P : List S → Prop => ⨆ (l : List S) (_ : P l), (l.length : ℕ∞)) hgood

private theorem sequenceSum_eq {S : Type*} [AddSemigroup S] (l : List S) (a : S) :
    WangSemigroupFormula.SequenceSum l a = SequenceSum l a := by
  cases l <;> rfl

private theorem relativeD_eq {S : Type*} [AddSemigroup S] (a : S) :
    WangSemigroupFormula.relativeD a = relativeD a := by
  have hirreducible : (fun l => WangSemigroupFormula.IrreducibleAt l a) =
      (fun l => IrreducibleAt l a) := by
    funext l
    simp only [WangSemigroupFormula.IrreducibleAt, IrreducibleAt, sequenceSum_eq]
  exact congrArg (fun P : List S → Prop => ⨆ (l : List S) (_ : P l), (l.length : ℕ∞)) hirreducible

private theorem epsilon_eq {S : Type*} [Add S] (a : S) :
    WangSemigroupFormula.epsilon a = epsilon a := by
  classical
  have hgroup : WangSemigroupFormula.CyclicIsGroup a = CyclicIsGroup a := by
    simp only [WangSemigroupFormula.CyclicIsGroup, CyclicIsGroup, cyclic_eq]
  exact congrArg (fun p : Prop => if p then (0 : ℕ∞) else 1) hgroup

private theorem quotient_relativeD_eq {S : Type*} [AddCommSemigroup S] (a : S) :
    WangSemigroupFormula.relativeD ((WangSemigroupFormula.greenCon S).toQuotient a) =
      relativeD ((greenCon S).toQuotient a) := by
  have hgreen : WangSemigroupFormula.greenCon S = greenCon S := rfl
  exact (relativeD_eq _).trans (congrArg (fun c : AddCon S => relativeD (c.toQuotient a)) hgreen)

private theorem gamma_algebraicD_eq {S : Type*} [AddCommSemigroup S] (a : S)
    (K : Type*) [Field K] :
    WangSemigroupFormula.algebraicD (WangSemigroupFormula.Gamma a) K =
      algebraicD (Gamma a) K := by
  calc
    _ = algebraicD (WangSemigroupFormula.Gamma a) K := algebraicD_eq _ _
    _ = _ := rfl

private theorem rightSide_eq (S K : Type*) [AddCommSemigroup S] [Field K] :
    WangSemigroupFormula.rightSide S K = rightSide S K := by
  unfold WangSemigroupFormula.rightSide rightSide
  refine congrArg (fun f : S → ℕ∞ => ⨆ a : S, f a) (funext fun a => ?_)
  rw [epsilon_eq, quotient_relativeD_eq, gamma_algebraicD_eq]

/-- The fixed six-element counterexample refutes the universal equality. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro S _ _ K _ hadmissible
  calc
    algebraicD S K = WangSemigroupFormula.algebraicD S K := (algebraicD_eq S K).symm
    _ = WangSemigroupFormula.rightSide S K := h S K (Eq.mpr (admissible_eq S K) hadmissible)
    _ = rightSide S K := rightSide_eq S K

end
