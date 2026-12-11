-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S0.Certificates.Algebra.WangConjecture53Refutation

/- The source declaration is D5.S0.Certificates.Algebra.WangConjecture53Refutation.result
   at TrureTuring commit 5f1bb01d92f79c036c93b564d2a7931573620ef4. -/

/-- The fixed six-element counterexample refutes the universal equality. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S0.Certificates.Algebra.WangConjecture53Refutation.claim
  exact D5.S0.Certificates.Algebra.WangConjecture53Refutation.result
