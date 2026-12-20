/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`. Importing `Spec`, `Proofs`, and `Audit` ensures that
`lake build` type-checks the specification, all proofs, non-vacuity
witnesses, and `#print axioms` checks. -/
import TttEngine.Verification.Spec
import TttEngine.Verification.Proofs
import TttEngine.Verification.Audit
