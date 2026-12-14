import LeanVM.Prover.Fast.Prover
import Spec.Schemes.LeanPcsVerifier

/-!
# The leanPCS verifier, compiled with `E`'s word-level arithmetic

The verifier's definitions (`Spec/Schemes/LeanPcsVerifier.lean`) that multiply in `E`, or call one
that does, copied by leanVM's copier (`Proofs/fast/Fast/Copy.lean`), callee-first, after
leanVM's own copies (`LeanVM.Prover.Fast.Prover`). The copier copies the structural recursion
`whirLevels` too, so that the copies of its callers call the copies of the steps. `lean-pcs-diff`
runs the verifier through these copies.
-/

open LeanVM.Parameters

fast_copy_modules_complete Spec.Schemes.LeanPcsVerifier
