import LeanPcs.Fast.Encode
import LeanPcs.Fast.Verifier
import Spec.Schemes.LeanPcsProver

/-!
# The leanPCS prover, compiled with the NTT and `E`'s word-level arithmetic

The prover's definitions (`Spec/Schemes/LeanPcsProver.lean`) that multiply in `E`, call one that
does, or call `encode`, copied by leanVM's copier (`Proofs/fast/Fast/Copy.lean`), callee-first,
after the verifier's (`Verifier.lean`) and after `encode.fast_eq` (`Encode.lean`), so that the
copies encode by the NTT. The copier copies the structural recursions `Prover.whirLevels` and
`runFrom` too. `lean-pcs-diff` runs the prover through these copies.
-/

open LeanVM.Parameters

fast_copy_modules_complete Spec.Schemes.LeanPcsProver
