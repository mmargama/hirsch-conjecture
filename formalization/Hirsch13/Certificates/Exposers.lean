import Hirsch13.Certificates.Check

namespace Hirsch13.Certificates

def ValidExposer (V : Vertices) (e : IntVec) (i : Fin 18) : Prop :=
  ∀ j, j ≠ i → intDot e (V j) < intDot e (V i)

instance (V : Vertices) (e : IntVec) (i : Fin 18) : Decidable (ValidExposer V e i) := by
  unfold ValidExposer
  infer_instance

end Hirsch13.Certificates
