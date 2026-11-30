import Hirsch13.Certificates.Check
import Hirsch13.Data.Facets

namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem fullDimension_valid : ValidFullDimension vertices fullDimension := by decide

theorem firstFacet_valid : ValidFacet vertices (facets 0) := by decide

end Hirsch13.Data
