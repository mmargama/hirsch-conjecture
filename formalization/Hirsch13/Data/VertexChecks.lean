import Hirsch13.Certificates.Exposers
import Hirsch13.Data.Exposers

namespace Hirsch13.Data
open Certificates

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem all_exposers_valid : ∀ i, ValidExposer vertices (exposers i) i := by decide

end Hirsch13.Data
