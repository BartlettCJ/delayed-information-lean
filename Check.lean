import OptimalChannels
import PooledPrices
import Comparison
import CalendarLimit
import IndexLemma
import Translations
import Uniform
import HeavyAtoms
import CentredSharp
import SharpCosts
import Fractional
import SelectTail
import Prediction
import NoisyChannel
import DelayedInformation
import Attainment
import Operational
import OperationalInterval
import Linear
import Exterior
import SharedCosts
import PricedThreshold
import Endpoints
import Orders
import Calendar

/-!
# Statements and axioms of the numbered results

Run `lake env lean Check.lean` after `lake build`. For each declaration that proves a numbered result of
*Delayed Information and the Landauer Cost of Erasure* (the table in `README.md` says which result), and for the
supporting declarations audited with them, this file prints the statement and the axioms it depends on.
-/

#check @DelayedInformation.Blocks.theorem1_finite
#print axioms DelayedInformation.Blocks.theorem1_finite
#check @DelayedInformation.Blocks.theorem1_pool
#print axioms DelayedInformation.Blocks.theorem1_pool
#check @DelayedInformation.Blocks.theorem1
#print axioms DelayedInformation.Blocks.theorem1
#check @DelayedInformation.Blocks.theorem1_limit
#print axioms DelayedInformation.Blocks.theorem1_limit
#check @DelayedInformation.Blocks.lemma2
#print axioms DelayedInformation.Blocks.lemma2
#check @DelayedInformation.Blocks.theorem3
#print axioms DelayedInformation.Blocks.theorem3
#check @DelayedInformation.Blocks.uniform_translation
#print axioms DelayedInformation.Blocks.uniform_translation
#check @DelayedInformation.Blocks.lemma4
#print axioms DelayedInformation.Blocks.lemma4
#check @DelayedInformation.Blocks.lemma5
#print axioms DelayedInformation.Blocks.lemma5
#check @DelayedInformation.Blocks.theorem6_corollary7
#print axioms DelayedInformation.Blocks.theorem6_corollary7
#check @DelayedInformation.Blocks.equal_laws
#print axioms DelayedInformation.Blocks.equal_laws
#check @DelayedInformation.Blocks.arbitrary_allocation
#print axioms DelayedInformation.Blocks.arbitrary_allocation
#check @DelayedInformation.Blocks.select_tail
#print axioms DelayedInformation.Blocks.select_tail
#check @DelayedInformation.Blocks.theorem8
#print axioms DelayedInformation.Blocks.theorem8
#check @DelayedInformation.Blocks.theorem8_entropy
#print axioms DelayedInformation.Blocks.theorem8_entropy
#check @DelayedInformation.Blocks.theorem8_joint
#print axioms DelayedInformation.Blocks.theorem8_joint
#check @DelayedInformation.Blocks.theorem8_channel
#print axioms DelayedInformation.Blocks.theorem8_channel
#check @DelayedInformation.theorem9
#print axioms DelayedInformation.theorem9
#check @DelayedInformation.ordinary_joint
#print axioms DelayedInformation.ordinary_joint
#check @DelayedInformation.Blocks.saving_is_cost_gap
#print axioms DelayedInformation.Blocks.saving_is_cost_gap
#check @DelayedInformation.Blocks.theorem9_coefficient
#print axioms DelayedInformation.Blocks.theorem9_coefficient
#check @DelayedInformation.Blocks.linear_iff_curves
#print axioms DelayedInformation.Blocks.linear_iff_curves
#check @DelayedInformation.Blocks.theorem9_exterior
#print axioms DelayedInformation.Blocks.theorem9_exterior
#check @DelayedInformation.Blocks.theorem10_costs
#print axioms DelayedInformation.Blocks.theorem10_costs
#check @DelayedInformation.Blocks.theorem10_pool
#print axioms DelayedInformation.Blocks.theorem10_pool
#check @DelayedInformation.Blocks.theorem10_threshold
#print axioms DelayedInformation.Blocks.theorem10_threshold
#check @DelayedInformation.Blocks.theorem11_finite
#print axioms DelayedInformation.Blocks.theorem11_finite
#check @DelayedInformation.Blocks.theorem11_orders
#print axioms DelayedInformation.Blocks.theorem11_orders
#check @DelayedInformation.Ledger.calendar_gap_bounds
#print axioms DelayedInformation.Ledger.calendar_gap_bounds
#check @DelayedInformation.Blocks.fractional_selection_bound
#print axioms DelayedInformation.Blocks.fractional_selection_bound
#check @DelayedInformation.Blocks.theorem3_separate
#print axioms DelayedInformation.Blocks.theorem3_separate
#check @DelayedInformation.Blocks.channelValue
#print axioms DelayedInformation.Blocks.channelValue
#check @DelayedInformation.Blocks.channelPoints
#print axioms DelayedInformation.Blocks.channelPoints
#check @DelayedInformation.Blocks.seeded_product_point
#print axioms DelayedInformation.Blocks.seeded_product_point
#check @DelayedInformation.Blocks.seeded_points
#print axioms DelayedInformation.Blocks.seeded_points
#check @DelayedInformation.Blocks.seeded_curve
#print axioms DelayedInformation.Blocks.seeded_curve
#check @DelayedInformation.Blocks.theorem8_noisy
#print axioms DelayedInformation.Blocks.theorem8_noisy
