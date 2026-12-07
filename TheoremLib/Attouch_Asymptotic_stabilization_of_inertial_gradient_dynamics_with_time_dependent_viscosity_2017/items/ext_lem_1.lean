import Mathlib
import Foundation.Hilbert.WeakConvergence

/-! Item `ext_lem_1`: the continuous-time Opial lemma and its helpers are
  supplied canonically by Foundation (`opial_lemma_continuous_weak`,
  `opial_for_time_sequence_weak`, `tendsto_apply_of_tendsto_toWeakSpace`,
  all in `Foundation.Hilbert.WeakConvergence`); this file recalls them.  The
  Foundation names differ from the paper's item names (`ext_lem_1`,
  `ext_lem_1_opial_for_time_sequence`, `ext_lem_1_weak_tendsto_apply`) per the
  `opial_lemma_continuous` naming convention.  The paper's
  `ext_lem_1_real_tendsto_of_all_divergent_sequences` and
  `ext_lem_1_interleave_tendsto_atTop` coincide with Foundation privates
  (`real_tendsto_atTop_of_all_divergent_sequences`,
  `interleave_tendsto_atTop`) and are dropped.  Downstream items use the
  Foundation names. -/

recall opial_lemma_continuous_weak

recall opial_for_time_sequence_weak

recall tendsto_apply_of_tendsto_toWeakSpace
