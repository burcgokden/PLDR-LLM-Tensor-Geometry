module

import PLDRGeometry
import all PLDRGeometry.AllWidths
import all PLDRGeometry.Balance
import all PLDRGeometry.BalancedRecovery
import all PLDRGeometry.Blocks
import all PLDRGeometry.Bridge
import all PLDRGeometry.Center
import all PLDRGeometry.CommonRows
import all PLDRGeometry.Consequences
import all PLDRGeometry.Coverage
import all PLDRGeometry.Dense
import all PLDRGeometry.Examples
import all PLDRGeometry.FiniteSelector
import all PLDRGeometry.FixedLength
import all PLDRGeometry.Gram
import all PLDRGeometry.Identities
import all PLDRGeometry.Integral
import all PLDRGeometry.Mask
import all PLDRGeometry.Model
import all PLDRGeometry.OneCopy
import all PLDRGeometry.OneWire
import all PLDRGeometry.Output
import all PLDRGeometry.OutputFit
import all PLDRGeometry.Panel
import all PLDRGeometry.Polar
import all PLDRGeometry.Rank
import all PLDRGeometry.Rate
import all PLDRGeometry.RecordedPairs
import all PLDRGeometry.Response
import all PLDRGeometry.Rows
import all PLDRGeometry.Scores
import all PLDRGeometry.SliceProjectors
import all PLDRGeometry.TokenWire
import all PLDRGeometry.Transfer
import all PLDRGeometry.Typical
import all PLDRGeometry.Width
import all PLDRGeometry.WireRate
import all PLDRGeometry.Wires

/-! Check theorem dependencies by namespace and by defining module.
The module traversal also reaches private names outside PLDR.
The hypotheses of a theorem remain visible in its type. -/
#print axioms PLDR.gram_fiber
#print axioms PLDR.gram_fiber_one_zero
#print axioms PLDR.centered_gain_lower
#print axioms PLDR.centered_gain_pair
#print axioms PLDR.fixed_length
#print axioms PLDR.two_zero_gains
#print axioms PLDR.width_bounds
#print axioms PLDR.CommonRows.retract
#print axioms PLDR.CommonRows.fixed_iff
#print axioms PLDR.CommonRows.select_iff
#print axioms PLDR.CommonRows.energy_iff
#print axioms PLDR.CommonRows.sum_selected
#print axioms PLDR.CommonRows.one_index
#print axioms PLDR.CommonRows.weighted_one_index
#print axioms PLDR.CommonRows.selected_head
#print axioms PLDR.CommonRows.projection_loss
#print axioms PLDR.CommonRows.best_rows
#print axioms PLDR.CommonRows.constant_loss
#print axioms PLDR.CommonRows.constant_iff
#print axioms PLDR.CommonRows.gain_rank
#print axioms PLDR.CommonRows.matrix_rank_pow
#print axioms PLDR.CommonRows.expanded_rank
#print axioms PLDR.CommonRows.family_rank
#print axioms PLDR.CommonRows.power_rank
#print axioms PLDR.CommonRows.rank_limit
#print axioms PLDR.secantSq_nonneg
#print axioms PLDR.distinct_pair_bound
#print axioms PLDR.recorded_bound_iff
#print axioms PLDR.recorded_energy
#print axioms PLDR.consistent_bound
#print axioms PLDR.recorded_conflict
#print axioms PLDR.recorded_scale64
#print axioms PLDR.diameter_tie_85
#print axioms PLDR.scaled_segment
#print axioms PLDR.shifted_loss
#print axioms PLDR.ridge_square
#print axioms PLDR.balanced_gain
#print axioms PLDR.sensitivity
#print axioms PLDR.radial_difference
#print axioms PLDR.weighted_sensitivity
#print axioms PLDR.transport
#print axioms PLDR.Wires.gram_price
#print axioms PLDR.Wires.polar_bounds
#print axioms PLDR.Wires.output_upper
#print axioms PLDR.Wires.full_slices
#print axioms PLDR.Wires.uses_one_wire
#print axioms PLDR.Wires.recover_product
#print axioms PLDR.Wires.cut_bound
#print axioms PLDR.Wires.OneCopy.one_fails
#print axioms PLDR.Wires.OneCopy.two_exist
#print axioms PLDR.Wires.FiniteSelector.pair_translates
#print axioms PLDR.Wires.FiniteSelector.pair_recovers
#print axioms PLDR.Wires.FiniteSelector.two_copies
#print axioms PLDR.Wires.FiniteSelector.width64
#print axioms PLDR.Wires.FiniteSelector.pivot_mass64
#print axioms PLDR.Wires.FiniteSelector.width64_spread
#print axioms PLDR.Wires.FiniteSelector.width64_endpoints
#print axioms PLDR.Wires.FiniteSelector.width64_choice
#print axioms PLDR.Wires.FiniteSelector.certificate_endpoints
#print axioms PLDR.Wires.FiniteSelector.extra_ceilings
#print axioms PLDR.Wires.FiniteSelector.width64_extension
#print axioms PLDR.Wires.FiniteSelector.ordinary_endpoints
#print axioms PLDR.Wires.FiniteSelector.ordinary_cut
#print axioms PLDR.Wires.FiniteSelector.ordinary_ten
#print axioms PLDR.Wires.symmetric_balance
#print axioms PLDR.Wires.centered_balance
#print axioms PLDR.Wires.balanced_product
#print axioms PLDR.Wires.signed_average
#print axioms PLDR.Wires.translated_projector
#print axioms PLDR.Wires.trace_gain
#print axioms PLDR.Wires.greedy
#print axioms PLDR.Wires.cover_stop
#print axioms PLDR.Wires.coverage
#print axioms PLDR.Wires.full_span
#print axioms PLDR.Wires.balanced_recovery
#print axioms PLDR.Wires.polar_projector
#print axioms PLDR.Wires.centered_projector
#print axioms PLDR.Wires.regroup_projectors
#print axioms PLDR.Wires.Slices.power_projector
#print axioms PLDR.Wires.polar_two_copies
#print axioms PLDR.Wires.polar_recovery
#print axioms PLDR.Wires.token_action
#print axioms PLDR.Wires.FeatureRecovery.with_tokens
#print axioms PLDR.Wires.polar_token_recovery
#print axioms PLDR.Wires.centered_token64
#print axioms PLDR.Wires.full_token64
#print axioms PLDR.Wires.cut_with_tokens
#print axioms PLDR.Wires.raw_cut_with_tokens
#print axioms PLDR.Wires.wire_rate
#print axioms PLDR.Wires.identity_interval
#print axioms PLDR.Wires.centered_interval
#print axioms PLDR.Coding.both_overlap
#print axioms PLDR.Coding.cosine_bound
#print axioms PLDR.Coding.eventual_lower
#print axioms PLDR.Coding.score_rate
#print axioms PLDR.Coding.score_eventual_lower

#print axioms PLDR.AllWidths.thresholds
#print axioms PLDR.AllWidths.rectangular
#print axioms PLDR.AllWidths.rounding
#print axioms PLDR.AllWidths.normalize_count
#print axioms PLDR.AllWidths.uniform_contradiction
#print axioms PLDR.Response.gram_panel
#print axioms PLDR.Response.gram_cross
#print axioms PLDR.Response.response_retraction
#print axioms PLDR.Response.row_visibility
#print axioms PLDR.Response.response_covariance
#print axioms PLDR.Response.panel_rank
#print axioms PLDR.Response.anchor_difference
#print axioms PLDR.Panel.call_bound
#print axioms PLDR.Panel.selected_zero
#print axioms PLDR.Panel.common_means
#print axioms PLDR.Panel.cyclic_kernel
#print axioms PLDR.Panel.patterned_kernel
#print axioms PLDR.OddPanel.call_bound
#print axioms PLDR.OddPanel.patterned_kernel
#print axioms PLDR.Panel.right_gram
#print axioms PLDR.OutputFit.scale_square
#print axioms PLDR.OutputFit.scale_variance
#print axioms PLDR.OutputFit.scale_nonneg
#print axioms PLDR.OutputFit.prompt_mass
#print axioms PLDR.OutputFit.residual
#print axioms PLDR.OutputFit.constant_output
#print axioms PLDR.OutputFit.pooled_loss
#print axioms PLDR.OutputFit.scaled_loss_gain
#print axioms PLDR.OutputFit.fixed_map_loss
#print axioms PLDR.OutputFit.score_numerators
#print axioms PLDR.OutputFit.score_pairs
#print axioms PLDR.OutputFit.sensitivity
#print axioms PLDR.OutputFit.paired_risk
#print axioms PLDR.OutputFit.unscaled_ridge
#print axioms PLDR.OutputFit.minimizer_survives
#print axioms PLDR.Consequences.edge_label_gap
#print axioms PLDR.Consequences.stochastic_label_gap
#print axioms PLDR.Consequences.bridge_incidence
#print axioms PLDR.Consequences.bridge_saving
#print axioms PLDR.Consequences.pivot_price
#print axioms PLDR.Consequences.rank_lt_two_bits
#print axioms PLDR.Consequences.component_gap
#print axioms PLDR.Consequences.uniform_component_iff
#print axioms PLDR.Consequences.tuned_gain
#print axioms PLDR.Integral.high_gap
#print axioms PLDR.Integral.low_gap
#print axioms PLDR.Integral.grid_cuts
#print axioms PLDR.Integral.row_lift_zero
#print axioms PLDR.Integral.lift_symmetrizes
#print axioms PLDR.Integral.integer_lift_slice
#print axioms PLDR.Integral.rectangular_slack
#print axioms PLDR.Integral.two_stage_loss
#print axioms PLDR.Integral.width64_split
#print axioms PLDR.Integral.bezout_inverse
#print axioms PLDR.Consequences.ceiling_of_cut
#print axioms PLDR.Consequences.rounded_rate
#print axioms PLDR.Consequences.strict_rank_gap
#print axioms PLDR.Consequences.entropy_balance
#print axioms PLDR.Consequences.mask_gap
#print axioms PLDR.Consequences.middle_mask
#print axioms PLDR.Consequences.distortion_cap

#print axioms PLDR.Consequences.block_lower
#print axioms PLDR.Consequences.centered_pair
#print axioms PLDR.Consequences.support_split
#print axioms PLDR.Consequences.two_edge_ratio
#print axioms PLDR.Integral.compose_entry
#print axioms PLDR.OutputFit.entry_score
#print axioms PLDR.Panel.embedding_room
#print axioms PLDR.Panel.selected_kernel
#print axioms PLDR.Panel.window_kernel
#print axioms PLDR.Wires.eval_row

#print axioms PLDR.OutputFit.fit_signed_sq
#print axioms PLDR.OutputFit.fit_distance_iff
#print axioms PLDR.Consequences.causal_increment
#print axioms PLDR.Consequences.causal_moment
#print axioms PLDR.Consequences.causal_telescope
#print axioms PLDR.Panel.anchored_means

#print axioms PLDR.Response.mixed_quadratic
#print axioms PLDR.CommonRows.repeated_rank
#print axioms PLDR.Consequences.centered_symmetric_pair
#print axioms PLDR.OutputFit.gain_negative_iff
#print axioms PLDR.OutputFit.scaled_gain_pos_iff
#print axioms PLDR.OutputFit.retention_boundary
#print axioms PLDR.OutputFit.sqrt_gain_sign
#print axioms PLDR.OutputFit.all_scaled_gain_pos_iff
#print axioms PLDR.OutputFit.retained_energy_bound

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut byPrefix := #[]
  let mut byModule := #[]
  let mut modules : NameSet := {}
  for (decl, info) in env.constants.toList do
    if info.isTheorem then
      if (`PLDR).isPrefixOf decl then
        byPrefix := byPrefix.push decl
      if let some idx := env.getModuleIdxFor? decl then
        let mod := env.header.moduleNames[idx.toNat]!
        if (`PLDRGeometry).isPrefixOf mod then
          modules := modules.insert mod
          byModule := byModule.push decl
  logInfo m!"Found theorems in {modules.toList.length} PLDRGeometry modules."
  for (source, names) in #[("PLDR namespace", byPrefix), ("PLDRGeometry modules", byModule)] do
    if names.isEmpty then throwError "No theorems loaded for {source}"
    let mut used : NameSet := {}
    for name in names do
      for axName in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains axName do
          throwError "Unexpected axiom in {source} for {name}: {axName}"
        used := used.insert axName
    logInfo m!"Checked {names.size} theorem declarations in {source}, including generated lemmas."
    logInfo m!"Combined dependencies: {used.toList}"
