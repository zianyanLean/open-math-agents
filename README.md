# Step-disproof evidence (2026-12-06)

Nine locally kernel-checked `OMA.disproof` files, one per reduction step reported as false:

| step | theorem |
|---|---|
| Erdos670.erdos_670.R1.H2 | `¬ (OMA.R_Erdos670_erdos_670_R1.H2)` |
| opg-stable-set-meeting-all-longest-directed-paths.R2.H2 | `¬ (OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H2)` |
| Erdos479.erdos_479.R1.H2.R1.H1 | `¬ (OMA.R_Erdos479_erdos_479_R1_H2_R1.H1)` |
| wp-atiyah-conjecture-on-configurations.R1.H2 | `¬ (OMA.R_wp_atiyah_conjecture_on_configurations_R1.H2)` |
| Erdos97.erdos_97.variants.k_equidistant.R1.H2 | `¬ (OMA.R_Erdos97_erdos_97_variants_k_equidistant_R1.H2)` |
| oeis-a341658.R1.H1 | `¬ (OMA.R_oeis_a341658_R1.H1)` |
| oeis-a352241.R1.H2 | `¬ (OMA.R_oeis_a352241_R1.H2)` |
| mo-511049.R1.H2 | `¬ (OMA.R_mo_511049_R1.H2)` |
| oeis-a060957.R1.H2 | `¬ (OMA.R_oeis_a060957_R1.H2)` |

Step disproof PRs are gated in `tools/lint.py` until `tools/step-disproofs-enabled` exists, so these are
published here as evidence for the corresponding false-step review reports. Files compile locally with no `sorry`.
