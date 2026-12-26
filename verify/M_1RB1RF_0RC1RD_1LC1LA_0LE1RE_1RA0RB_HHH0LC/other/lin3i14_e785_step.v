From L3 Require lin3e756_step lin3e776_step lin3i14_e785_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Local Open Scope nat_scope.
Local Opaque lin3e767_back.aboveRuns lin3e636_base.clockState lin3e20_zone.runsZ.
From Coq Require Import String.
From L3 Require Import lin3e756_step lin3e776_step lin3i14_e785_cap.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e729_inner.beforeTwo shortRows lin3e767_rows.aboveSaved lin3e764_map.cutoffZ lin3e687_row.dbAt lin3e686_select.startDepth.
Definition capInfo k t u j : lin3e756_step.saved := fun R U =>
 exists s, U=shortRows k j s R /\ capSaved k t u j R s.
