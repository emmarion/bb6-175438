From BusyCoq Require Individual62 TM.
From L3 Require lin3e681_map lin3e684_advance lin3e756_seven lin3e756_wide lin3e760_seed_run lin3e761_eight lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e681_map lin3e684_advance lin3e756_wide lin3e756_seven.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e72_ind.seqL lin3e56_memo.lp lin3e584_plan.altitude lin3e93_sweep.p4.
From L3 Require Import lin3e761_eight.
Theorem wide_eight :
 exists r t u T I dst,sizes8 r t u /\ c0 -[tm]->+ dst /\ afterSweep 4 t u T I dst /\
 Wide 4 t u (outGap 4 t u T I) (outDigit t T I) 1 Inner dst.
Proof. exact (lin3e760_seed_run.from_width (width_seven _)). Qed.
