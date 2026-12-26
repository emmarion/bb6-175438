From L3 Require lin3e636_base lin3e763_chain lin3e764_clock.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e636_base lin3e763_chain.
Import ListNotations.
From L3 Require Import lin3e764_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e550_first.firstPrice lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.present lin3e637_depth.deepState lin3e638_launch.phaseStart lin3e634_seed.next_input lin3e637_depth.finalPrice lin3e653_site.update lin3e626_kind.suffix windowRows visitDate lin3e570_row.rowIn clockState.
Lemma frame_timeZ k z :
 timedZ z (3+S z) (visitDate (windowRows k z)).
Proof.
 replace (3+S z) with (S (length (windowRows k z))) by (rewrite window_length;lia).
 apply time_raw. rewrite window_length. lia.
Qed.
