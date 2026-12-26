From L3 Require lin3e221_loop lin3e228_loop lin3e255_run lin3e368_opening lin3e372_entry lin3e374_dates lin3e390_span lin3e427_room.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e368_opening.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e255_run lin3e228_loop lin3e374_dates lin3e390_span lin3e427_room.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window591 n :
 let irr:=branch n in 2<=n -> initialTests n ->
 window (level n) (indexB irr 24 591) (waitB irr 24 591) 95.
Proof.
 intros irr N T. destruct (advance_indices irr 24 336 255 ltac:(lia)) as [I J].
 change (336+255) with 591 in I,J. rewrite I,J.
 exact (window_tail _ _ _ 95 255 (bare_window n N T) ltac:(lia)).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e258_forecast.forecast.
