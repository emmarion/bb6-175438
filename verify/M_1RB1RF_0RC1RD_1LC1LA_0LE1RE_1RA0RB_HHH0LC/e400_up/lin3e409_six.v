From L3 Require lin3e221_loop lin3e228_loop lin3e255_run lin3e368_opening lin3e372_entry lin3e374_dates lin3e389_date lin3e390_span.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e368_opening.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e389_date lin3e255_run lin3e228_loop lin3e390_span lin3e374_dates.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window111 n :
 let irr:=branch n in 1<=n -> initialTests n ->
 window (level n) (indexB irr 8 111) (waitB irr 8 111) 42.
Proof.
 intros irr N Test. pose proof (long_window n N Test) as W.
 destruct (advance_indices irr 8 48 63 ltac:(lia)) as [I J].
 change (48+63) with 111 in I,J. rewrite I,J.
 exact (window_tail _ _ _ 42 63 W ltac:(lia)).
Qed.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e369_relay.RelayAt lin3e280_gap.rebuild.
