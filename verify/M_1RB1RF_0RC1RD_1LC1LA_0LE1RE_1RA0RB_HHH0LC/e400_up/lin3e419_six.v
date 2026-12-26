From L3 Require lin3e221_loop lin3e228_loop lin3e255_run lin3e368_opening lin3e372_entry lin3e374_dates lin3e390_span lin3e391_column lin3e411_width lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e368_opening.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e255_run lin3e228_loop lin3e390_span lin3e374_dates lin3e411_width lin3e391_column.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_window n :
 let irr:=branch n in
 1<=n -> initialTests n -> window (level n) (indexB irr 8 175) (waitB irr 8 175) 23.
Proof.
 intros irr N Test.
 destruct (advance_indices irr 8 112 63 ltac:(lia)) as [I W].
 change (112+63) with 175 in I,W. rewrite I,W.
 exact (window_tail _ _ _ 23 63 (next_window n N Test) ltac:(lia)).
Qed.
Lemma two_lower (D F:nat->lin3e41_tow.ldat) z Q r :
 D 0=F 0 -> D 1=F 1 ->
 column_input 2 D z Q r=column_input 2 F z Q r /\
 (column_fits 2 D z Q r <-> column_fits 2 F z Q r).
Proof.
 intros E H. cbn [column_input column_fits]. rewrite E,H. tauto.
Qed.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt column_input lin3e258_forecast.forecast column_fits.
