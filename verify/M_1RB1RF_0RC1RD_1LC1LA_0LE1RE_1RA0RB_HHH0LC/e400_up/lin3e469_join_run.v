From L3 Require lin3e401_six lin3e434_test lin3e468_below lin3e469_join lin3e469_paid_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e401_six lin3e434_test.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
Local Open Scope nat_scope.
Local Opaque lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e227_relay.balanceAt lin3e316_place.behind lin3e41_tow.TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e468_below.
Local Open Scope nat_scope.
Local Opaque lin3e338_segment.SectionR lin3e344_last.Charges lin3e346_reset.Reserve.
From L3 Require Import lin3e469_join.
Theorem pass_two base : two6 base -> exists rest,last_record6 base rest.
Proof. exact (read_two 2 remSix 0 base lin3e434_test.six_prices lin3e469_paid_run.margin592). Qed.
