From L3 Require lin3e259_block lin3e283_request lin3e284_period lin3e287_level lin3e288_table.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e283_request lin3e284_period lin3e287_level lin3e288_table.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition level_checks ka v x u y a j w A b m top :=
 let Q:=16*b+cycle_length m in
 checks_at (S m) (table_at ka v x u y a j w) (delayed A b m 1) Q (currentR ka A Q) top.
Local Opaque lin3e268_profile.higher checks_at lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges lin3e285_index.history lin3e285_index.payable_at lin3e41_tow.TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed lin3e41_tow.TInv lin3e257_budget.betweenD lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e137_cnt.cntA.
