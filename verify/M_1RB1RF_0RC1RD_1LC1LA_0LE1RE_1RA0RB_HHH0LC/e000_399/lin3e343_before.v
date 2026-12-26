From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_start lin3e255_run lin3e259_block lin3e263_age lin3e268_profile lin3e283_live lin3e283_test lin3e288_higher lin3e288_profile lin3e288_table lin3e289_level lin3e307_dates lin3e309_factors lin3e310_payment lin3e310_span lin3e312_charge lin3e312_cut lin3e312_cycle lin3e312_root lin3e312_test lin3e319_cut.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_start lin3e259_block lin3e283_live lin3e263_age lin3e288_table lin3e283_test lin3e310_payment lin3e310_span lin3e312_charge lin3e312_cycle lin3e312_root lin3e307_dates lin3e289_level lin3e268_profile lin3e255_run lin3e288_profile lin3e288_higher lin3e312_cut.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e319_cut lin3e312_cycle lin3e221_start lin3e312_test lin3e309_factors lin3e255_run.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition top191 top := output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 47.
Definition ask191 := higher 5 14 15 0 1.
Local Opaque currentR DatedInv lin3e228_loop.window lin3e284_flow.fields output block_prices local_price root_value canPay lin3e137_cnt.cntA.
Lemma num144 : cycle_at 1 1 2=144. Proof. reflexivity. Qed.
Theorem before191 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 canPay stack5 ask191 stamp5 191 (currentR 5 8 191) (top191 top) /\
 exists dst, c -[L3]->+ dst /\ DatedInv 1 count5 l Rt stack5 8 stamp5 191 (top191 top) dst.
Proof.
 intro T.
 assert (G:uniform 2 (standard 5 3 3 0)) by (intros i H;exact (three_rows_five i (le_S _ _ H))).
 assert (Good:block_prices 5 8 1 1 144 47) by (apply five_cutoff;lia).
 assert (Good2:block_prices 5 8 1 1 144 48) by (apply five_cutoff;lia).
 split.
 2:{ pose proof (cycle_prefix 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 47
   (le_n 5) ltac:(clear;lia) ltac:(clear;change (0<47<64);lia) G Good T) as C.
   rewrite num144 in C. unfold top191. exact (proj2 C). }
 destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
 assert (B:local_price 5 0 (established 8 1 1) 144 (root_value 5 8 144) 48).
 { rewrite weight_zero. apply five_first. lia. }
 pose proof (proj1 (root_local 5 3 8 1 144 48 ltac:(clear;lia)) B) as Fit.
 pose proof (proj1 (root_block 1 true 8 144 48 3 1 1 ltac:(clear;lia) E H
    ltac:(clear;lia) (or_intror (le_n 5)) Fit)) as W.
 pose proof (window_shrink _ _ _ _ (47-1+2) W ltac:(clear;lia) ltac:(clear;lia)) as W0.
 destruct (cycle_payments 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 47
    ltac:(clear;lia) ltac:(clear;change (47<64);lia) G W0 T) as [_ O].
 destruct (cycle_payments 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 48
    ltac:(clear;lia) ltac:(clear;change (48<64);lia) G W T) as [I0 _].
 pose proof (proj2 I0 Good2 47 (le_n 48)) as P.
 rewrite (O Good) in P. rewrite num144 in P. unfold top191. exact P.
Qed.
