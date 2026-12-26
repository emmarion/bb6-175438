From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e221_start lin3e284_shelf lin3e312_block lin3e319_cut lin3e320_input lin3e328_opening lin3e328_opening_run lin3e329_dated lin3e339_middle lin3e340_class lin3e341_stored lin3e343_before lin3e343_gap lin3e38_lvl lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e312_block lin3e284_shelf.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e340_class lin3e42_fast lin3e38_lvl lin3e339_middle lin3e320_input lin3e329_dated lin3e328_opening lin3e221_start lin3e341_stored lin3e343_before.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque mark lin3e343_read.stored lin3e343_read.report lin3e313_peel.next_cash.
Local Opaque lin3e283_live.DatedInv lin3e283_test.canPay lin3e259_block.currentR lin3e257_gate.scaleR lin3e137_cnt.cntA.
From L3 Require Import lin3e343_gap.
Theorem paid191 : mark (PL 5 3) high_gap.
Proof.
 destruct (with_five_entry c0 bottom5 lin3e328_opening_run.blank_bottom) as (R & Rt & start & top & c & m & entry & _ & _ & _ & _ & _ & H).
 destruct (before191 bottom5 Rt top entry H) as (Pay & dst & _ & T).
 pose proof (dated_budget 1 count5 bottom5 Rt stack5 8 stamp5 191 (top191 top) dst T) as J.
 unfold count5 in J. pose proof (shelf_ok 1 true 191 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 pose proof (carry_at 1 count5 bottom5 Rt 3 row5 high5 [] 8 stamp5 191 (top191 top) dst ask191
    (regA_PL 5 2 ltac:(clear;lia)) res_middle L T eq_refl eq_refl Pay) as A.
 cbv zeta in A. change (level 1) with 5 in A.
 rewrite <- (root_step 191) in A. unfold high_gap. rewrite same_middle. exact A.
Qed.
