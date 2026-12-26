From L3 Require lin3e137_cnt lin3e284_shelf lin3e288_profile lin3e312_block lin3e313_five lin3e315_witness lin3e319_cut lin3e322_return_run lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e312_block lin3e284_shelf lin3e313_five lin3e288_profile.
Local Open Scope Z_scope.
From Coq Require Import String.
From L3 Require Import lin3e315_witness lin3e319_cut.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e259_block.currentR lin3e283_live.DatedInv Firstd InvLd LvD.
Theorem actual_middle : LvD row5 /\ exists st,
 InvLd row5 st /\ Firstd row5 middle_cash (rsOf st) /\ List.length (rsOf st)=24.
Proof.
 destruct (proj2 (proj2 lin3e322_return_run.blank_paid)) as (l & Rt & top & mid & contact & _ & T & _).
 pose proof (dated_budget 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid T) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 destruct (dated_witness 2 (standard 5 3 3 0) 1 (cntA 2 true) l Rt 8 stamp5 195 top mid 1
   (ex_intro _ 3 eq_refl) L T ltac:(clear;lia)) as [D [st [_ E]]].
 exact (conj D (ex_intro _ st E)).
Qed.
