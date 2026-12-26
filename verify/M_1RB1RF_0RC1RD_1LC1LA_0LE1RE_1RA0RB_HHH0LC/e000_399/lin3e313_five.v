From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e257_measured lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e284_shelf lin3e288_higher lin3e288_profile lin3e289_level lin3e309_five lin3e312_block lin3e312_five lin3e313_column lin3e313_peel lin3e313_stop lin3e313_travel lin3e41_fin lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e259_block lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf.
Import ListNotations.
From L3 Require Import lin3e309_five lin3e312_block lin3e289_level lin3e288_higher lin3e288_profile lin3e312_five lin3e313_peel lin3e313_column lin3e313_travel lin3e313_stop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition middle_cash := next_cash (lowD 5 3) (delayed 8 1 1 2) 195 (currentR 5 8 195).
Definition rejected_row := (d3K 5 12 13 3,middle_cash,24).
Local Opaque currentR due_here next_cash DatedInv lin3e283_test.canPay cntA oversize at_target output.
Lemma five_send :
 transmit 1 (standard 5 3 3 0) (delayed 8 1 1 2) 195 (currentR 5 8 195).
Proof.
 split;[reflexivity|]. split;[exact (Nat.le_0_l _)|].
 split;[exact (proj2 (five_root 195) (le_n _))|reflexivity].
Qed.
Theorem five_middle l Rt top c :
 let p:=higher 5 14 15 0 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) p 1 in
 let z:=delayed 8 1 1 2 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 let ss:=rows_at ds z 195 (currentR 5 8 195) out in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 oversize rejected_row ss 1 /\
 exists mid dst, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 mid -[tm]->+ dst /\ at_target rejected_row ds ss 1 Rt dst.
Proof.
 intros p ds z out ss B.
 destruct (five_boundary l Rt top c B) as (N & mid & P & T).
 pose proof (dated_budget 1 (cntA 2 true) l Rt ds 8 z 195 out mid T) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 destruct (refused_column 1 (standard 5 3 3 0) [] (p 1) 1 (cntA 2 true) l Rt
   8 z 195 out mid (ex_intro _ 3 eq_refl) L (fun i H=>three_rows_five i (le_S _ _ H))
   five_send N T) as (C & dst & [[E _]|Path] & End);[discriminate|].
 split;[exact C|]. exists mid,dst. exact (conj P (conj T (conj Path End))).
Qed.
