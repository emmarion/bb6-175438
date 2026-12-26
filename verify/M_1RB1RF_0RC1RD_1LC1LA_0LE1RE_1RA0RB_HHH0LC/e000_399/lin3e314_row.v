From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e259_block lin3e283_age lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf.
Import ListNotations.
From L3 Require Import lin3e289_level lin3e288_profile lin3e313_peel lin3e313_travel lin3e313_stop lin3e313_five lin3e314_clock lin3e314_nine.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque DatedInv currentR small_here output next_cash cntA.
Lemma second_refuses D z Q r :
 due_here (D 0) z Q r ->
 ~due_here (D 1) (over z) (age z Q) (next_cash (D 0) z Q r) ->
 reject_height 2 D z Q r=1.
Proof.
 intros A B. cbn [reject_height].
 rewrite (proj2 (small_iff _ _ _ _) A).
 destruct (small_here (D 1) (over z) (age z Q) (next_cash (D 0) z Q r)) eqn:E.
 - exfalso. exact (B (proj1 (small_iff _ _ _ _) E)).
 - reflexivity.
Qed.
Theorem selected_middle l Rt top c :
 let D:=standard 5 3 3 0 in let z:=delayed 8 1 1 2 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 let r:=currentR 5 8 195 in let ss:=rows_at ds z 195 r out in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 reject_height 2 D z 195 r=1 /\
 oversize rejected_row ss 1 /\
 exists mid dst, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 mid -[tm]->+ dst /\ at_target rejected_row ds ss 1 Rt dst.
Proof.
 intros D z ds out r ss T.
 assert (J:reject_height 2 D z 195 r=1).
 { pose proof (proj1 (proj1 (five_middle l Rt top c T))) as Bad.
   refine (second_refuses _ _ _ _ (proj1 (proj2 (proj2 five_send))) _).
   exact (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Bad H)). }
 split;[exact J|].
 destruct (proj2 (nine l Rt top c T)) as (mid & P & End & Loc).
 unfold D,z,r in J. rewrite J in Loc.
 destruct Loc as [M [dst [[[E _]|Path] A]]];[discriminate|].
 split;[exact M|]. exists mid,dst. exact (conj P (conj End (conj Path A))).
Qed.
