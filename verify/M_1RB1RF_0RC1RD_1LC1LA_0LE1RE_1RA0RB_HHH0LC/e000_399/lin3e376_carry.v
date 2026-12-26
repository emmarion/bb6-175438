From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e255_tick lin3e221_loop lin3e255_run lin3e236_push lin3e229_window lin3e137_cnt lin3e369_depth lin3e368_origin lin3r_rules lin3e236_back lin3e372_split lin3e236_fresh lin3e236_deposit lin3e226_space lin3e375_join lin3e237_amount lin3e237_next lin3e238_merge lin3e239_point.
Import ListNotations.
From L3 Require Import lin3e376_meet lin3e376_saved lin3e376_scalar lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition carryEnd n irr k i t l Rt rs y z c :=
 let ka:=level n in let N:=cntA (S n) irr in
 let left:=restAt ka irr N (k+28) l in let xs:=after3 ka i t rs y in
 let r:=balanceAt ka i t in let m:=length rs in
 let h:=placedGap ka r m y in let u:=incoming3 ka r m in
 exists a dst, savedInput ka i t rs y a h /\
 (p4 z<=3*Z.of_nat h)%Z /\ u=budget3 ka (last rs 0%Z) /\
 fullRow ka (i+32) (t+8) xs (N.to_nat a) 3 /\
 stopped4 ka 0 0 (i+32) (t+8) left xs (N.to_nat a) h u (den Rt 0inf) dst /\
 c -[tm]->+ dst.
Theorem carry_both n irr k i t l Rt rs y z c :
 let ka:=level n in
 rs<>[] -> length rs<=30 -> 16*length rs+2*(ka+7)+2+6+8*t<=4*i ->
 (exitSize n<=z /\ front3 ka+5<=z<=front3 ka+front3 ka) ->
 (p4 z<=Z.of_nat y<=120*p4 z)%Z ->
 2*(k+28)<=cntA (S n) irr -> window ka i t 16 -> lifts ka 3 ->
 TowerBoth n irr k i t l Rt [root ka 0 0 0] [freshL rs y] c ->
 carryEnd n irr k i t l Rt rs y z c.
Proof.
 intros ka R Len Room Scale Bound J W L H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (delay_branch n irr k i t l Rt rs y z c Scale Bound L
    (window_shrink _ _ _ _ 5 W ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia) H) as F.
 destruct (save_both n irr k i t l Rt rs y z c R Len Room (proj2 Scale)
    (proj2 Bound) ltac:(lia) W F) as (a & h & dst & Data & Low & Run & Row).
 pose proof Data as (Ready & Paid & Count & _ & _ & _ & E & A & B & U & Big).
 pose proof (carry_prices ka i t rs y a h K R W Ready Paid) as (Input & Gap).
 set (xs:=after3 ka i t rs y) in *.
 change (length xs=S (S (length rs))) in Count.
 assert (W1:window ka (i+32) (t+8) 5).
 { exact (window_tail ka i t 5 4 (window_shrink _ _ _ _ 9 W ltac:(lia) ltac:(lia)) ltac:(lia)). }
 destruct (meet_both n irr (k+16) (i+32) (t+8) l (stored3 ka h Rt) xs (N.to_nat a) dst
    (reenter3 _ _ Big) ltac:(intro M;rewrite M in Count;discriminate)
    L W1 ltac:(rewrite Count;lia) ltac:(lia) Row)
   as (Full & mid & Q & Linked).
 replace (k+16+12) with (k+28) in Linked by lia.
 destruct (linked_merge ka 0 0 (i+32) (t+8) _ Rt xs (N.to_nat a) h _ mid
    K B A E Linked) as (up & T & Merge).
 destruct (stop4 ka 0 0 (i+32) (t+8) _ Rt xs (N.to_nat a) h _ up (den Rt 0inf)
    K A ltac:(clear - B;lia) U eq_refl Merge) as (out & V & End).
 unfold carryEnd. cbv zeta. fold ka xs. rewrite Gap,Input.
 exists a,out. split;[exact Data|]. split;[exact Low|]. split;[reflexivity|].
 exact (conj Full (conj End (progress_trans _ _ _ _ Run
    (progress_trans _ _ _ _ Q (progress_evstep_trans _ _ _ _ T V))))).
Qed.
