From BusyCoq Require Individual62 TM.
From L3 Require lin3e201_apply lin3e201_law lin3e202_blank lin3e202_five lin3e203_parent lin3e203_ret lin3e209_drop lin3e210_pair lin3e210_six lin3e212_place lin3e214_rear lin3e216_five lin3e216_gap lin3e218_five lin3e218_pair lin3e218_space lin3e221_loop lin3e221_partial lin3e221_place lin3e221_start lin3e234_scale lin3e241_entry lin3e248_decrease lin3e248_opening_run lin3e93_sweep.
From L3 Require Import lin3e248_decrease.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e209_drop lin3e203_ret lin3e210_pair lin3e212_place lin3e214_rear lin3e210_six lin3e216_gap lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e202_blank lin3e216_five lin3e218_pair lin3e218_five lin3e221_place lin3e221_partial lin3e221_loop lin3e221_start lin3e218_space lin3e234_scale lin3e93_sweep lin3e241_entry.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT count5 lin3e137_cnt.cntA lin3e78_old.chk.
Theorem interval_start z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists L v g h c,
 h<=N.to_nat rear /\ slack z h /\ ready_pair 1 5 1 v g h /\ c0 -[L3]->+ c /\
 PairInv 1 count5 3 0 (Placed (tailgap 5 1 v)) L (rearTrains 1 g h beyond) c.
Proof.
 intros Zlo Zhi.
 destruct lin3e248_opening_run.blank_interval as (L & x & y & V & (Y & Y1) & X & (VN & WV) & u & c & v & U & _ & C & B & R).
 pose proof (rear_bound 5 1 x y u c ltac:(lia) ltac:(change (4<=4);lia) Y U) as Z.
 pose proof (gap_ceiling 5 1 x y u c ltac:(lia) ltac:(change (4<=4);lia) C X U) as Y2.
 pose proof (proj2 (proj2 (scale_room 1))) as D2.
 change (3*p4 (S (sizeV (t0 1)))<=p4 (height 5))%Z in D2.
 assert (G:(Z.of_nat (afterV 5 1 x y u c)<=p4 (height 5))%Z) by (clear - Y1 Y2 D2;lia).
 pose proof (ready_five _ _ _ B (conj Z G) (ample_five V WV)) as F.
 destruct (next_pair 5 3 1 v ltac:(lia) enough5 ltac:(lia) (proj1 B)) as [_ A].
 set (h:=remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))) in *.
 set (g:=afterV 5 1 x y u c) in *.
 destruct (normalize_six 1 5 1 v g h beyond (left6 L) F) as (dst & P & S1).
 exists L,v,g,h,dst. split;[unfold h;eapply Nat.le_trans;[apply first_spend;exact VN|apply Nat.le_sub_l]|]. split;[exact (supply_slack z V Zlo Zhi WV)|]. split;[exact F|]. split.
 - eapply progress_trans;[|exact P]. eapply progress_trans;[exact R|].
   rewrite six_input. exact (A (left6 L) _).
 - split;[exact (Nat.le_succ_diag_r 5)|].
   split;[exact (Nat.le_trans 6 16 _ ltac:(lia) enough_pairs)|].
   exact S1.
Qed.
