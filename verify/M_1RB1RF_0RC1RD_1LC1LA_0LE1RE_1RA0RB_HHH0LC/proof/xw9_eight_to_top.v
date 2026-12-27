(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e20_to_ex5_tie e343_to_e695_law e445_to_i49_final e565_to_exv_law e649_to_ya6_rows exv_to_exv_rows exv_to_yb1_paid
 w12_to_w14_rootg w41_to_xt7_root x12_to_yb7_date xs7_to_xw4_visit xw9_base_to_base.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw9_eight.
(* The dates of rows two and three at level 8: 3369 (deadline 3392) and 838 (deadline 840), row three under its price at its date.
   At level 8 the date bounds of lin3xw9_top.nat_up fail; the root and the two cuts are compared once, with the integers of lin3y03_num. *)
Definition X8 : Z := lin3y03_num.scaleT 8.
Lemma cut0 : lin3w48_fast.cutE (lin3w48_fast.direct 8 X8 0) 3369 3392 X8=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cut1 : lin3w48_fast.cutE (lin3w48_fast.direct 8 X8 1) 838 840 X8=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma rM_S k j : lin3xu0_row.rM k (S j)=lin3e565_tail.thirdLength (lin3xu0_row.rU k j). Proof. reflexivity. Qed.
Lemma two_names k : lin3xu0_row.rU k 0=lin3e653_start.horizonX k /\ lin3xu0_row.rU k 1=lin3e653_start.horizonY k. Proof. split;reflexivity. Qed.
Lemma cut_facts8 j U M u m : Z.of_nat u=U -> Z.of_nat m=M -> lin3w48_fast.cutE (lin3w48_fast.direct 8 X8 j) U M X8=true ->
 exists h,u=S h /\ lin3w11_rows.safeN 8 j h /\ lin3w11_rows.highN 8 j (S h) (S h/2) /\ u<m.
Proof.
 intros EU EM T. rewrite lin3w48_fast.cut_e in T. destruct (lin3w12_level.cut_facts 8 j u m U M X8 ltac:(clear;lia) (lin3y03_num.scale_ok 8) EU EM T) as (h & A & B & C & _ & _ & _ & _ & D).
 exists h. exact (conj A (conj B (conj C D))).
Qed.
Lemma date0 : lin3xu0_row.rU 8 0=3369.
Proof.
 destruct (cut_facts8 0 3369 3392 (Z.to_nat 3369) (Z.to_nat 3392) ltac:(clear;lia) ltac:(clear;lia) cut0) as (h & E & S0 & H1 & _).
 pose proof (proj1 (lin3w11_rows.second_cut 8 h ltac:(clear;lia) S0 H1)) as A. rewrite (proj1 (two_names 8)),A,<-E. clear. lia.
Qed.
Lemma date1 : lin3xu0_row.rU 8 1=838 /\ lin3xu0_row.rU 8 1<lin3xu0_row.rM 8 1 /\ (lin3xv6_kind.rowToll 8 1<=lin3xv6_kind.price 8 1)%Z.
Proof.
 destruct (cut_facts8 1 838 840 (Z.to_nat 838) (Z.to_nat 840) ltac:(clear;lia) ltac:(clear;lia) cut1) as (h & E & S0 & H1 & _).
 assert (M:lin3xu0_row.rM 8 1=840) by (rewrite rM_S,date0;reflexivity).
 destruct (lin3w11_rows.third_cut 8 h ltac:(clear;lia) ltac:(rewrite <-(proj1 (two_names 8)),<-rM_S,M,<-E;clear;lia) S0 H1) as (A & _ & Pd).
 assert (R:lin3xu0_row.rU 8 1=838) by (rewrite (proj2 (two_names 8)),A,<-E;clear;lia).
 split;[exact R|]. split;[rewrite R,M;clear;lia|]. rewrite <-(proj2 (two_names 8)) in Pd. exact Pd.
Qed.
End lin3xw9_eight.

Module lin3xw9_top.
(* TopSafe k for every k >= 8, NatUp k for every k >= 9, topDates k for every k >= 8.
   top_safe : the three top prices from lin3xw9_base.safe_top0/1/2 through lin3xu0_row.row_safe; row 0's deadline from lin3xw9_root.deadline
              (row 0 is under its ceiling at Lk (k-5) - 1 by the down_safe chain, prices_low).
   nat_up   : row k-8 is over its toll, hence over its ceiling, at date 3364 (lin3xw9_base.high_top3, lin3w11_rows.row_paid, lin3xu0_row.over_toll).
   At k = 8 NatUp fails (the depth-3 row crosses at 3369): there the dates are the numbers of lin3xw9_eight (dates8: 3369, 838, 207).
   prices_low repeats the chain inside lin3xw7_top.natlow_of_top (which needs the deadline as an input). *)
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation dM := lin3e41_tow.dM.
Local Notation Lk := lin3xw3_top.Lk.
Lemma top0 k : 8<=k -> (rowPrice (rD k (k-5)) (rR k (k-5)) 48<=dM (rD k (k-5)))%Z.
Proof. intro K. pose proof (lin3xw9_base.safe_top0 (k-5)) as S. replace (k-5+5) with k in S by lia. exact (lin3xu0_row.row_safe k (k-5) 48 ltac:(lia) ltac:(lia) S 48 (le_n _)). Qed.
Lemma top1 k : 8<=k -> (rowPrice (rD k (k-6)) (rR k (k-6)) 206<=dM (rD k (k-6)))%Z.
Proof. intro K. pose proof (lin3xw9_base.safe_top1 (k-6)) as S. replace (k-6+6) with k in S by lia. exact (lin3xu0_row.row_safe k (k-6) 206 ltac:(lia) ltac:(lia) S 206 (le_n _)). Qed.
Lemma top2 k : 8<=k -> (rowPrice (rD k (k-7)) (rR k (k-7)) 837<=dM (rD k (k-7)))%Z.
Proof. intro K. pose proof (lin3xw9_base.safe_top2 (k-7)) as S. replace (k-7+7) with k in S by lia. exact (lin3xu0_row.row_safe k (k-7) 837 ltac:(lia) ltac:(lia) S 837 (le_n _)). Qed.

Lemma prices_low k : 8<=k -> forall i,i<=k-5 -> (rowPrice (rD k (k-5-i)) (rR k (k-5-i)) (Lk i-1)<=dM (rD k (k-5-i)))%Z.
Proof.
 intros K i. induction i as [|i IH];intro I.
 - rewrite Nat.sub_0_r. exact (top0 k K).
 - destruct i as [|[|e]].
   + replace (k-5-1) with (k-6) by lia. exact (top1 k K).
   + replace (k-5-2) with (k-7) by lia. exact (top2 k K).
   + specialize (IH ltac:(lia)). replace (k-5-S (S e)) with (S (k-5-S (S (S e)))) in IH by lia.
     pose proof (lin3xw7_link.down_safe k (k-5-S (S (S e))) _ ltac:(lia) ltac:(lia) IH) as D.
     pose proof (lin3xw7_top.Lk_pos (S (S e))) as P.
     replace (4*(Lk (S (S e))-1+3)) with (Lk (S (S (S e)))-1) in D by (change (Lk (S (S (S e)))) with (4*Lk (S (S e))+9);lia). exact D.
Qed.

Theorem top_safe k : 8<=k -> lin3xw7_top.TopSafe k.
Proof.
 intro K. split;[|split;[exact (top0 k K)|split;[exact (top1 k K)|exact (top2 k K)]]].
 apply lin3xw9_root.deadline;[exact K|]. pose proof (prices_low k K (k-5) (le_n _)) as P. replace (k-5-(k-5)) with 0 in P by lia. exact P.
Qed.

Theorem nat_up k : 9<=k -> lin3xw3_top.NatUp k.
Proof.
 intro K. exists 3364. split;[lia|]. pose proof (lin3xw9_base.high_top3 (k-9)) as H. replace (k-9+9) with k in H by lia. replace (S (k-9)) with (k-8) in H by (clear - K;lia).
 pose proof (lin3w11_rows.row_paid k (k-8) (rD k (k-8)) (rR k (k-8)) 3364 ltac:(clear - K;lia) (lin3xu0_row.row_is k (k-8) ltac:(clear - K;lia) ltac:(clear - K;lia)) H) as P.
 exact (lin3xu0_row.over_toll k (k-8) _ ltac:(clear - K;lia) ltac:(clear - K;lia) P).
Qed.

Theorem natlow k : 8<=k -> lin3xw3_top.NatLow k.
Proof. intro K. exact (lin3xw7_top.natlow_of_top k K (top_safe k K)). Qed.

Theorem dates8 : lin3xu0_row.rU 8 0=3369 /\ lin3xu0_row.rU 8 1=838 /\ lin3xu0_row.rU 8 2=207.
Proof.
 split;[exact lin3xw9_eight.date0|]. split;[exact (proj1 lin3xw9_eight.date1)|].
 pose proof (lin3xw3_top.low_all 8 ltac:(clear;lia) (natlow 8 ltac:(clear;lia)) 2 ltac:(clear;lia)) as L. replace (8-5-2) with 1 in L by (clear;lia). change (lin3xw3_top.Lk 1) with 207 in L.
 pose proof (lin3xw3_top.date_le 8 2 ltac:(clear;lia)) as U. rewrite lin3xw9_eight.rM_S,(proj1 lin3xw9_eight.date1) in U. change (lin3e565_tail.thirdLength 838) with 207 in U. clear -L U. lia.
Qed.
Lemma top_dates8 : lin3xv6_cover.topDates 8.
Proof.
 destruct dates8 as (A & B & C). destruct (proj2 lin3xw9_eight.date1) as (Lt & Pd). unfold lin3xv6_cover.topDates. replace (8-7) with 1 by lia. replace (8-6) with 2 by lia. replace (8-5) with 3 by lia.
 pose proof (lin3xw3_top.low_all 8 ltac:(clear;lia) (natlow 8 ltac:(clear;lia)) 3 ltac:(clear;lia)) as L3. replace (8-5-3) with 0 in L3 by lia. change (lin3xw3_top.Lk 0) with 49 in L3.
 pose proof (lin3xw3_top.date_le 8 3 ltac:(clear;lia)) as U3. assert (M3:lin3xu0_row.rM 8 3=49) by (rewrite lin3xw9_eight.rM_S,C;reflexivity).
 assert (E3:lin3xu0_row.rU 8 3=49) by lia. rewrite E3,M3,C. split;[rewrite B;reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[right;split;[(clear - Lt;lia)|exact Pd]|reflexivity].
Qed.
Theorem top_dates k : 8<=k -> lin3xv6_cover.topDates k.
Proof. intro K0. destruct (Nat.eq_dec k 8) as [->|Ne];[exact top_dates8|]. assert (K:9<=k) by lia. exact (lin3xw3_top.top_of k ltac:(lia) (natlow k ltac:(lia)) (nat_up k K)). Qed.
End lin3xw9_top.
