(* The price of a level and the size of its register are the same number on two scales. *)
From L3 Require register_late level_death.
From L3 Require Import visit_contact counter_levels counter_level.
From L3 Require counter_visit_gap.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require child_behind_parent counter_visit level_number pair_first pinch_register size_level register_state.
Import register_late level_death counter_level_numbers visit_contact level_number size_level register_state.
Local Open Scope Z_scope.
Local Opaque P0K lp register_late.aL.

(* The level price and the sequence size are the same coordinate
   at different scales. This includes the initial sequence. *)
Lemma level_price m : P0K (level m)=(8*lp (S m)+23)%nat.
Proof.

 unfold level. rewrite (counter_visit_gap.P0K_real (S (S m)) ltac:(lia)),(register_late.lp_S (S m)). lia.
Qed.

(* Every part of the credit is at most a small multiple of 4^(2 P0K + 2). *)
Lemma credit_limit m : credit m<=p4 (2*P0K (level m)+12).
Proof.
 pose proof (proj2 (proj2 (counter_levels.level_time (S m) ltac:(lia)))) as A. pose proof (level_price m) as P. pose proof (register_late.lp_S (S m)) as S'.
 pose proof (lev_pa (S (S m))) as Pa. pose proof (counter_visit.visitV_le (S (S m)) ltac:(lia) 0) as V.
 pose proof (counter_first_gap.KdU_bnd (P0K (level m)) ltac:(lia)) as K. pose proof (LpN_Z (P0K (level m))) as L. pose proof (LpN_Z (lp (S (S m)))) as L1.
 unfold credit,rowPrice,startPrice. rewrite turn_val. unfold size_costs.LN_. fold (level m). cbv zeta. set (t:=P0K (level m)) in *.
 replace (2*t+12)%nat with (10+(2*t+2))%nat by lia. rewrite p4plus. change (p4 10) with 1048576. replace (S (pair_first.wide t)) with (2*t+2)%nat by (unfold pair_first.wide;lia).
 set (J:=p4 (2*t+2)) in *.
 assert (B:forall z,(z<=2*t+2)%nat -> p4 z<=J) by (intros;apply compare_p4;lia). pose proof (pow4_lin (2*t+2)) as Lin. fold J in Lin.
 pose proof (B (S t) ltac:(lia)). pose proof (B (S (lp (S (S m)))) ltac:(lia)). pose proof (B (2*lp (S (S m))+4)%nat ltac:(lia)) as V1. pose proof (B (4*lp (S m)+12)%nat ltac:(lia)) as A1.
 unfold child_behind_parent.FF in A. rewrite Z.pow_2_r,<-p4plus in A.
 replace (2*lp (S m)+4+2+(2*lp (S m)+4+2))%nat with (4*lp (S m)+12)%nat in A by lia. pose proof (four_pos (2*lp (S m)+4+2)).
 rewrite counter_level_numbers.double_power in V1. change (p4 4) with 256 in V1. lia.
Qed.
(* The bound on the cells passed at the start of a level, at any height e above a row. *)
Theorem meter_limit m e : (13*P0K (level m)+17<=e)%nat -> pinch_register.startCap m<=p4 (e-7).
Proof.
 intro E. pose proof (level_price m). pose proof (counter_visit_gap.P0K_real (S m) ltac:(lia)).
 pose proof (compare_p4 (6+PK (S m+2)) (e-7) ltac:(unfold PK;lia)) as C. rewrite p4plus in C. exact C.
Qed.
