(* A child enters below its row: its value, its counter, and that it stands in the middle of its range. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require pair_start level_number line_descent.
From L3 Require Import row_table row_visit size_row token_balance.

Import line_descent row_visit level_number pair_place token_balance pair_start size_costs row_table row_ascent register_state price_register.
Local Open Scope nat_scope.
Definition childP n := S (depth n).
Definition exitSize n := trainExit (qHigh (level n)) (childP n).
Theorem line_sizes n : let t:=t0 n in
 20<=t /\ size_level.P0K (level n)=2*t+3 /\ upperP (level n)=16*t+40 /\ qHigh (level n)=32*t+84 /\ depth n=21*t+55 /\ exitSize n=53*t+142.
Proof. pose proof (sizes n). unfold exitSize,trainExit,childP,qHigh,level,upperP,Pnx,size_level.PK in *. cbv zeta. lia. Qed.
Local Open Scope Z_scope.
Lemma merge_cap P M : RegA P -> M<=11*p4 P ->
 KR P+tollL P+8+MRof P M<=2048*(p4 P*p4 P).
Proof.
 intros A B.
 destruct (price_charge.bill_form _ A M) as (Big & _ & Q & Pw & _).
 pose proof (price_charge.bill_below _ A M 730 ltac:(lia)) as Eq. rewrite Pw in Eq.
 pose proof (proj1 A) as H. pose proof (L_A P) as L.
 unfold MRof. rewrite (KR_R _ H) at 1. rewrite (UK_R _ H),(size_row.Tthr_R _ (proj1 (proj2 A))).
 set (a:=p4 P) in *. assert (1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Local Open Scope nat_scope.
Export merge_fee.
Import size_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cost_child P : RegA P ->
 child_cost.parentFee (2*P+3)<=1024*(p4 P*p4 P).
Proof.
 intros (R & C & D).
 rewrite (fee_R _ C D). pose proof (A_big _ R) as Big.
 pose proof (LpN_Z (2*P+3)) as H.
 replace (S (2*P+3)) with (P+P+4)%nat in H by lia. rewrite !p4plus in H. change (p4 4) with 256 in H. nia.
Qed.
Local Open Scope Z_scope.
Definition scales3 (q p:nat) := (10<=p /\ p+6<=q /\ q+2<=3*p)%nat.
