From BusyCoq Require Individual62 TM.
From L3 Require lin3e212_place lin3e218_pair lin3e218_return lin3e219_path lin3e220_path lin3e221_blocks lin3e221_five lin3e221_full lin3e221_loop lin3e221_moves lin3e221_next lin3e221_partial lin3e221_place lin3e221_start lin3e222_five lin3e222_pair lin3e223_eight lin3e223_five lin3e223_place lin3e223_return lin3e224_cross lin3e224_five lin3e224_guard lin3e224_merge lin3e224_rear lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e212_place lin3e218_pair lin3e218_return lin3e219_path lin3e221_blocks lin3e221_place lin3e221_full lin3e221_partial lin3e221_loop lin3e221_start lin3e221_moves lin3e221_next lin3e221_five lin3e222_pair lin3e223_place lin3e222_five lin3e223_return lin3e223_eight lin3e224_guard lin3e224_cross lin3e224_merge lin3e224_rear lin3e224_five lin3e220_path lin3e223_five lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque gapAfter lin3e220_choice.countM lin3e220_choice.residueM realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque upperRemainder upperReturn newGap lin3e223_lower.nextRear highState lin3e92_inv.remT qHigh.
Local Opaque upperOK highPaid.
Local Opaque lin3e222_child.ascent pending blocks lin3e222_values.childNumbers suffix8 bigToken.
Theorem reach_merge L v g h r c :
 ready_pair 1 5 1 v g h ->
 PairInv 1 count5 3 0 (Placed (tailgap 5 1 v)) L (rearTrains 1 g h r) c ->
 exists s m u x rho a,
 let y:=upperRemainder 5 s (lin3e222_five.behind v g) in
 let dst:=highState 5 (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x)
   y (suffix8 1 1 v g h r) rho a in
 carryData 5 9 0 s m /\ carryData 5 17 2 u x /\
 (p4 (depth 1)<=3*Z.of_nat y)%Z /\ upperOK 5 d24 /\
 highPaid 5 d24 rho a /\ c -[tm]->+ dst.
Proof.
 intros H I.
 pose proof enough_pairs as J.
 destruct (three_pairs 1 count5 3 5 9 1 v g h L r c eq_refl ltac:(lia) H fit12 (le_n 9) I)
   as (c12 & A & B).
 set (R:=suffix8 1 1 v g h r).
 set (F:=frozenM 5 11 1 (realGap 1 1 v g) R).
 destruct (pair_step 1 count5 6 _ _ _ _ _ _ L F c12 ltac:(lia) move14 B) as (c14 & X & Y).
 destruct (pay16 _ _ _ H) as (C & G).
 destruct (carry_pair 1 count5 7 13 2 w14 (behind v g) L R
   c14 enough_pairs fit16 (le_n 13) merge15 test15 C Y) as (_ & s & m & U & P).
 destruct (first_cycle 1 count5 8 21 2 w14 s m (behind v g) L R
   ltac:(change (5<=16);lia) room24 fit24 (le_n 21) tokens16
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia)) test15 U G)
   as (T & _ & _ & u & x & Num & Path).
 destruct (second_merge 5 9 0 s m u x (pending 5 count5 12 L) (blocks 5 23 4)
    (upperRemainder 5 s (behind v g)) R
    ltac:(lia) (gates_five 9 0 ltac:(lia) ltac:(lia) ltac:(lia))
    (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia)) margin9 exp9 U Num
    (high_room 1 _ T)) as (D & rho & a & Z0 & Run).
 exists s,m,u,x,rho,a. cbv zeta.
 split;[exact U|]. split;[exact Num|]. split;[exact T|]. split;[exact D|]. split;[exact Z0|].
 pose proof (progress_trans _ _ _ _ A X) as P1.
 pose proof (progress_trans _ _ _ _ P1 P) as P2.
 pose proof (progress_trans _ _ _ _ P2 Path) as P3.
 exact (progress_trans _ _ _ _ P3 Run).
Qed.
