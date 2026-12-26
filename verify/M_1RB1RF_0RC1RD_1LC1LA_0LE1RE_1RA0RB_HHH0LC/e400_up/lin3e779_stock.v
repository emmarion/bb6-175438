From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e227_room lin3e288_class lin3e34_tr lin3e41_tow lin3e520_gaps lin3e570_lift lin3e572_start lin3e584_plan lin3e584_row lin3e648_wide lin3e687_row lin3e779_back lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e687_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed lin3e606_gate.LevelInv.
From L3 Require Import lin3e572_start lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt.
From L3 Require Import lin3e779_back lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e606_gate.LevelInv.
From L3 Require Import lin3e648_wide lin3e288_class lin3e227_room lin3e34_tr lin3e213_train lin3e214_end lin3e216_room lin3e570_lift lin3e520_gaps lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma receipt_floor n Q p e t u f w y R :
 1<=u -> receipt n Q p e t u f w y R ->
 (p4 (S (u+e))<=Z.of_nat y)%Z.
Proof.
 intros U (ds & ss & Bs & C & x & v & _ & _ & _ & _ & _ & _ & _ & Price).
 destruct t.
 - destruct Price as [[L _] _]. replace (S (u+e)) with (S (S (u-1+e))) by lia. exact L.
 - exact (proj2 (proj1 Price)).
Qed.
Theorem receipt_slots k z u y :
 let d:=profile k z in let e:=dbAt k z in
 7<=k -> z+6<=k -> 2<=u -> (p4 (S (u+e))<=Z.of_nat y)%Z ->
 emptySlots d (amount k z) 1 (N.of_nat y) (lin3e520_gaps.fresh (y+2)) nil.
Proof.
 intros d e K L U B. destruct (profiles k z K ltac:(lia)) as (Lv & Reg & _).
 fold d in Lv,Reg.
 set (C:=dP d).
 assert (E:6+(C+C)<=S (u+e)).
 { unfold e. change (6+(C+C)<=S (u+S (altitude k z+PEof C))). unfold PEof. lia. }
 split.
 - apply fresh_present.
   change (B0of C (dM d)<=Z.of_N (N.of_nat (y+2-2)))%Z.
   apply large_B0;[exact Reg|exact (max_width _ Lv)|].
   pose proof (compare_p4 _ _ E) as T.
   rewrite p4plus,(p4plus C C) in T. change (p4 6) with 4096%Z in T.
   pose proof (four_pos C). nia.
 - replace (N.of_nat y) with (N.of_nat (y+2-2)) by lia. split;reflexivity.
Qed.
