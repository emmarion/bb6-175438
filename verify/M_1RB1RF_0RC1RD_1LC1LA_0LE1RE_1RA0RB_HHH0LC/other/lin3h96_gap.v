From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e105_skel lin3e83_law lin3e92_crossz lin3e213_train lin3e221_blocks lin3e223_place lin3e223_cycle lin3e223_token lin3e224_rear lin3e227_relay lin3f16_price lin3e93_sweep.
Local Open Scope nat_scope.
Lemma cap_positive k : (0<capK k)%Z.
Proof.
 unfold capK,p2. rewrite Z.shiftl_1_l.
 pose proof (Z.pow_nonneg 2 (4*pK k+7) ltac:(lia)). lia.
Qed.
Theorem crossing_gap k i t s m :
 (3<=k)%nat -> gates k i t -> enables k (nextEight i) (twoExtra t) -> carryData k i t s m ->
 let w:=lowerGap k (nextEight i) (twoExtra t) (bigToken s m) in
 (2*p4 (upperP k)<=Z.of_nat w<=64*p4 (upperP k))%Z /\ rN (N.of_nat w)=3%nat.
Proof.
 intros K G En C w.
 destruct (carried_token k i t s m K G C) as ((Lo & Hi) & Md).
 destruct (lower_room k (nextEight i) (twoExtra t) (bigToken s m) K En ltac:(lia)) as (_ & L2 & E3).
 fold w in L2,E3.
 pose proof (cap_positive k) as Cp. pose proof (proj2 En) as T.
 pose proof (four_pos (upperP k)) as Fp.
 set (X:=Z.of_N (bigToken s m)) in *. set (Y:=p4 (upperP k)) in *.
 set (tk:=tokJ k (nextEight i) (2+twoExtra t)) in *.
 split;[clearbody X Y tk w;lia|].
 unfold rN.
 assert (R:(Z.of_nat w mod 4=3)%Z).
 { clearbody X Y tk w. clear - E3 Md.
   pose proof (Z.div_mod (X-2) 4 ltac:(lia)) as D1. rewrite Md in D1.
   pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D2.
   pose proof (Z.mod_pos_bound (Z.of_nat w) 4 ltac:(lia)). lia. }
 assert (R2:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact R). lia.
Qed.
