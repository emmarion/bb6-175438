From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e116_abs lin3e216_room lin3e361_end lin3e213_contact lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e213_pair lin3e214_end lin3e216_five lin3e361_train lin3h04_contact lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma contact_floor ka g b :
 let q:=PK ka in (3<=ka)%nat -> short_space q g ->
 0<=Z.of_nat b<=3*p4 (S (countT ka)) ->
 value (sizeM ka) (contactD q g b)=valueE q g-Z.of_nat b /\
 p4 (lin3e216_five.height ka)<=3*trainOut (sizeM ka) (countT ka) (contactD q g b).
Proof.
 intros q K F (B0 & B1).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 assert (Vd:value (sizeM ka) (contactD q g b)=valueE q g-Z.of_nat b)
   by (unfold value,contactD;rewrite SM;lia).
 split;[exact Vd|].
 destruct (value_wide q g F) as (_ & Low).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 unfold trainOut. rewrite Vd.
 pose proof (trv_formula (countT ka) (valueE q g-Z.of_nat b)) as TR.
 unfold lin3e216_five.height. rewrite <-SM. unfold sizeE.
 replace (countT ka+(3+tailSize q))%nat with (3+(countT ka+tailSize q))%nat by lia.
 rewrite !lin3e214_end.p4plus. change (p4 3) with 64.
 rewrite fourS in CP,B1.
 pose proof (four_pos (countT ka)) as Pc.
 set (P1:=p4 (countT ka)) in *. set (T:=p4 (tailSize q)) in *.
 set (val:=valueE q g-Z.of_nat b) in *.
 assert (LV:27*T<=val) by (unfold val;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ P1 ltac:(lia) LV) as M1.
 assert (LP:4*P1<=T) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ P1 ltac:(lia) LP) as M2.
 set (TT:=trv (countT ka) val) in *. nia.
Qed.
Local Open Scope nat_scope.
