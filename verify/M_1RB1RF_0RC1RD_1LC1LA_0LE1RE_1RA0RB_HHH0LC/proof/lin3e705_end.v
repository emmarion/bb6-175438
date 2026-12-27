From L3 Require Import e105_to_e707_train e36_to_e78_old e451_to_e451_guard e74_to_e196_spill e83_to_e89_tokj.
From Coq Require Import Arith Lia ZArith.
From L3 Require lin3e35_kap lin3e36_res lin3e134_tok lin3e478_seed.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e134_tok lin3e137_cnt lin3e477_index lin3e478_seed lin3e478_ratio.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leftCount m := if Nat.even (cntA m false) then 2 else 1.
Definition tailOffset m : Z := ((if Nat.even m then 19 else 17)+4*Z.of_nat (leftCount m))%Z.
Definition tailSeed m := if Nat.even m then 2*leftCount m else 2*leftCount m-1.
Lemma seed_cases m :
 let k:=m+3 in
 1<=tailSeed m<8 /\ bracket (cqK k) (start_at k (tailOffset m)) (tailSeed m).
Proof.
 intro k. split.
 - unfold tailSeed,leftCount. destruct (Nat.even m),(Nat.even (cntA m false));lia.
 - apply seed_bracket;[unfold k;lia|].
   unfold tailOffset,tailSeed,leftCount. destruct (Nat.even m),(Nat.even (cntA m false));intuition (try reflexivity;try discriminate).
Qed.
Lemma align_last m i u :
 let k:=m+3 in cntA m false=i+2+2*u+leftCount m ->
 (start_at k (tailOffset m)+8*Z.of_nat u=pK k+6-4*Z.of_nat i)%Z.
Proof.
 intros k E. pose proof (last_margin m false) as H. fold k in H.
 unfold expZ,last_index in H. cbn [Nat.add] in H.
 unfold start_at,tailOffset. lia.
Qed.
Lemma fits_end m a u :
 let k:=m+3 in 4<=a -> cntA m false=i0K k+a+2*u+leftCount m ->
 fitsK k (a+2*u-1).
Proof.
 intros k A E. pose proof (last_margin m false) as H. fold k in H.
 unfold expZ,last_index,pK in H. unfold fitsK,PbK.
 assert (D:1<=leftCount m) by (unfold leftCount;destruct (Nat.even (cntA m false));lia).
 destruct (Nat.even m);lia.
Qed.
Definition turnsLeft m h := (cntA m false-2*h-leftCount m)/2.
Lemma turns_spec m h : 2*h+4<=cntA m false ->
 let u:=turnsLeft m h in 1<=u /\ cntA m false=2*h+2*u+leftCount m.
Proof.
 intros H u. unfold u,turnsLeft,leftCount.
 destruct (Nat.even (cntA m false)) eqn:E.
 - apply Nat.even_spec in E. destruct E as [a Ea].
   replace (cntA m false-2*h-2) with ((a-h-1)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - assert (T:Nat.odd (cntA m false)=true) by (unfold Nat.odd;rewrite E;reflexivity).
   apply Nat.odd_spec in T. destruct T as [a Ea].
   replace (cntA m false-2*h-1) with ((a-h)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
Qed.
