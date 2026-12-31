From L3 Require Import e37_to_e127_toti e134_to_i06_rear e137_to_e293_walk e227_to_e373_lift e21_to_e196_balance e83_to_e105_model.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e478_seed lin3e477_index.
From L3 Require Export lin3e705_end.
Import lin3e37_lean lin3e451_pairs lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e83_law lin3e478_seed lin3e478_ratio.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma seed_casesO o m :
 let k:=m+3 in
 1<=tailSeedO o m<8 /\ bracket (cqK k) (start_at k (tailOffsetO o m)) (tailSeedO o m).
Proof.
 intro k. split.
 - unfold tailSeedO,leftCountO. destruct (Nat.even m),(Nat.even (cntA m o));lia.
 - apply seed_bracket;[unfold k;lia|].
   unfold tailOffsetO,tailSeedO,leftCountO. destruct (Nat.even m),(Nat.even (cntA m o));intuition (try reflexivity;try discriminate).
Qed.
Lemma align_lastO o m i u :
 let k:=m+3 in cntA m o+origin o=i+2+2*u+leftCountO o m ->
 (start_at k (tailOffsetO o m)+8*Z.of_nat u=pK k+6-4*Z.of_nat i)%Z.
Proof.
 intros k E. pose proof (list_length o m) as H. cbv zeta in H. replace (S m+2) with k in H by (unfold k;lia).
 unfold start_at,tailOffsetO. destruct (Nat.even m);lia.
Qed.
Lemma turns_specO o m h : 2*h+4<=cntA m o ->
 let u:=turnsLeftO o m h in 1<=u /\ cntA m o=2*h+2*u+leftCountO o m.
Proof.
 intros H u. unfold u,turnsLeftO,leftCountO.
 destruct (Nat.even (cntA m o)) eqn:E.
 - apply Nat.even_spec in E. destruct E as [a Ea].
   replace (cntA m o-2*h-2) with ((a-h-1)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - assert (T:Nat.odd (cntA m o)=true) by (unfold Nat.odd;rewrite E;reflexivity).
   apply Nat.odd_spec in T. destruct T as [a Ea].
   replace (cntA m o-2*h-1) with ((a-h)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
Qed.
(* Moving the head forward by d pairs consumes exactly d turns. *)
Lemma turns_gap o m h k d : h+d=k -> 2*k+4<=cntA m o ->
 turnsLeftO o m h=turnsLeftO o m k+d.
Proof.
 intros E N. destruct (turns_specO o m h ltac:(lia)) as (_ & A).
 destruct (turns_specO o m k N) as (_ & B). lia.
Qed.
Definition trailEnd o m := cntA m o+origin o-leftCountO o m.
(* A pass through the trail ends at the same place from every pair. What it leaves there are the words os. *)
Definition tailAt o m l os R dst :=
 TrL (S m+2) (trailEnd o m) (tailSeedO o m+1) (L6K (S m+2)) os R (leftFrom (S m+2) (trailEnd o m) l) dst.
Definition exactRoom k i t (g:N) :=
 (4*((tokJ k (i+2) (t+2)-14)/3)+12<=Z.of_N g)%Z.
(* what is left of the gap after one object has gone into it *)
Definition leanGap k i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ k (i+2) (t+2)-14)/3)-12).
