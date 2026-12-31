(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand e111_conv_to_int e126_to_e402_gate e134_to_i06_rear e331_to_e709_stage e478_to_e478_gen e131_to_f79_base
 e33_to_e108_tow.
From L3 Require lin3e105_skel lin3e35_kap lin3e707_cost lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f10_guard.
Import lin3e105_skel lin3e111_marg lin3e35_kap lin3e714_reserve lin3e714_step lin3e93_sweep lin3e126_read lin3f79_train.
Local Open Scope Z_scope.
Theorem end_r r X k h q s g k' h' q' :
 (1<=r)%Z -> 256<=X -> margin r X k h q 2 s ->
 BQ q<=Z.of_N g<=64*X ->
 after (k,h,q,2%nat) Long g=Some (k',h',q',rN g) ->
 exists d,Read s Long g d /\ margin r X k' h' q' (rN g) d.
Proof. intros R A F U E. exact (read_to r X k h q 2 s Long g _ _ _ _ R A ltac:(lia) F U E). Qed.
Definition snugR r k := margin r (p4 (PK k)).

End lin3f10_guard.

Module lin3f10_train.
Import lin3f79_train lin3e714_step lin3e105_skel lin3e35_kap lin3e707_cost lin3e17_val lin3e707_token lin3e707_train lin3e714_train lin3f10_guard
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem broad_train_r r k j h gs g :
 (1<=r)%Z -> 3<=k -> j<>KV -> Forall (broad k) gs -> broad k g ->
 forall q b s,q+length gs+1<=ceiling k ->
 snugR r k j h q b s ->
 exists d,Train s (gs++[g]) d /\ snugR r k j h (q+length gs+1) (rN g) d.
Proof.
 intros R K J L G q b s U F. destruct (large_scale k K) as (A & B & C).
 assert (W:Forall (broad k) (gs++[g])) by (apply Forall_app;auto).
 destruct (floor_train r (p4 (PK k)) j h (p4 (P0K k)) (gs++[g]) R ltac:(lia) J W q b s) as (d & T & M);[|exact F|].
 - apply small_cost;[lia|]. rewrite length_app. cbn [length]. unfold ceiling in U. unfold limit. lia.
 - exists d. split;[exact T|]. rewrite endRes_snoc,length_app,Nat.add_assoc in M. exact M.
Qed.
Theorem units_read_r r k j h p :
 (1<=r)%Z -> 3<=k -> j<>KV -> p<=PK k ->
 forall q s,snugR r k j h q 2 s ->
 exists d,Train s (dtsN p) d /\ snugR r k j h (q+p) 2 d.
Proof. intros R0 K J P. pose proof (large_scale k K). exact (six_train r (PK k) j h p R0 ltac:(unfold PK;lia) J (le_S _ _ P)). Qed.
End lin3f10_train.

Module lin3f10_body.
Import lin3f79_train lin3e111_int lin3e35_kap lin3e17_val lin3e707_token lin3e707_train lin3e709_body lin3f10_guard lin3f10_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* Both lean and fallen heads consist of broad gaps, the last with
   residue two, followed by a possibly shorter train of units. *)
Definition head_train k n ts :=
 exists gs g p,ts=(gs++[g])++dtsN p /\ n=length gs+1+p /\ p<=PK k /\
  Forall (broad k) gs /\ broad k g /\ lin3e105_skel.rN g=2.
Lemma head_read_r r k j h q s n ts :
 (1<=r)%Z -> 3<=k -> j<>KV -> q+n<=ceiling k ->
 head_train k n ts -> snugR r k j h q 2 s ->
 exists d,Train s ts d /\ snugR r k j h (q+n) 2 d.
Proof.
 intros R0 K J C (gs & g & p & -> & -> & P & A & B & G) F.
 destruct (broad_train_r r k j h gs g R0 K J A B q 2 s ltac:(lia) F) as (a & E & D).
 rewrite G in D. replace (q+(length gs+1+p)) with (q+length gs+1+p) by lia.
 destruct (units_read_r r k j h p R0 K J P (q+length gs+1) a D) as (d & T & M).
 exists d. exact (conj (train_app _ _ _ _ _ E T) M).
Qed.
Lemma lean_train k p t : P0K k<=p<PK k -> broad k (t-2)%N ->
 head_train k (PK k+1) (lin3e108_l1.leanGs p (PK k-p-1) t++dtsN p).
Proof.
 intros P T. unfold lin3e108_l1.leanGs.
 exists (map (fun i=>(6*lin3b1_jump.LpN (p+i))%N) (rev (seq 1 (PK k-p-1)))++[(t-2)%N]),(6*lin3b1_jump.LpN p)%N,p.
 split;[rewrite <-!app_assoc;reflexivity|].
 split;[rewrite length_app,length_map,length_rev,length_seq;cbn [length];lia|].
 split;[lia|]. split;[|exact (conj (inner_gap k p P) (six_res p))].
 apply Forall_app. split;[|constructor;auto].
 apply Forall_forall. intros g H. apply in_map_iff in H as (i & <- & I).
 rewrite <-in_rev in I. apply in_seq in I. apply inner_gap;lia.
Qed.
End lin3f10_body.

Module lin3f10_stage.
Import lin3f79_train lin3e35_kap lin3e17_val lin3e707_train lin3e708_shape lin3e709_body lin3f10_guard lin3f10_train lin3f10_body lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma core_read_r r k G n m o j h q s :
 (1<=r)%Z -> 3<=k -> j<>KV -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snugR r k j h q 2 s ->
 exists d,Train s (core k o) d /\ snugR r k j h (q+length (core k o)) 2 d.
Proof.
 intros R0 K J C D F. destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - cbn [core]. rewrite dtsN_length. exact (units_read_r r k j h _ R0 K J (le_n _) _ _ F).
 - cbn [core]. rewrite app_length,dtsN_length.
   assert (H:length (lin3e108_l1.leanGs p (PK k-p-1) t)=PK k-p-1+2).
   { unfold lin3e108_l1.leanGs. rewrite app_length,length_map,length_rev,length_seq. reflexivity. }
   rewrite H. replace (q+(PK k-p-1+2+p)) with (q+(PK k+1)) by lia.
   exact (head_read_r r k j h q s (PK k+1) _ R0 K J ltac:(lia) (lean_train k p t L T) F).
Qed.
End lin3f10_stage.
