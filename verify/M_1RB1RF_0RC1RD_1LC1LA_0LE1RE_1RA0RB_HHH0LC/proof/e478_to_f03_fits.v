(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import e134_to_i06_rear e21_to_e196_balance e37_to_e127_toti e478_to_e478_gen e83_to_e105_model e89_to_e701_range.
From L3 Require lin3e221_loop lin3e705_end.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e478_moves.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e134_fast.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition plan ka y k := map fst (endW ka y (S k)).
Lemma plan_length ka y k : length (plan ka y k)=S k.
Proof.
 assert (L:forall c p t x a w acc, length (genR c p x t a w acc)=t+length acc).
 { intros c p t. induction t;intros;[reflexivity|].
   cbn [genR]. rewrite IHt. cbn [length]. lia. }
 unfold plan,endW. rewrite map_length,L. cbn [length]. lia.
Qed.
Local Opaque endW.
End lin3e478_moves.

Module lin3f01_tight.
Import lin3e92_inv lin3e83_law lin3e134_fast lin3e134_inst lin3e37_lean lin3e108_l1s lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope Z_scope.
Lemma head_tight c p X m o W tl :
 chkW c p X (m+2) ((m,o,W)::tl)=true -> roomb p (m+1) m o=true ->
 chkW c p X (m+1) ((m,o,W)::tl)=true.
Proof.
 cbn [chkW]. intros H R.
 apply andb_true_iff in H. destruct H as [H F].
 apply andb_true_iff in H. destruct H as [H E].
 apply andb_true_iff in H. destruct H as [H D].
 apply andb_true_iff in H. destruct H as [H C].
 apply andb_true_iff in H. destruct H as [A B].
 rewrite A,C,R,E,F.
 replace (m <? m+1)%nat with true by (symmetry;apply Nat.ltb_lt;lia).
 reflexivity.
Qed.
Definition firstCount ka y a k := final_count (cqK ka) (start_at ka y) a k.
Definition firstTag ka y a k :=
 tag (cqK ka) (2*pK ka+2) (start_at ka y+8*Z.of_nat k) (firstCount ka y a k).
Definition firstRoom ka y a k n :=
 roomb (2*pK ka+2) n (firstCount ka y a k) (firstTag ka y a k)=true.
Lemma slack_room ka y a k n :
 (firstCount ka y a k+2<=n)%nat -> firstRoom ka y a k n.
Proof.
 intro H. unfold firstRoom,roomb. apply orb_true_iff. left. apply Nat.ltb_lt. lia.
Qed.
Lemma full_room ka y a k n :
 firstTag ka y a k=None -> firstRoom ka y a k n.
Proof.
 intro H. unfold firstRoom,roomb. rewrite H. apply orb_true_r.
Qed.
Theorem tight_chk ka y a k n :
 (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
 (firstCount ka y a k+1<=n)%nat -> firstRoom ka y a k n ->
 chkW (cqK ka) (2*pK ka+2) (start_at ka y+8*Z.of_nat (S k)) n (endW ka y (S k))=true.
Proof.
 intros A B N R.
 destruct (all_schedules ka y a k A B) as (_ & _ & (tl & E) & C).
 replace (start_at ka y+8*Z.of_nat (S k)) with (start_at ka y+8*Z.of_nat k+8) by lia.
 fold (firstCount ka y a k) in E,C. set (m:=firstCount ka y a k) in *.
 destruct (le_lt_dec (m+2) n) as [L|L];[exact (C n L)|].
 assert (X:n=(m+1)%nat) by lia. subst n.
 pose proof (C (m+2)%nat (le_n _)) as H. rewrite E in H |- *. unfold entry in H |- *.
 apply head_tight;[exact H|]. exact R.
Qed.
Theorem tight_ready ka y b k i n g :
 (3<=ka)%nat -> (1<=b<8)%nat -> bracket (cqK ka) (start_at ka y) b ->
 (firstCount ka y b k+1<=n)%nat -> firstRoom ka y b k n ->
 start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i ->
 expOK i (n+1) -> (L6K ka<=g)%N -> trlOK ka i n g (plan ka y k).
Proof.
 intros K B H N R X E G. exact (trl_of_chkW ka K _ _ _ n _ g
   (tight_chk ka y b k n B H N R) X (le_n n) E G).
Qed.
Lemma price_tight k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=1280*Yq k i (2+t) ->
 limit x t<=price (cqK k) t.
Proof.
 intros E X Z0 Y.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)) in *.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 assert (H:0<2^e) by (apply Z.pow_pos_nonneg;lia).
 assert (A:2^pK k=256*(limit x t*2^e)).
 { unfold limit. rewrite <-Z.pow_add_r by lia.
   change 256 with (2^8). rewrite <-Z.pow_add_r by lia.
   f_equal. unfold e. lia. }
 assert (B:5*Yq k i (2+t)=price (cqK k) t*2^e).
 { unfold Yq,price. rewrite p2_pow. fold e.
   replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia. ring. }
 rewrite A in Y.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ H)). lia.
Qed.
Theorem count_tight k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a ->
 expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i ->
 2^pK k<=1280*Yq k i (2+t) ->
 (firstCount k y a v+1<=t)%nat.
Proof.
 intros A B E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & L & _) & _).
 pose proof (price_tight k i t (start_at k y+8*Z.of_nat v) E ltac:(lia) H D) as F.
 unfold firstCount.
 destruct (le_dec t (final_count (cqK k) (start_at k y) a v)) as [J|J].
 - pose proof (below_price _ _ _ _ H J L). lia.
 - lia.
Qed.
Lemma tag_full c p x m :
 0<=x -> 4*limit x (m+1)<=3*price c (m+1) -> tag c p x m=None.
Proof.
 intros X H. unfold tag,vSW.
 replace (p2 (x+8*Z.of_nat (m+1)+2)) with (4*limit x (m+1)).
 2:{ rewrite p2_pow. unfold limit.
     replace (x+8*Z.of_nat (m+1)+2) with (2+(x+8*Z.of_nat (m+1))) by lia.
     rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 replace (22185*c*(1021*1021^Z.of_nat m)) with (3*price c (m+1)).
 2:{ unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (1021^Z.of_nat 1) with 1021. ring. }
 destruct (Z.leb_spec (4*limit x (m+1)) (3*price c (m+1)));[reflexivity|lia].
Qed.
Lemma price_full k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 4*2^pK k<=3840*Yq k i (2+t) ->
 4*limit x t<=3*price (cqK k) t.
Proof.
 intros E X Z0 Y.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)) in *.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 assert (H:0<2^e) by (apply Z.pow_pos_nonneg;lia).
 assert (A:2^pK k=256*(limit x t*2^e)).
 { unfold limit. rewrite <-Z.pow_add_r by lia.
   change 256 with (2^8). rewrite <-Z.pow_add_r by lia.
   f_equal. unfold e. lia. }
 assert (B:5*Yq k i (2+t)=price (cqK k) t*2^e).
 { unfold Yq,price. rewrite p2_pow. fold e.
   replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia. ring. }
 rewrite A in Y.
 assert (G:4*limit x t*2^e<=3*price (cqK k) t*2^e) by lia.
 exact (proj2 (Z.mul_le_mono_pos_r _ _ _ H) G).
Qed.
End lin3f01_tight.

Module lin3e706_single.
Import lin3e221_loop lin3e36_res lin3e108_l1s lin3e478_moves lin3e705_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition finalPlan n h := plan (level n) (tailOffset (S n)) (turnsLeft (S n) h-1).
Definition rearRuns n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlan n h)) R.
End lin3e706_single.

Module lin3f03_fits.
Import lin3e92_inv lin3e83_law lin3e134_tok lin3e134_fast lin3e478_ratio lin3e478_gen lin3e478_seed lin3f01_tight.
Local Open Scope Z_scope.
Lemma tag_fits c p n x m :
 0<=x -> 2<=p -> 5*limit x (m+1)<=4*price c (m+1) ->
 roomb p n m (tag c p x m)=true.
Proof.
 intros X P H. unfold roomb. apply orb_true_iff. right. unfold tag,vSW.
 set (Y:=x+8*Z.of_nat (m+1)).
 assert (L:limit x (m+1)=2^Y) by reflexivity.
 assert (E4:p2 (Y+2)=4*2^Y).
 { rewrite p2_pow. replace (Y+2) with (2+Y) by lia.
   rewrite (Z.pow_add_r 2 2) by (unfold Y;lia). reflexivity. }
 assert (E3:22185*c*(1021*1021^Z.of_nat m)=3*price c (m+1)).
 { unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (1021^Z.of_nat 1) with 1021. ring. }
 rewrite E4,E3. rewrite L in H.
 destruct (Z.leb_spec (4*2^Y) (3*price c (m+1))) as [F|F];[reflexivity|].
 apply Z.leb_le.
 set (D:=4*2^Y-3*price c (m+1)) in *.
 assert (S2:2^Y=4*2^(Y-2)).
 { replace Y with (2+(Y-2)) at 1 by lia. rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 assert (El:Elean D<=Y-3).
 { unfold Elean. destruct (Z.eqb_spec D 1) as [E|E];[lia|].
   assert (Q:Z.log2 (D-1)<Y-2) by (apply Z.log2_lt_pow2;unfold D in *;lia). lia. }
 lia.
Qed.
Lemma price_fits k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=1024*Yq k i (2+t) ->
 5*limit x t<=4*price (cqK k) t.
Proof.
 intros E X Z0 Y.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)) in *.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 assert (H:0<2^e) by (apply Z.pow_pos_nonneg;lia).
 assert (A:2^pK k=256*(limit x t*2^e)).
 { unfold limit. rewrite <-Z.pow_add_r by lia.
   change 256 with (2^8). rewrite <-Z.pow_add_r by lia.
   f_equal. unfold e. lia. }
 assert (B:5*Yq k i (2+t)=price (cqK k) t*2^e).
 { unfold Yq,price. rewrite p2_pow. fold e.
   replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia. ring. }
 rewrite A in Y.
 assert (G:5*limit x t*2^e<=4*price (cqK k) t*2^e) by lia.
 exact (proj2 (Z.mul_le_mono_pos_r _ _ _ H) G).
Qed.
Theorem room_fits k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a ->
 expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i ->
 2^pK k<=1024*Yq k i (2+t) ->
 firstRoom k y a v t.
Proof.
 intros A B E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & _) & _).
 pose proof (count_tight k i t y a v A B E X ltac:(lia)) as J.
 destruct (le_lt_dec (firstCount k y a v+2) t) as [L|L];[exact (slack_room _ _ _ _ _ L)|].
 assert (Ec:firstCount k y a v=(t-1)%nat) by lia.
 unfold firstRoom,firstTag. rewrite Ec.
 apply tag_fits;[exact H|unfold pK;lia|].
 replace (t-1+1)%nat with t by lia.
 exact (price_fits k i t (start_at k y+8*Z.of_nat v) E ltac:(lia) H D).
Qed.
End lin3f03_fits.
