From Coq Require Import Arith ZArith NArith Lia List Bool.
From L3 Require Import lin3e92_inv lin3e83_law lin3e134_tok lin3e134_fast lin3e478_ratio lin3e478_gen lin3e478_seed.
Import ListNotations.
From L3 Require Import lin3f01_tight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
 assert (Y8:8<=Y) by (unfold Y;lia).
 assert (S2:2^Y=4*2^(Y-2)).
 { replace Y with (2+(Y-2)) at 1 by lia. rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 assert (Dle:D<=2^(Y-2)) by (unfold D;lia).
 assert (El:Elean D<=Y-3).
 { unfold Elean. destruct (Z.eqb_spec D 1) as [E|E];[lia|].
   assert (Q:Z.log2 (D-1)<Y-2) by (apply Z.log2_lt_pow2;unfold D in *;lia). lia. }
 assert (Hh:2<=(Y-Elean D+1)/2) by (apply Z.div_le_lower_bound;lia).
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
 assert (Pos:0<2^pK k) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Yp:0<Yq k i (2+t)) by lia.
 pose proof (count_tight k i t y a v A B E X ltac:(lia)) as J.
 destruct (le_lt_dec (firstCount k y a v+2) t) as [L|L];[exact (slack_room _ _ _ _ _ L)|].
 assert (Ec:firstCount k y a v=(t-1)%nat) by lia.
 unfold firstRoom,firstTag. rewrite Ec.
 apply tag_fits;[exact H|unfold pK;lia|].
 replace (t-1+1)%nat with t by lia.
 exact (price_fits k i t (start_at k y+8*Z.of_nat v) E ltac:(lia) H D).
Qed.
