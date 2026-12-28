(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e28_to_e28_merge e306_to_e534_residue e33_to_e509_amount
 e35_to_e702_origin e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short e508_to_e510_size e522_to_e596_marker e83_to_e105_model
 e89_to_e493_accept.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e596_width.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e511_price
 lin3e507_bill lin3e522_origin lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law lin3e534_size lin3e229_hit
 lin3e534_residue lin3e555_age lin3e563_width lin3e596_variation lin3e93_sweep.
Local Opaque stretched hitY.
Lemma regular_early ka d j :
 (4<=ka)%nat -> (2<=d /\ j<=d)%nat -> (spanT d<ka+12)%nat ->
 fitPrice ka (spanT d-12) (arc d j) (crossAge d j).
Proof.
 intros K J D.
 destruct (pair_shape d j) as [U [v V]].
 assert (H:(36<=spanT d)%nat) by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
 split.
 - unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia.
 - split.
   + set (m:=(spanT d-12)%nat).
     pose proof (room_t (m-2) ltac:(unfold m;lia)).
     replace m with (S (S (m-2))) at 1 by (unfold m;lia). rewrite !quad_step.
     unfold m,arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia.
   + split;[exact U|]. split;[|exact (parts d j)].
     exists (v*p4 12). rewrite V. replace (spanT d) with ((spanT d-12)+12)%nat at 1 by lia.
     rewrite quad_plus. ring.
Qed.
Definition fitsCharge k t r w :=
 fitPrice k t r w \/ (t=12%nat /\ r=12%nat /\ w=0).
Lemma regular_widths ka d j :
 (4<=ka)%nat -> (2<=d /\ j<=d)%nat ->
 exists t r w, fitsCharge ka t r w /\ exists z,crossAge d j=w+z*mZ (ka+r-1).
Proof.
 intros K J. destruct (le_dec (ka+12) (spanT d)) as [B|B].
 - exists 12%nat,12%nat,0. split;[right;repeat split|].
   destruct (proj2 (pair_shape d j)) as [v V].
   replace (spanT d) with ((ka+12)+(spanT d-(ka+12)))%nat in V by lia.
   rewrite quad_plus in V. exists (v*p4 (spanT d-(ka+12))).
   unfold mZ. replace (S (ka+12-1)) with (ka+12)%nat by lia.
   rewrite <-p4_eq,V. ring.
 - exists (spanT d-12)%nat,(arc d j),(crossAge d j). split;[left;apply regular_early;lia|].
   exists 0. ring.
Qed.
Lemma charge_amount ka t r w : (4<=ka)%nat -> fitsCharge ka t r w ->
 exists y:N, 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) /\
 4*Z.of_nat (extent ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+r).
Proof.
 intros K Fit.
 assert (J:(15|w) /\ 32285<=32285+87*w /\ 32*(32285+87*w)<=p4 r /\
           160000<=160000+30*w /\ 32*(160000+30*w)<=p4 r).
 { destruct Fit as [(_ & _ & U & _ & V)|(_ & -> & ->)];[exact (conj U V)|].
   change (p4 12) with 16777216. split;[exists 0;ring|lia]. }
 destruct J as ([b E] & C & D & F & G). pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=12819+32000*Z.of_N (lK ka)+b*(87+30*p4 ka)).
 assert (A:15*x=(32285+87*w)+p4 ka*(160000+30*w)).
 { unfold x. rewrite E. ring_simplify. lia. }
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (extent ka)+7<=x) by (unfold extent,upstairs,Pnx;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). refine (conj A (conj B _)). clear - A C D F G H. nia.
Qed.
Lemma charge_space ka t r w : (4<=ka)%nat -> fitsCharge ka t r w ->
 let h:=(ka+r-1)%nat in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=extent ka /\ S h<=upstairs ka)%nat /\
 8*Z.of_nat (extent ka)+7<=p4 h.
Proof.
 intros K B0.
 assert (R:(12<=r<=36*ka)%nat).
 { destruct B0 as [((J & U & R) & _)|(_ & -> & _)];lia. } pose proof (pK_big ka ltac:(lia)).
 intros h. split.
 - unfold extent,h,pK,upstairs,upperP,Pnx,PK in *. lia.
 - assert (A:(ka+8<=h)%nat) by (unfold h;lia).
   pose proof (quad_le _ _ A) as B. rewrite quad_plus in B. change (p4 8) with 65536 in B.
   pose proof (upper_level ka ltac:(lia)). pose proof (quad_pos ka).
   unfold extent,upstairs,Pnx. lia.
Qed.
Local Transparent stretched.
Lemma regular_bill ka a j h :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(skew ka-ageValue ka a j)=ageSmall d j+p4 ka*ageHigh d j+u*mZ h.
Proof.
 intros K W d. destruct (regular_pair ka a j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
Theorem charge_residue ka a j x h w y :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 (exists z, crossAge (2+2*a) j=w+z*mZ h) ->
 15*y=(32285+87*w)+p4 ka*(160000+30*w) ->
 hitY (upstairs ka) (ageValue ka a j) (ageValue ka (S a) j) x mod mZ h=y mod mZ h.
Proof.
 intros K W [z B] Y.
 destruct (regular_bill ka a j h K W) as [u E].
 destruct (regular_bill ka (S a) j h K W) as [v F].
 replace (2+2*S a)%nat with (2+2*a+2)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 ka))).
 set (d:=(2+2*a)%nat) in *.
 assert (R:baseLo d j+p4 ka*baseHi d j=15*y+z*mZ h*(87+30*p4 ka)).
 { unfold baseLo,baseHi. rewrite B,Y. unfold mZ;ring. }
 destruct (low_terms d j) as [A C]. rewrite A,C in R.
 unfold skew,mZ in *. ring_simplify in R. ring_simplify in E. ring_simplify in F. ring_simplify. lia.
Qed.
End lin3e596_width.

Module lin3e596_child.
Import lin3e508_dist lin3e481_width lin3s7_blk lin3e514_deficit lin3e510_spans lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin lin3e531_accept
 lin3e28_cert lin3e555_age lin3e563_words lin3e596_width lin3e93_sweep.
Local Opaque hitY.
Lemma charge_words ka t r w y :
 (5<=ka)%nat -> fitsCharge ka t r w ->
 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K [B|(_ & -> & ->)] E h M a U.
 - exact (fitting_words ka t r w y B E U).
 - destruct (Nat.eq_dec ka 5) as [->|N5].
   { assert (Y5:y=10924819%N) by (change (15*Z.of_N y=32285+1024*160000) in E;clear - E;lia).
     subst a M h y. clear. vm_compute. repeat split;try reflexivity;try discriminate. }
   assert (K6_:(6<=ka)%nat) by lia. clear K. rename K6_ into K.
   change (15*Z.of_N y=32285+p4 ka*160000) in E.
   destruct (two_words 9 9 (ka+3) 9 32285 1 4 32285 2500 y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change (p4 9) with 262144;lia)
     ltac:(exists 0;ring) ltac:(intros [v X];lia) ltac:(lia) ltac:(change (p4 9) with 262144;lia)
     ltac:(rewrite quad_plus;change (p4 3) with 64;lia)) as (Low & W);replace (ka+3+9-1)%nat with (ka+12-1)%nat in * by lia;[exact U|].
   split;[exact (proj1 (Low 1%nat 1%N ltac:(lia)))|]. split;[exact (proj2 (Low 1%nat 0%N ltac:(lia)))|exact W].
Qed.
Theorem regular_child ka a j x :
 (6<=ka)%nat -> (j<=2+2*a)%nat ->
 let Y:=hitY (upstairs ka) (ageValue ka a j) (ageValue ka (S a) j) x in
 0<=Y -> exists h,winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age Y X.
 destruct (regular_widths ka (2+2*a) j (lin3r_rules.le_4_6 _ K) ltac:(lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h.
 destruct (charge_space ka t r w (lin3r_rules.le_4_6 _ K) B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w (lin3r_rules.le_4_6 _ K) B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 pose proof (mod_price _ _ _ X (charge_residue ka a j x h w _ (lin3r_rules.le_4_6 _ K) J Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y ltac:(lia) B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3e596_child.
