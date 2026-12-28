(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e252_to_e620_drop
 e270_to_e615_leaf e306_to_e534_residue e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e40_to_e273_merge e424_to_e580_sound e445_to_i49_final e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short e508_to_e510_size
 e516_to_e581_gate e522_to_e596_marker e575_fit_to_words e83_to_e105_model e89_to_e493_accept ex6_to_ex6_row h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h41_four.
Import Znumtheory Zpow_facts lin3e39_inst lin3h41_class.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamT.
Lemma lam_low i : 4<=lamT i.
Proof. destruct (lam_four i) as [q E]. pose proof (lin3e40_w4.lamT_ge i). lia. Qed.
End lin3h41_four.

Module lin3x34_four.
Import Znumtheory Zpow_facts lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place
 lin3e481_width lin3e511_price lin3s7_blk lin3e522_origin lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law
 lin3e229_hit lin3e531_accept lin3e555_age lin3e252_amount lin3e252_range lin3e236_deposit lin3e538_size lin3e39_inst lin3e39_link lin3e41_fin lin3e40_w4
 lin3e516_digit lin3e567_pair lin3e567_class lin3e511_top lin3e567_size lin3e39_ncfz lin3e40_x lin3e516_unit lin3e516_checkwin lin3e40_lvg lin3e38_lvl
 lin3e575_prices lin3e575_fit lin3e510_spans lin3e575_scale lin3e575_words lin3e93_sweep lin3e575_gate.
Local Open Scope Z_scope.
Local Notation strO := lin3x17_mark.strO.
Local Notation cfL := lin3h32_line.cfL.
Local Notation W2 := lin3h32_rows.W2.
Local Notation factor := lin3e302_pure.factor.
Local Opaque stretched hitY budget4 lam3 lamT kapT.
Definition walkO d b j := muL (lamT 2)^Z.of_nat j*(multiplier*strO d b).
Definition spanO d := (14+8*d)%nat.
Lemma walk_scaleO d b j : walkScale d b j=16336*walkO d b j.
Proof. unfold walkScale,scaled4,walkO. rewrite lin3x17_mark.str_scale. ring. Qed.
Lemma walk_sizeO d b j : 1<=walkO d b j /\ 65536*walkO d b j<=p4 (walkWidth d b j).
Proof. destruct (walk_size d b j) as [A B]. rewrite walk_scaleO in A,B. lia. Qed.
Lemma walk_shapeO d b j : (15|walkO d b j) /\ (p4 (spanO d)|walkO d b j).
Proof.
 destruct (walk_shape d b j) as [A [v B]]. rewrite walk_scaleO in A,B. split.
 - exact (Gauss 15 16336 _ A ltac:(apply Zgcd_1_rel_prime;reflexivity)).
 - apply lin3x17_mark.odd_part. exists v. replace (localSpan d) with (2+spanO d)%nat in B by (unfold localSpan,spanO;lia). rewrite quad_plus in B. change (p4 2) with 16 in B. lia.
Qed.
Lemma walk_roomO d b j : (8<=d /\ b<=d /\ j<=d)%nat -> 240*Z.of_nat (walkWidth d b j)<=p4 (spanO d).
Proof.
 intro B. set (t:=spanO d). pose proof (room_t (t-6) ltac:(unfold t,spanO;lia)).
 replace t with (S (S (S (S (S (S (t-6))))))) at 1 by (unfold t,spanO;lia).
 rewrite !quad_step. unfold walkWidth,width4,ageWidth,reach_width,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO in *. lia.
Qed.
Definition lowO d b j := 64600+87*walkO d b j.
Definition highO d b j := 320000+30*walkO d b j.
Theorem amount_four ka d b0 j : (8<=d /\ b0<=d /\ j<=d)%nat -> (4<=ka)%nat -> (spanO d<=ka)%nat ->
 let h:=(ka+walkWidth d b0 j-1)%nat in
 exists x:N, 15*Z.of_N x=lowO d b0 j+p4 ka*highO d b0 j /\
 4*Z.of_N x+20<p4 h /\ (x mod 16=8)%N /\ okW (lowW x h).
Proof.
 intros J K D. destruct (walk_shapeO d b0 j) as [A B]. destruct (walk_sizeO d b0 j) as [B0 U].
 destruct (marker_number 9 13 64600 320000 (spanO d) ka (walkWidth d b0 j) (walkO d b0 j) eq_refl
   ltac:(clear - J D;unfold spanO,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia) (walk_roomO d b0 j J) A B ltac:(lia)) as (x & E & X & M & O).
 exists x. exact (conj E (conj X (conj (M 2%nat ltac:(unfold spanO;lia)) O))).
Qed.
Definition massF ka a b j := muL (lamT 2)^Z.of_nat j*(factor (upstairs ka) lam3*(cfL lam3 (a+b) b*W2 ka)).
Lemma mass_four ka a b j : (4<=ka)%nat -> vL (lamT 2) (kapT ka 2) (diagonalAge ka a b j)=16336*massF ka a b j.
Proof.
 intro K. unfold massF. induction j as [|j IH].
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   change (diagonalAge ka a b 0) with (budget4 ka (lin3e555_age.ageValue ka a b)).
   rewrite (fourth_factor ka _ ltac:(lia)),(lin3x17_mark.massO ka a b K). change (front3 ka) with (upstairs ka).
   rewrite (lin3e252_range.factor4L (upstairs ka)). change (Z.of_nat 0) with 0. ring.
 - change (diagonalAge ka a b (S j)) with (reG (lamT 2) (kapT ka 2) (diagonalAge ka a b j)). rewrite vL_reG,IH.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Local Transparent stretched.
Theorem pair_four ka a b j h v : (4<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j ->
 exists z, 15*(baseShift ka-v)=lowO (2+2*a) b j+p4 ka*highO (2+2*a) b j+z*mZ h.
Proof.
 intros K W M. destruct (lin3e597_res.lift_regular ka a b j (h+2) K W) as (u & z & E & R). cbv zeta in E,R.
 assert (S0:muL (lamT 2)^Z.of_nat j*tilt ka a b=16336*((87+30*p4 ka)*walkO (2+2*a) b j)).
 { transitivity ((87+30*p4 ka)*walkScale (2+2*a) b j);[unfold tilt,variation,walkScale,scaled4,stretched;ring|]. rewrite walk_scaleO. ring. }
 rewrite S0 in E,R. destruct (lin3x17_mark.part_digits _ _ _ _ _ _ _ v u z fourth_prime ltac:(rewrite (mass_four ka a b j K),<-M;reflexivity) E R) as [d D].
 exists d. rewrite D. unfold slopeBase,floorPart,lowO,highO. ring.
Qed.
Theorem residue_four ka a b j h x v : (4<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j ->
 15*Z.of_N x=lowO (2+2*a) b j+p4 ka*highO (2+2*a) b j ->
 v mod mZ h=(baseShift ka-Z.of_N x) mod mZ h.
Proof. intros K W M X. destruct (pair_four ka a b j h v K W M) as [u E]. exact (lin3x17_mark.residue_of _ _ _ _ _ _ E X). Qed.
Lemma scale_room ka : (18<=ka)%nat -> 2000*Z.of_nat ka<=lin3e83_law.pK ka.
Proof.
 intro K. pose proof (room_t ka K) as R. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L. rewrite pK_l. unfold widthR in R. lia.
Qed.
Theorem ready_four ka a b j v :
 let d:=(2+2*a)%nat in
 (8<=d /\ b<=d /\ j<=d)%nat -> (4<=ka)%nat -> (spanO d<=ka)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j ->
 let h:=(ka+walkWidth d b j-1)%nat in
 LvG ucb3 (Pnx (upstairs ka)) h (v mod mZ h)
  (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka).
Proof.
 intros d R K D Mv h. destruct (amount_four ka d b j R K D) as (x & A & X & F & O). fold h in X,O.
 assert (U:(2*S (h+2)<=P0K ka /\ ka+2+5<=h)%nat).
 { pose proof (scale_room ka ltac:(unfold spanO in K,D;lia)). clear - H R K D. unfold h,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO,pK in *. lia. }
 rewrite (residue_four ka a b j h x v K (proj1 U) Mv A). destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
 exact (mark_ready _ _ ka 2 h x (lamT 2) (kapT ka 2) marks_cb3 HC (lamT_ge 2) ltac:(clear - K;lia) ltac:(clear - U;lia) X F O).
Qed.
Lemma digit_four ka a b j : (4<=ka)%nat -> (p4 (39+16*a) | 15*massF ka a b j).
Proof.
 intro K. destruct (lin3e596_digit.regular_digit ka a b K) as [z Z0]. rewrite (lin3x17_mark.massO ka a b K) in Z0.
 assert (D:(p4 (39+16*a) | 15*(cfL lam3 (a+b) b*W2 ka))).
 { apply lin3x17_mark.odd_part. exists (1+2*z). replace (41+16*a)%nat with (2+(39+16*a))%nat in Z0 by lia. rewrite quad_plus in Z0. change (p4 2) with 16 in Z0. lia. }
 unfold massF. destruct D as [q Q]. exists (muL (lamT 2)^Z.of_nat j*factor (upstairs ka) lam3*q).
 transitivity (muL (lamT 2)^Z.of_nat j*factor (upstairs ka) lam3*(15*(cfL lam3 (a+b) b*W2 ka)));[ring|]. rewrite Q. ring.
Qed.
Theorem marker_four ka a b j v :
 let d:=(2+2*a)%nat in (4<=ka)%nat -> (8<=d /\ b<=d /\ j<=d)%nat ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j -> lo4K ka<=v<=M4K ka ->
 lin3e15_ucls.LandG ucb3 (Pnx (upstairs ka)) (Z.to_N v) /\ lin3e503_direct.merge_test (Pnx (upstairs ka)) (D04K ka) v.
Proof.
 intros d K J M B. set (P:=Pnx (upstairs ka)). assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 assert (Fin:forall h c, LvG ucb3 P h c (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka) -> v mod mZ h=c ->
   lin3e15_ucls.LandG ucb3 P (Z.to_N v) /\ lin3e503_direct.merge_test P (D04K ka) v).
 { intros h c L R. exact (lin3e522_pattern.class_tests P v L B R). }
 destruct (le_dec (ka+10) (39+16*a)) as [L|L].
 - refine (Fin (ka+9)%nat (c4h ka) (lvg4_K ka ltac:(lia)) _).
   rewrite c4h_eq. apply (proj2 (class_divides _ _ _ _ _ (res_tower ka (ka+9) 2 ltac:(lia) (Hj9 ka ltac:(lia))) fourth_prime)).
   rewrite M. unfold mZ. rewrite <-p4_eq. replace (S (ka+9)) with (ka+10)%nat by lia.
   apply (Z.divide_trans _ (p4 (39+16*a)));[|exact (digit_four ka a b j K)].
   exists (p4 (39+16*a-(ka+10))). rewrite <-quad_plus. f_equal. lia.
 - exact (Fin _ _ (ready_four ka a b j v J K ltac:(unfold spanO,d;lia) M) eq_refl).
Qed.
Definition crossO4 d b j := walkO d b j+4*walkO (d+4) (b+2) j.
Lemma cross_shapeO d b j : (15|crossO4 d b j) /\ (p4 (spanO d)|crossO4 d b j).
Proof.
 destruct (walk_shapeO d b j) as [A B]. destruct (walk_shapeO (d+4) (b+2) j) as [C D].
 unfold crossO4. split;apply Z.divide_add_r;try assumption;apply Z.divide_mul_r;try assumption.
 eapply Z.divide_trans;[|exact D]. unfold spanO.
 replace (14+8*(d+4))%nat with (14+8*d+32)%nat by lia.
 rewrite (quad_plus _ 32). apply Z.divide_factor_l.
Qed.
Lemma cross_sizeO d b j :
 1<=crossO4 d b j /\ 32*(323285+87*crossO4 d b j)<=p4 (span4 d b j) /\ 32*(1600000+30*crossO4 d b j)<=p4 (span4 d b j).
Proof.
 destruct (walk_sizeO d b j) as [L U]. destruct (walk_sizeO (d+4) (b+2) j) as [A B].
 pose proof (quad_le (walkWidth d b j) (walkWidth (d+4) (b+2) j)
   ltac:(unfold walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia)) as C.
 pose proof (quad_le 12 (walkWidth (d+4) (b+2) j) ltac:(unfold walkWidth,width4;lia)) as E.
 change (p4 12) with 16777216 in E.
 unfold crossO4,span4. rewrite quad_plus. change (p4 4) with 256. lia.
Qed.
Lemma fit_crossO k d b j : (60<=k -> 8<=d -> b<=d -> j<=d -> spanO d<k+15 -> frozenFit k (spanO d-14) (span4 d b j) (crossO4 d b j))%nat.
Proof.
 intros K D B J T. pose proof (cross_sizeO d b j) as (L & A & C).
 destruct (cross_shapeO d b j) as [M [v V]].
 set (t:=(spanO d-14)%nat).
 assert (Ea:t=(8*d)%nat) by (unfold t,spanO;lia).
 split.
 - unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,spanO in *;lia.
 - split.
   + pose proof (room_t (t-6) ltac:(lia)).
     replace t with (S (S (S (S (S (S (t-6))))))) at 1 by lia. rewrite !quad_step.
     unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia.
   + split;[exact M|]. split;[|lia].
     exists (v*p4 14). rewrite V.
     replace (spanO d) with (t+14)%nat at 1 by (unfold t,spanO;lia).
     rewrite quad_plus. ring.
Qed.
Lemma cross_four k a b j x h v0 v1 w y : (4<=k)%nat -> (2*S (h+2)<=P0K k)%nat ->
 vL (lamT 2) (kapT k 2) v0=massF k a b j -> vL (lamT 2) (kapT k 2) v1=massF k (a+2) (b+2) j ->
 (exists z,crossO4 (2+2*a) b j=w+z*mZ h) ->
 15*y=(323285+87*w)+p4 k*(1600000+30*w) ->
 hitY (Pnx (upstairs k)) v0 v1 x mod mZ h=y mod mZ h.
Proof.
 intros K W M0 M1 [z B] Y. destruct (pair_four k a b j h v0 K W M0) as [u E]. destruct (pair_four k (a+2) (b+2) j h v1 K W M1) as [v F].
 apply (lin3x17_mark.hit_of (Pnx (upstairs k)) h v0 v1 x y _ _ u v (-z*(87+30*p4 k)) ltac:(unfold upstairs,upperP,Pnx,PK;lia) E F).
 rewrite Y. replace w with (crossO4 (2+2*a) b j-z*mZ h) by lia. replace (2+2*(a+2))%nat with (2+2*a+4)%nat by lia. unfold crossO4,lowO,highO. ring.
Qed.
(* The size of p4 and the words of the frozen window, from 5 on. *)
Lemma scale_low e : (5<=e)%nat -> 200*Z.of_nat e<=p4 e.
Proof.
 intro H. destruct (Nat.eq_dec e 5) as [->|N];[change (p4 5) with 1024;lia|]. pose proof (lin3e510_spans.scale_bound e ltac:(lia)). lia.
Qed.
Lemma words_low k y :
 (5<=k)%nat -> 15*Z.of_N y=323285+p4 k*1600000 ->
 let h:=(k+15-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 64=28)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intro K. destruct (Nat.eq_dec k 5) as [->|N];[|exact (lin3e597_fixed.regular_frozen_words k y ltac:(lia))].
 intro E. change (p4 5) with 1024 in E. assert (E1:y=109248219%N) by lia. clear - E1. subst y. vm_compute. intros _. repeat split;(reflexivity||discriminate||lia||idtac).
Qed.
Theorem frozen_four k a b j v0 v1 x :
 (5<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ j<=2+2*a)%nat ->
 vL (lamT 2) (kapT k 2) v0=massF k a b j -> vL (lamT 2) (kapT k 2) v1=massF k (a+2) (b+2) j ->
 let Y:=hitY (Pnx (upstairs k)) v0 v1 x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J M0 M1 Y X. set (d:=(2+2*a)%nat) in *.
 destruct (le_dec (k+15) (spanO d)) as [T|T].
 - set (h:=(k+15-1)%nat). exists h.
   pose proof (lK_Z k ltac:(lia)) as B. rewrite <-p4_eq in B.
   pose proof (scale_low k K) as I.
   pose proof (upper_level k ltac:(lia)) as P.
   assert (Space:(4<=h /\ 2*S (h+2)<=P0K k /\ 2*h+h+2<=size4 k /\ S h<=Pnx (upstairs k))%nat).
   { unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia. }
   destruct Space as (L & U & V & _).
   assert (G:8*Z.of_nat (size4 k)+7<=p4 h).
   { unfold h. replace (k+15-1)%nat with (k+14)%nat by lia.
     rewrite quad_plus. change (p4 14) with 268435456. unfold size4,upstairs,Pnx. lia. }
   set (y:=(128219+320000*lK k)%N).
   assert (E:15*Z.of_N y=323285+p4 k*1600000).
   { unfold y. rewrite N2Z.inj_add,N2Z.inj_mul. lia. }
   assert (A:4*Z.of_nat (size4 k)+7<=Z.of_N y) by (unfold size4,upstairs,Pnx;lia).
   assert (M:(8*y<4^N.of_nat (S h))%N).
   { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
     replace (S h) with (k+15)%nat by (unfold h;lia). rewrite quad_plus. change (p4 15) with 1073741824. lia. }
   assert (Z0:exists z,crossO4 d b j=0+z*mZ h).
   { destruct (proj2 (cross_shapeO d b j)) as [v W].
     replace (spanO d) with ((k+15)+(spanO d-(k+15)))%nat in W by lia.
     rewrite quad_plus in W. exists (v*p4 (spanO d-(k+15))).
     unfold mZ. replace (S h) with (k+15)%nat by (unfold h;lia). rewrite <-p4_eq,W. ring. }
   pose proof (mod_price _ _ _ X (cross_four k a b j x h v0 v1 0 _ ltac:(lia) U M0 M1 Z0 E) ltac:(lia)) as R.
   destruct (words_low k y K E M) as (W & S0 & T0 & F & C).
   rewrite R.
   refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T0 F C).
   + clear - V. lia.
   + clear - V. lia.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
 - assert (K6:(60<=k)%nat) by (unfold spanO in T;lia).
   set (t:=(spanO d-14)%nat). set (r:=span4 d b j). set (w:=crossO4 d b j).
   assert (B:frozenFit k t r w) by (apply fit_crossO;lia).
   assert (Rr:(r<=100*k)%nat) by (destruct B as ((_ & _ & B) & _);exact B).
   set (h:=(k+r-1)%nat). exists h.
   destruct (frozen_space k t r w K6 B) as ((L & U & V & _) & G). fold h in L,U,V,G.
   assert (U2:(2*S (h+2)<=P0K k)%nat).
   { pose proof (scale_room k ltac:(lia)). unfold h,lin3e83_law.pK in *. lia. }
   destruct (amount4_fit k t r w K6 B) as (y & E & A & D).
   assert (M:(8*y<4^N.of_nat (S h))%N).
   { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
     replace (S h) with (k+r)%nat by (unfold h;lia). exact D. }
   pose proof (mod_price _ _ _ X (cross_four k a b j x h v0 v1 w _ ltac:(lia) U2 M0 M1 ltac:(exists 0;unfold w,d;ring) E) ltac:(lia)) as R.
   destruct (frozen_words k t r w y B E M) as (W & S0 & T0 & F & C).
   rewrite R.
   refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T0 F C).
   + clear - V. lia.
   + clear - V. lia.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
   + apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3x34_four.

Module lin3x34_cap.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e35_kap lin3b1_jump lin3s7_blk lin3h30_ladder lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place
 lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e302_pure lin3e38_lvl lin3h32_line lin3e229_hit lin3e580_sound lin3e581_paid lin3h32_rows lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque kap2K lam3 kapT lamT.
Local Notation seedO ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation massF := lin3x34_four.massF.
Definition occThree (c:Z) : Prop := exists a b j, (3<=a /\ b<=2+2*a /\ j<=2+2*a)%nat /\ c=muL (lamT 2)^Z.of_nat j*lin3h30_ladder.coefAt (a+b) b.
Definition deepUnit (c:Z) : Prop := exists u k, (k+3<=u /\ 3*k<=2*u+2)%nat /\ c=lin3h30_ladder.coefAt u k.
Lemma deep_unit u k : (k+3<=u)%nat -> (3*k<=2*u+2)%nat -> deepUnit (lin3h30_ladder.coefAt u k).
Proof. intros A B. exists u,k. split;[lia|reflexivity]. Qed.
Lemma lamT_two : lamT 2=(lam3*muL lam3)^2.
Proof. reflexivity. Qed.
Lemma coef_three u0 k0 u k : (k0<=u0)%nat -> (k<=u)%nat ->
 cfL (lamT 2) u k*lin3h30_ladder.coefAt u0 k0=
 muL (lamT 2)^Z.of_nat k*lin3h30_ladder.coefAt ((u0-k0+2*(u-k))+(k0+2*(u-k))) (k0+2*(u-k)).
Proof.
 intros H0 H. rewrite !lin3h32_rows.cf_coef by lia. unfold lin3h32_line.cfL.
 replace (u0-k0+2*(u-k)+(k0+2*(u-k))-(k0+2*(u-k)))%nat with (u0-k0+2*(u-k))%nat by lia.
 replace (lamT 2^Z.of_nat (u-k)) with ((lam3*muL lam3)^Z.of_nat (2*(u-k))).
 2:{ rewrite lamT_two,<-Z.pow_mul_r by lia. f_equal. lia. }
 rewrite Z.pow_mul_l. rewrite (Nat2Z.inj_add (u0-k0)),(Nat2Z.inj_add k0),!Z.pow_add_r by lia.
 generalize (muL (lamT 2)^Z.of_nat k),(lam3^Z.of_nat (2*(u-k))),(muL lam3^Z.of_nat (2*(u-k))),(muL lam3^Z.of_nat k0),(lam3^Z.of_nat (u0-k0)),(lin3h22_values.wt 0). clear. intros. ring.
Qed.
Lemma occ_cf c0 u k : deepUnit c0 -> (3*k<=2*u+2)%nat -> occThree (cfL (lamT 2) u k*c0).
Proof.
 intros (u0 & k0 & H0 & ->) H. exists (u0-k0+2*(u-k))%nat,(k0+2*(u-k))%nat,k. split;[lia|].
 apply coef_three;lia.
Qed.
Lemma mass_three ka a b j v :
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(muL (lamT 2)^Z.of_nat j*lin3h30_ladder.coefAt (a+b) b*seedO ka)) ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j.
Proof.
 intros ->. unfold lin3x34_four.massF. rewrite (lin3h32_rows.cf_coef (a+b) b) by lia. unfold lin3h32_rows.W2.
 generalize (muL (lamT 2)^Z.of_nat j),(factor (upstairs ka) lam3),(factor (upperP ka) lam2),(cfL lam3 (a+b) b),(lin3h22_values.wt 0),(seedO ka). clear. intros. ring.
Qed.
Theorem three_ok ka w c v : (4<=ka)%nat -> occThree c ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seedO ka)) ->
 lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka -> okG (e4 ka w) v.
Proof.
 intros K (a & b & j & H & ->) M B. split;[exact B|].
 exact (lin3x34_four.marker_four ka a b j v K ltac:(lia) (mass_three _ _ _ _ _ M) B).
Qed.
Theorem three_hit ka c0 u k b c d : (5<=ka)%nat -> deepUnit c0 -> (3*k<=2*u+2)%nat ->
 vL (lamT 2) (kapT ka 2) b=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(cfL (lamT 2) u k*c0*seedO ka)) ->
 vL (lamT 2) (kapT ka 2) c=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(cfL (lamT 2) (S u) k*c0*seedO ka)) ->
 0<=hitY (PL ka 3) b c d -> lin3e581_paid.accepts (PL ka 3) (hitY (PL ka 3) b c d).
Proof.
 intros K (u0 & k0 & H0 & ->) H Mb Mc Y. rewrite coef_three in Mb,Mc by lia. apply mass_three in Mb. apply mass_three in Mc.
 replace (u0-k0+2*(S u-k))%nat with (u0-k0+2*(u-k)+2)%nat in Mc by lia. replace (k0+2*(S u-k))%nat with (k0+2*(u-k)+2)%nat in Mc by lia.
 destruct (lin3x34_four.frozen_four ka (u0-k0+2*(u-k)) (k0+2*(u-k)) k b c d K ltac:(lia) Mb Mc Y) as [h G].
 exists h,h,0%nat. unfold lin3e580_sound.allGate,lin3e273_merge.gate. unfold lin3e575_fit.size4 in G.
 change (2*S (PL ka 3)+2)%nat with (2*S (Pnx (upstairs ka))+2)%nat. change (PL ka 3) with (Pnx (upstairs ka)). rewrite G.
 rewrite !Bool.orb_true_r. reflexivity.
Qed.
Lemma len_wide n : (1365+4*N.of_nat n<=lin3b1_jump.LpN (5+n))%N.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite Nat.add_succ_r,lin3s7_blk.LpN_S. lia. Qed.
End lin3x34_cap.

Module lin3ex6_wave.
Import Zpow_facts lin3e35_kap lin3e35_hcr lin3e93_sweep lin3e41_tow lin3e20_zone lin3e9_inv lin3e27_geo lin3e302_slope lin3e302_pure lin3e39_ncfz lin3h32_line
 lin3e229_hit lin3e581_range lin3e267_law Znumtheory lin3e581_paid lin3e40_w3 lin3e40_x lin3e38_lvl lin3e39_inst lin3e267_class lin3e269_middle lin3e270_range
 lin3e567_pair lin3e522_origin lin3e522_turn lin3e567_size lin3e538_size lin3e522_width lin3e516_credit lin3e510_size lin3e511_scale lin3e508_dist
 lin3h41_class lin3ex6_clear lin3ex6_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Notation factor := lin3e302_pure.factor.
Local Notation spread := lin3e302_slope.spread.
Local Opaque kapT lamT.
Fixpoint zz (i:nat) : nat := match i with O => 74 | S n => 4*zz n+2 end.
Definition vv (i:nat) : nat := 2^(i+4).
Lemma lam_low i : 4<=lamT i. Proof. induction i as [|i IH];[vm_compute;discriminate|]. cbn [lamT]. unfold lamNext,muL. nia. Qed.
Lemma mu_low i : 13<=muL (lamT i). Proof. pose proof (lam_low i). unfold muL. lia. Qed.
Lemma lam_high i : lamT (S i)<=p4 (zz i).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. change (lamT (S (S i))) with (lamNext (lamT (S i))). cbn [zz]. pose proof (lam_low (S i)) as L.
 rewrite Nat.add_comm,quad_plus. change (p4 2) with 16. replace (4*zz i)%nat with (zz i+zz i+(zz i+zz i))%nat by lia. rewrite !quad_plus.
 set (l:=lamT (S i)) in *. set (q:=p4 (zz i)) in *. unfold lamNext,muL. rewrite Z.pow_2_r.
 assert (A:0<=l*(4*l-3)<=4*(q*q)) by nia. transitivity ((4*(q*q))*(4*(q*q)));[apply Z.mul_le_mono_nonneg;lia|]. replace (4*(q*q)*(4*(q*q))) with (16*(q*q*(q*q))) by ring. lia.
Qed.
Lemma lam_div i : (p4 (vv i) | lamT (S i)).
Proof.
 induction i as [|i [q Q]].
 - exists (lamT 1/p4 16). vm_compute. reflexivity.
 - change (lamT (S (S i))) with (lamNext (lamT (S i))). unfold lamNext. rewrite Z.pow_2_r,Q.
   replace (vv (S i)) with (vv i+vv i)%nat by (unfold vv;cbn [Nat.add Nat.pow];lia). rewrite quad_plus.
   exists (q*muL (q*p4 (vv i))*(q*muL (q*p4 (vv i)))). ring.
Qed.
Lemma vv_low i : (16<=vv i)%nat. Proof. unfold vv. rewrite Nat.add_comm,Nat.pow_add_r. pose proof (Nat.pow_nonzero 2 i ltac:(lia)). change (2^4)%nat with 16%nat. lia. Qed.
Lemma vv_zz i : (vv i<=zz i)%nat. Proof. induction i as [|i IH];[vm_compute;lia|]. unfold vv in *. cbn [Nat.add Nat.pow zz] in *. lia. Qed.
Lemma quad_pow a n : p4 a^Z.of_nat n=p4 (a*n).
Proof. rewrite !p4_eq,<-Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma cf_size i u k e : (k<=u)%nat -> (e=u-k)%nat -> (k<=2*e+2)%nat -> 1<=cfL (lamT (S i)) u k<=p4 ((zz i+1)*(3*e+2)) /\ (p4 (vv i*e) | cfL (lamT (S i)) u k).
Proof.
 intros H E K. pose proof (lam_low (S i)) as L. pose proof (mu_low (S i)) as Mu. pose proof (lam_high i) as U.
 unfold lin3h32_line.cfL. rewrite <-E.
 assert (A:1<=muL (lamT (S i))^Z.of_nat k<=p4 ((zz i+1)*k)).
 { split;[pose proof (Z.pow_pos_nonneg (muL (lamT (S i))) (Z.of_nat k) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. split;[lia|].
   rewrite Nat.add_1_r,quad_step. unfold muL. lia. }
 assert (B:1<=lamT (S i)^Z.of_nat e<=p4 (zz i*e)).
 { split;[pose proof (Z.pow_pos_nonneg (lamT (S i)) (Z.of_nat e) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. lia. }
 split;[split|].
 - revert A B. generalize (muL (lamT (S i))^Z.of_nat k),(lamT (S i)^Z.of_nat e). clear. intros. nia.
 - apply (Z.le_trans _ (p4 ((zz i+1)*k)*p4 (zz i*e))).
   + apply Z.mul_le_mono_nonneg;(clear - A B;lia).
   + rewrite <-quad_plus. apply quad_le. clear - K. nia.
 - apply Z.divide_mul_r. destruct (lam_div i) as [q Q]. rewrite Q,Z.pow_mul_l,quad_pow. apply Z.divide_factor_r.
Qed.
Definition gain0 (l:Z) : Z := (1+4*l)*muL l^2+l*muL l^3+4*muL l*lamNext l.
Lemma factor_mod P l : exists z,factor P l=spread l*gain0 l+z*4^Z.of_nat P.
Proof.
 unfold factor,lin3e302_pure.multiplier. assert (F5:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (2*P+5)) with (5+(Z.of_nat P+Z.of_nat P)) by lia. rewrite !Z.pow_add_r by lia. reflexivity. }
 rewrite F5. generalize (4^Z.of_nat P). intro p. unfold lin3e302_slope.slope,gain0. cbv zeta. generalize (spread l),(muL l),(lamNext l). intros s m L.
 exists (s*((L-1)*2*(1024*p)*(128*p*(l*m^3)-(128*p+1+4*l)*m^2)+128*m^2-L*128*m^2)). ring.
Qed.
Lemma spread_split l : lamNext l-1=(l-1)*spread l. Proof. unfold lamNext,lin3e302_slope.spread,muL. ring. Qed.
Lemma gain_size i : 1<=gain0 (lamT (S i))<=p4 (5*zz i+5).
Proof.
 pose proof (lam_low (S i)) as L. pose proof (lam_high i) as U. set (l:=lamT (S i)) in *. set (q:=p4 (zz i)) in *.
 assert (M:1<=muL l<=4*l) by (unfold muL;lia). set (m:=muL l) in *.
 assert (M2:1<=m^2<=16*l^2) by (rewrite !Z.pow_2_r;nia).
 assert (M3:1<=m^3<=64*l^3) by (split;[pose proof (Z.pow_pos_nonneg m 3 ltac:(lia) ltac:(lia));lia|replace (64*l^3) with ((4*l)^3) by ring;apply Z.pow_le_mono_l;lia]).
 assert (N:1<=lamNext l<=16*l^4) by (unfold lamNext;fold m;replace ((l*m)^2) with (l^2*m^2) by ring;replace (16*l^4) with (l^2*(16*l^2)) by ring;assert (1<=l^2) by (rewrite Z.pow_2_r;nia);split;[nia|apply Z.mul_le_mono_nonneg_l;lia]).
 assert (P4:l^4=l*(l*l^2)) by ring. assert (P5:l^5=l*(l*(l*l^2))) by ring.
 split.
 - unfold gain0. fold m. assert (0<=(1+4*l)*m^2) by (apply Z.mul_nonneg_nonneg;lia). assert (0<=l*m^3) by (apply Z.mul_nonneg_nonneg;(clear - L M3 l m;lia)). assert (1<=m*lamNext l) by nia. (clear - H1 L M l m; lia).
 - apply (Z.le_trans _ (1024*l^5)).
   + unfold gain0. fold m.
     assert (X1:(1+4*l)*m^2<=(5*l)*(16*l^2)) by (apply Z.mul_le_mono_nonneg;lia).
     assert (X2:l*m^3<=l*(64*l^3)) by (apply Z.mul_le_mono_nonneg_l;lia).
     assert (X3:m*lamNext l<=(4*l)*(16*l^4)) by (apply Z.mul_le_mono_nonneg;lia).
     assert (Y1:l^2*l<=l^5) by (rewrite P5;(clear - L;nia)). assert (Y2:l^4<=l^5) by (rewrite P5,P4;(clear - L M N l m; nia)).
     replace ((5*l)*(16*l^2)) with (80*(l^2*l)) in X1 by ring. replace (l*(64*l^3)) with (64*l^4) in X2 by ring. replace ((4*l)*(16*l^4)) with (64*l^5) in X3 by ring. lia.
   + rewrite quad_plus. change (p4 5) with 1024. replace (5*zz i)%nat with (zz i*5)%nat by lia. rewrite <-quad_pow. change (Z.of_nat 5) with 5. fold q.
     pose proof (Z.pow_le_mono_l l q 5 ltac:(lia)). lia.
Qed.
Lemma waved_mul ka i h M B x : waved ka i h M B -> waved ka i h (x*M) (x*B).
Proof. intros [q Q]. exists (x*q). unfold wave in *. rewrite <-Z.mul_assoc,<-Q. ring. Qed.
Lemma waved_up ka i h M B : (S h<=sizeAt ka i)%nat -> waved ka i h M B -> waved ka (S i) h (factor (sizeAt ka i) (lamT (S i))*M) (gain0 (lamT (S i))*B).
Proof.
 intros H [q Q]. destruct (factor_mod (sizeAt ka i) (lamT (S i))) as [z Z0].
 assert (D:exists y,4^Z.of_nat (sizeAt ka i)=y*mZ h) by (exists (p4 (sizeAt ka i-S h));rewrite mZ_p4,<-p4_eq,(p4_split (S h) _ H);ring). destruct D as [y Y].
 exists (spread (lamT (S i))*gain0 (lamT (S i))*q+z*y*M). change (lamT (S (S i))) with (lamNext (lamT (S i))). rewrite Z0,Y,spread_split. unfold wave in *.
 transitivity (spread (lamT (S i))*gain0 (lamT (S i))*(q*mZ h)+z*y*M*mZ h);[|ring]. rewrite <-Q. ring.
Qed.
Definition roomy (i t r:nat) (B:Z) : Prop :=
 (4*i+20<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))<=p4 t /\ p4 (2*i+20)*powZ 10 i<=p4 t.
Definition carried (ka i:nat) (W:Z) : Prop := exists t r B,roomy i t r B /\ forall h,(2*S (h+2)<=P0K ka)%nat -> waved ka i h W B.
Lemma quad_above n : Z.of_nat n+1<=p4 n.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite quad_step. lia. Qed.
Lemma quad_steep v e : (4<=v)%nat -> (1<=e)%nat -> 256*(Z.of_nat e+5)<=6*p4 (v*e).
Proof.
 intros V E. pose proof (quad_le (4*e) (v*e) ltac:(nia)) as Q. enough (256*(Z.of_nat e+5)<=6*p4 (4*e)) by lia. clear - E.
 induction E as [|e E IH];[vm_compute;discriminate|]. replace (4*S e)%nat with (S (S (S (S (4*e))))) by lia. rewrite !quad_step. lia.
Qed.
Lemma roomy_marker i t r B u k : roomy i t r B -> (3*k<=2*u+2)%nat -> (k<=u)%nat -> exists t' r',(t<=t')%nat /\ (t'<=r')%nat /\ (r+2<=r')%nat /\
 1<=cfL (lamT (S i)) u k*B /\ (p4 t' | cfL (lamT (S i)) u k*B) /\ 1048576*((1+4*lamT (S i))*(cfL (lamT (S i)) u k*B))<=p4 r' /\ p4 (2*i+20)*Z.of_nat r'<=p4 t' /\ p4 (2*i+20)*powZ 10 i<=p4 t'.
Proof.
 intros (Tr & B1 & Dv & Br & Rm & Tn) K KU. set (e:=(u-k)%nat). destruct (cf_size i u k e KU eq_refl ltac:(unfold e;lia)) as (C & Cd).
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2. pose proof (lam_high i) as LH. pose proof (lam_low (S i)) as LL.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2)+(zz i+2))%nat. set (cf:=cfL (lamT (S i)) u k) in *.
 split;[lia|]. split;[(clear - Cd Dv K Tr V1 V2 cf e;nia)|]. split;[lia|]. split;[nia|]. split;[|split;[|split]].
 - rewrite quad_plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
 - rewrite !quad_plus. change (p4 2) with 16. replace (1048576*((1+4*lamT (S i))*(cf*B))) with ((1048576*B)*(cf*(1+4*lamT (S i)))) by ring.
   rewrite <-(Z.mul_assoc (p4 r)). apply Z.mul_le_mono_nonneg;[(clear - B1 Cd Dv cf e;lia)|exact Br|apply Z.mul_nonneg_nonneg;(clear - C Cd Dv LL cf e;lia)|]. apply Z.mul_le_mono_nonneg;lia.
 - assert (Y:Z.of_nat e+1<=p4 (vv i*e)) by (pose proof (quad_above (vv i*e)) as Q;clear - Q V2;nia).
   rewrite (quad_plus t). pose proof (quad_pos (2*i+20)) as P0.
   apply (Z.le_trans _ (p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+1))).
   + rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;lia.
   + apply Z.mul_le_mono_nonneg;(clear - Cd Dv P0 Rm Y cf e;lia).
 - rewrite (quad_plus t). pose proof (quad_pos (vv i*e)) as P0. pose proof (quad_pos t). (clear - Cd Dv H K KU P0 Tn V1 V2 cf e; nia).
Qed.
Lemma p0_room ka t r : (4<=ka)%nat -> (12<=t<=ka)%nat -> 1048576*Z.of_nat r<=p4 t -> (t<=r)%nat -> (2*S (ka+r-1+2)<=P0K ka)%nat.
Proof.
 intros K T R H. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (quad_le t ka ltac:(lia)) as Q. pose proof (lin3e510_spans.scale_bound ka ltac:(lia)) as S0. unfold P0K. lia.
Qed.
Lemma widths_all ka i : (6<=ka)%nat -> (i<=200+ka)%nat -> (2*S (childH ka i+2)<=P0K ka)%nat /\ (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof.
 intros K I. pose proof (lin3x34_cap.len_wide (ka-6)) as L. replace (5+(ka-6))%nat with (ka-1)%nat in L by lia.
 unfold childH,span,PbK. cbn [PL]. unfold Pnx,PK,P0K,lK. lia.
Qed.
Lemma carry_mass ka i e W c v : dlam e=lamT (S i) -> dkap e=kapT ka (S i) -> massG e W c v -> vL (lamT (S i)) (kapT ka (S i)) v=c*W.
Proof. unfold massG. intros -> -> H. exact H. Qed.
Lemma valid_two ka cl i : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> LvD (descriptor ka i cl (span ka i) 0 0 0).
Proof.
 intros K I Cl. destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2). unfold childH in *.
 destruct Cl as [(-> & ->)|(I3 & ->)].
 - replace (span ka 2) with (ka+11)%nat by (unfold span;lia). exact (lin3e267_class.fifth_ok ka 0 0 0 ltac:(lia)).
 - apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
   exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
Lemma marker_cases ka i W u k : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 (exists t r B,(t<=ka)%nat /\ (2*i+10<=t)%nat /\ (12<=t<=r)%nat /\ fits i t r ((1+4*lamT (S i))*B) /\ fits i t r B /\ waved ka i (ka+r-1) (cfL (lamT (S i)) u k*W) B /\
   waved ka i (ka+r-1) (cfL (lamT (S i)) (S u) k*W) (lamT (S i)*B)) \/
 ((mZ (childH ka i) | (lamT (S i)-1)*0+15*0+cfL (lamT (S i)) u k*W) /\ (mZ (childH ka i) | cfL (lamT (S i)) (S u) k*W)).
Proof.
 intros K I (t & r & B & Rm & Wv) Hk Hu. destruct (roomy_marker i t r B u k Rm Hk Hu) as (t' & r' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
 destruct Rm as (Tr & _). pose proof (lam_low (S i)) as LL.
 assert (Next:cfL (lamT (S i)) (S u) k=lamT (S i)*cfL (lamT (S i)) u k).
 { unfold lin3h32_line.cfL. replace (Z.of_nat (S u-k)) with (Z.of_nat (u-k)+1) by lia. rewrite Z.pow_add_r,Z.pow_1_r by lia. ring. }
 set (cf:=cfL (lamT (S i)) u k) in *. rewrite Next.
 assert (Big:p4 12*p4 (2*i+8)=p4 (2*i+20)) by (rewrite <-quad_plus;f_equal;lia). change (p4 12) with 16777216 in Big.
 assert (Pw:0<=powZ 10 i) by (unfold powZ;apply Z.pow_nonneg;lia). pose proof (quad_pos (2*i+8)) as P8.
 destruct (le_dec (ka+2*i+9) t') as [Far|Near].
 - right. set (h:=childH ka i). destruct (widths_all ka i K ltac:(lia)) as (W0 & _ & _). fold h in W0.
   assert (Sh:S h=(ka+2*i+9)%nat) by (unfold h,childH,span;lia).
   assert (D0:(mZ h | cf*B)) by (rewrite mZ_p4;apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split (S h) t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   assert (D1:(mZ h | cf*W)).
   { pose proof (waved_mul ka i h W B cf (Wv h W0)) as [q Q]. destruct D0 as [q0 Q0]. unfold wave in Q. rewrite Q0 in Q.
     exists (q-(lamT (S i)-1)*(87+30*p4 ka)*q0). rewrite Z.mul_sub_distr_r,<-Q. ring. }
   split;[destruct D1 as [q Q];exists q;lia|]. rewrite <-Z.mul_assoc. apply Z.divide_mul_r. exact D1.
 - left. set (t1:=Nat.min t' ka). exists t1,r',(cf*B).
   assert (T1:(t1<=ka)%nat) by (clear - A5 cf t1;lia). assert (T2:(2*i+12<=t1)%nat) by lia. assert (T3:(t1<=r')%nat) by lia.
   assert (T4:p4 t'<=p4 (2*i+8)*p4 t1) by (rewrite <-quad_plus;apply quad_le;lia).
   assert (Q1:1048576*Z.of_nat r'<=p4 t1).
   { rewrite <-Big in A7. apply (Z.mul_le_mono_pos_l _ _ (p4 (2*i+8)) P8). apply (Z.le_trans _ (p4 t'));[|exact T4].
     apply (Z.le_trans _ (16777216*p4 (2*i+8)*Z.of_nat r'));[|exact A7]. pose proof (Zle_0_nat r'). (clear - P8;nia). }
   assert (Q2:1048576*powZ 10 i<=p4 t1).
   { rewrite <-Big in A8. apply (Z.mul_le_mono_pos_l _ _ (p4 (2*i+8)) P8). apply (Z.le_trans _ (p4 t'));[|exact T4].
     apply (Z.le_trans _ (16777216*p4 (2*i+8)*powZ 10 i));[|exact A8]. (clear - A1 A2 A3 A5 I K Near P8 Pw Q1 T3 Tr cf t1; nia). }
   assert (Dv:(p4 t1 | cf*B)) by (apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split t1 t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   pose proof (p0_room ka t1 r' (lin3r_rules.le_4_6 _ K) ltac:(clear - A1 A5 Dv I Near T1 Tr cf t1;lia) Q1 T3) as W0. pose proof (waved_mul ka i _ W B cf (Wv _ W0)) as Wc.
   split;[exact T1|]. split;[lia|]. split;[lia|]. split;[|split;[|split]].
   + split;[lia|]. split;[(clear - A4 I LL cf; nia)|]. split;[apply Z.divide_mul_r;exact Dv|]. split;[exact A6|]. split;[exact Q1|exact Q2].
   + split;[lia|]. split;[exact A4|]. split;[exact Dv|]. split;[(clear - A4 A6 I LL cf; nia)|]. split;[exact Q1|exact Q2].
   + exact Wc.
   + rewrite <-Z.mul_assoc. apply waved_mul. exact Wc.
Qed.
Theorem carried_ok ka i cl h0 kc jc kk W u k v : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> carried ka i W ->
 (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 let e:=descriptor ka i cl h0 kc jc kk in massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e -> okG e v.
Proof.
 intros K I Cl Cr Hk Hu e M Bd. pose proof (carry_mass ka i e W _ v eq_refl eq_refl M) as M'.
 destruct (marker_cases ka i W u k K I Cr Hk Hu) as [(t & r & B & T1 & T2 & T3 & _ & F & Wv & _)|(D & _)].
 - exact (own_okG ka i t r B (lin3r_rules.le_4_6 _ K) ltac:(lia) T1 F T2 _ v Wv M' cl h0 kc jc kk Cl Bd).
 - destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2). pose proof (valid_two ka cl i K I Cl) as HD.
   assert (Sp:(span ka i<=childH ka i)%nat) by (unfold childH;lia).
   assert (R:v mod mZ (span ka i)=residue ka (span ka i) i).
   { apply (upper_class ka i cl (childH ka i) 0 0 0 (span ka i) (cfL (lamT (S i)) u k*W) 1 v ltac:(lia) ltac:(lia)).
     - destruct D as [q Q]. exists (15*q*p4 (childH ka i-span ka i)). rewrite (mZ_p4 (childH ka i)),(p4_split (S (span ka i)) (S (childH ka i)) ltac:(lia)) in Q.
       replace (S (childH ka i)-S (span ka i))%nat with (childH ka i-span ka i)%nat in Q by lia. rewrite mZ_p4. lia.
     - unfold massG. cbn [dlam dkap lin3e267_class.descriptor]. rewrite M',Z.mul_1_l. reflexivity. }
   exact (lin3h41_ok.ok_class (descriptor ka i cl (span ka i) 0 0 0) v HD eq_refl eq_refl ltac:(change (4<=sizeAt ka i)%nat;pose proof (sizes_grow ka i);pose proof (P3_ka ka ltac:(lia));unfold sizeAt in *;lia) Bd R).
Qed.
Theorem carried_hit ka i cl h0 kc jc kk W u k b c d : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 let e:=descriptor ka i cl h0 kc jc kk in massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
 0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d).
Proof.
 intros K I Cr Hk Hu e Mb Mc Y. pose proof (carry_mass ka i e W _ b eq_refl eq_refl Mb) as Mb'. pose proof (carry_mass ka i e W _ c eq_refl eq_refl Mc) as Mc'.
 destruct (marker_cases ka i W u k K I Cr Hk Hu) as [(t & r & B & T1 & T2 & T3 & F & _ & Wv & Wn)|(D & Dn)].
 - replace ((1+4*lamT (S i))*B) with (B+4*(lamT (S i)*B)) in F by ring.
   exact (own_hit ka i t r B (lamT (S i)*B) (lin3r_rules.le_4_6 _ K) ltac:(lia) T1 F T2 _ _ b c d Wv Wn Mb' Mc' Y).
 - destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2).
   assert (R:forall x w,(mZ (childH ka i) | x) -> vL (lamT (S i)) (kapT ka (S i)) w=x -> w mod mZ (childH ka i)=residue ka (childH ka i) i).
   { intros x w [q Q] E. apply (upper_class ka i cl (childH ka i) 0 0 0 (childH ka i) x 1 w ltac:(lia) W1).
     - exists (15*q). lia.
     - unfold massG. cbn [dlam dkap lin3e267_class.descriptor]. rewrite E,Z.mul_1_l. reflexivity. }
   assert (D':(mZ (childH ka i) | cfL (lamT (S i)) u k*W)) by (destruct D as [q Q];exists q;rewrite <-Q;ring).
   exact (lin3e581_paid.upper_cert ka i b c d K ltac:(lia) W1 W2 (R _ _ D' Mb') (R _ _ Dn Mc') Y).
Qed.
Theorem carried_up ka i W u k : (4<=ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<u)%nat ->
 carried ka (S i) (factor (sizeAt ka i) (lamT (S i))*(cfL (lamT (S i)) u k*W)).
Proof.
 intros K (t & r & B & (Tr & B1 & Dv & Br & Rm & Tn) & Wv) Hk Hu. set (e:=(u-k)%nat). assert (E1:(1<=e)%nat) by (unfold e;lia).
 destruct (cf_size i u k e ltac:(lia) eq_refl ltac:(unfold e;lia)) as (C & Cd). pose proof (gain_size i) as G.
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2. set (cf:=cfL (lamT (S i)) u k) in *. set (g:=gain0 (lamT (S i))) in *.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2)+(5*zz i+5))%nat,(g*(cf*B)). split.
 - assert (Zz:(vv i*e<=(zz i+1)*(3*e+2))%nat) by (apply Nat.mul_le_mono;lia).
   assert (P0:1<=cf*B) by (clear - C B1;nia).
   split;[lia|]. split;[clear - P0 G;nia|]. split;[|split;[|split]].
   + apply Z.divide_mul_r. rewrite quad_plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
   + rewrite (quad_plus _ (5*zz i+5)),(quad_plus r). replace (1048576*(g*(cf*B))) with ((1048576*B)*cf*g) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia| |lia|lia]. apply Z.mul_le_mono_nonneg;lia.
   + replace (2*S i+20)%nat with (S (S (2*i+20))) by lia. rewrite !quad_step,(quad_plus t). pose proof (quad_steep (vv i) e ltac:(lia) E1) as St.
     pose proof (quad_pos (2*i+20)) as P1.
     assert (X:Z.of_nat (r+(zz i+1)*(3*e+2)+(5*zz i+5)+8*(zz (S i)+1))<=Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5)) by (cbn [zz];clear;nia).
     apply (Z.le_trans _ (16*p4 (2*i+20)*(Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5)))).
     * replace (4*(4*p4 (2*i+20))) with (16*p4 (2*i+20)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
     * replace (16*p4 (2*i+20)*(Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5))) with (p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))*(16*(Z.of_nat e+5))) by ring.
       apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Rm|lia|lia].
   + replace (2*S i+20)%nat with (S (S (2*i+20))) by lia. rewrite !quad_step,(quad_plus t). pose proof (quad_le 16 (vv i*e) ltac:(lia)) as Q. change (p4 16) with 4294967296 in Q.
     assert (Pn:powZ 10 (S i)=10*powZ 10 i) by (unfold powZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity). rewrite Pn.
     pose proof (quad_pos (2*i+20)) as P1. assert (Pw:0<=powZ 10 i) by (unfold powZ;apply Z.pow_nonneg;lia).
     replace (4*(4*p4 (2*i+20))*(10*powZ 10 i)) with (p4 (2*i+20)*powZ 10 i*160) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Tn|lia|lia].
 - intros h H. apply waved_up.
   + pose proof (sizes_grow ka i) as Sg. pose proof (P3_u ka ltac:(lia)) as P. pose proof (lK_Z ka ltac:(lia)) as L. unfold sizeAt,P0K in *. lia.
   + apply waved_mul. exact (Wv h H).
Qed.
Lemma three_wave ka a b j h : (4<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat -> (15 | lin3x34_four.walkO (2+2*a) b j) ->
 waved ka 1 h (lin3x34_four.massF ka a b j) (lin3x34_four.walkO (2+2*a) b j/15).
Proof.
 intros K W D. destruct (lin3e597_res.lift_regular ka a b j (h+2) K W) as (u & z & _ & R). cbv zeta in R.
 rewrite (lin3x34_four.mass_four ka a b j K),lin3x17_mark.mZ_two in R. set (w:=lin3x34_four.walkO (2+2*a) b j) in *.
 assert (S0:muL (lamT 2)^Z.of_nat j*tilt ka a b=16336*((87+30*p4 ka)*w)).
 { transitivity ((87+30*p4 ka)*walkScale (2+2*a) b j);[unfold tilt,variation,walkScale,scaled4,stretched;ring|].
   unfold w. rewrite lin3x34_four.walk_scaleO. ring. }
 rewrite S0 in R. set (m:=lin3x34_four.massF ka a b j) in *.
 assert (Q:(mZ h | 15*m+(lamT 2-1)*((87+30*p4 ka)*w))).
 { apply (Gauss _ 1021).
   - exists z. apply (Z.mul_reg_l _ _ 16);[lia|]. transitivity (15*(16336*m)+(lamT 2-1)*(16336*((87+30*p4 ka)*w)));[ring|]. rewrite R. ring.
   - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 destruct D as [q D]. rewrite D in *. rewrite Z.div_mul by lia. unfold waved,wave.
 apply (Gauss _ 15).
 - destruct Q as [y Y]. exists y. rewrite <-Y. ring.
 - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma quad_base d : (8<=d)%nat -> 768*(12000+439*Z.of_nat d)<=p4 (8*d-46).
Proof.
 intro D. induction D as [|d D IH];[vm_compute;discriminate|]. replace (8*S d-46)%nat with (S (S (S (S (S (S (S (S (8*d-46)))))))))%nat by lia. rewrite !quad_step. lia.
Qed.
Lemma mass_alg1 c f g x y : c*(f*(g*(x*y)))=f*(g*((c*x)*y)). Proof. ring. Qed.
Lemma mass_alg2 m f g x w y : f*(g*((m*(x*w))*y))=m*(f*(x*(g*(w*y)))). Proof. ring. Qed.
Theorem carried_four ka c0 u k : (4<=ka)%nat -> lin3x34_cap.deepUnit c0 -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 carried ka 2 (factor (sizeAt ka 1) (lamT 2)*(cfL (lamT 2) u k*lin3h36_four.W4 ka c0)).
Proof.
 intros K Du Hk Hu. destruct (lin3x34_cap.occ_cf c0 u k Du Hk) as (a & b & j & H & E).
 set (d:=(2+2*a)%nat). pose proof (lin3x34_four.walk_sizeO d b j) as (S1 & S2). pose proof (lin3x34_four.walk_shapeO d b j) as (D15 & Dt). pose proof (gain_size 1) as G.
 set (rw:=walkWidth d b j) in *. set (w:=lin3x34_four.walkO d b j) in *. set (g:=gain0 (lamT 2)) in *. change (5*zz 1+5)%nat with 1495%nat in G.
 exists (lin3x34_four.spanO d),(rw+1+1495)%nat,(g*(w/15)). split.
 - destruct D15 as [q Q]. rewrite Q,Z.div_mul by lia. assert (Q1:1<=q) by lia.
   assert (Rw:(lin3x34_four.spanO d<=rw<=712+439*d)%nat).
   { unfold rw,walkWidth,width4,lin3x34_four.spanO. unfold ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr. lia. }
   unfold roomy. split;[unfold lin3x34_four.spanO in *;unfold d;lia|]. split;[clear - Q1 G;nia|]. split;[|split;[|split]].
   + apply Z.divide_mul_r. apply (Gauss _ 15);[destruct Dt as [x X];exists x;rewrite <-X,Q;ring|]. rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
   + rewrite (quad_plus _ 1495),(quad_plus rw 1). change (p4 1) with 4. replace (1048576*(g*q)) with ((1048576*q)*g) by ring. apply Z.mul_le_mono_nonneg;(clear - Dt G Q S1 S2 d g rw w;lia).
   + change (zz 2) with 1194%nat. pose proof (quad_base d ltac:(unfold d;lia)) as Qb.
     replace (lin3x34_four.spanO d) with (24+(36+(8*d-46)))%nat by (unfold lin3x34_four.spanO,d;(clear - Dt H d w;lia)). change (2*2+20)%nat with 24%nat. rewrite (quad_plus 24),(quad_plus 36).
     pose proof (quad_pos 24). pose proof (quad_le 0 36 ltac:(lia)) as Q0. change (p4 0) with 1 in Q0. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (Y:Z.of_nat (rw+1+1495+8*(1194+1))<=768*(12000+439*Z.of_nat d)) by lia. clear - Y Qb Q0. nia.
   + change (2*2+20)%nat with 24%nat. change (powZ 10 2) with 100. pose proof (quad_le 28 (lin3x34_four.spanO d) ltac:(unfold lin3x34_four.spanO,d;lia)) as Qq.
     rewrite (quad_plus 24 4 : p4 28=_) in Qq. change (p4 4) with 256 in Qq. pose proof (quad_pos 24). lia.
 - intros h W0. pose proof (three_wave ka a b j h K W0 D15) as T. fold d in T. fold w in T.
   assert (M:cfL (lamT 2) u k*lin3h36_four.W4 ka c0=lin3x34_four.massF ka a b j).
   { unfold lin3h36_four.W4,lin3x34_four.massF. rewrite mass_alg1,E,(lin3h32_rows.cf_coef (a+b) b) by (clear - D15 Dt H d w;lia). unfold lin3h32_rows.W2. apply mass_alg2. }
   rewrite M. apply (waved_up ka 1);[|exact T].
   pose proof (sizes_grow ka 1) as Sg. pose proof (P3_u ka ltac:(clear - D15 Dt K d w;lia)) as P. pose proof (lK_Z ka ltac:(clear - D15 Dt K d w;lia)) as L. unfold sizeAt,P0K in *. clear - D15 Dt L P Sg W0 d w;lia.
Qed.
End lin3ex6_wave.
