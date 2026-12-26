From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e35_hcr lin3e35_kap lin3e493_match lin3e507_bill lin3e508_dist lin3e510_size lin3e511_price lin3e511_scale lin3e514_deficit lin3e516_credit lin3e522_origin lin3e522_turn lin3e522_width lin3e534_residue lin3e534_size lin3e555_age lin3e563_width lin3e596_variation lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
From L3 Require Import lin3e534_size lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque highAge hitY.
From L3 Require Import lin3e534_residue lin3e555_age lin3e563_width lin3e596_variation lin3e93_sweep.
Local Open Scope Z_scope.
Lemma regular_early ka d j :
 (6<=ka)%nat -> (2<=d /\ j<=d)%nat -> (spanT d<ka+12)%nat ->
 fitPrice ka (spanT d-12) (arc d j) (crossAge d j).
Proof.
 intros K J D.
 destruct (pair_shape d j) as [U [v V]].
 assert (H:(36<=spanT d)%nat) by (unfold spanT;lia).
 split.
 - unfold arc,ageWidth,reach_width,widthR,spanT in *. lia.
 - split.
   + set (m:=(spanT d-12)%nat).
     pose proof (room_t (m-2) ltac:(unfold m;lia)).
     replace m with (S (S (m-2))) at 1 by (unfold m;lia). rewrite !quad_step.
     unfold m,arc,ageWidth,reach_width,widthR,spanT in *. lia.
   + split;[exact U|]. split;[|exact (parts d j)].
     exists (v*p4 12). rewrite V. replace (spanT d) with ((spanT d-12)+12)%nat at 1 by lia.
     rewrite quad_plus. ring.
Qed.
Definition fitsCharge k t r w :=
 fitPrice k t r w \/ (t=12%nat /\ r=12%nat /\ w=0).
Lemma regular_widths ka d j :
 (6<=ka)%nat -> (2<=d /\ j<=d)%nat ->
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
Lemma charge_amount ka t r w : (6<=ka)%nat -> fitsCharge ka t r w ->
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
Lemma charge_space ka t r w : (6<=ka)%nat -> fitsCharge ka t r w ->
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
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(skew ka-ageValue ka a j)=ageSmall d j+p4 ka*ageHigh d j+u*mZ h.
Proof.
 intros K W d. destruct (regular_pair ka a j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
Theorem charge_residue ka a j x h w y :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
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
