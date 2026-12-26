From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e27_geo lin3e28_cert lin3e35_kap lin3e39_inst lin3e481_width lin3e482_checkwin lin3e493_match lin3e507_bill lin3e508_dist lin3e510_size lin3e511_scale lin3e514_deficit lin3e516_credit lin3e522_origin lin3e522_width lin3e531_accept lin3e531_cert lin3e534_size lin3e596_child lin3e596_width lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv lin3h32_line lin3h32_rows lin3x17_mark.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque highAge hitY.
From L3 Require Import lin3e531_accept lin3e28_cert lin3e596_width.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e39_inst lin3e514_deficit lin3e93_sweep lin3e596_child lin3x17_mark.
Definition crossO d j := strO d j+4*strO (d+2) j.
Lemma cross_scale d j : crossAge d j=16336*crossO d j.
Proof. unfold crossAge,crossO. rewrite !str_scale. ring. Qed.
Lemma crossO_shape d j : (15|crossO d j) /\ (p4 (18+8*d)|crossO d j) /\ 0<=crossO d j.
Proof.
 destruct (strO_shape d j) as [[a A] [b B]]. destruct (strO_shape (d+2) j) as [[c C] [f F]].
 pose proof (strO_bound d j). pose proof (strO_bound (d+2) j).
 unfold crossO. split;[|split;[|lia]].
 - exists (a+4*c). rewrite A,C. ring.
 - exists (b+4*f*p4 16). rewrite B,F. replace (18+8*(d+2))%nat with (18+8*d+16)%nat by lia. rewrite (quad_plus (18+8*d) 16). ring.
Qed.
Lemma widthsO ka d j :
 (6<=ka)%nat -> (2<=d /\ j<=d)%nat ->
 exists t r w, fitsCharge ka t r w /\ exists z,crossO d j=w+z*mZ (ka+r-1).
Proof.
 intros K J. destruct (crossO_shape d j) as (U & [v V] & P0).
 destruct (le_dec (ka+12) (18+8*d)) as [B|B].
 - exists 12%nat,12%nat,0. split;[right;repeat split|].
   replace (18+8*d)%nat with ((ka+12)+(18+8*d-(ka+12)))%nat in V by lia.
   rewrite quad_plus in V. exists (v*p4 (18+8*d-(ka+12))).
   unfold mZ. replace (S (ka+12-1)) with (ka+12)%nat by lia.
   rewrite <-p4_eq,V. ring.
 - exists (6+8*d)%nat,(arc d j),(crossO d j). split;[left|exists 0;ring].
   split;[unfold arc,ageWidth,reach_width,widthR,spanT in *;lia|].
   split.
   { pose proof (room_t (6+8*d-2) ltac:(lia)) as R.
     replace (6+8*d)%nat with (S (S (6+8*d-2))) by lia. rewrite !quad_step.
     unfold arc,ageWidth,reach_width,widthR,spanT in *. lia. }
   split;[exact U|]. split.
   { exists (v*p4 12). rewrite V. replace (18+8*d)%nat with ((6+8*d)+12)%nat by lia. rewrite (quad_plus (6+8*d) 12). ring. }
   destruct (parts d j) as (Q1 & Q2 & Q3 & Q4). unfold baseLo,baseHi in *. rewrite cross_scale in Q2,Q4. lia.
Qed.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Theorem residue_hit ka a j b c x h w y :
 (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) b=cfL lam3 (a+j) j*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S a+j) j*W2 ka ->
 (exists z, crossO (2+2*a) j=w+z*mZ h) ->
 15*y=(32285+87*w)+p4 ka*(160000+30*w) ->
 hitY (upstairs ka) b c x mod mZ h=y mod mZ h.
Proof.
 intros K W Mb Mc [z B] Y.
 destruct (pairO ka a j h b K W Mb) as [u E].
 destruct (pairO ka (S a) j h c K W Mc) as [v F].
 replace (2+2*S a)%nat with (2+2*a+2)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 ka))).
 set (d:=(2+2*a)%nat) in *.
 assert (R:32285+87*crossO d j+p4 ka*(160000+30*crossO d j)=15*y+z*mZ h*(87+30*p4 ka)).
 { rewrite B,Y. unfold mZ;ring. }
 unfold crossO in R. unfold smallO,highO in E,F.
 unfold skew,mZ in *. ring_simplify in R. ring_simplify in E. ring_simplify in F. ring_simplify. lia.
Qed.
Theorem hitO ka u k b c x :
 (6<=ka)%nat -> (3*k<=2*u+2)%nat ->
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 let Y:=hitY (upstairs ka) b c x in
 0<=Y -> exists h,winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age Mb Mc Y X. set (a:=(u-k)%nat).
 replace u with (a+k)%nat in Mb by (unfold a;lia). replace (S u) with (S a+k)%nat in Mc by (unfold a;lia).
 destruct (widthsO ka (2+2*a) k K ltac:(unfold a;lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h.
 destruct (charge_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 assert (J2:(2*S (h+2)<=P0K ka)%nat).
 { assert (R:(12<=r<=36*ka)%nat) by (destruct B as [((J0 & U0 & R) & _)|(_ & -> & _)];lia).
   pose proof (pK_big ka ltac:(lia)). unfold h,pK in *. lia. }
 pose proof (mod_price _ _ _ X (residue_hit ka a k b c x h w _ K J2 Mb Mc Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y K B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
