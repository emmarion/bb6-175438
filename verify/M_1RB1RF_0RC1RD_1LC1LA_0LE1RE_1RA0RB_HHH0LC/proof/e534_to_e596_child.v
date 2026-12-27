(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e232_to_e493_land e246_to_i25_sizes e26_to_e485_digits e27_to_e28_merge e30_to_e40_chk
 e38_to_e772_index e481_to_e597_fixed e482_to_e492_test e499_to_e512_hit e516_credit_to_credit e522_to_e566_weight e522_to_e567_amount
 e531_to_e563_words e534_to_e575_words e554_to_e596_variation e83_to_e89_tokj e92_to_e509_factor.
From L3 Require lin3e531_cert.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e534_residue.
Import lin3e522_turn lin3e534_size.
Local Opaque lin3e38_k2.kap2K lin3e229_hit.hitY.
Local Transparent stretched.
Lemma low_terms d j :
 baseLo d j=285+ageSmall d j+4*ageSmall (d+2) j /\
 baseHi d j=ageHigh d j+4*ageHigh (d+2) j.
Proof. unfold baseLo,baseHi,ageSmall,ageHigh,crossAge. split;ring. Qed.
End lin3e534_residue.

Module lin3e596_width.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e511_price
 lin3e507_bill lin3e522_origin lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law lin3e534_size lin3e229_hit
 lin3e534_residue lin3e555_age lin3e563_width lin3e596_variation lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K stretched hitY.
Lemma regular_early ka d j :
 (6<=ka)%nat -> (2<=d /\ j<=d)%nat -> (spanT d<ka+12)%nat ->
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
End lin3e596_width.

Module lin3e596_child.
Import lin3e508_dist lin3e481_width lin3s7_blk lin3e508_bound lin3e514_deficit lin3e531_spans lin3e534_size lin3e531_cert lin3e229_hit
 lin3e482_checkwin lin3e531_accept lin3e28_cert lin3e555_age lin3e563_words lin3e596_width lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched hitY.
Lemma fixed_credit k y c :
 (6<=k)%nat -> origin c -> residue15 y (k+3) c ->
 okW (lowW y (k+12-1)).
Proof.
 intros K C X. replace (k+12-1)%nat with (k+3+9-1)%nat by lia.
 apply (upper_credit _ 9 (k+3) 9 c c);try assumption;try (exact (keep15 _ 9 (k+3) _ ltac:(lia) X)).
 all: try change (p4 9) with 262144.
 all: unfold origin in C;try lia;intros [v H];lia.
Qed.
Lemma charge_words ka t r w y :
 (6<=ka)%nat -> fitsCharge ka t r w ->
 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K [B|(_ & -> & ->)] E h M a U.
 - exact (fitting_words ka t r w y B E U).
 - change (15*Z.of_N y=32285+p4 ka*160000) in E.
   assert (H:residue15 (y+1) (ka+3) 32300).
   { exists 2500. rewrite N2Z.inj_add,quad_plus. change (p4 3) with 64. lia. }
   assert (M0:Z.of_N M=p4 ka*16777216).
   { unfold M. rewrite radix_Z. replace (S h) with (ka+12)%nat by (unfold h;lia).
     rewrite quad_plus. reflexivity. }
   assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
   { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
   assert (Y:residue15 a (ka+3) (-64600)).
   { exists (15*262144-5000). rewrite quad_plus. change (p4 3) with 64. lia. }
   assert (A:(4<=a)%N) by (pose proof (quad_pos ka);lia).
   split;[apply N2Z.inj;rewrite N2Z.inj_mod,N2Z.inj_add;change (Z.of_N 4) with 4;lia|].
   split;[apply N2Z.inj;rewrite N2Z.inj_mod;change (Z.of_N 4) with 4;lia|].
   split;[exact (fixed_credit _ _ _ K (or_introl eq_refl) H)|].
   split;[exact (fixed_credit _ _ _ K (or_intror (or_introl eq_refl)) Y)|].
   apply (fixed_credit _ _ (-64660) K (or_intror (or_intror eq_refl))).
   destruct Y as [v V]. exists v. rewrite N2Z.inj_sub by exact A. change (Z.of_N 4) with 4. lia.
Qed.
Theorem regular_child ka a j x :
 (6<=ka)%nat -> (j<=2+2*a)%nat ->
 let Y:=hitY (upstairs ka) (ageValue ka a j) (ageValue ka (S a) j) x in
 0<=Y -> exists h,winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age Y X.
 destruct (regular_widths ka (2+2*a) j K ltac:(lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h.
 destruct (charge_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 pose proof (mod_price _ _ _ X (charge_residue ka a j x h w _ K J Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y K B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3e596_child.
