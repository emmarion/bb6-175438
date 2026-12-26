From L3 Require lin3e20_zone lin3e223_place lin3e35_hcr lin3e35_kap lin3e38_fin lin3e38_sz lin3e481_width lin3e498_cross lin3e504_age lin3e504_hist lin3e508_dist lin3e510_size lin3e511_amount lin3e511_price lin3e511_scale lin3e511_test lin3e511_win lin3e92_wok lin3e93_sweep lin3e9_inv lin3e9_unit.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e504_age lin3e504_hist lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e9_unit lin3e20_zone lin3e223_place lin3e38_sz lin3e481_width lin3e511_amount lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e38_fin lin3e35_hcr lin3e92_wok lin3e498_cross lin3e511_win lin3e511_test lin3e511_price lin3e93_sweep.
Local Open Scope Z_scope.
Lemma high_value ka h x :
 (6<=ka)%nat -> (h<=upperP ka)%nat -> 4*Z.of_N x+4<p4 h ->
 let P:=upperP ka in let c:=(-3*Z.of_nat P-5-Z.of_N x) mod mZ h in
 Z.to_N ((AP P+4-(c-3)) mod mZ h)=x.
Proof.
 intros K H X P c. fold P in H.
 pose proof (AP_R P (regP2 ka ltac:(lia))) as A.
 pose proof (pow4_L P) as D.
 assert (G:(mZ h|4^Z.of_nat (S P))) by (unfold mZ;apply pow_div92;lia).
 destruct G as [z G].
 replace (AP P+4-(c-3)) with (AP P+7-c) by ring.
 unfold c. rewrite Zminus_mod_idemp_r.
 replace (AP P+7-(-3*Z.of_nat P-5-Z.of_N x)) with (Z.of_N x+2*z*mZ h)
    by (ring_simplify;lia).
 rewrite Z.mod_add by (pose proof (mZ_pos h);lia).
 rewrite Z.mod_small;[apply N2Z.id|unfold mZ;rewrite <-p4_eq,quad_step;lia].
Qed.
Lemma high_debit ka h x :
 4*Z.of_N x+4<p4 h ->
 let P:=upperP ka in let c:=(-3*Z.of_nat P-5-Z.of_N x) mod mZ h in
 Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h)))=
 (4^N.of_nat (S (S h))-(4*x+4))%N.
Proof.
 intros X P c. set (M:=4^Z.of_nat (S (S h))).
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 assert (U:M=16*p4 h) by (unfold M;rewrite <-p4_eq,!quad_step;ring).
 assert (V:Z.of_N (4*x+4)=4*Z.of_N x+4) by (rewrite N2Z.inj_add,N2Z.inj_mul;reflexivity).
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite radix_Z,p4_eq;fold M;lia).
 rewrite radix_Z,p4_eq,V. fold M. unfold c,D02K. fold (upperP ka) P.
 pose proof (mZ_pos h).
 rewrite E,<- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r. rewrite <-E.
 replace (12*Z.of_nat P+16+4*(-3*Z.of_nat P-5-Z.of_N x)) with
   (M-(4*Z.of_N x+4)+(-1)*M) by ring.
 rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Theorem full_window ka d j :
 (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in
 highWindow ka h h (aged ka j (due ka d) mod mZ h).
Proof.
 intros D J h.
 assert (K:(6<=ka)%nat) by (unfold spanT in *;lia).
 destruct (upper_room ka d D) as ((H & W & P) & G). fold h in H,W,P,G.
 destruct (small_upper ka d j D J) as (x & A & X & F & O). fold h in X,O.
 rewrite (upper_residue_price ka d j h x K W A).
 assert (B:(4*x+4<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 split.
 - apply (landing_upper (upperP ka) h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 256 ltac:(lia)) as L. rewrite F in L.
     unfold upperP,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (PK ka). intro n. lia.
   + exact (high_value ka h x K ltac:(lia) X).
   + clear - B. lia.
 - rewrite (high_debit ka h x X). exact (merge_upper _ h h x ltac:(lia) P G B F O).
Qed.
