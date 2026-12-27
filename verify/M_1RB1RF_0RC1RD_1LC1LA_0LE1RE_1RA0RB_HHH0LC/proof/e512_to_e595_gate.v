(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e232_to_e493_land e26_to_e485_digits e30_to_e40_chk e38_to_e772_index e481_to_e597_fixed
 e482_to_e492_test e491_to_e706_join e499_to_e512_hit e512_cert_to_cert e83_to_e89_tokj e92_to_e509_factor h16_e512_size_to_words.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e512_guard.
Notation witness := (@lin3h16_e512_guard.witness false).
End lin3e512_guard.

Module lin3e512_size.
Notation carry_room := (@lin3h16_e512_size.carry_room false).
End lin3e512_size.

Module lin3e512_words.
Notation carry_first := (@lin3h16_e512_words.carry_first false).
End lin3e512_words.

Module lin3e557_early.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_scale lin3e83_law lin3e92_crossz lin3e20_zone lin3e223_place
 lin3e481_width lin3e511_price lin3e512_hit lin3e224_cross lin3s7_blk lin3e508_bound lin3e512_spans lin3e512_size lin3e512_words lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Definition lowWidth d := (14+8*d)%nat.
Lemma room_low d : 240*Z.of_nat (height d)<=p4 (lowWidth d).
Proof.
 unfold lin3h16_e512_hit.height,widthR.
 replace (spanT d) with (lowWidth d+6)%nat by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,lowWidth;lia).
 assert (H:(14<=lowWidth d)%nat) by (unfold lowWidth;lia).
 remember (lowWidth d) as t. clear Heqt.
 induction H;[change (p4 14) with 268435456;lia|rewrite quad_step;lia].
Qed.
Lemma amount_low ka d : (spanT d<=ka+6)%nat ->
 exists y:N, 15*Z.of_N y=carryA d+p4 ka*carryB d /\
 4*Z.of_nat (qHigh ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+height d).
Proof.
 unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr. intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct (weight_shape d (S d)) as [[b E] _].
 set (x:=1279+3200*Z.of_N (lK ka)+(1+4*lam2)*b*(87+30*p4 ka)).
 assert (A:15*x=carryA d+p4 ka*carryB d).
 { unfold x,lin3h16_e512_hit.carryA,lin3h16_e512_hit.carryB,lin3h16_e512_hit.raised. rewrite E. ring_simplify. lia. }
 destruct (carry_room d) as (C & D & F & G).
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (qHigh ka)+7<=x) by (unfold qHigh;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). repeat split;try assumption;nia.
Qed.
Lemma space_low ka d : (spanT d<=ka+6)%nat ->
 (2*(ka+height d)<=P0K ka /\ 3*(ka+height d-1)+2<=qHigh ka)%nat.
Proof.
 unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr. intro K. pose proof (pK_big ka ltac:(lia)).
 unfold qHigh,upperP,Pnx,PK,lin3h16_e512_hit.height,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,pK in *. lia.
Qed.
Lemma words_low ka d y :
 (lowWidth d<=ka)%nat ->
 15*Z.of_N y=carryA d+p4 ka*carryB d ->
 let h:=(ka+height d-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intros K E h M a U.
 destruct (carry_first d) as [b D]. destruct (carry_room d) as (C & L & _).
 pose proof (room_low d) as V.
 set (t:=lowWidth d) in *.
 replace (spanT d) with (t+6)%nat in D by (unfold t,lowWidth,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
 rewrite quad_plus in D.
 assert (T:(14<=t /\ t<=height d)%nat) by (unfold lin3h16_e512_hit.height,widthR,t,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,lowWidth;lia).
 assert (H:residue15 (y+1) ka (carryA d+15)).
 { exists (carryB d). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+1) t 3200).
 { apply (shrink15 _ t ka _ (p4 6*b) K). replace (3200+p4 t*(p4 6*b)) with (carryA d+15) by (rewrite D;ring). exact H. }
 assert (R:((y+1) mod 4=0)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+1) 16384 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));(clear - H0 K T W h t;lia). }
 assert (M0:Z.of_N M=p4 ka*p4 (height d)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*carryA d-30)).
 { exists (15*p4 (height d)-2*carryB d). rewrite AU,M0. ring_simplify. lia. }
 assert (Y:residue15 a t (-6400)).
 { apply (shrink15 _ t ka _ (-2*(p4 6*b)) K).
   replace (-6400+p4 t*(-2*(p4 6*b))) with (-2*carryA d-30) by (rewrite D;ring). exact X. }
 assert (A:(a mod 1024=256)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 16384 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ (16*(a/16384)+10));(clear - AU H0 K M M0 R T U W a h t;lia). }
 split;[exact R|]. split;[exact A|]. split.
 - apply (carry_credit _ t ka (height d) 3200 (carryA d+15));try unfold seed;try assumption;try lia.
   intros [v F]. unfold lin3h16_e512_hit.carryA in F. clear - F. lia.
 - split.
   + apply (carry_credit _ t ka (height d) (-6400) (-2*carryA d-30));try unfold seed;try assumption;try lia.
     intros [v F]. unfold lin3h16_e512_hit.carryA in F. clear - F. lia.
   + assert (B:(12<=a)%N) by (pose proof (N.div_mod a 1024 ltac:(clear;lia));(clear - A AU H0 K M M0 R T U a h t;lia)).
     apply (carry_credit _ t ka (height d) (-6580) (-2*carryA d-210));try unfold seed;try assumption;try lia.
     * destruct Y as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. clear - B W a h t;lia.
     * intros [v F]. unfold lin3h16_e512_hit.carryA in F. clear - F. lia.
     * destruct X as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. clear - B W a h;lia.
Qed.
End lin3e557_early.

Module lin3e557_earlyguard.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e511_scale lin3e481_width lin3e507_bit lin3e507_bill lin3e512_hit lin3e224_cross lin3e512_cert
 lin3e512_guard lin3e557_early.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Theorem low_accepts ka d : (spanT d<=ka+6)%nat ->
 let h:=witness ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K h. destruct (space_low ka d K) as [T J]. fold (witness ka d) h in J.
 destruct (amount_low ka d K) as (y & E & L & U).
 assert (H:(4<=h)%nat) by (unfold h,lin3h16_e512_guard.witness,lin3h16_e512_hit.height,widthR;lia).
 assert (I:(S h=ka+height d)%nat) by (unfold h,lin3h16_e512_guard.witness,lin3h16_e512_hit.height,widthR;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,I. exact U. }
 destruct (words_low ka d y ltac:(unfold lowWidth,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia) E M) as (R & D & A & B & C).
 unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in K.
 assert (V:(2*S h<=P0K ka)%nat) by (clear - D H I T h;lia).
 split;[exact V|]. unfold lin3h16_e507_bill.accepts. rewrite (carry_residue ka d (S h) (Z.of_N y) ltac:(clear - D H I K h;lia) V E),I.
 rewrite Z.mod_small by (clear - D H J L U h;lia). rewrite N2Z.id.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by (clear - D H I K h;lia);unfold qHigh;(clear - D H I h;lia)).
 apply higher_prices;try assumption;try (clear - H J L;lia).
 apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,!N2Z.inj_mul,nat_N_Z.
 rewrite <-I,quad_step in U. change (Z.of_N 8) with 8. change (Z.of_N 7) with 7. clear - D H L U h;lia.
Qed.
End lin3e557_earlyguard.

Module lin3e595_gate.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e511_scale lin3e83_law lin3e92_crossz lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width
 lin3e493_match lin3e511_rem lin3e511_price lin3e507_bit lin3e507_bill lin3e512_hit lin3e224_cross lin3e512_cert lin3e557_words lin3e482_checkwin
 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Theorem regular_test ka :
 (6<=ka)%nat ->
 let h:=fixedWidth ka in
 wquick (N.of_nat (qHigh ka)) h h 3 (fixedHit ka)=true.
Proof.
 intros K h. destruct (fixed_words ka ltac:(lia)) as (B & C & D & E & F & G).
 pose proof (fixed_amount ka ltac:(lia)) as A.
 pose proof (upper_level ka ltac:(lia)) as V.
 pose proof (quad_pos ka) as U.
 assert (J:Z.of_nat ka<=p4 ka).
 { clear - K. clear K. induction ka as [|ka IH];[change (p4 0) with 1;lia|].
   rewrite quad_step. pose proof (quad_pos ka). lia. }
 assert (Q:Z.of_N (N.of_nat (qHigh ka))=2*Z.of_nat (upperP ka)+4).
 { unfold qHigh. lia. }
 apply higher_prices;try assumption.
 - unfold h,fixedWidth;lia.
 - unfold h,fixedWidth;lia.
 - unfold qHigh;lia.
 - unfold qHigh,h,fixedWidth. lia.
 - apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,N2Z.inj_mul,Q.
   replace h with (ka+6)%nat by (unfold h,fixedWidth;lia).
   rewrite quad_plus. change (p4 6) with 4096. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,Q. lia.
Qed.
Lemma regular_residue ka d :
 (6<=ka)%nat -> (ka+7<=spanT d)%nat ->
 charge ka d (ka+7)=Z.of_N (fixedHit ka).
Proof.
 intros K D. assert (L:(6<=ka)%nat) by lia.
 assert (W:(2*(ka+7)<=P0K ka)%nat) by (pose proof (pK_big ka ltac:(lia));unfold PK,pK in *;lia).
 destruct (paid_low ka d (S d) (ka+7) L W) as [z B].
 destruct (paid_low ka (S d) (S d) (ka+7) L W) as [t C]. rewrite comp_next in C.
 destruct (proj2 (weight_shape d (S d))) as [v V].
 replace (spanT d) with ((ka+7)+(spanT d-(ka+7)))%nat in V by lia.
 rewrite quad_plus in V. set (w:=v*p4 (spanT d-(ka+7))) in *.
 assert (E:weight d (S d)=p4 (ka+7)*w) by (unfold w;rewrite V;ring).
 pose proof (combine_hit _ _ (weight d (S d)) _ _ _ _ _ (upper_level ka ltac:(lia)) B C) as H.
 rewrite E in H.
 pose proof (fixed_amount ka ltac:(lia)) as A.
 rewrite <-(charge_value ka d _ 0 L W). unfold lin3h16_e507_bill.realHit.
 rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 pose proof (proj1 (fixed_words ka ltac:(lia))) as S0. apply N2Z.inj_lt in S0.
 rewrite radix_Z,N2Z.inj_mul in S0.
 replace (S (fixedWidth ka)) with (ka+7)%nat in S0 by (unfold fixedWidth;lia).
 symmetry. rewrite <-(Z.mod_small (Z.of_N (fixedHit ka)) (p4 (ka+7)) ltac:(lia)) at 1.
 symmetry. replace (ka+7)%nat with (S (ka+6)) by lia.
 rewrite p4_eq. apply (cancel15 _ _ _
   (z+4*t-(1+4*lam2)*w*(87+30*p4 ka))).
 unfold mZ. rewrite <-p4_eq. replace (S (ka+6)) with (ka+7)%nat by lia.
 ring_simplify in H. ring_simplify. lia.
Qed.
Theorem regular_accepts ka d :
 (6<=ka)%nat -> (ka+7<=spanT d)%nat ->
 accepts ka d (fixedWidth ka) (fixedWidth ka) 3=true.
Proof.
 intros K D. unfold lin3h16_e507_bill.accepts.
 replace (S (fixedWidth ka)) with (ka+7)%nat by (unfold fixedWidth;lia).
 rewrite regular_residue,N2Z.id by assumption.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by lia;unfold qHigh;lia).
 apply regular_test,K.
Qed.
Import lin3e557_earlyguard lin3e512_guard.
Definition paymentWidth ka d :=
 if Nat.leb (ka+7) (spanT d) then fixedWidth ka else witness ka d.
Theorem regular_payment ka d :
 (6<=ka)%nat ->
 let h:=paymentWidth ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intro K. unfold paymentWidth. destruct (Nat.leb_spec (ka+7) (spanT d)) as [D|D].
 - split;[|exact (regular_accepts _ _ K D)].
   pose proof (pK_big ka ltac:(lia)). unfold fixedWidth,pK in *. lia.
 - exact (low_accepts ka d ltac:(lia)).
Qed.
End lin3e595_gate.
