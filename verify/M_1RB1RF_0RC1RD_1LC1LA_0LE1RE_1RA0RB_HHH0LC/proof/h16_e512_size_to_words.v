(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e26_to_e485_digits e30_to_e40_chk e38_to_e772_index e481_to_e597_fixed e499_to_e512_hit
 e83_to_e89_tokj e92_to_e509_factor.
From L3 Require lin3h16_base.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3h16_e512_size.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e83_law lin3e92_crossz lin3e20_zone lin3e223_place lin3e511_price
 lin3e224_cross lin3e93_sweep lin3h15_base lin3h16_base lin3h16_e511_scale lin3h16_e512_hit.
Local Opaque lin3e38_k2.kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation weight_bound := (@lin3h16_e511_scale.weight_bound LINE_).
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Lemma carry_room d :
 3185<=carryA d /\ 32*carryA d<=p4 (height d) /\
 16000<=carryB d /\ 32*carryB d<=p4 (height d).
Proof.
 destruct (weight_bound d (S d) ltac:(lia)).
 unfold height,carryA,carryB,raised,lam2. rewrite quad_plus. change (p4 24) with 281474976710656. lia.
Qed.
Lemma carry_amount ka d : spanW ka d ->
 exists y:N, 15*Z.of_N y=carryA d+p4 ka*carryB d /\
 4*Z.of_nat (qHigh ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+height d).
Proof.
 unfold spanW,spanT. intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct (weight_shape d (S d)) as [[b E] _].
 set (x:=1279+3200*Z.of_N (lK ka)+(1+4*lam2)*b*(87+30*p4 ka)).
 assert (A:15*x=carryA d+p4 ka*carryB d).
 { unfold x,carryA,carryB,raised. rewrite E. ring_simplify. lia. }
 destruct (carry_room d) as (C & D & F & G).
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (qHigh ka)+7<=x) by (unfold qHigh;(clear - A C D F G H K L P x; nia)).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). repeat split;try assumption;(clear - A B C D F G H K L P x; nia).
Qed.
Lemma height_space ka d : spanW ka d ->
 (2*(ka+height d)<=P0K ka /\ 3*(ka+height d-1)+2<=qHigh ka)%nat.
Proof.
 unfold spanW,spanT. intro K. pose proof (pK_big ka ltac:(lia)).
 unfold qHigh,upperP,Pnx,PK,height,widthR,spanT,pK in *. lia.
Qed.
End Line.
End lin3h16_e512_size.

Module lin3h16_e512_words.
Import lin3e27_geo lin3e508_dist lin3e510_size lin3e481_width lin3s7_blk lin3e508_bound lin3e512_spans lin3e93_sweep lin3h15_base lin3h16_base
 lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size.
Local Opaque lin3e38_k2.kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Local Notation carry_room := (@lin3h16_e512_size.carry_room LINE_).
Lemma carry_first d : exists z, carryA d=3185+p4 (spanT d)*z.
Proof.
 destruct (weight_shape d (S d)) as [_ [v E]].
 exists (87*(1+4*lam2)*v). unfold carryA,raised. rewrite E. ring.
Qed.
Lemma carry_words ka d y :
 spanW ka d ->
 15*Z.of_N y=carryA d+p4 ka*carryB d ->
 let h:=(ka+height d-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intros K0 E h M a U.
 destruct (carry_first d) as [b0 D0]. destruct (carry_room d) as (C & L & _).
 pose proof origin_range as OR_. unfold spanW in K0.
 set (t:=Nat.min (spanT d) ka).
 assert (K:(t<=ka)%nat) by (unfold t;lia).
 assert (T:(7<=t /\ t<=height d)%nat) by (unfold height,widthR,t,spanT;(clear - K0 OR_ h;lia)).
 assert (V:240*Z.of_nat (height d)<=p4 t).
 { pose proof (quad_le 9 t ltac:(unfold t,spanT;(clear - K0 OR_ T h t; lia))) as Q9. change (p4 9) with 262144 in Q9.
   unfold height,widthR,spanT. lia. }
 assert (D:carryA d=3185+p4 t*(p4 (spanT d-t)*b0)).
 { rewrite D0. replace (spanT d) with (t+(spanT d-t))%nat at 1 by (unfold t;lia). rewrite quad_plus. ring. }
 set (b:=p4 (spanT d-t)*b0) in *.
 assert (H:residue15 (y+1) ka (carryA d+15)).
 { exists (carryB d). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+1) t 3200).
 { apply (shrink15 _ t ka _ b K). replace (3200+p4 t*b) with (carryA d+15) by lia. exact H. }
 assert (R:((y+1) mod 4=0)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+1) 16384 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));(first [clear - H0 K0 T W h t; lia | clear; lia | lia]). }
 assert (M0:Z.of_N M=p4 ka*p4 (height d)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;(clear - K0 M R T U h t; lia). }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*carryA d-30)).
 { exists (15*p4 (height d)-2*carryB d). rewrite AU,M0. ring_simplify. clear - E h;lia. }
 assert (Y:residue15 a t (-6400)).
 { apply (shrink15 _ t ka _ (-2*b) K).
   replace (-6400+p4 t*(-2*b)) with (-2*carryA d-30) by (rewrite D;ring). exact X. }
 assert (A:(a mod 1024=256)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 16384 ltac:((clear; lia))). symmetry;apply (N.mod_unique _ _ (16*(a/16384)+10));(first [clear - AU H0 K0 M M0 R T U W a h t; lia | clear; lia | lia]). }
 split;[exact R|]. split;[exact A|]. split.
 - apply (carry_credit _ t ka (height d) 3200 (carryA d+15));try unfold seed;try assumption;try (first [clear - C K L T a h t; lia | clear - K T t; lia | clear - T t; lia | clear; lia | clear - C L a h; lia | lia]).
   intros [v F]. unfold carryA in F. clear - F. lia.
 - split.
   + apply (carry_credit _ t ka (height d) (-6400) (-2*carryA d-30));try unfold seed;try assumption;try (first [clear - C K L T a h t; lia | clear - K T t; lia | clear - T t; lia | clear; lia | clear - C L a h; lia | lia]).
     intros [v F]. unfold carryA in F. clear - F. lia.
   + assert (B:(12<=a)%N) by (pose proof (N.div_mod a 1024 ltac:(clear;lia));(clear - A AU H0 K0 M M0 R T U a h t; lia)).
     apply (carry_credit _ t ka (height d) (-6580) (-2*carryA d-210));try unfold seed;try assumption;try (first [clear - B C K L T a h t; lia | clear - K T t; lia | clear - T t; lia | clear; lia | clear - B C L a h; lia | lia]).
     * destruct Y as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. (clear - B W a h t; lia).
     * intros [v F]. unfold carryA in F. clear - F. lia.
     * destruct X as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. (clear - B W a h; lia).
Qed.
End Line.
End lin3h16_e512_words.
