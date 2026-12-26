From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e27_geo lin3e35_hcr lin3e35_kap lin3e481_width lin3e508_bound lin3e508_dist lin3e510_size lin3e511_price lin3e511_scale lin3e512_hit lin3e512_size lin3e512_spans lin3e512_words lin3e83_law lin3e92_crossz lin3e93_sweep lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e508_bound lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_hit lin3e224_cross lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3s7_blk lin3e508_bound lin3e512_spans lin3e512_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_words lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_words lin3e93_sweep.
Local Open Scope Z_scope.
Definition lowWidth d := (14+8*d)%nat.
Lemma room_low d : 240*Z.of_nat (height d)<=p4 (lowWidth d).
Proof.
 unfold height,widthR.
 replace (spanT d) with (lowWidth d+6)%nat by (unfold spanT,lowWidth;lia).
 assert (H:(14<=lowWidth d)%nat) by (unfold lowWidth;lia).
 remember (lowWidth d) as t. clear Heqt.
 induction H;[change (p4 14) with 268435456;lia|rewrite quad_step;lia].
Qed.
Lemma amount_low ka d : (spanT d<=ka+6)%nat ->
 exists y:N, 15*Z.of_N y=carryA d+p4 ka*carryB d /\
 4*Z.of_nat (qHigh ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+height d).
Proof.
 unfold spanT. intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct (weight_shape d (S d)) as [[b E] _].
 set (x:=1279+3200*Z.of_N (lK ka)+(1+4*lam2)*b*(87+30*p4 ka)).
 assert (A:15*x=carryA d+p4 ka*carryB d).
 { unfold x,carryA,carryB,raised. rewrite E. ring_simplify. lia. }
 destruct (carry_room d) as (C & D & F & G).
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (qHigh ka)+7<=x) by (unfold qHigh;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). repeat split;try assumption;nia.
Qed.
Lemma space_low ka d : (spanT d<=ka+6)%nat ->
 (2*(ka+height d)<=P0K ka /\ 3*(ka+height d-1)+2<=qHigh ka)%nat.
Proof.
 unfold spanT. intro K. pose proof (pK_big ka ltac:(lia)).
 unfold qHigh,upperP,Pnx,PK,height,widthR,spanT,pK in *. lia.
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
 replace (spanT d) with (t+6)%nat in D by (unfold t,lowWidth,spanT;lia).
 rewrite quad_plus in D.
 assert (T:(14<=t /\ t<=height d)%nat) by (unfold height,widthR,t,spanT,lowWidth;lia).
 assert (H:residue15 (y+1) ka (carryA d+15)).
 { exists (carryB d). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+1) t 3200).
 { apply (shrink15 _ t ka _ (p4 6*b) K). replace (3200+p4 t*(p4 6*b)) with (carryA d+15) by (rewrite D;ring). exact H. }
 assert (R:((y+1) mod 4=0)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+1) 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));lia. }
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
   pose proof (N.div_mod a 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (16*(a/16384)+10));lia. }
 split;[exact R|]. split;[exact A|]. split.
 - apply (carry_credit _ t ka (height d) 3200 (carryA d+15));try unfold seed;try assumption;try lia.
   intros [v F]. unfold carryA in F. clear - F. lia.
 - split.
   + apply (carry_credit _ t ka (height d) (-6400) (-2*carryA d-30));try unfold seed;try assumption;try lia.
     intros [v F]. unfold carryA in F. clear - F. lia.
   + assert (B:(12<=a)%N) by (pose proof (N.div_mod a 1024 ltac:(lia));lia).
     apply (carry_credit _ t ka (height d) (-6580) (-2*carryA d-210));try unfold seed;try assumption;try lia.
     * destruct Y as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. lia.
     * intros [v F]. unfold carryA in F. clear - F. lia.
     * destruct X as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. lia.
Qed.
