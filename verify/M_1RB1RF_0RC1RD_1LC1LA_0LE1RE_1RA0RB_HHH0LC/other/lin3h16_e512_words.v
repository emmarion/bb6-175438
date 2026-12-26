From L3 Require lin3e27_geo lin3e481_width lin3e508_bound lin3e508_dist lin3e510_size lin3e512_spans lin3e93_sweep lin3h15_base lin3h16_base lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e508_dist lin3e510_size lin3e508_bound lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3s7_blk lin3e508_bound lin3e512_spans lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3h15_base lin3h16_base lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size.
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
 assert (T:(7<=t /\ t<=height d)%nat) by (unfold height,widthR,t,spanT;lia).
 assert (V:240*Z.of_nat (height d)<=p4 t).
 { pose proof (quad_le 9 t ltac:(unfold t,spanT;lia)) as Q9. change (p4 9) with 262144 in Q9.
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
   pose proof (N.div_mod (y+1) 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));lia. }
 assert (M0:Z.of_N M=p4 ka*p4 (height d)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*carryA d-30)).
 { exists (15*p4 (height d)-2*carryB d). rewrite AU,M0. ring_simplify. lia. }
 assert (Y:residue15 a t (-6400)).
 { apply (shrink15 _ t ka _ (-2*b) K).
   replace (-6400+p4 t*(-2*b)) with (-2*carryA d-30) by (rewrite D;ring). exact X. }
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
End Line.
