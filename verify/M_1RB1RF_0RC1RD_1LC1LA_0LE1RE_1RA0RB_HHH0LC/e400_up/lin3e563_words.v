From L3 Require lin3e481_width lin3e508_bound lin3e508_dist lin3e531_spans lin3e563_width lin3e93_sweep lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e508_dist lin3e508_bound lin3e93_sweep.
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
From L3 Require Import lin3s7_blk lin3e508_bound lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e531_spans lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
From L3 Require Import lin3e563_width lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fitting_words ka t r w y :
 fitPrice ka t r w ->
 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros ((T & J0 & _) & V & [u Eq] & [q Q] & C & L & _) E h M a U.
 assert (K:(t<=ka)%nat) by lia.
 set (b:=87*q).
 assert (D:32285+87*w=32285+p4 t*b) by (unfold b;rewrite Q;ring).
 assert (H:residue15 (y+1) ka ((32285+87*w)+15)).
 { exists ((160000+30*w)). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+1) t 32300).
 { apply (shrink15 _ t ka _ b K). replace (32300+p4 t*b) with ((32285+87*w)+15) by lia. exact H. }
 assert (R:((y+1) mod 4=0)%N).
 { destruct (initial _ _ (keep15 _ 9 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+1) 262144 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (65536*((y+1)/262144)+44229));lia. }
 assert (M0:Z.of_N M=p4 ka*p4 (r)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*(32285+87*w)-30)).
 { exists (15*p4 (r)-2*(160000+30*w)). rewrite AU,M0. ring_simplify. lia. }
 assert (Y:residue15 a t (-64600)).
 { apply (shrink15 _ t ka _ (-2*b) K).
   replace (-64600+p4 t*(-2*b)) with (-2*(32285+87*w)-30) by (rewrite D;ring). exact X. }
 assert (A:(a mod 4=0 /\ 4<=a)%N).
 { destruct (initial _ _ (keep15 _ 9 t _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 262144 ltac:(lia)). split;[|lia]. symmetry;apply (N.mod_unique _ _ (65536*(a/262144)+42614));lia. }
 split;[exact R|]. destruct A as [A B]. split;[exact A|]. split.
 - apply (upper_credit _ t ka (r) 32300 ((32285+87*w)+15));try unfold origin;try assumption;try lia.
   intros [v F]. rewrite Eq in F. clear - F. lia.
 - split.
   + apply (upper_credit _ t ka (r) (-64600) (-2*(32285+87*w)-30));try unfold origin;try assumption;try lia.
     intros [v F]. rewrite Eq in F. clear - F. lia.
   + apply (upper_credit _ t ka (r) (-64660) (-2*(32285+87*w)-90));try unfold origin;try assumption;try lia.
     * destruct Y as [q0 W]. exists q0. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. lia.
     * intros [v F]. rewrite Eq in F. clear - F. lia.
     * destruct X as [q0 W]. exists q0. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. lia.
Qed.
