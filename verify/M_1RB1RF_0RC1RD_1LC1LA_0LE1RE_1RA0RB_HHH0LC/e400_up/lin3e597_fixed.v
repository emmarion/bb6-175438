From L3 Require lin3e481_width lin3e508_bound lin3e508_dist lin3e575_credit lin3e93_sweep lin3s7_blk.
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
From Coq Require Import Znumtheory.
From L3 Require Import lin3e575_credit lin3e93_sweep.
Local Open Scope Z_scope.
Lemma regular_frozen_words k y :
 (7<=k)%nat -> 15*Z.of_N y=323285+p4 k*1600000 ->
 let h:=(k+15-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 64=28)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K E h M a U.
 assert (J:residue15 (y+5) (k+4) 323360).
 { exists 6250. rewrite N2Z.inj_add,quad_plus. change (p4 4) with 256. lia. }
 assert (R:((y+1) mod 64=28)%N).
 { destruct (initial4 _ _ (keep15 _ 11 (k+4) _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+5) 4194304 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (65536*((y+5)/4194304)+44027));lia. }
 assert (M0:Z.of_N M=p4 k*1073741824).
 { unfold M. rewrite radix_Z. replace (S h) with (k+15)%nat by (unfold h;lia).
   rewrite quad_plus. reflexivity. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (Y:residue15 a (k+4) (-646600)).
 { exists (15*4194304-12500). rewrite quad_plus. change (p4 4) with 256. lia. }
 assert (C:forall z c,origin4 c -> residue15 z (k+4) c -> okW (lowW z h)).
 { intros z c V D. unfold h. replace (k+15)%nat with (k+4+11)%nat by lia.
   refine (credit4 z 11 (k+4) 11 c c ltac:(lia) (le_n _) _ V (keep15 z 11 (k+4) c ltac:(lia) D) _ _ _ D).
   - change (p4 11) with 4194304. lia.
   - intros [v F]. unfold origin4 in V. lia.
   - change (p4 11) with 4194304. unfold origin4 in V;lia.
   - change (p4 11) with 4194304. unfold origin4 in V;lia. }
 assert (A:(a mod 4=0 /\ 4<=a)%N).
 { destruct (initial4 _ _ (keep15 _ 11 (k+4) _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 4194304 ltac:(lia)). split;[|lia]. symmetry;apply (N.mod_unique _ _ (1048576*(a/4194304)+688274));lia. }
 split;[exact R|]. destruct A as [A B]. split;[exact A|]. split.
 - exact (C _ 323360 (or_introl eq_refl) J).
 - split;[exact (C _ (-646600) (or_intror (or_introl eq_refl)) Y)|].
   apply (C _ (-646660) (or_intror (or_intror eq_refl))).
   destruct Y as [v V]. exists v. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. lia.
Qed.
