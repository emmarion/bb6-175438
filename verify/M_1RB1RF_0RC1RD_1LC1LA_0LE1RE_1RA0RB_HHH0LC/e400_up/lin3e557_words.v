From L3 Require lin3e35_hcr lin3e35_kap lin3e481_width lin3e508_bound lin3e508_dist lin3e512_spans lin3e93_sweep lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e508_bound lin3e93_sweep.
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
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition fixedHit ka := (1279+3200*lK ka)%N.
Definition fixedWidth ka := (ka+7-1)%nat.
Lemma fixed_amount ka :
 (7<=ka)%nat -> 15*Z.of_N (fixedHit ka)=3185+p4 ka*16000.
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)) as E. rewrite <-p4_eq in E.
 unfold fixedHit. rewrite N2Z.inj_add,N2Z.inj_mul.
 change (Z.of_N 1279) with 1279. change (Z.of_N 3200) with 3200. lia.
Qed.
Lemma fixed_words ka :
 (7<=ka)%nat ->
 let y:=fixedHit ka in let h:=fixedWidth ka in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N /\ ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intros K y h M a.
 pose proof (fixed_amount _ K) as E. fold y in E.
 assert (M0:Z.of_N M=p4 ka*16384).
 { unfold M. rewrite radix_Z. replace (S h) with (ka+7)%nat by (unfold h,fixedWidth;lia).
   rewrite quad_plus. reflexivity. }
 assert (U:(8*y<M)%N).
 { pose proof (quad_pos ka). apply N2Z.inj_lt. rewrite N2Z.inj_mul. change (Z.of_N 8) with 8. lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 (y+1) ka 3200) by (exists 16000;rewrite N2Z.inj_add;lia).
 assert (Y:residue15 a ka (-6400)) by (exists (15*16384-32000);lia).
 assert (R:((y+1) mod 4=0)%N).
 { destruct (early _ _ (keep15 _ 7 ka _ K X) (or_introl eq_refl)) as [[_ W]|[[V _]|[V _]]];try discriminate.
   pose proof (N.div_mod (y+1) 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));lia. }
 assert (A:(a mod 1024=256)%N).
 { destruct (early _ _ (keep15 _ 7 ka _ K Y) (or_intror (or_introl eq_refl))) as [[V _]|[[_ W]|[V _]]];try discriminate.
   pose proof (N.div_mod a 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (16*(a/16384)+10));lia. }
 assert (B:(12<=a)%N) by (pose proof (N.div_mod a 1024 ltac:(lia));lia).
 assert (Z0:residue15 (a-12) ka (-6580)).
 { exists (15*16384-32000). rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. lia. }
 refine (conj U (conj R (conj A _))). unfold h,fixedWidth.
 assert (C:forall t c,seed c -> -6580<=c<=3200 -> ~(15|c) -> residue15 t ka c ->
    okW (lowW t (ka+7-1))).
 { intros t c S0 L F J. apply (carry_credit _ 7 ka 7 c c);try assumption;try (change (p4 7) with 16384;lia).
   exact (keep15 _ 7 ka _ K J). }
 split;[apply (C _ 3200)|split;[apply (C _ (-6400))|apply (C _ (-6580))]];
   try assumption;unfold seed;try lia;intros [v V];lia.
Qed.
