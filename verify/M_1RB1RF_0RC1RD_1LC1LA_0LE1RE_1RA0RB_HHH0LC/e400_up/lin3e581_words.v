From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e9_inv lin3e267_law lin3e269_low lin3e581_low lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e269_suffix lin3e270_range lin3e581_wide lin3e581_range.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shifted_clear a d k i X h q :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (h<=k+2*i+8)%nat ->
 Z.of_N X=a*target k i+d+q*mZ h -> okW (lowW X h).
Proof.
 intros K I0 W L E.
 assert (C:forall j,(1<=j<=h)%nat -> clearance (Z.of_N X) j).
 { intros j J. rewrite E. destruct (width_div j h ltac:(lia)) as [b B].
   intros n H. rewrite B,Z.mul_assoc in H |- *.
   pose proof (companion_clear k i a d j K I0 W ltac:(lia) (n-q*b)).
   rewrite Z.mul_sub_distr_r in H0. lia. }
 destruct (safe_word X h C) as (s & R & _).
 apply okb_ok. eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact R.
Qed.
Local Opaque target childN.
Lemma bill_words k i y :
 (6<=k)%nat -> (2<=i)%nat -> Z.of_N y=bill k i ->
 let h:=childH k i in let M:=(4^N.of_nat (S h))%N in let a:=(M-(2*y+2))%N in
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K I0 E h M a. destruct (bill_size k i y ltac:(lia) E) as (_ & _ & _ & L & U).
 fold h M in U. assert (H:(h<=k+2*i+8)%nat) by (unfold h,childH,span;lia).
 assert (R:Z.of_N M=mZ h) by apply powN.
 assert (A:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 unfold bill in E. split.
 - apply (shifted_clear 5 24 k i _ _ 0 K I0 ltac:(unfold companion;auto) H). lia.
 - split.
   + apply (shifted_clear (-10) (-40) k i _ _ 1 K I0 ltac:(unfold companion;auto) H). lia.
   + apply (shifted_clear (-10) (-44) k i _ _ 1 K I0 ltac:(unfold companion;auto) H). lia.
Qed.
