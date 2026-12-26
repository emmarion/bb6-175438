From L3 Require Import lin3e233_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r20_round lin3e107_cfold lin3e194_cut lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e249_room lin3e249_fall lin3e249_pass lin3e249_end lin3e200_gap lin3e212_upper lin3e17_val.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma object_mod p b : (Z.of_nat (olen1 (lastObj p b)) mod 4=(Z.of_nat b+3) mod 4)%Z.
Proof.
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id.
 pose proof (lin3e212_upper.train_cost (dtsN (S (S p)))) as T.
 rewrite dtsN_length in T. destruct (sum_four (S (S p))) as (k & K). lia.
Qed.
Lemma fits_stop F s m g :
 let U:=offset F s g in
 famOK F -> (s<=maxSN F)%N ->
 cellsFN F (stopAt F U)+remGap F U<=mass F s m g.
Proof.
 intros U K S0.
 assert (P:(U<=psi F s)%Z) by (unfold U,offset;lia).
 pose proof (increasing F s _ K (N.le_refl _) S0) as Q.
 pose proof (stop_spec F U ltac:(lia)) as A.
 pose proof (cutoff_le _ _ _ _ s K A P) as J.
 destruct A as (_ & E & _).
 assert (R:U=(3*Z.of_N s-Z.of_nat (cellsFN F s)-Z.of_nat g)%Z) by reflexivity.
 unfold offset,psi in E. unfold mass. lia.
Qed.
Lemma token_mod q p D B :
 (token5 q p D B mod 4=(Z.of_nat B+3) mod 4)%Z.
Proof.
 unfold token5,endV5,word5.
 assert (G:(lin3e190_merge.bias [] (final5 (p+q)) tE= -4*Z.of_nat (final5 (p+q))-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 rewrite G. lia.
Qed.
