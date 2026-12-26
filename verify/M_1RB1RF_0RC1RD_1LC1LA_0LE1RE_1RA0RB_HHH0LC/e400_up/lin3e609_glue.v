From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e609_zero lin3e609_value lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition zeroState q p I : sst := (K1,[0],q+p+2,jointValue p I).
Theorem zero_fold q p I : 1<=p -> (0<=I)%Z -> bres I=0 ->
 StepOKC (KV,[0],q,I) (fun r=>fzB p ([S1] *> r)) (length (fz1L p 0)) (zeroState q p I).
Proof.
 intros P B H W G R l n r.
 assert (V:lval [0] q I=I).
 { unfold lval. rewrite H. change (hv [0]) with 0%Z. lia. }
 destruct (landingC KV [0] q I W G R ltac:(lia))
  as (X & N & L & E & D & Run). rewrite H in Run.
 destruct (Run l n (fz1L p 0 *> r)) as (a & Path & Mass).
 exists (joinedWord p X),0%N,a. split.
 - unfold zeroState,Rep. split.
   + unfold joinedWord. intro T. apply app_eq_nil in T. tauto.
   + split.
     * unfold joinedWord. rewrite length_app. cbn [length]. unfold rearBlock. rewrite blk_len. lia.
     * split;[reflexivity|]. unfold Eh. rewrite zero_value by assumption.
       rewrite D,V. change (hv [0]) with 0%Z. lia.
 - split.
   + change (cfgK KV [0] W l n ([S0]^^(N.to_nat G) *> fz1L p 0 *> r) -[tm]->*
       cfgK KV [0] X l a (fz1L p 0 *> r)) in Path.
     rewrite (zero_glue p X P N l a r) in Path.
     rewrite <- (fz1_L p 0 r) in Path. exact Path.
   + cbn [clS zeroState]. rewrite zero_cost by assumption. lia.
Qed.
