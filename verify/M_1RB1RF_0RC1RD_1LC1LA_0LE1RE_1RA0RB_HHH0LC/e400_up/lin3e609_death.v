From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e213_train lin3e401_first lin3e401_scale lin3e609_zero lin3e609_value lin3e609_glue lin3e136_fs lin3e402_end lin3e88_pure lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 bres.
Lemma joint_room q p I : far_scale q p -> enoughV q p I ->
 (0<=I /\ 12*Z.of_nat (q+p+2)<=jointValue p I)%Z.
Proof.
 intros (A & U & B) (L & H & _).
 pose proof (four_pos p). rewrite !fourS in H.
 assert (K:(Z.of_nat (length (fz1L p 0))<=9*Z.of_nat p+18)%Z).
 { rewrite zero_length by lia.
   destruct (rearBlock_facts p ltac:(lia)) as (_ & V & _).
   pose proof (lin3e88_pure.cellsW_le (rearBlock p)). rewrite V in H1. lia. }
 assert (D:(0<=mqZ (Z.of_nat q))%Z) by (unfold mqZ;nia).
 assert (F:(32*p4 p<=p4 p*(16*I+32))%Z) by nia.
 unfold jointValue. lia.
Qed.
Definition zeroToken q p I B :=
 (Z.of_nat B+p4 p*(16*I+32)+p4 (S (q+p+2))-4*Z.of_nat q-1)%Z.
Theorem zero_death q p I W G l n :
 far_scale q p -> enoughV q p I -> bres I=0 -> Rep (KV,[0],q,I) W G ->
 exists X, cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> 0inf))
   -[tm]->+ died (p+S q) l X /\
 (Z.of_nat X=zeroToken q p I (n+cl KV [0%nat] W+N.to_nat G))%Z /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2)%Z.
Proof.
 intros Scale E M R.
 destruct (joint_room _ _ _ Scale E) as [P A].
 pose proof (zero_fold q p I ltac:(destruct Scale;lia) P M) as F.
 destruct (death_1_blank _ _ _ (q+p+2) (jointValue p I) ltac:(lia) 0 F
    ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact A) W G R l n)
    as (X & Run & Price).
 replace (q+p+2-1) with (p+S q) in Run by lia.
 exists X. split;[exact Run|]. cbn [clS] in Price. split.
 - unfold zeroToken. unfold jointValue in Price. lia.
 - replace (S (p+S q)) with (q+p+2) by lia. lia.
Qed.
