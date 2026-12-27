From L3 Require Import b2_to_d1_level2 e105_to_e107_skel e111_to_e612_bound e131_to_e197_turn e22_to_e55_even e74_to_e196_spill e74_to_e84_seq
 e93_to_e612_life.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d38_level0.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump.
Import lin3r_rules lin3r_round lin3b1_jump lin3e84_seq lin3e91_sweep lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e51_wakef lin3e93_sweep.
Import lin3d24_leftend lin3e96_ind lin3e123_tg lin3e111_marg lin3e51_wakef lin3e136_fs lin3e23_body lin3e111_conv lin3e105_skel lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bare_fit k q c r s :
 64<=q -> (1<=c)%Z -> fitsT s ((k,0,q,r),c) ->
 exists I, s=(k,[],q,I) /\ (12*Z.of_nat q+12<=I)%Z /\ (p4 (q-16)<=I)%Z.
Proof.
 intros Q C [F (m & M & B)].
 pose proof (marg_BQ _ _ _ _ F Q C B) as G. cbn [qK] in G.
 destruct s as [[[j H] y] I]. destruct F as (-> & L & -> & _).
 destruct H;[|discriminate]. exists I. split;[reflexivity|].
 pose proof (BQ_ge q). pose proof (p4_pos q) as P. cbn [zl] in B.
 assert (D:(p4 (q-16)<=m)%Z).
 { apply (Z.mul_le_mono_pos_l _ _ UU UU_pos).
   pose proof (p4_15 q ltac:(lia)) as A.
   replace (q-15) with (S (q-16)) in A by lia.
   rewrite p4S' in A. replace (UU*(4*p4 (q-16)))%Z with (4*(UU*p4 (q-16)))%Z in A by ring.
   assert (2*p4 q<=c*(2*p4 q))%Z by nia. lia. }
 destruct M as [M|M];lia.
Qed.
Definition frozen_tail q := fzB (q-1) ([S1] *> 0inf).
Definition return_from m q (a:N) :=
 lin3d38_level0.Barr0 (retS (map N.to_nat (pinchK m)) ([S0]^^(N.to_nat a) *> frozen_tail q)).
Lemma freeze_return m q I W G n :
 64<=q -> (12*Z.of_nat q+12<=I)%Z -> Rep (K1,[],q,I) W G ->
 exists a, (Z.of_N a=Z.of_nat (n+cl K1 [] W+N.to_nat G)+I-4*Z.of_nat q-6)%Z /\
 cfgS (K1,[],q,I) W (Lpin m) n ([S0]^^(N.to_nat G) *> 0inf) -[tm]->+ return_from m q a.
Proof.
 intros Q H R.
 assert (Id:StepOKC (K1,[],q,I) (fun x=>x) 0 (K1,[],q,I)).
 { intros V J T l j r. exists V,J,j. split;[exact T|]. split;[apply evstep_refl|lia]. }
 destruct (freeze_P_blank _ _ _ q I ltac:(lia) K1 ltac:(discriminate)
   Id ltac:(lia) W G R 0inf (map N.to_nat (pinchK m)++lin3d24_leftend.KA) n)
   as (X & Run & Eq).
 change (tlen (kT K1)) with 1 in Eq. cbn [clS] in Eq.
 destruct X as [|x];[lia|].
 exists (N.of_nat x). split;[lia|]. unfold return_from. rewrite Nat2N.id.
 pose proof (ret_run _ (repeat Tp (S x)) (frozen_tail q) (pinchK_ge2 m) eq_refl) as U.
 rewrite rs_tl0_rep in U. exact (progress_trans _ _ _ _ Run U).
Qed.
