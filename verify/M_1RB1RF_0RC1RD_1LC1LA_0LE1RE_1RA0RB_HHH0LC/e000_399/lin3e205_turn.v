From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3w_episodes lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3e93_sweep lin3e136_gap lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3c3_marker lin3t_lang lin3e196_born lin3e197_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition slack ka i u :=
 (Z.of_nat u - 6 - costE (PbK ka) (strength ka i))%Z.
Definition input ka i u l r :=
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) [2;u] [Tp] r.
Definition suffix ka i u r :=
 WOv (PbK ka) *> [S0]^^(Z.to_nat (slack ka i u)) *> mk6 *> r.
Definition facing ka i u l r :=
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
 ([S0]^^(Z.to_nat (bridgeGap ka i)) *> suffix ka i u r).
Lemma peel u r : 3<=u ->
 rs (tl0 (lin3w_episodes.fw [2;u] [Tp])) r = [S0]^^(u-2) *> mk6 *> r.
Proof.
 intro H. unfold lin3w_episodes.fw. cbn [fold_left]. unfold lin3r_round.wstep. cbn [tl0 app repeat Nat.sub].
 replace (u-2) with (S (u-3)) by lia. cbn [repeat app tl0].
 rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Theorem turn ka i u l r :
 3<=ka -> i<=i0K ka -> (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 input ka i u l r -[tm]->+ facing ka i u l r /\
 (10*lin3e93_sweep.p4 (S (P0K ka)) <= slack ka i u)%Z.
Proof.
 intros H I D.
 pose proof (p4_Lp (P0K ka)) as P. pose proof (far_room ka i H I) as F.
 unfold PbK in D. rewrite !base_scale in D.
 assert (U:6<=u) by lia.
 destruct (fresh_E ka i H I) as [L E].
 destruct (fresh_bounds ka i H I) as [A B].
 destruct (spill (PbK ka) (fresh ka i) (u-6) (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i))))
   (3+token ka i) (mk6 *> r) L ltac:(unfold PbK;lia) ltac:(lia) ltac:(lia))
   as (v & g & V & G & R).
 rewrite E in V,G.
 assert (J:1<=v) by (unfold sent in V;lia).
 split;[|unfold farGap in F;unfold slack;lia].
 eapply evstep_progress_trans;[apply (chunk_walk (resL l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))))
   (token ka i) (snd (lin3e78_old.chk ka i)) [2;u] [Tp] r ltac:(repeat constructor;lia) eq_refl)|].
 rewrite peel by lia. replace (u-2) with (4+(u-6)) by lia. rewrite zeros_split.
 eapply progress_trans; [apply thaw;apply birth|].
 eapply progress_trans;[exact R|].
 eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+v))) _
      (Forall_nil _) eq_refl)|].
 change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
 replace (3+v) with (4+Z.to_nat (bridgeGap ka i)) by (unfold bridgeGap;lia).
 rewrite zeros_split. unfold facing,suffix.
 replace (Z.to_nat (slack ka i u)) with g by (unfold slack;lia).
 apply thaw. apply birth.
Qed.
