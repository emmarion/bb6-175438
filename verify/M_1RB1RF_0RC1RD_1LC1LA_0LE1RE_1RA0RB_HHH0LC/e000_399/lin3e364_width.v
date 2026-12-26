From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3d31_child lin3e13_turn lin3e21_pass lin3e35_kap lin3e36_res lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e89_arr lin3c9_glue lin3e356_width lin3e16_res lin3e78_old lin3e35_cst lin3e16_child lin3e106_width lin3r_count lin3r19_jump.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stack_length L : Forall (le 2) L -> rl (lin3r_count.dec L)=kc L.
Proof.
 intro H. induction H as [|x l X _ IH];[reflexivity|].
 cbn [lin3r_count.dec kc]. rewrite rl_app,IH. unfold Dt.
 destruct (Nat.eqb_spec x 2);[change (rl [T0]) with 3%nat;lia|].
 rewrite rl_app,rl_rep. change (rl [T1]) with 4%nat. lia.
Qed.
Lemma pass_length p g n W :
 PassOK p g n W ->
 Z.of_nat (lsLen (chK W++[0%nat;n]))=Z.of_nat g+cO p (lin3e21_pass.s0N p)+9.
Proof.
 intros (k & t & w & s & K & A & B & G & D & S1 & E & N).
 destruct (psweep_eqv _ w (le_n _) [3%nat] _ ltac:(repeat constructor) S1) as (F & _ & U & _).
 rewrite rl_app,(stack_length _ F) in U.
 change (rl (lin3r_count.dec [3%nat])) with 4%nat in U.
 pose proof (used_psi (FO p tE) _ k (or_introl eq_refl)
   (ltac:(change (lin3e21_pass.s0N p<=2*LpN p)%N;unfold lin3e21_pass.s0N;lia)
    : (lin3e21_pass.s0N p<=maxSN (FO p tE))%N) A) as V.
 rewrite !psiO_cells in V. unfold cO in V |- *. unfold lin3e21_pass.s0N in V. rewrite D in V.
 rewrite <-E,!lsLen_app. change (lsLen K) with (kc K).
 cbn [kc] in U. cbn [rl rtl] in V. unfold lin3e21_pass.s0N.
 destruct t as [|[|[|[|t]]]];cbn [lsLen c7toks keyE app] in *; lia.
Qed.
Lemma packet_width ka i Nw : (3<=ka)%nat -> (i<=i0K ka)%nat -> OldP ka i Nw ->
 Z.of_nat (lsLen (packetK (lin3e78_old.chk ka i)))=Z.of_N (GK ka i)+7*pZ ka+21.
Proof.
 intros H I B.
 pose proof (pass_length _ _ _ _ (old_pass ka i Nw H I B)) as T.
 pose proof (PZ ka H). pose proof (lZ ka H).
 rewrite (cO_gen (P0K ka) ltac:(lia)),(kap3_P0K ka H) in T.
 unfold packetK,lin3e78_old.chk,pZ. cbn [fst snd]. lia.
Qed.
Lemma width_six : Z.of_nat (pair_width 6 4) mod 16777216=10597164.
Proof.
 unfold pair_width. rewrite Nat2Z.inj_add.
 rewrite (packet_width 6 4 18 ltac:(lia) ltac:(vm_compute;lia) (ltac:(apply oldB_P;vm_compute;reflexivity))),
 (packet_width 6 5 20 ltac:(lia) (le_n 5) (ltac:(apply oldB_P;vm_compute;reflexivity))).
 vm_compute. reflexivity.
Qed.
