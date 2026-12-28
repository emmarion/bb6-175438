(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 e272_to_e424_suffix
 e28_to_e28_merge e28_to_xs8_can e31_cert_to_cert e40_to_e273_merge e9_to_e16_pi r_to_t_count s_frame_to_shed.
From L3 Require lin3e580_suffix.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e424_landing.
Import lin3r_round lin3k_phi lin3s7_blk lin3e31_child lin3d31_child lin3e19_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma ad_walk v : NF v ->
 lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ 3::3::3::stk (dg v)++[3]) [Tp] =
 enc (2::dg (v++[pB;pA])++[0;1]).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 assert (E:3::2::2::3::3::3::stk (dg v)++[3]=stk (1::dg v++[1;1;1;0;0;1])).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. reflexivity. }
 rewrite E. pose proof (walk_stk (1::dg v++[1;1;1;0;0;1]) [Tp] ltac:(discriminate) eq_refl) as W.
 rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r.
 rewrite dg_app,<-app_assoc. reflexivity.
Qed.
End lin3e424_landing.

Module lin3e424_gate.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e28_crit lin3e28_cert lin3e424_suffix lin3zg_tail
 lin3e424_landing.
Local Open Scope N_scope.
Definition adGate (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && adB n j yl && head1B k (lowW yl j) (8*N.of_nat n).
(* The certificate for every hit value Y with 15Y < 44*4^n. *)
Theorem ad_childE P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> adGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 apply (word_child (okTail [pB;pA] [pA;pDp]) adB); [|exact ad_low|].
 - intros n i e. unfold adB. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
 - apply (cert_tail pB pA [3;3;3]%nat 0); [repeat constructor|reflexivity|repeat constructor|exact lin3e31_child.psweepF|(intros v V; cbn [iterC app]; rewrite (ad_walk v V); reflexivity)].
Qed.
End lin3e424_gate.

Module lin3e580_cd.
Import lin3r_round lin3k_phi lin3s7_blk lin3e31_child lin3d31_child lin3e19_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma cd_sweep v : NF v ->
 lin3s_frame.psweep [3] (enc (dg (v++[pC;pDp]) ++ [0])) =
 Some (2::2::3::3::2::stk (dg v)++[3]).
Proof.
 intro H. rewrite dg_app. cbn [dg pdig app]. rewrite <-app_assoc.
 rewrite enc_app,(psweep_01app _ _ _ (dg_le1 v H)). reflexivity.
Qed.
Lemma cd_walk v : NF v ->
 lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ 3::3::2::stk (dg v)++[3]) [Tp] =
 enc (2::dg (v++[pD;pA])++[0;1]).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 assert (E:3::2::2::3::3::2::stk (dg v)++[3]=stk (1::dg v++[0;1;1;0;0;1])).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. reflexivity. }
 rewrite E. pose proof (walk_stk (1::dg v++[0;1;1;0;0;1]) [Tp] ltac:(discriminate) eq_refl) as W.
 rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r.
 rewrite dg_app,<-app_assoc. reflexivity.
Qed.
End lin3e580_cd.

Module lin3e580_gate.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e28_crit lin3e28_cert lin3e580_suffix lin3zg_tail
 lin3e580_cd.
Local Open Scope N_scope.
Definition cdGate (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && cdB n j yl && head1B k (lowW yl j) (8*N.of_nat n).
(* The certificate for every hit value Y with 15Y < 44*4^n. *)
Theorem cd_childE P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> cdGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 apply (word_child (okTail [pD;pA] [pC;pDp]) cdB); [|exact cd_low|].
 - intros n i e. unfold cdB. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
 - apply (cert_tail pD pC [3;3;2]%nat 0); [repeat constructor|reflexivity|repeat constructor|exact cd_sweep|(intros v V; cbn [iterC app]; rewrite (cd_walk v V); reflexivity)].
Qed.
End lin3e580_gate.

Module lin3e580_sound.
Import lin3e36_deb lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert lin3e424_gate lin3e580_gate lin3e273_merge.
Local Open Scope Z_scope.
Definition allGate n a j k y :=
 (lin3e273_merge.gate n a j k y || (adGate n a j k y || cdGate n a j k y))%bool.
(* every window, for every hit value with 15Y < 44*4^n *)
Theorem all_sharp P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (15*Y<44*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T W. refine (lin3zg_tail.sound_of (fun n y => allGate n a j k (y mod 4^N.of_nat (S j))%N=true) _ P n rho g Y H L R G E B T W).
 clear. intros P rho g c y Y L R G D A V U W. unfold allGate,lin3e273_merge.gate in W. rewrite !orb_true_iff in W. destruct W as [[W|W]|[W|W]].
 - exact (lin3e28_cert.cert_numC_sharp P rho g c y Y a j k L R G D A V U W).
 - exact (lin3e272_gate.frozen_childE P rho g c y Y a j k L R G D A V U W).
 - exact (ad_childE P rho g c y Y a j k L R G D A V U W).
 - exact (cd_childE P rho g c y Y a j k L R G D A V U W).
Qed.
Theorem all_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T. apply (all_sharp P n rho g Y a j k H L R G E B). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n)). lia.
Qed.
End lin3e580_sound.
