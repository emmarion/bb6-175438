(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c4_to_e30_gen c6_to_z09_h2 d0_to_e18_cycle d18_to_d26_hand e0_to_e0_fastphi e101_to_i18_meter
 e12_to_e12_place e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e35_to_e702_origin e50_to_e54_e3end e56_to_e84_odd
 e74_to_e96_ind.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e453_spec.
Import lin3e12_place Znumtheory Zpow_facts lin3r_rules lin3r_round lin3t_lang lin3k_phi lin3d25_train lin3d27_death lin3e35_kap lin3e72_ind lin3e9_inv
 lin3c3_marker lin3e96_ind lin3e50_sweep lin3e137_emp lin3e13_turn lin3e452_exit.
Local Open Scope Z_scope.
Definition last_side ka g Z :=
 [S1]^^6 *> [S0]^^(6*Lp (PK ka)) *>
 trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z).
Lemma plain_spec m Fb X g Z st cs :
 let ka:=(S m+2)%nat in
 specL m Fb=Some (st,cs) -> (2<=X)%N -> (cs<=X-2)%N ->
 plain_return ka (Lres m Fb) X g Z -[tm]->*
 lin3e50_sweep.rden st (LbotL m Fb)
   ([S0]^^(N.to_nat (X-2-cs)) *> last_side ka g Z).
Proof.
 intros ka ES H C.
 set (r0:=[S0]^^(6*Lp (PK ka)) *>
   trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z)).
 assert (A:Forall (fun Y=>(2<=Y)%N) [X]) by (constructor;[exact H|constructor]).
 pose proof (e13_trail [] X [] [Tp] r0 (Forall_nil _) eq_refl A) as B.
 change (rs (tl0 (lin3w_episodes.fw (btoks [X]) [Tp])) r0=
    [S0]^^(N.to_nat (X-2)) *> last_side ka g Z) in B.
 replace (N.to_nat (X-2)) with (N.to_nat cs+N.to_nat (X-2-cs))%nat in B by lia.
 rewrite zeros_split in B.
 assert (F:Forall (le 2) (btoks [X])) by (apply btoks_ge2;exact A).
 replace (plain_return ka (Lres m Fb) X g Z) with
   (lin3w_wipe.CHr (Lres m Fb) (btoks [X]) [Tp] r0).
 2:{ unfold plain_return,lin3w_wipe.CHr,r0. cbn [rs rc].
     replace (6*Lp (PK ka)+2)%nat with (S (S (6*Lp (PK ka)))) by lia. reflexivity. }
 unfold Lres,specL,LbotL in *. destruct (Nat.even m).
 - exact (end2_odd (S m) (seqL m) Fb st cs _ [Tp] r0 _ ES F eq_refl B).
 - exact (end2_even (seqL m) (FbStop m Fb) st cs _ [Tp] r0 _ ES F eq_refl B).
Qed.
End lin3e453_spec.

Module lin3e455_op.
Import lin3k_phi lin3b1_jump lin3e51_sweepv lin3e17_val lin3e35_kap lin3e453_spec lin3d25_train.
Local Open Scope nat_scope.
Definition lastA ka g := OA (dtsN (S (PK ka))) (N.of_nat g).
Lemma as_A ka g r : last_side ka g r=objsV [lastA ka g] r.
Proof.
 unfold last_side,lastA. rewrite dts_train by (unfold PK;lia).
 cbn [objsV dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (PK ka)))) with (6*Lp (PK ka)) by lia. reflexivity.
Qed.
End lin3e455_op.

Module lin3e453_pinch.
Import Znumtheory Zpow_facts lin3r_rules lin3k_phi lin3d25_train lin3d38_level0 lin3e23_body lin3e35_kap lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e21_res lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind lin3e16_turn lin3e140_dth lin3e140_gap lin3e452_exit lin3e140_val
 lin3e453_spec lin3e93_sweep.
Local Open Scope Z_scope.
Definition empty_pinch m Fb r :=
 Barr0 (retS (map N.to_nat (pinchK m))
   ([S0]^^(Z.to_nat (a2L m Fb)) *> mk6 *>
    [S0]^^(6 * Lp (qS m - 1)) *> trainR (lin3e51_wake.dts (qS m - 1))
    (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (gd2L m Fb)) *> r))).
Theorem pinch_one m Fb1 X0 g Z :
 let ka:=(S m+2)%nat in
 (2<=X0)%N ->
 30*(Z.of_N X0-6)=L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka))
   (kpZ (P0K ka) (kcK ka)) (kcK ka)
   (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m-1))) ->
 12*Z.of_nat (qS m)<=gd2L m Fb1 /\
 progress tm (plain_return ka (Lres m Fb1) X0 g Z)
   (empty_pinch m Fb1 (last_side ka g Z)).
Proof.
 intros ka HX EL. destruct (specL_form m Fb1) as (ES & HZ & H1 & HL).
 pose proof (plain_spec m Fb1 X0 g Z _ _ ES HX) as RS.
 pose proof (gapL m Fb1 X0 EL) as HG. pose proof (valL m Fb1) as HV.
 assert (Ed : gd2L m Fb1 = Z.of_N X0 - 6 - needL m Fb1).
 { unfold gd2L. cbv zeta. unfold ka in EL. rewrite <- EL. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
 split;[lia|]. unfold empty_pinch. rewrite Ed.
  assert (Hq : (2 <= qS m)%nat) by (unfold qS; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  pose proof (lin3e93_sweep.p4_eq (S (qS m))) as EP.
  assert (HP : 0 <= (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m))) by (rewrite EP; nia).
  assert (Hc : (4 <= X0 - 2)%N) by (unfold needL in HG; lia).
  specialize (RS Hc). rewrite LbotL_pin in RS.
  set (G := (X0 - 2 - 4)%N) in *.
  set (Iv := Ew (ZL m Fb1) - Z.of_nat (hL m) * lin3e93_sweep.p4 (S (qS m)) - Z.of_N G).
  assert (Eg : lin3e136_gap.gdead (qS m) Iv = Z.of_N X0 - 6 - needL m Fb1).
  { unfold lin3e136_gap.gdead, Iv, needL, G. lia. }
  set (r:=last_side ka g Z) in *.
  destruct (death_pinch (qS m) (hL m) (ZL m Fb1) (nsL m Fb1) G (map N.to_nat (pinchK m)) r Hq HZ HL H1 Hh (lin3e91_sweep.pinchK_ge2 m) HV
              ltac:(unfold needL, G in *; lia) ltac:(fold Iv; rewrite Eg; unfold needL in *; lia)) as (X & HX2 & EX & RD).
  fold Iv in RD. rewrite Eg in RD.
  assert (Ea : a2L m Fb1 = Z.of_nat X - 2) by (unfold a2L; lia).
  replace (Z.to_nat (a2L m Fb1)) with (X - 2)%nat by lia.
  exact (evstep_progress_trans _ _ _ _ RS RD).
Qed.
End lin3e453_pinch.
