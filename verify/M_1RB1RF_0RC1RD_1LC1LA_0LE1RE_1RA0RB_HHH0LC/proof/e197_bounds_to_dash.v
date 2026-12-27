(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d40_to_r20_jumpc e12_to_e17_bval e131_to_e197_turn
 e196_balance_to_balance e26_to_e485_digits e36_to_e78_old e48_to_e88_norm e54_to_e121_law e74_to_e196_spill e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e197_bounds.
Import lin3k_phi lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e136_gap lin3m2_ahalf
 lin3e36_ar lin3e196_spill lin3e93_sweep lin3e197_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma space2 ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  65536 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (Pb_val ka H) as B. pose proof (lK_lin ka H) as L.
  pose proof (lK_ge ka H) as G. unfold i0K in I.
  pose proof (Nat.Div0.mul_div_le ka 2).
  pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma safe_range l W E A p s :
  21 <= l -> 1 <= E -> 5*A+1=E -> p=23*l+4 ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  64*p+100 <= 4*cz l*W*E - 4*W + 2*s - 8 /\
  64*(4*cz l*W*E - 4*W + 2*s - 8) + 1024*p+1024 <= W*W.
Proof.
  intros Hl He Ha Hp HW Hs. unfold cz in *.
  assert (T : 3*l+1 <= (3*l+1)*E) by nia.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  assert (V : 5 <= (348+120*(3*l+1))*E) by nia.
  assert (B : 0 <= s <= W) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  assert (C : 512*((348+120*(3*l+1))*E)*W <= W*W) by nia.
  split; nia.
Qed.
Theorem first_room ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  64*Z.of_nat (P0K ka)+100 <= strength ka i /\
  64*strength ka i + 1024*Z.of_nat (P0K ka)+1024 <= p4 (S (P0K ka)).
Proof.
  intros H I. rewrite p4_eq, (WWZ ka H). unfold strength.
  apply safe_range with (A:=Z.of_N (Ai i)); [exact (lZ ka H)|exact (o_E1 ka i H I)|
   exact (o_AE ka i H I)|exact (PZ ka H)|exact (space2 ka i H I)|exact (o_sZ ka i H)].
Qed.
Lemma first_scale p : (1<=p)%nat -> 2*Z.of_nat (gap1 p) = p4 (S p)-4.
Proof.
  destruct p; [lia|]. intros _. unfold gap1. replace (S p-1)%nat with p by lia.
  rewrite base_scale, p4_Lp. lia.
Qed.
Definition left_gap ka i c := (Z.to_nat (farGap ka i) - c)%nat.
Theorem enabled ka i c : (3<=ka)%nat -> (i<=i0K ka)%nat -> (c<=4)%nat ->
  permit (P0K ka) (left_gap ka i c).
Proof.
  intros H I C.
  pose proof (first_room ka i H I) as B.
  pose proof (PZ ka H). pose proof (lZ ka H).
  assert (P : (2<=P0K ka)%nat) by lia.
  pose proof (first_scale _ ltac:(exact (Nat.le_trans _ _ _ (le_S _ _ (le_n 1)) P))) as J.
  pose proof (p4_Lp (P0K ka)) as A.
  pose proof (cw0_le (P0K ka) ltac:(lia)) as T.
  pose proof (proj1 (cOv_spec (PbK ka))) as U.
  pose proof (lin3e35_cst.cellsW_le (blk (PbK ka) 0)) as D. rewrite blk_len in D.
  unfold permit, surplus, left_gap, farGap, costE, lin3r20_round.gB, bk,offh.
  change 0%N with (N.of_nat 0). rewrite blkN_eq. cbn [Nat.eqb].
  replace (S (P0K ka)-1)%nat with (P0K ka) by lia.
  unfold PbK in *. repeat split; lia.
Qed.
Lemma shrink_info p G : permit p G ->
  (N.of_nat (shrink p G) mod 4 = 2)%N /\
  Ew (W0 p) - Z.of_nat (shrink p G) =
     p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4 /\
  4 ^ Z.of_nat (p-1) + 12*Z.of_nat (p+(p-1)+2) <= Ew (W0 p) - Z.of_nat (shrink p G).
Proof.
  intros (P & _ & L & U). pose proof (first_scale p ltac:(lia)) as D.
  pose proof (small_bk p ltac:(lia)) as S0.
  pose proof (p4S p) as T. rewrite <- !p4_eq in T.
  pose proof (p4S (p-1)) as M. replace (S (p-1)) with p in M by lia. rewrite <- p4_eq in M.
  destruct (Ew4 (W0 p)) as [x H].
  assert (E : Z.of_nat (shrink p G) =
    Z.of_nat (gap1 p) - 4*surplus p G - 4 - bk (S p) 1).
  { unfold shrink. rewrite Z2Nat.id; lia. }
  split; [|split; lia].
  apply N2Z.inj. rewrite N2Z.inj_mod, nat_N_Z.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4.
  symmetry. apply (Z.mod_unique _ _ (2*4^Z.of_nat (p-1) - 2 - surplus p G - 4*4^Z.of_nat (p-1) + x)).
  - left. lia.
  - lia.
Qed.
End lin3e197_bounds.

Module lin3e197_dash.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d31_child lin3d31_death lin3e196_entry lin3e17_any lin3e82_word lin3e107_cfold
 lin3e136_gap lin3e17_val lin3e98_train lin3e107_cons lin3c3_marker lin3e51_wake lin3e50_btrain lin3e93_sweep lin3e197_turn lin3e197_bounds
 lin3e48_abse lin3e49_te.
Local Open Scope nat_scope.
Definition afterI p G := (p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4)%Z.
Definition afterE p G := (16*absI (afterI p G) (dtsN (p-1))+16)%Z.
Definition wide p := 2*p+1.
Lemma end_raw w G :
 w <> [] -> (G mod 4 = 2)%N -> (1 <= Ew w - Z.of_N G)%Z ->
 exists X k, length X = length w+2 /\
   Ew X = (16 * (Ew w - Z.of_N G) + 16)%Z /\
   forall l n rr, cfgR l n (regU [0] w) ([S0]^^(N.to_nat G) *> Db *> rr) -[tm]->*
     cfgR l (3*k+n) (regP [0] X) (tc t1 *> rr).
Proof.
 intros A B C.
 destruct (lin3e98_train.jumpE [0] ltac:(repeat constructor) tE (or_introl eq_refl) w G A ltac:(lia))
   as (Y & j & L & E & _ & R).
 exists (Y ++ [pb (G mod 4);pD]),j. split; [rewrite length_app; cbn [length]; lia|].
 split; [rewrite Ew_pbD by lia; lia|].
 intros l n r. eapply evstep_trans; [exact (R l n (Db *> r))|].
 pose proof (ident_b [0] Y (G mod 4) l (3*j+n) r ltac:(lia)) as T.
 unfold rg in T. unfold regU. rewrite T. apply evstep_refl.
Qed.
Lemma finish_d p G : permit p G ->
 exists X k, length X = wide p /\ Ew X = afterE p G /\
 forall l r, launch p l (shrink p G) (trainR (dts (p-1)) (DdE *> r)) -[tm]->*
     cfgR l (3*k+2) (regP [0] X) (tc t1 *> r).
Proof.
 intro H. destruct (shrink_info _ _ H) as (M & E & U).
 destruct (W0_facts p ltac:(destruct H;lia)) as (_ & L & N & R & _).
 set (g := N.of_nat (shrink p G)) in *.
 destruct (AnyE_dts (p-1) (Ew (W0 p)-Z.of_N g)%Z g 0%Z M ltac:(lia)
     ltac:(unfold g; lia)) as (HA & HB & HC).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN (p-1)) _ _ N HA)
     as (Y & j & LY & EY & T). rewrite dtsN_length in LY.
 destruct (end_raw Y _ ltac:(intro J; rewrite J in LY; cbn in LY; destruct H; (clear - H HC L LY M g;lia)) HC ltac:(clear - EY HB HC M g;lia))
     as (X & k & LX & EX & Q).
 exists X,(k+j). split; [unfold wide; destruct H; (clear - H HC L LX LY M g;lia)|].
 split; [unfold afterE,afterI; rewrite EX,EY; unfold g; rewrite nat_N_Z,E; reflexivity|].
 intros l r. unfold launch. rewrite R, <- dts_dtsN. unfold g in T. rewrite Nat2N.id in T.
 eapply evstep_trans; [exact (T l 2 (DdE *> r))|].
 replace (3*(k+j)+2) with (3*k+(3*j+2)) by (clear;lia). apply Q.
Qed.
Lemma all_train p : dgaps p ++ [6] = dts (S p).
Proof. induction p; [reflexivity|]. cbn [dgaps app]. rewrite IHp. reflexivity. Qed.
Lemma first_train p r : 2 <= p -> trainD (p-1) r =
  mk6 *> [S0]^^(gap1 p) *> trainR (dts (p-1)) r.
Proof.
  intro P. unfold trainD. rewrite all_train. reflexivity.
Qed.
Definition span p G :=
  cl KE [0] (W0 p) + shrink p G + length (trainL (dts (p-1))) + 16.
Lemma finish_span p G X k :
  (forall l r, launch p l (shrink p G) (trainR (dts (p-1)) (DdE *> r)) -[tm]->*
     cfgR l (3*k+2) (regP [0] X) (tc t1 *> r)) ->
  1<=p -> 3*k+2 + cl K1 [0] X = span p G.
Proof.
  intros H P. destruct (W0_facts p P) as (_ & _ & _ & E & _).
  assert (R : forall l r, cfgK KE [0] (W0 p) l 2
    (([S0]^^(shrink p G) ++ trainL (dts (p-1)) ++ DdE) *> r) -[tm]->*
     cfgK K1 [0] X l (3*k+2) ([] *> r)).
  { intros l r. specialize (H l r). unfold launch in H.
    rewrite trainR_L, E in H. rewrite !Str_app_assoc. exact H. }
  pose proof (conserve_K _ _ _ _ _ _ _ _ _ _ R) as C.
  rewrite !length_app, len_p1 in C. change (length DdE) with 14 in C.
  cbn [length] in C. unfold span. lia.
Qed.
Definition out_spec p G X n := length X = wide p /\ Ew X = afterE p G /\
  n + cl K1 [0] X = span p G.
Definition drop_spec p G x :=
  x + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Theorem child_path p G : permit p G ->
 exists X n, out_spec p G X n /\
 forall l r, exists x, drop_spec p G x /\
  launch p l G (trainD (p-1) (DdE *> r)) -[tm]->+
  cfgR (ls l [2;x]) n (regP [0] X) (tc t1 *> r).
Proof.
  intro H. pose proof (proj1 H) as P.
  destruct (finish_d p G H) as (X & k & L & E & Q).
  exists X, (3*k+2). split; [exact (conj L (conj E (finish_span _ _ _ _ Q ltac:(lia))))|].
  intros l r. rewrite first_train by exact P.
  destruct (one_descent p G H l (trainR (dts (p-1)) (DdE *> r))) as (x & T & D).
  exists x. split; [exact D|]. eapply progress_evstep_trans; [exact T|apply Q].
Qed.
End lin3e197_dash.
