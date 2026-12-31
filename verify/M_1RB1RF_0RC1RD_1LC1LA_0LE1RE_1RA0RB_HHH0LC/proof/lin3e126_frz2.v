From L3 Require Import e17_to_e54_endl e51_to_e107_sweep e54_to_e90_res r_to_t_count lin3d14_kappa.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e82_word lin3e90_dig lin3e90_inv lin3e107_cons.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3e82_word lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd
 lin3e93_hd0 lin3e107_frzv.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_k12 : forall l r, l <* <[S1;S1;S0] {{B}}> [S1;S1;S0;S1;S1;S1;S1;S1;S1] *> r -[tm]->* l {{C}}> [S1;S0;S0;S1;S1;S1;S0;S0;S1;S1;S1;S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12_contact l K r : CBr l (2 :: K) [] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> r) -[tm]->* CHr l K [T1; Tp; T1] ([S1] *> r).
Proof. unfold CBr, CHr. cbn [ls rs rc lpow Str_app app]. exact (c_k12 (ls l K) r). Qed.
(* e = 1 : two blanks before the word;  e = 0 : none *)
Lemma dn_k12 e b K3 : e <= 1 -> AK (0 :: b :: K3) -> (4 * Z.of_nat e <= fst (st (0%nat :: b :: K3)))%Z -> (Z.of_nat e <= snd (st (0%nat :: b :: K3)))%Z ->
  Inv ((rev K3 ++ [e + b; e; 0; 0]) ++ [2]) /\
  fin ((rev K3 ++ [e + b; e; 0; 0]) ++ [2%nat]) = (8 * snd (st (0%nat :: b :: K3)) + 4 + 8 * Z.of_nat e, 8 * fst (st (0%nat :: b :: K3)) + 3 - 8 * Z.of_nat e)%Z.
Proof.
  intros He HA H1 H2. pose proof (hf_spec b). pose proof (hf_spec (S b)).
  destruct e as [|[|e]]; [| |lia]; cbn [Nat.add]; change (Z.of_nat 0) with 0%Z in *; change (Z.of_nat 1) with 1%Z in *; [dig K3 K3 [b; 0; 0; 0; 2]|dig K3 K3 [S b; 1; 0; 0; 2]].
Qed.
Section Contact.
Variable Y : list rt.
Lemma k12_stack K W l m r : walk (2 :: K) [T1; Tp; T1] = Some W -> CBr (base l m) K [] ([S1] *> fzV Y r) -[tm]->* cfgR l m W (tc t1 *> rs (T1 :: Y) r).
Proof.
  intro HW. unfold fzV.
  change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs (T1 :: Y) r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply k12_contact|].
  exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_introl eq_refl))).
Qed.
Lemma frz_contact e D b K3 l n r : e <= 1 -> sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^(2 * e) *> fzV Y r) -[tm]->+
  cfgR l (3 + n) (enc (2 :: (rev K3 ++ [e + b; e; 0; 0]) ++ [2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intros He HS. apply (touch_walk _ _ _ _ _ _ HS).
  destruct e as [|[|e]]; [| |lia]; cbn [Nat.mul Nat.add].
  - rewrite stkL_stk. change (tc t1 *> [S0]^^0 *> fzV Y r) with ([S1] *> fzV Y r). apply k12_stack.
    replace (2 :: (rev K3 ++ [b; 0; 0; 0]) ++ [2]) with (inc_head (1 :: rev (0 :: b :: K3)) ++ [0; 0; 2]) by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
    rewrite enc_app. cbn [walk Nat.leb nz andb wstep Nat.sub repeat app tl0]. rewrite walk_stk by (try reflexivity; discriminate). reflexivity.
  - change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3). change (tc t1 *> [S0]^^2 *> fzV Y r) with ([S1;S0;S0] *> fzV Y r).
    eapply evstep_trans; [apply st_merge1|].
    change (3 :: S (2 + b) :: stkL K3) with (3 :: stkL (S b :: K3)). rewrite stkL_stk. apply k12_stack.
    replace (2 :: (rev K3 ++ [S b; 1; 0; 0]) ++ [2]) with (inc_head (1 :: rev (S b :: K3)) ++ [1; 0; 0; 2]) by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
    rewrite enc_app. cbn [walk Nat.leb nz andb wstep Nat.sub repeat app tl0]. rewrite walk_stk by (try reflexivity; discriminate). reflexivity.
Qed.
End Contact.
(* A register on K1 in front of a frozen word, after no blank (e = 0) or
   two (e = 1). *)
Section CellN.
Variable e : nat.
Hypothesis He : e <= 1.
Variable Y : list rt.
Lemma frz_ready q B : Inv (B ++ [0]) -> ds (B ++ [0]) <= 3 * q + 1 -> 1 <= length B <= 2 * q + 1 ->
  (4 * Z.of_nat e <= fst (fin (B ++ [0%nat])))%Z -> (Z.of_nat e <= snd (fin (B ++ [0%nat])))%Z ->
  exists j D K, sweepE [3] (enc D) = End (stkL (0 :: K)) /\
    Inv (rev K) /\ (fs (rev K) = 4 * fst (fin (B ++ [0%nat])) + 1 - 4 * Z.of_nat e)%Z /\ length K = length B + 3 /\
    within (passes q) (rev K) /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> [S0]^^(2 * e) *> fzV Y r) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intros HS1 HS2 LB HS3 HS4.
  destruct (preP_core [] B 0 t1 ltac:(constructor) eq_refl HS1) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  cbn [app rev] in B6, R1. rewrite app_nil_r in B6.
  rewrite <- B2 in HS3, HS4.
  destruct K2 as [|b K3]; [cbn [length] in B3; lia|]. cbn [length] in B3.
  destruct (dn_k12 e b K3 He B1 HS3 HS4) as (I1 & I2).
  destruct (preP_core [] (rev K3 ++ [e + b; e; 0; 0]) 2 t1 ltac:(constructor) eq_refl I1) as (j3 & K4 & D3 & E1 & E2 & E3 & E4 & E5 & R3).
  cbn [app rev] in E5, R3. rewrite app_nil_r in E5.
  destruct (dn_vC K4 E1) as (F1 & F2).
  assert (LK4 : length K4 = length B + 3) by (rewrite E3, length_app, length_rev; cbn [length]; lia).
  exists (j3 + 1 + j), D3, K4. split; [exact E5|]. split; [exact F1|].
  split; [rewrite <- B2; rewrite E2, I2 in F2; cbn [snd] in F2; lia|]. split; [exact LK4|].
  split; [count|].
  intros l0 n r.
  eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_contact Y e D' b K3 l0 (3 * j + n) _ He B6)|].
  replace (3 * (j3 + 1 + j) + n) with (3 * j3 + (3 + (3 * j + n))) by lia. apply R3.
Qed.
(* The turns kk and the c blanks spent make up the growth of the register, whatever wakes. *)
Lemma frozen_cells Hd X D K Hd' Z j k c : sweepE [3] (enc D) = End (stkL (0 :: K)) ->
  (forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^(2 * e) *> fzV Y r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) r)) ->
  (forall l n r, cfgR l n (enc (2 :: rev K)) ([S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd' Z) (tc tE *> r)) ->
  3 * (k + 1 + j) + lin3b1_jump.rl (regP Hd' Z) = lin3b1_jump.rl (regP Hd X) + 2 * e + c + 14.
Proof.
  intros HD R1 R2. assert (E : roundT (enc (2 :: D)) t11 = Some (enc (2 :: rev (0 :: K)) ++ [], t011, 4)).
  { change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbv [roundT rest]. rewrite HD. cbn [endT]. rewrite (walk_stkL (0 :: K) [Tp] eq_refl). reflexivity. }
  rewrite app_nil_r in E.
  pose proof (lin3b1_jump.roundT_cells _ _ _ _ _ E) as C1.
  pose proof (lin3b1_jump.conserve_R 0 (regP Hd X) (tc t1 ++ [S0]^^(2 * e) ++ [S1]^^7 ++ lin3b1_jump.flat (T1 :: T0 :: T1 :: Y)) (3 * j + 0) (enc (2 :: D))
    (tc t1 ++ lin3b1_jump.flat (T1 :: Y))) as C3.
  rewrite !length_app, !lin3b1_jump.flat_len, !lin3e107_cons.len_p1 in C3. specialize (C3 ltac:(intros l r; rewrite !Str_app_assoc, <- !lin3b1_jump.rs_flat; exact (R1 l 0 r))).
  pose proof (lin3b1_jump.conserve_R 0 (enc (2 :: rev K)) ([S0]^^c) (3 * k + 0) (regP Hd' Z) [] (fun l r => R2 l 0 r)) as C4.
  rewrite lin3e107_cons.len_p1 in C4.
  change (enc (2 :: rev (0 :: K))) with (enc ((2 :: rev K) ++ [0])) in C1. rewrite enc_app, lin3b1_jump.rl_app in C1. change (lin3b1_jump.rl (enc [0])) with 3 in C1.
  cbn [lin3b1_jump.rl lin3b1_jump.rtl length] in *. cbn [lin3b1_jump.tlen tc length] in C1, C3, C4. lia.
Qed.
(* In between, the register of the frozen word runs with the stack K under it. Here it leaves N - 3 blanks and Beh. *)
Variable N : nat.
Variables Far Beh : side -> side.
Hypothesis WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
Theorem frozen_t1_law Hd X : hok Hd = true -> 1 <= length X + length Hd -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (Z.of_nat (length Hd) - hv Hd))%Z ->
  4 * (passes (length X) + 1) + 12 * length X + 15 <= N ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' = length Hd /\ okG Z /\ length Z = S (length X) /\
    (Eh Hd' Z + Z.of_nat c = 4 * (Eh Hd X - 2 * Z.of_nat e) + 2)%Z /\ (c <= 4 * (passes (length X) + 1) + 12 * length X + 12 /\
      3 * k + lin3b1_jump.rl (regP Hd' Z) = lin3b1_jump.rl (regP Hd X) + 2 * e + c + 14) /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^(2 * e) *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP Hd' Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros HH LX HE HS HR. destruct (head_string Hd X HH HE) as (S1 & S2 & S3 & S4).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)) as PX. assert (LH : length Hd <= 1) by (clear - HH; heads3 Hd HH; lia).
  assert (PL : 7 <= passes (length X)) by (unfold passes; lia).
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length (Hd ++ dg X) = 2 * length X + length Hd) by (rewrite length_app, lin3d14_kappa.dg_len'; lia).
  destruct (frz_ready (length X) (Hd ++ dg X) S1 ltac:(lia) ltac:(lia) ltac:(heads3 Hd HH; lia) ltac:(heads3 Hd HH; lia)) as (j & D & K & HD & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3. replace (enc (2 :: (Hd ++ dg X) ++ [0])) with (regP Hd X) in R1 by (rewrite <- app_assoc; reflexivity).
  destruct (finish_head tE (rev K) (passes (length X)) (S (length X)) (length Hd) (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; (clear - F3;lia)) LH ltac:(clear;lia) ltac:(clear - F2 HS S3 He HH; heads3 Hd HH; lia))
    as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R2).
  exists Hd', Z, (k + 1 + j), c. split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [exact A4|].
  split; [rewrite A5; unfold Eh; rewrite !p4S; clear - F2 S3 HH; heads3 Hd HH; lia|].
  split; [split; [lia|exact (frozen_cells Hd X D K Hd' Z j k c HD R1 R2)]|]. intros l n r.
  eapply evstep_trans; [apply R1|]. eapply evstep_trans; [apply progress_evstep, (WT _ _ _ _ _ HD)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by lia. rewrite lin3b1_jump.zeros_add.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R2.
Qed.
End CellN.
