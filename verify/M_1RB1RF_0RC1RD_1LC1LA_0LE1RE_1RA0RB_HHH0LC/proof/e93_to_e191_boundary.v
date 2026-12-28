(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e17_to_e54_endl e51_to_e107_sweep e54_to_e90_res
 e90_endv_to_endv e9_to_e16_pi r_to_t_count.
From L3 Require lin3e107_cons.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e93_nil.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e90_dig
 lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endw lin3e90_endd lin3e93_hd0 lin3zg_core.
Theorem marker_V_g1_law_nilc X : 2 <= length X -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mq (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) + 4)%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - 1) + 3 + 2 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mq (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> r).
Proof.
  intros LX HE HS. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  rewrite ED in S1, S2, S3, S4.
  destruct (preV_core [] B lo 1 (length X) ltac:(constructor) Hlo ltac:(lia) S1 S2)
    as (j & l & K1c & B' & lo' & _ & [Hl _] & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in S3, S4.
  destruct (dn_v1 l K1c (length X) Hl B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K1c ++ [l + 2]) <= mq (length X)) by (unfold mq; nia).
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c t1 (rev K1c ++ [l + 2]) (mq (S (length X'))) (length X') (or_intror eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; lia|]. split; [lia|].
  intros l0 n r. specialize (R1 l0 n ([S0]^^1 *> mk6 *> [S0]^^c *> r)). cbn [app] in R1.
  rewrite EV, ET. eapply evstep_trans; [exact R1|].
  cbn [vdg vT vc] in EM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^c *> r) EM) as RC. cbn [lpow Str_app] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by (clear;lia). apply (R l0 (3 + (3 * j + n)) r).
Qed.
(* The end word Dd at the residues 0 and 2: factor 32. *)
Definition aftD0 (K : list nat) : list nat := rev K ++ [0; 0; 0; 0; 2; 0].
Definition aftD2 (K : list nat) : list nat := match K with [] => [] | b :: K3 => rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0] end.
Lemma down_D0 : Down 2 aftD0 0 0 6 md.
Proof. intros K P _ LK (HZ & HA) H1 H2 HP. unfold aftD0. cbn [st] in *. grows K K [0; 0; 0; 0; 2; 0] HA HP (2 * P + 1) P. unfold md. lia. Qed.
Lemma down_D2 : Down 2 aftD2 4 1 38 md.
Proof.
  intros [|b K] P NE LK; [congruence|]. intros (_ & HB & HA) H1 H2 HP. cbn [st aftD2 length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
  grows K (S b :: K) [1; 0; 0; 0; 2; 0] HA HP (2 * P + 1) (P + 1). unfold md. lia.
Qed.
Lemma touch_D0 N : Touches t1 tE aftD0 (fun r => Dd *> [S0]^^(4 + N) *> r) (fun r => r) N.
Proof.
  intros D K l n r _ HS. rewrite zsplit. apply (ocontact_sound (enc (2 :: D)) t1 0 ODd _ tE 4 0 None l n).
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [ocontact]. rewrite HS. cbn [oend o1 o1z d1z option_map pushK].
  wp [0; 0; 0] (0 :: K) 2 [T0] [0]. cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma touch_D2 N : Touches t1 tE aftD2 (fun r => [S0]^^2 *> Dd *> [S0]^^(4 + N) *> r) (fun r => r) N.
Proof.
  intros D [|b K] l n r NE HS; [congruence|]. rewrite zsplit. apply (ocontact_sound (enc (2 :: D)) t1 2 ODd _ tE 4 0 None l n).
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [ocontact]. rewrite HS.
  change (stkL (0 :: b :: K)) with (2 :: S (S b) :: stkL K). cbn [oend o1 o1z d1z option_map pushK].
  change (3 :: S (S (S b)) :: stkL K) with (stkL (1 :: S b :: K)).
  wp [0; 0; 0] (1 :: S b :: K) 2 [T0] [0]. cbn [rev aftD2]. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem endword_t1_Dd_g0_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 12 * Z.of_nat (length X) + 88 <= 128 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh [] Z + Z.of_nat c = -32 * Eh [h] X - 48 + 128 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 12 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof. word_hd h X t1 tE down_D0 touch_D0. Qed.
Theorem endword_t1_Dd_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 12 * Z.of_nat (length X) + 88 <= 128 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh [] Z + Z.of_nat c = -32 * (Eh [h] X - 2) - 48 + 128 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 12 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof. word_hd h X t1 tE down_D2 touch_D2. Qed.
Theorem endword_t1_Dd_g0_law_nilc X : (0 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * Eh [] X - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof. word_nil X t1 tE down_D0 touch_D0. Qed.
Theorem endword_t1_Dd_g2_law_nilc X : (8 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * (Eh [] X - 2) - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof. word_nil X t1 tE down_D2 touch_D2. Qed.
End lin3e93_nil.

Module lin3e107_cfold.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3e50_btrain lin3e17_abs lin3e17_val lin3e17_law
 lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_norm lin3e88_dec lin3e88_pure lin3e51_wake lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e90_mark
 lin3e90_v1 lin3e90_endw lin3e90_endv lin3e90_res lin3e93_hd0 lin3e93_nil lin3e93_frz lin3e93_sweep lin3e107_frzt lin3e107_frzv lin3e107_sweep lin3e107_cons.
Definition cl (k : kd) (Hd : list nat) (W : list ps) : nat := rl (rin (isV k) Hd W) + tlen (tin (isV k) (kT k) W).
Definition clS (s : sst) (W : list ps) : nat := let '(k, Hd, _, _) := s in cl k Hd W.
Lemma conserve_K k Hd W n (A : list sym) k' Hd' W' n' (B : list sym) :
  (forall l r, cfgK k Hd W l n (A *> r) -[tm]->* cfgK k' Hd' W' l n' (B *> r)) ->
  n' + cl k' Hd' W' + length B = n + cl k Hd W + length A.
Proof.
  intro H.
  assert (H' : forall l r, cfgR l n (rin (isV k) Hd W) ((tc (tin (isV k) (kT k) W) ++ A) *> r) -[tm]->*
                           cfgR l n' (rin (isV k') Hd' W') ((tc (tin (isV k') (kT k') W') ++ B) *> r)).
  { intros l r. rewrite !Str_app_assoc. apply H. }
  apply conserve_R in H'. rewrite !length_app in H'. unfold cl, tlen. change Sym with sym in *. lia.
Qed.
Lemma pure_mk_cl k Hd X g x : inOK (isV k) (kT k) X -> pureC (isV k) (kT k) g = Some x -> cl k Hd (X ++ [x]) = cl k Hd X + g + 6.
Proof.
  intros HI HP.
  assert (CQ : forall l r, cfgK k Hd X l 0 (([S0]^^g ++ mk6) *> r) -[tm]->* cfgK k Hd (X ++ [x]) l 0 ([] *> r)).
  { intros l r. rewrite Str_app_assoc. exact (eq_rect _ (fun c => c -[tm]->* _) (evstep_refl _ _) _ (eq_sym (pure_mk k Hd X g x l 0 r HI HP))). }
  apply conserve_K in CQ. rewrite length_app, len_p1 in CQ. cbn [length mk6] in CQ. change Sym with sym in *. lia.
Qed.
Lemma pure_end_cl Hd X g o S vo : pureO o g = Some (S, vo) ->
  cl (if vo then KV else K1) Hd (X ++ S) = cl KE Hd X + g + length (ocells o).
Proof.
  intro HP.
  assert (CQ : forall l r, cfgK KE Hd X l 0 (([S0]^^g ++ ocells o) *> r) -[tm]->* cfgK (if vo then KV else K1) Hd (X ++ S) l 0 ([] *> r)).
  { intros l r. rewrite Str_app_assoc. unfold cfgK. cbn [isV kT rin tin].
    pose proof (pure_end Hd X g o S vo l 0 r HP) as PP. destruct vo; exact (eq_rect _ (fun c => c -[tm]->* _) (evstep_refl _ _) _ (eq_sym PP)). }
  apply conserve_K in CQ. rewrite length_app, len_p1 in CQ. cbn [length] in CQ. change Sym with sym in *. lia.
Qed.
Fixpoint trainL (Hs : list nat) : list sym := match Hs with [] => [] | H :: t => mk6 ++ [S0]^^H ++ trainL t end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|H t IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint tlenN (hs : list N) : nat := match hs with [] => 0 | h :: t => (6 + N.to_nat h) + tlenN t end.
Lemma trainL_len hs : length (trainL (map N.to_nat hs)) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [map trainL tlenN]. rewrite !length_app, len_p1, IH. reflexivity. Qed.
Definition fzBL (p x : nat) : list sym := [S1]^^7 ++ flat (T1 :: fzr p) ++ [S0]^^x.
Lemma fzB_L p x r : fzB p ([S0]^^x *> r) = fzBL p x *> r.
Proof. unfold fzB, fzBL. rewrite rs_flat, !Str_app_assoc. reflexivity. Qed.
Definition fbL (p g : nat) : list sym := trainL (dts p) ++ Db ++ [S0]^^g.
Lemma fbehind_L p g r : fbehind p g r = fbL p g *> r.
Proof. unfold fbehind, fbL. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
Lemma fbL_len p g : length (fbL p g) = tlenN (dtsN p) + (14 + g).
Proof. unfold fbL. rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity. Qed.
Lemma landingC k Hd q Iv W G : Rep (k, Hd, q, Iv) W G -> (0 <= lval Hd q Iv)%Z ->
  exists X, X <> [] /\ length X = q /\ (Eh Hd X = Iv + Z.of_nat (bres Iv))%Z /\ (Ew X = lval Hd q Iv)%Z /\ forall l n r, exists n',
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> r) /\
    n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G.
Proof.
  intros (Hne & L & HH & HE) HL. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. destruct (bres_spec Iv) as (d & Ed & Hb). destruct (Eh4 Hd W) as [a Ea].
  set (m := Z.to_nat (a + d)).
  assert (EG : N.to_nat G = 4 * m + bres Iv) by lia.
  assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite L; lia).
  destruct (jump_any (isV k) (kT k) Hd m W HH (inOK_k k W Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & R).
  exists (itw j W). split; [exact (ne_len' W _ Hne Lj)|]. split; [lia|]. split; [unfold Eh; rewrite Lj, L; lia|]. split; [lia|].
  assert (RR : forall l n r, cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd (itw j W) l (3 * j + n) ([S0]^^(bres Iv) *> r)).
  { intros l n r. unfold cfgK. rewrite EG, zsplit. apply R. }
  intros l n r. exists (3 * j + n). split; [apply RR|].
  pose proof (conserve_K k Hd W n ([S0]^^(N.to_nat G)) k Hd (itw j W) (3 * j + n) ([S0]^^(bres Iv)) (fun l0 r0 => RR l0 n r0)) as CQ.
  rewrite !len_p1 in CQ. exact CQ.
Qed.
Lemma fin_stepC k Hd (Iv : Z) W G k' Hd' q' (F : Z) (room cb : nat) (X : list ps) (obj beh : side -> side) (Mo Mb : list sym) :
  (forall r, obj r = Mo *> r) -> (forall r, beh r = Mb *> r) ->
  (forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> r) /\
                            n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G) ->
  cb <= room ->
  (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
     forall l n r, cfgK k Hd X l n ([S0]^^(bres Iv) *> obj r) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) ([S0]^^(room - c) *> beh r)) ->
  forall l n r, exists W' G' n', Rep (k', Hd', q', F - Z.of_nat room)%Z W' G' /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgK k' Hd' W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
    n' + cl k' Hd' W' + N.to_nat G' + length Mb = n + cl k Hd W + N.to_nat G + length Mo.
Proof.
  intros HMo HMb R Hcb (Z & kk & c & HZne & LZ & HH' & EF & Hc & RL) l n r.
  destruct (R l n (obj r)) as (n' & R' & EQ).
  exists Z, (N.of_nat (room - c)), (3 * kk + n'). split; [|split].
  - unfold Rep; cbv beta iota zeta. split; [exact HZne|]. split; [exact LZ|]. split; [exact HH'|]. lia.
  - rewrite Nat2N.id. eapply evstep_trans; [exact R'|]. apply RL.
  - assert (RC : forall l0 r0, cfgK k Hd X l0 n' (([S0]^^(bres Iv) ++ Mo) *> r0) -[tm]->* cfgK k' Hd' Z l0 (3 * kk + n') (([S0]^^(room - c) ++ Mb) *> r0)).
    { intros l0 r0. rewrite !Str_app_assoc, <- HMo, <- HMb. apply RL. }
    apply conserve_K in RC. rewrite !length_app, !len_p1 in RC. rewrite Nat2N.id. change Sym with sym in *. lia.
Qed.
(* One step of a register over one word.
   Lands k k' Hd b X room obj beh s1 : from the register X, b blanks before it, the word obj leaves a register that s1 describes and room - c blanks before beh.
   land_step : with the landing (landingC) the step from any W, with the cells counted;  land_norm : for a word M with h blanks behind it.
   lands_hd L HV, lands_nil L HV : Lands from the machine law L and the test HV of the step function, new head known or read off the sign. *)
Definition Lands (k k' : kd) (Hd : list nat) (b : nat) (X : list ps) (room : nat) (obj beh : side -> side) (s1 : sst) : Prop :=
  exists Hd' Z kk c, Z <> [] /\ hok Hd' = true /\ c <= room /\ s1 = (k', Hd', length Z, Eh Hd' Z + Z.of_nat c - Z.of_nat room)%Z /\
    forall l n r, cfgK k Hd X l n ([S0]^^b *> obj r) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) ([S0]^^(room - c) *> beh r).
Definition LandsAll k k' Hd q Iv room obj beh s1 : Prop := (0 <= lval Hd q Iv)%Z /\
  forall X, X <> [] -> length X = q -> (Eh Hd X = Iv + Z.of_nat (bres Iv))%Z -> (Ew X = lval Hd q Iv)%Z -> Lands k k' Hd (bres Iv) X room obj beh s1.
Lemma land_step k Hd q Iv k' room obj beh Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, beh r = Mb *> r) ->
  (hok Hd = true -> LandsAll k k' Hd q Iv room obj beh s1) -> forall W G, Rep (k, Hd, q, Iv) W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
    cfgS (k, Hd, q, Iv) W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
    n' + clS s1 W' + N.to_nat G' + length Mb = n + clS (k, Hd, q, Iv) W + N.to_nat G + length Mo.
Proof.
  intros EO EB LA W G HR. destruct (LA (proj1 (proj2 (proj2 HR)))) as [HL LX]. destruct (landingC k Hd q Iv W G HR HL) as (X & HX & EX & EH & EL & R).
  destruct (LX X HX EX EH EL) as (Hd' & Z & kk & c & HZ & HH & Hc & -> & RL).
  apply (fin_stepC k Hd Iv W G k' Hd' (length Z) (Eh Hd' Z + Z.of_nat c)%Z room c X obj beh Mo Mb EO EB R Hc). exists Z, kk, c. repeat (split; [assumption || reflexivity || lia|]). exact RL.
Qed.
Lemma land_norm k Hd q Iv k' M h s1 : (hok Hd = true -> LandsAll k k' Hd q Iv (N.to_nat h) (fun r => M *> [S0]^^(N.to_nat h) *> r) (fun r => r) s1) ->
  forall W G, Rep (k, Hd, q, Iv) W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
    cfgS (k, Hd, q, Iv) W l n ([S0]^^(N.to_nat G) *> M *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s1 W' + N.to_nat G' = n + clS (k, Hd, q, Iv) W + N.to_nat G + (length M + N.to_nat h).
Proof.
  intros LA W G HR l n r. destruct (land_step k Hd q Iv k' (N.to_nat h) _ _ (M ++ [S0]^^(N.to_nat h)) [] s1 (fun r => eq_sym (Str_app_assoc M _ r)) (fun r => eq_refl) LA W G HR l n r)
    as (W' & G' & n' & A & B & C). rewrite length_app, len_p1 in C. cbn [length] in C. exists W', G', n'. split; [exact A|]. split; [exact B|]. lia.
Qed.
Lemma blank_split c m (r : side) : c <= m -> [S0]^^m *> r = [S0]^^c *> [S0]^^(m - c) *> r.
Proof. intro H. rewrite <- zsplit. do 2 f_equal. lia. Qed.
Lemma sst_eq (k : kd) (Hd : list nat) (q q' : nat) (a a' : Z) : q = q' -> a = a' -> (k, Hd, q, a) = (k, Hd, q', a').
Proof. intros -> ->. reflexivity. Qed.
Lemma room_Z p : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p).
Proof. rewrite LpN_eq. lia. Qed.
Ltac cond H := let C := fresh "C" in match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|try discriminate H] end.
(* the numbers of the step functions as numbers in nat;  nz0 : for a later file with numbers of its own *)
Ltac nz0 := idtac.
Ltac nz := nz0; repeat match goal with H : context[mvnZ (2 * Z.of_nat ?q - 1)] |- _ => replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia
  | H : context[mvnZ (2 * Z.of_nat ?q)] |- _ => replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia end;
  rewrite ?p4_eq, ?p4S, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z, ?mvn_Z, ?room_Z in *.
Ltac lands_open HV := repeat match goal with H : Rep _ _ _ |- _ => clear H | H : length _ = _ |- _ => clear H | H : Eh _ _ = _ |- _ => clear H end; cbv zeta in HV; cond HV; bools; nz; split; [lia|]; intros X HX LX EX EL;
  assert (HL : 1 <= length X) by (destruct X; [congruence|cbn [length]; lia]); match type of LX with _ = ?q => subst q end.
Ltac feed L := repeat match type of L with ?A -> _ => let H := fresh in assert (H : A) by (match A with _ <> _ => assumption | _ = true => assumption | _ => lia end); specialize (L H); clear H end.
Ltac halve HV := try match goal with A4 : (2 * ?a = _)%Z |- _ => match type of HV with context[(?n / 2)%Z] =>
  replace (n / 2)%Z with a in HV by (symmetry; replace n with (a * 2)%Z by lia; apply Z.div_mul; lia) end end.
Ltac land_run RL c := intros l n r; cbv beta; match goal with
  | |- _ -[tm]->* cfgK _ _ _ _ _ ([S0]^^(?m - c) *> ?x) => is_var x; rewrite (blank_split c m x) by lia; apply RL
  | EZ : forall x, fzB _ x = _ |- _ => rewrite EZ; apply RL
  | _ => match type of RL with context[_ -[tm]->+ _] => apply progress_evstep | _ => idtac end; apply RL end.
Ltac lands_end HV RL Hd Z kk c := apply Some_inj in HV; match type of HV with _ = ?s => subst s end; exists Hd, Z, kk, c;
  split; [intros ->; cbn [length] in *; lia|]; split; [first [assumption|reflexivity]|]; split; [lia|]; split; [apply sst_eq; lia|];
  land_run RL c.
Ltac lands_hd L HV := lands_open HV; let Q := fresh in match goal with _ : ?X <> [] |- _ => pose proof (L X) as Q end; feed Q; destruct Q as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL); halve HV;
  match type of HV with Some (_, ?h, _, _) = _ => lands_end HV RL h Z kk c end.
Ltac lands_nil L HV := lands_open HV; let Q := fresh in match goal with _ : ?X <> [] |- _ => pose proof (L X) as Q end; feed Q; destruct Q as (h9 & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL); halve HV;
  let D0 := fresh in let D1 := fresh in destruct (head_of Z h9 _ A1 A2 A0 eq_refl) as [D0 D1]; cond HV; [|cond HV]; bools;
  [assert (h9 = 0) by (apply D0; lia)|assert (h9 = 1) by (apply D1; lia)]; subst h9; clear D0 D1; [lands_end HV RL [0] Z kk c|lands_end HV RL [1] Z kk c].
Theorem vmkC_ok s h s' W G : vmk s h = Some s' -> Rep s W G ->
  forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + (6 + N.to_nat h).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vmk in HV. cbn [cfgS clS].
  assert (PURE : forall x, pureC (isV k) (kT k) (bres Iv) = Some x -> edg x = (1 - Z.of_nat (bres Iv))%Z -> (0 <= lval Hd q Iv)%Z ->
            s' = (k, Hd, S q, 4 * Iv + 4 - Z.of_N h)%Z ->
            forall l n r, exists W' G' n', Rep s' W' G' /\
              cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
              n' + clS s' W' + N.to_nat G' = n + cl k Hd W + N.to_nat G + (6 + N.to_nat h)).
  { intros x HP Hx HL -> l n r. destruct (landingC k Hd q Iv W G HR HL) as (X & HXne & LX & EX & _ & R).
    destruct (R l n (mk6 *> [S0]^^(N.to_nat h) *> r)) as (n' & R' & EQ). exists (X ++ [x]), h, n'. split; [|split].
    - unfold Rep; cbv beta iota zeta. split; [apply snoc_ne|]. split; [rewrite length_app; cbn [length]; lia|]. split; [exact HH|]. rewrite Eh_snoc. clear - EX Hx;lia.
    - cbn [cfgS]. rewrite <- (pure_mk k Hd X (bres Iv) x l n' _ (inOK_k k X HXne) HP). exact R'.
    - cbn [clS]. rewrite (pure_mk_cl k Hd X (bres Iv) x (inOK_k k X HXne) HP). clear - EQ;lia. }
  destruct k; cbn [isV kT] in *.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pD); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pDp); [reflexivity|reflexivity|exact C|reflexivity].
    + refine (land_norm KE Hd q Iv KE mk6 h s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (marker_tE_g3_law Hd) HV.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + refine (land_norm K1 Hd q Iv K1 mk6 h s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (marker_t1_g1_law Hd) HV.
    +
      destruct ((0 <=? lval Hd q Iv) && (4 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (Eh4 Hd W) as [a Ea]. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. rewrite ?EB in *.
      assert (EG : G = (4 * Z.to_N (a + d) + 2)%N) by lia.
      assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
      assert (HA : AnyOK (Ew W) G [h]).
      { cbn [AnyOK]. split; [rewrite EG; clear; rewrite N.add_comm, N.mul_comm, N.Div0.mod_add; reflexivity|]. split; [lia|]. split; [lia|exact I]. }
      intros l n r. destruct (abs_any Hd (hok_le Hd HH) [h] W G l n r Hne HA) as (Zf & n' & LF & EF & QF & RF).
      cbn [absT lin3e17_law.absG length map trainR] in LF, EF, RF. cbn [absQ] in QF.
      exists Zf, (h - 4)%N, n'. split; [|split; [exact RF|]].
      { unfold Rep; cbv beta iota zeta. split; [exact (len_ne Zf W 1 ltac:(lia) Hne)|]. split; [lia|]. split; [exact HH|].
        unfold Eh. rewrite LF, LW, Nat.add_1_r, (p4S (S q)). lia. }
      cbn [clS]. unfold cl. cbn [isV kT rin tin]. rewrite !rl_regP by exact HH. unfold tlen. cbn [tc length]. lia.
    + refine (land_norm K1 Hd q Iv K1 mk6 h s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (marker_t1_g3_law Hd) HV.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH]; refine (land_norm KV _ q Iv K1 mk6 h s' (fun _ => _) W G HR); unfold LandsAll; rewrite EB;
      [lands_nil marker_V_g1_law_nilc HV|lands_hd (marker_V_g1_law_hd hd) HV].
    + refine (land_norm KV Hd q Iv KE mk6 h s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (marker_V_g2_law Hd) HV.
    + refine (land_norm KV Hd q Iv KE mk6 h s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (marker_V_g3_law Hd) HV.
Qed.
Definition StepOKC (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len.
Lemma StepOKC_trans s o1 a1 s1 o2 a2 s2 : StepOKC s o1 a1 s1 -> StepOKC s1 o2 a2 s2 -> StepOKC s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2). exists W2, G2, n2. split; [exact HR2|]. split; [|lia].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKC_mk s h s' : vmk s h = Some s' -> StepOKC s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intros HV W G HR. exact (vmkC_ok s h s' W G HV HR). Qed.
Lemma vtrainC_ok hs : forall s s', vtrain s hs = Some s' -> StepOKC s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [tlenN]; lia].
  - destruct (vmk s h) as [s1|] eqn:E; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Theorem vendC_ok s o g s' : vend s o g = Some s' -> StepOKC s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vend in HV. cbn [cfgS clS].
  destruct k; cbn [isV kT] in *.
  -
    destruct ((bres Iv <? 3)%nat && (0 <=? lval Hd q Iv)%Z)%bool eqn:C; [|discriminate]. apply andb_true_iff in C as [C1 C2].
    apply Nat.ltb_lt in C1. apply Z.leb_le in C2. apply Some_inj in HV. subst s'.
    destruct (landingC KE Hd q Iv W G HR C2) as (X & HXne & LX & EX & _ & R). intros l n r.
    destruct (R l n (endc o *> [S0]^^(N.to_nat g) *> r)) as (n' & R' & EQ).
    destruct o; cbn [endc] in *.
    + assert (PE : exists S, pureO ODd (bres Iv) = Some (S, true) /\ length S = 3 /\ (Eh Hd (X ++ S) = 64 * Iv + 80)%Z).
      { destruct (bres Iv) as [|[|[|b]]]; [| | |lia]; eexists; (split; [reflexivity|]); (split; [reflexivity|]); rewrite Eh_app3, EX; cbn [edg]; lia. }
      destruct PE as (S & PO & LS & ES). exists (X ++ S), g, n'. split; [|split].
      * unfold Rep; cbv beta iota zeta. split; [exact (app_ne X S HXne)|]. split; [rewrite length_app; lia|]. split; [exact HH|]. lia.
      * exact (eq_rect _ (fun c => _ -[tm]->* c) R' _ (pure_end Hd X (bres Iv) ODd S true l n' ([S0]^^(N.to_nat g) *> r) PO)).
      * pose proof (pure_end_cl Hd X (bres Iv) ODd S true PO) as PC. cbn iota in PC. change (length (ocells ODd)) with 15 in PC.
        cbn [clS]. change (length Dd) with 15. lia.
    + assert (PE : exists S, pureO ODb (bres Iv) = Some (S, false) /\ length S = 2 /\ (Eh Hd (X ++ S) = 16 * Iv + 16)%Z).
      { destruct (bres Iv) as [|[|[|b]]]; [| | |lia]; eexists; (split; [reflexivity|]); (split; [reflexivity|]); rewrite Eh_app2, EX; cbn [edg]; lia. }
      destruct PE as (S & PO & LS & ES). exists (X ++ S), g, n'. split; [|split].
      * unfold Rep; cbv beta iota zeta. split; [exact (app_ne X S HXne)|]. split; [rewrite length_app; lia|]. split; [exact HH|]. lia.
      * exact (eq_rect _ (fun c => _ -[tm]->* c) R' _ (pure_end Hd X (bres Iv) ODb S false l n' ([S0]^^(N.to_nat g) *> r) PO)).
      * pose proof (pure_end_cl Hd X (bres Iv) ODb S false PO) as PC. cbn iota in PC. change (length (ocells ODb)) with 14 in PC.
        cbn [clS]. change (length Db) with 14. lia.
  -
    destruct (Nat.even (bres Iv)) eqn:EV; [|discriminate].
    assert (EB : bres Iv = 0 \/ bres Iv = 2).
    { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate|right; reflexivity|discriminate|lia]. }
    destruct o; cbn [endc].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH]; refine (land_norm K1 _ q Iv KE Dd g s' (fun _ => _) W G HR); unfold LandsAll; destruct EB as [EB|EB]; rewrite EB in *;
      [lands_nil endword_t1_Dd_g0_law_nilc HV|lands_nil endword_t1_Dd_g2_law_nilc HV|lands_hd (endword_t1_Dd_g0_law_hd hd) HV|lands_hd (endword_t1_Dd_g2_law_hd hd) HV].
    + refine (land_norm K1 Hd q Iv KV Db g s' (fun _ => _) W G HR). unfold LandsAll.
      destruct EB as [EB|EB]; rewrite EB in *; [lands_hd (endword_t1_Db_g0_law Hd) HV|lands_hd (endword_t1_Db_g2_law Hd) HV].
  -
    destruct o; cbn [endc].
    + destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [discriminate| | | |lia].
      * refine (land_norm KV Hd q Iv KE Dd g s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (endword_V_Dd_g1_law Hd) HV.
      * refine (land_norm KV Hd q Iv KV Dd g s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (endword_V_Dd_g2_law Hd) HV.
      * refine (land_norm KV Hd q Iv KV Dd g s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (endword_V_Dd_g3_law Hd) HV.
    + destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [discriminate|discriminate| | |lia].
      * refine (land_norm KV Hd q Iv K1 Db g s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (endword_V_Db_g2_law Hd) HV.
      * refine (land_norm KV Hd q Iv K1 Db g s' (fun _ => _) W G HR). unfold LandsAll. rewrite EB. lands_hd (endword_V_Db_g3_law Hd) HV.
Qed.
(* On KE the head count h is 0 or 1. A contact replaces (h,q) by
   (1-h,q+h), doubling the scale 2^(2q+h+1). Before subtracting
   room, the new value is twice that scale minus (2*Iv+4).
   The limits lo, un and uh allow the sharper test used at odd residues. *)
Definition turnE Hd q Iv (room lo un uh : Z) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (lo <=? L)
                && (2 * L + 4 * (mfZ qz + 1) + 12 * qz + uh <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ qz + 1) + 12 * qz + 12 <=? room))%Z
            then Some (KE, [], S q, -2 * Iv - 4 + 8 * p4 q - room)%Z else None
  | _ => let F := (-2 * Iv - 4 + 4 * p4 q)%Z in let cb := (4 * (mfZ qz + 1) + 32 * qz + 8)%Z in
         if ((1 <=? qz) && (lo <=? L) && (2 * L + 4 * (mfZ qz + 1) + 32 * qz + un <=? 8 * p4 q) && (cb <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], q, F - room)%Z
               else if (F <? -5 * qz)%Z then Some (KE, [1%nat], q, F - room)%Z else None)
         else None
  end.

(* The same test suffices for an arbitrary object touched at residue b. *)
Lemma turn_lands Hd q Iv N lo un uh obj beh a :
  let b := bres Iv in
  (0 <= 2 * lin3zg_touch.oE b <= lo)%Z ->
  (12 - 2 * Z.of_nat b <= un)%Z -> (16 - 2 * Z.of_nat b <= uh)%Z ->
  lin3zg_core.Touches tE tE (lin3zg_touch.aftE b) (fun r => [S0]^^b *> obj r) beh N ->
  turnE Hd q Iv (Z.of_nat N) lo un uh = Some a -> hok Hd = true ->
  LandsAll KE KE Hd q Iv N obj beh a.
Proof.
  intros b L U V T HV HH. destruct (bres_spec Iv) as (d & _ & B).
  assert (M : lin3zg_touch.mE b q <= mf q).
  { destruct b; [unfold lin3zg_touch.mE,mf; nia|apply Nat.le_refl]. }
  unfold LandsAll. unfold turnE in HV. unfold b in *.
  destruct Hd as [|hd [|hd2 Hd]].
  - pose proof (lin3zg_touch.touchE_nil (bres Iv) _ _ _ ltac:(lia) T) as R. lands_nil R HV.
  - pose proof (lin3zg_touch.touchE_hd (bres Iv) _ _ _ ltac:(lia) T hd) as R. lands_hd R HV.
  - discriminate HH.
Qed.

Lemma frozen_lands Hd q Iv p nb g lo un uh a :
  let b := bres Iv in
  1 <= p -> nb + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  (0 <= 2 * lin3zg_touch.oE b <= lo)%Z ->
  (12 - 2 * Z.of_nat b <= un)%Z -> (16 - 2 * Z.of_nat b <= uh)%Z ->
  turnE Hd q Iv (Z.of_N (6 * LpN p)) lo un uh = Some a -> hok Hd = true ->
  LandsAll KE KE Hd q Iv (6 * Lp p) (fun r => fzB p ([S0]^^(nb + g) *> r)) (fbehind p g) a.
Proof.
  intros b P R L U V. rewrite room_Z.
  refine (turn_lands _ _ _ _ _ _ _ _ _ _ L U V _).
  exact (lin3zg_touch.touch_wakes b _ _ _ _ ltac:(destruct (bres_spec Iv); unfold b; lia)
    (lin3zg_touch.frozen_wakes p nb g P R)).
Qed.
(* the same in the form of the step functions: the word fzB p with the blank g2, nb of it used up; Db and the train of p' stand behind *)
Lemma land_frz k Hd q Iv k' room p p' nb g2 s1 : (nb <= g2)%N ->
  (hok Hd = true -> LandsAll k k' Hd q Iv room (fun r => fzB p ([S0]^^(N.to_nat nb + N.to_nat (g2 - nb)) *> r)) (fun r => fbehind p' (N.to_nat (g2 - nb)) r) s1) ->
  forall W G, Rep (k, Hd, q, Iv) W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
    cfgS (k, Hd, q, Iv) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
    cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p')) (Db *> [S0]^^(N.to_nat (g2 - nb)) *> r)) /\
    n' + clS s1 W' + N.to_nat G' + length (fbL p' (N.to_nat (g2 - nb))) = n + clS (k, Hd, q, Iv) W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  intros Hg LA. rewrite dts_dtsN. replace (N.to_nat g2) with (N.to_nat nb + N.to_nat (g2 - nb)) by lia.
  exact (land_step k Hd q Iv k' room _ _ _ _ s1 (fun r => fzB_L p _ r) (fun r => fbehind_L p' _ r) LA).
Qed.
Theorem vfrzC_ok s p g2 s1 : vfrz s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g2 - bneed p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrz in HV. destruct k; try discriminate.
  destruct (bchk p g2 && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
  destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
  refine (land_frz KE Hd q Iv KE (6 * Lp p) p p (bneed p) g2 s1 Hg2 _ W G HR).
  refine (frozen_lands Hd q Iv p _ _ (4 * (Z.of_nat (bres Iv) - 1)) 10 14 _ Hp HN _ _ _ HV).
  all: destruct (bres_spec Iv) as (d & _ & B);
    destruct (bres Iv) as [|[|[|[|b]]]]; try discriminate CO; cbn [lin3zg_touch.oE]; lia.
Qed.
Theorem vfrzXC_ok s p g2 s1 : vfrzX s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pX s p))) (Db *> [S0]^^(N.to_nat (g2 - bnX s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pX s p) (N.to_nat (g2 - bnX s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intro HV. unfold vfrzX in HV. cbv zeta in HV. unfold pX, bnX. cbn [kOf]. destruct k; cbn [isV].
  - exact (vfrzC_ok _ p g2 s1 HV).
  - cond HV. apply andb_true_iff in C as [CB CO]. apply Nat.eqb_eq in CO. destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    apply (land_frz K1 Hd q Iv K1 (6 * Lp p - 6) p p (bneed p) g2 s1 Hg2). intro HH. unfold LandsAll. rewrite CO.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (frozen_t1_g3_law_nil p Hp _ (N.to_nat (g2 - bneed p)) HN) HV|lands_hd (frozen_t1_g3_law_hd p Hp _ (N.to_nat (g2 - bneed p)) HN hd) HV|discriminate HH].
  - cond HV. apply andb_true_iff in C as [CB CO]. apply Nat.eqb_eq in CO. destruct (bchkV_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
    assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity). assert (Hp' : 2 <= p - 1) by lia.
    apply (land_frz KV Hd q Iv KE (6 * Lp (p - 1) - 3) p (p - 1) (bneedV p) g2 s1 Hg2). intro HH. unfold LandsAll. rewrite CO.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (frozen_V_g1_law_nil (p - 1) Y Hp' EY _ (N.to_nat (g2 - bneedV p)) HN) HV
      |lands_hd (frozen_V_g1_law_hd (p - 1) Y Hp' EY _ (N.to_nat (g2 - bneedV p)) HN hd) HV|discriminate HH].
Qed.
Definition olen1 (o : sobj) : nat :=
  match o with
  | OA gs g => tlenN gs + (15 + N.to_nat g)
  | OB p g2 => length (fzBL p (N.to_nat g2))
  | OT hs g => tlenN hs + (14 + N.to_nat g)
  end.
Fixpoint olen (os : list sobj) : nat := match os with [] => 0 | o :: t => olen1 o + olen t end.
End lin3e107_cfold.

Module lin3e190_merge.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round lin3e107_cfold
 lin3e88_law lin3r19_jump lin3e9_unit lin3r20_jumpc lin3e88_dec lin3e88_norm.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition scene F s l n g r :=
 cfgR l n (enc (fst (phiFN F s)))
 (tc (snd (phiFN F s)) *> [S0]^^g *> r).
Definition mass F s n g := n + cellsFN F s + g.
Definition offset F s g := (psi F s-Z.of_nat g)%Z.
Lemma catchup F s t l n m g h r : famOK F -> (s<=maxSN F)%N -> (t<=s)%N ->
 offset F s g = offset F t h -> mass F s n g = mass F t m h ->
 scene F s l n g r -[tm]->* scene F t l m h r.
Proof.
 intros A S0 H V M.
 pose proof (used_psi F s (s-t) A S0 ltac:(lia)) as U.
 replace (s-(s-t))%N with t in U by lia. unfold offset in V.
 destruct (phi_jump_N F s (s-t) (N.of_nat g) l n r A S0 ltac:(lia) ltac:(lia)) as [j [_ R]].
 rewrite Nat2N.id in R. replace (s-(s-t))%N with t in R by lia.
 replace (N.to_nat (N.of_nat g - usedFN F s (s-t))) with h in R by lia.
 unfold mass in M. unfold psi in V.
 replace (3*N.to_nat (s-t)+n) with m in R by lia.
 exact (without_counter _ _ _ _ R).
Qed.
Definition packet k A W l n g r := cfgK k A W l n ([S0]^^g *> r).
Definition full k A W n g := n + cl k A W + g.
Definition room W g := 12*List.length W <= g /\ (12*Z.of_nat (List.length W) <= Ew W)%Z.
Lemma settle k A W n g : hok A=true -> W<>[] -> room W g ->
 exists Y m h, okG Y /\ (1<=idx Y)%N /\ List.length Y=List.length W /\
 (Ew Y - Z.of_nat h = Ew W - Z.of_nat g)%Z /\
 full k A Y m h = full k A W n g /\
 forall l r, packet k A W l n g r -[tm]->* packet k A Y l m h r.
Proof.
 intros H X [G B].
 pose proof (fun l r => norm_run _ _ _ _ l n r H (inOK_k k W X) X B) as M.
 destruct (M 0inf 0inf) as [_ [OK [J [L [E [C [D _]]]]]]].
 set (j := tnorm (3*List.length W) W) in *.
 set (Y := itw j W) in *.
 set (u := lin3e88_pure.ckW W Y) in *.
 assert (R: forall l r, packet k A W l n g r -[tm]->*
    packet k A Y l (3*j+n) (g-u) r).
 { intros l r. unfold packet,cfgK.
   replace g with (u+(g-u)) at 1 by lia. rewrite zeros_add.
   exact (proj1 (M l ([S0]^^(g-u) *> r))). }
 exists Y,(3*j+n),(g-u). repeat split;try assumption;try lia.
 pose proof (conserve_K k A W n ([S0]^^g) k A Y (3*j+n) ([S0]^^(g-u)) R) as Q.
 rewrite !lin3e107_cons.len_p1 in Q. exact Q.
Qed.
Definition normal (A:list nat) q T := match A with [] => FE q T | _ => FO q T end.
Definition degree (A:list nat) q w :=
 match A with [] => idx w | a::_ => stOf q (Nat.eqb a 0) (idx w) end.
Definition bias (A:list nat) q T :=
 let F := normal A q T in
 match A with
 | [] => (2 * Z.of_nat q - Z.of_N (baseF F))%Z
 | a::_ => Kc F (regN (Nat.eqb a 0))
 end.
Lemma identify A q T w : hok A=true -> okG w -> List.length w=q -> (1<=idx w)%N ->
 T=tE \/ T=t1 ->
 let F := normal A q T in let s := degree A q w in
 famOK F /\ (s<=maxSN F)%N /\ phiFN F s = ((2::A)++dg w++[0],T) /\
 psi F s = (Ew w + bias A q T)%Z.
Proof.
 intros H G L J HT. destruct (okG_blk w G) as [_ [U X]]. rewrite L in U,X.
 destruct A as [|a [|b A]]; [| |discriminate].
 - pose proof (psi_fam_G (FE q T) (idx w) HT ltac:(cbn [maxSN];lia) U) as E.
   unfold offF in E. cbn [levF rrF hdF isOdd] in E. rewrite X,Ew_Ev in E.
   cbn [normal degree bias]. split; [exact HT|]. split; [cbn [maxSN];lia|]. split.
   + cbn [phiFN]. rewrite <-lin3d31_orbit.phiE_N. unfold phiE. rewrite <-blkN_eq,N2Nat.id,X. reflexivity.
   + lia.
 - assert (a=hdd (a=?0)) by (destruct a as [|[|a]]; [reflexivity|reflexivity|discriminate]).
   set (b := (a=?0)) in *. set (i := stOf q b (idx w)) in *.
   destruct (stOf_spec q b _ U J) as [D [R [O M]]]. fold i in D,R,O,M.
   assert (P:rrF (FO q T) i=idx w) by exact R.
   pose proof (psi_fam_G (FO q T) i HT M ltac:(rewrite P;exact U)) as E.
   rewrite P in E. cbn [levF] in E. rewrite X,Ew_Ev in E.
   pose proof (stOf_phi q b _ U J) as Y. fold i in Y. rewrite X,<-H0 in Y.
   cbn [normal degree bias]. fold b i. split; [exact HT|]. split; [exact M|]. split.
   + exact (f_equal (fun z=>(z,T)) Y).
   + unfold Kc. change (offF (FO q t1) i) with (offF (FO q T) i) in O.
     change (hdF (FO q t1) i) with (hdF (FO q T) i) in D.
     rewrite D,O in E. cbn [offR levF isOdd] in E |- *. lia.
Qed.
Definition data k A q V B W n g :=
 W<>[] /\ hok A=true /\ List.length W=q /\ room W g /\
 (Ew W - Z.of_nat g = V)%Z /\ full k A W n g = B.
Theorem discard k A q V B W n g l r : k<>KV -> data k A q V B W n g ->
 let F := normal A q (kT k) in
 exists s m h, famOK F /\ (s<=maxSN F)%N /\
 offset F s h = (V + bias A q (kT k))%Z /\ mass F s m h = B /\
 packet k A W l n g r -[tm]->* scene F s l m h r.
Proof.
 intros K [N [H [L [G [P E]]]]] F.
 destruct (settle k _ _ n _ H N G) as (Y & m & h & OK & J & LY & EY & MY & R).
 assert (T:kT k=tE \/ kT k=t1) by (destruct k;cbn;auto).
 rewrite L in LY. destruct (identify _ _ _ _ H OK LY J T) as [U [D [X Z]]].
 fold F in U,D,X,Z. exists (degree A q Y),m,h. split; [exact U|]. split; [exact D|].
 split; [unfold offset;lia|].
 assert (Q:isV k=false) by (destruct k;cbn;congruence).
 split.
 - unfold mass,cellsFN. rewrite X. unfold full,cl in MY,E. rewrite Q in MY,E.
   rewrite <- E,<- MY. reflexivity.
 - unfold scene. rewrite X. specialize (R l r). unfold packet,cfgK in R |- *. rewrite Q in R |- *. exact R.
Qed.
End lin3e190_merge.

Module lin3e191_boundary.
Import lin3r_rules lin3b1_jump lin3r13_psi lin3e93_sweep lin3r19_jump lin3e190_merge.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition cutoff F t h U :=
 (t <= maxSN F)%N /\ offset F t h = U /\
 (t = 0%N \/ (psi F (t-1) < U)%Z).
Lemma land F t h U s m b l r B : famOK F -> cutoff F t h U ->
 (s<=maxSN F)%N -> offset F s b=U -> mass F s m b=B ->
 scene F s l m b r -[tm]->* scene F t l (B-(cellsFN F t+h)) h r.
Proof.
 intros K [L [E H]] S0 P Q.
 assert (A:(t<=s)%N).
 { destruct (N.le_gt_cases t s);auto. destruct H as [H|H];[lia|].
   pose proof (psi_mono F (t-1) (t-1-s) K ltac:(lia) ltac:(lia)) as T.
   replace (t-1-(t-1-s))%N with s in T by lia. unfold offset in P. lia. }
 apply catchup;try assumption; [congruence|].
 unfold offset,psi in P,E. unfold mass in Q |- *. lia.
Qed.
Theorem converge k A q V B W n g l r t h :
 k<>KV -> data k A q V B W n g ->
 let F := normal A q (kT k) in
 cutoff F t h (V+bias A q (kT k))%Z ->
 packet k A W l n g r -[tm]->* scene F t l (B-(cellsFN F t+h)) h r.
Proof.
 intros K D F H. destruct (discard _ _ _ _ _ _ _ _ l r K D)
 as (s & m & b & OK & L & E & M & P).
 eapply evstep_trans;[exact P|]. exact (land _ _ _ _ _ _ _ _ _ _ OK H L E M).
Qed.
Import String.
Local Open Scope string_scope.
End lin3e191_boundary.
