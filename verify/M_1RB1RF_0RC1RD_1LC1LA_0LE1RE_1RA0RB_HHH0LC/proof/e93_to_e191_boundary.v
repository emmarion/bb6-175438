(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e17_to_e54_endl e54_to_e90_res r_to_t_count.
From L3 Require lin3e107_cons lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e93_nil.
Import lin3s7_blk lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e17_any lin3e82_word lin3e86_obj lin3e90_inv lin3e90_pair
 lin3e90_mark lin3e90_v1 lin3e90_endw lin3e90_endd lin3e93_hd0 lin3zg_core.
(* The marker at one blank, for every number c of blanks behind it. *)
Lemma markerV_step q B lo : lo <= 2 -> Inv (B ++ [lo; 0]) -> ds (B ++ [lo; 0]) <= 3 * q + 1 -> (6 <= fst (fin (B ++ [lo; 0%nat])))%Z -> length B <= 2 * q ->
  Vstep (fun c r => [S0]^^1 *> mk6 *> [S0]^^c *> r) (fun _ r => r) (fun c => c) t1 3 (passes q) B lo.
Proof.
  intros Hlo S1 S2 S3 LB.
  destruct (preV_core [] B lo 1 ltac:(constructor) Hlo ltac:(lia) S1) as (j & l & K1c & B' & lo' & [Hl _] & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in S3. destruct (dn_v1 l K1c B1 S3) as (I1 & I2).
  exists (1 + j), (rev K1c ++ [l + 2]). split; [exact I1|]. split; [rewrite I2, B2; reflexivity|].
  split; [rewrite length_app, length_rev; cbn [length]; lia|]. split; [count|].
  intros c l0 n r. eapply evstep_trans; [exact (R1 l0 n _)|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^c *> r) EM) as RC. cbn [lpow Str_app] in RC.
  replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply progress_evstep. exact RC.
Qed.
Theorem marker_V_g1_law Hd X : hok Hd = true -> 2 <= length X + length Hd -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (passes (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (hv Hd + 1) + 4)%Z ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' + length Hd = 1 /\ okG Z /\ S (length Z) = length X + length Hd /\
    (2 * (Eh Hd' Z + Z.of_nat c) = - (Eh Hd X - 1) + 3 + 2 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))%Z /\ c <= 4 * (passes (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd' Z) (tc t1 *> r).
Proof.
  intros HH LX HE HS. assert (length Hd <= 1) by (heads3 Hd HH; lia).
  destruct (V_law _ _ _ t1 3 (2 * length X + length Hd - 1) X (or_intror eq_refl) ltac:(lia) ltac:(intros; apply markerV_step; lia || assumption) Hd ltac:(lia) HH LX ltac:(lia))
    as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R).
  exists Hd', Z, k, c. repeat (split; [first [assumption|lia]|]). intros l n r. pose proof (R c (le_n c) l n r) as H'. rewrite Nat.sub_diag in H'. exact H'.
Qed.
(* The end word Dd at the residues 0 and 2: factor 32. *)
Definition aftD d K := rev (gap_tail d K) ++ [d; 0; 0; 0; 2; 0].
Lemma down_D d : d <= 1 ->
  Down 2 (aftD d) (4 * Z.of_nat d) (Z.of_nat d) (6 + 32 * Z.of_nat d).
Proof.
  intros G K P NE LK HA H1 H2 HP. unfold aftD. destruct d as [|[|d]]; [| |lia]; cbn [st gap_tail] in *.
  - destruct HA as [HZ HA]. grows K K [0; 0; 0; 0; 2; 0].
  - destruct K as [|b K]; [congruence|]. destruct HA as (_ & HB & HA). cbn [st length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
    grows K (S b :: K) [1; 0; 0; 0; 2; 0].
Qed.
Lemma touch_D d : d <= 1 -> forall N,
  Touches t1 tE (aftD d) (fun r => [S0]^^(2 * d) *> Dd *> [S0]^^(4 + N) *> r) (fun r => r) N.
Proof.
  intros G N D K l n r NE HS. rewrite lin3b1_jump.zeros_add. rewrite <- (app_nil_r K) in HS.
  exact (even_touch d K [] D (fun r => Dd *> [S0]^^4 *> r) (Str_app (tc tE)) [0; 0; 0; d] 2 [0] G (fun _ => NE) HS (fun L l r => t1_Dd l _ r) l n _).
Qed.
Theorem endword_t1_Dd_law d Hd X : d <= 1 -> hok Hd = true -> 1 <= length X + length Hd -> (8 * Z.of_nat d <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + 88 <= 128 * 4 ^ Z.of_nat (length X) * (hv Hd + 1))%Z ->
  Turned t1 tE Hd X (fun r => [S0]^^(2 * d) *> Dd *> r) 2 (-32 * (Eh Hd X - 2 * Z.of_nat d) - 48 + 64 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))
    (4 * (passes (length X) + 1) + 12 * length X + 40).
Proof. intro G. word_law Hd X t1 tE (down_D d G) (touch_D d G). Qed.
End lin3e93_nil.

Module lin3e107_cfold.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3e17_val lin3e17_any lin3e82_word
 lin3e51_wake lin3e51_wakef lin3e51_sweepv lin3e93_hd0 lin3e93_sweep lin3e107_cons.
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
Fixpoint trainL (Hs : list nat) : list sym := match Hs with [] => [] | H :: t => mk6 ++ [S0]^^H ++ trainL t end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|H t IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint tlenN (hs : list N) : nat := match hs with [] => 0 | h :: t => (6 + N.to_nat h) + tlenN t end.
Lemma trainL_len hs : length (trainL (map N.to_nat hs)) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [map trainL tlenN]. rewrite !length_app, len_p1, IH. reflexivity. Qed.
(* An object is a word of known length in front of any tape. *)
Definition isWord (obj : side -> side) (len : nat) : Prop := exists w : list sym, (forall r, obj r = w *> r) /\ length w = len.
Lemma word_app o1 a1 o2 a2 : isWord o1 a1 -> isWord o2 a2 -> isWord (fun r => o1 (o2 r)) (a1 + a2).
Proof. intros (w1 & E1 & <-) (w2 & E2 & <-). exists (w1 ++ w2). split; [intro r; rewrite E1, E2, Str_app_assoc; reflexivity|apply length_app]. Qed.
Lemma word_id : isWord (fun r => r) 0.
Proof. exists (@nil sym). split; reflexivity. Qed.
Lemma word_fzB p x : isWord (fun r => fzB p ([S0]^^x *> r)) (fzcl p + x + 6).
Proof.
  exists ([S1]^^7 ++ flat (T1 :: fzr p) ++ [S0]^^x). split; [intro r; unfold fzB; rewrite rs_flat, !Str_app_assoc; reflexivity|].
  rewrite !length_app, flat_len, !len_p1, fzcl_eq. cbn [length rl rtl]. lia.
Qed.
Lemma word_train w p g : isWord (train w p g) (tlenN (dtsN p) + (length (cells w) + g)).
Proof.
  exists (trainL (dts p) ++ cells w ++ [S0]^^g). split; [intro r; unfold train; rewrite trainR_L, !Str_app_assoc; reflexivity|].
  rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity.
Qed.
Lemma landingC k Hd q Iv W G : Rep (k, Hd, q, Iv) W G -> (0 <= lval Hd q Iv)%Z ->
  exists X, X <> [] /\ length X = q /\ (Eh Hd X = Iv + Z.of_nat (bres Iv))%Z /\ (Ew X = lval Hd q Iv)%Z /\ exists j, forall l n r,
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l (j + n) ([S0]^^(bres Iv) *> r).
Proof.
  intros (Hne & L & HH & HE) HL. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. destruct (bres_spec Iv) as (d & Ed & Hb). destruct (Eh4 Hd W) as [a Ea].
  set (m := Z.to_nat (a + d)).
  assert (EG : N.to_nat G = 4 * m + bres Iv) by lia.
  assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite L; lia).
  destruct (jump_any (isV k) (kT k) Hd m W (hok_le Hd HH) (inOK_k k W Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & _ & R).
  exists (itw j W). split; [exact (ne_len W _ Hne Lj)|]. split; [lia|]. split; [unfold Eh; rewrite Lj, L; lia|]. split; [lia|].
  exists (3 * j). intros l n r. unfold cfgK. rewrite EG, zeros_add. apply R.
Qed.
(* One step of a register over one word.
   Lands k k' Hd b X room obj beh s1 : from the register X, b blanks before it, the word obj leaves a register that s1 describes and room - c blanks before beh.
   land_step : with the landing (landingC) the step from any W. *)
Definition Lands (k k' : kd) (Hd : list nat) (b : nat) (X : list ps) (room : nat) (obj beh : side -> side) (s1 : sst) : Prop :=
  exists Hd' Z kk c, Z <> [] /\ hok Hd' = true /\ c <= room /\ s1 = (k', Hd', length Z, Eh Hd' Z + Z.of_nat c - Z.of_nat room)%Z /\
    forall l n r, cfgK k Hd X l n ([S0]^^b *> obj r) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) ([S0]^^(room - c) *> beh r).
Definition LandsAll k k' Hd q Iv room obj beh s1 : Prop := (0 <= lval Hd q Iv)%Z /\
  forall X, X <> [] -> length X = q -> (Eh Hd X = Iv + Z.of_nat (bres Iv))%Z -> (Ew X = lval Hd q Iv)%Z -> Lands k k' Hd (bres Iv) X room obj beh s1.
Lemma land_step k Hd q Iv k' room obj beh s1 : (hok Hd = true -> LandsAll k k' Hd q Iv room obj beh s1) ->
  forall W G, Rep (k, Hd, q, Iv) W G -> forall n, exists W' G' n', Rep s1 W' G' /\
    forall l r, cfgS (k, Hd, q, Iv) W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> beh r).
Proof.
  intros LA W G HR n. destruct (LA (proj1 (proj2 (proj2 HR)))) as [HL LX]. destruct (landingC k Hd q Iv W G HR HL) as (X & HX & EX & EH & EL & j & R).
  destruct (LX X HX EX EH EL) as (Hd' & Z & kk & c & HZ & HH & Hc & -> & RL).
  exists Z, (N.of_nat (room - c)), (3 * kk + (j + n)). split; [repeat (split; [assumption || reflexivity|]); lia|].
  intros l r. rewrite Nat2N.id. exact (evstep_trans _ _ _ _ (R l n _) (RL l _ r)).
Qed.
Lemma blank_split c m (r : side) : c <= m -> [S0]^^m *> r = [S0]^^c *> [S0]^^(m - c) *> r.
Proof. intro H. rewrite <- zeros_add. do 2 f_equal. lia. Qed.
Lemma sst_eq (k : kd) (Hd : list nat) (q q' : nat) (a a' : Z) : q = q' -> a = a' -> (k, Hd, q, a) = (k, Hd, q', a').
Proof. intros -> ->. reflexivity. Qed.
Lemma room_Z p : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p).
Proof. rewrite LpN_eq. lia. Qed.
(* the numbers of the step functions as numbers in nat *)
Ltac nz := rewrite ?p4_eq, ?p4S, ?passes_Z, ?room_Z in *.
Ltac feed L := repeat match type of L with ?A -> _ => let H := fresh in assert (H : A) by (match A with _ <> _ => assumption | _ = true => first [assumption|reflexivity|apply Nat.leb_le; lia] | _ => lia end); specialize (L H); clear H end.
Definition olen1 (o : sobj) : nat :=
  match o with
  | OA gs g => tlenN gs + (15 + N.to_nat g)
  | OT hs g => tlenN hs + (14 + N.to_nat g)
  end.
End lin3e107_cfold.

Module lin3e190_merge.
Import lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition scene F s l n g r :=
 cfgR l n (enc (fst (phiFN F s)))
 (tc (snd (phiFN F s)) *> [S0]^^g *> r).
Definition mass F s n g := n + cellsFN F s + g.
Definition bias q := (-4*Z.of_nat q-8)%Z.
End lin3e190_merge.
