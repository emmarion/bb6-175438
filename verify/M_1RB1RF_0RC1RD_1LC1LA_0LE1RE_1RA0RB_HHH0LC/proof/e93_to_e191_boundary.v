(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e17_to_e54_endl e51_to_e107_sweep e54_to_e90_res
 e90_endv_to_endv e9_to_e16_pi r_to_t_count.
From L3 Require lin3e107_cons.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e93_nil.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e15_psi lin3e17_any lin3e82_word lin3e86_obj lin3e90_dig
 lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endw lin3e90_endv lin3e90_endd lin3e93_hd0 lin3zg_core.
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
    as (j & l & K1c & B' & lo' & [Hl _] & B1 & B2 & B3 & B4 & EM & R1).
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
Definition aftD d K := rev (gap_tail d K) ++ [d; 0; 0; 0; 2; 0].
Lemma down_D d : d <= 1 ->
  Down 2 (aftD d) (4 * Z.of_nat d) (Z.of_nat d) (6 + 32 * Z.of_nat d) md.
Proof.
  intro G. destruct d as [|[|d]]; [| |lia].
  - change (Down 2 (aftD 0) 0 0 6 md).
    intros K P _ LK (HZ & HA) H1 H2 HP. unfold aftD. cbn [st gap_tail] in *.
    grows K K [0; 0; 0; 0; 2; 0] HA HP (2 * P + 1) P. unfold md. lia.
  - change (Down 2 (aftD 1) 4 1 38 md).
    intros [|b K] P NE LK; [congruence|]. intros (_ & HB & HA) H1 H2 HP.
    unfold aftD. cbn [st gap_tail length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
    grows K (S b :: K) [1; 0; 0; 0; 2; 0] HA HP (2 * P + 1) (P + 1). unfold md. lia.
Qed.
Lemma touch_D d : d <= 1 -> forall N,
  Touches t1 tE (aftD d) (fun r => [S0]^^(2 * d) *> Dd *> [S0]^^(4 + N) *> r) (fun r => r) N.
Proof.
  intros G N D K l n r NE HS. rewrite lin3b1_jump.zeros_add.
  apply (ocontact_sound (enc (2 :: D)) t1 (2 * d) ODd _ tE 4 0 None l n).
  pose proof (even_end d K [] ODd G (fun _ => NE)) as A. rewrite !app_nil_r in A.
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [ocontact]. rewrite HS, A.
  cbn [o1z d1z option_map pushK]. wp [0; 0; 0] (d :: gap_tail d K) 2 [T0] [0].
  cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem endword_t1_Dd_hd d h X : d <= 1 -> h <= 1 -> (8 * Z.of_nat d <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 12 * Z.of_nat (length X) + 88 <= 128 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh [] Z + Z.of_nat c = -32 * (Eh [h] X - 2 * Z.of_nat d) - 48 + 128 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 12 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^(2 * d) *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof. intro G. word_hd h X t1 tE (down_D d G) (touch_D d G). Qed.
Theorem endword_t1_Dd_nilc d X : d <= 1 -> (8 * Z.of_nat d <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * (Eh [] X - 2 * Z.of_nat d) - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^(2 * d) *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof. intro G. word_nil X t1 tE (down_D d G) (touch_D d G). Qed.
End lin3e93_nil.

Module lin3e107_cfold.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3e50_btrain lin3e17_abs lin3e17_val lin3e17_law
 lin3e17_any lin3e82_word lin3e86_obj lin3e88_norm lin3e88_dec lin3e88_pure lin3e51_wake lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e90_mark
 lin3e90_v1 lin3e90_endw lin3e90_endv lin3e90_res lin3e93_hd0 lin3e93_nil lin3e93_frz lin3e93_sweep lin3e107_frzv lin3e107_sweep lin3e107_cons.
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
  destruct (jump_any (isV k) (kT k) Hd m W (hok_le Hd HH) (inOK_k k W Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & _ & _ & R).
  exists (itw j W). split; [exact (ne_len W _ Hne Lj)|]. split; [lia|]. split; [unfold Eh; rewrite Lj, L; lia|]. split; [lia|].
  assert (RR : forall l n r, cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd (itw j W) l (3 * j + n) ([S0]^^(bres Iv) *> r)).
  { intros l n r. unfold cfgK. rewrite EG, zeros_add. apply R. }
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
(* A pure contact appends digits without moving the head. It is a
   landing with no new steps and all the space behind the word intact. *)
Lemma lands_pure k k' Hd b X h M S q' F :
  hok Hd = true -> X <> [] -> length (X ++ S) = q' -> Eh Hd (X ++ S) = F ->
  (forall l n r, cfgK k Hd X l n ([S0]^^b *> M *> r) = cfgK k' Hd (X ++ S) l n r) ->
  Lands k k' Hd b X (N.to_nat h) (fun r => M *> [S0]^^(N.to_nat h) *> r) (fun r => r)
    (k', Hd, q', F - Z.of_N h)%Z.
Proof.
  intros HH NE L E Run. exists Hd, (X ++ S), 0, 0.
  split; [apply app_ne; exact NE|]. split; [exact HH|]. split; [lia|]. split.
  - rewrite L, E. f_equal. lia.
  - intros l n r. rewrite Run, Nat.sub_0_r. apply evstep_refl.
Qed.
Lemma pg_digit b : b < 3 -> exists x, pg b = Some x /\ edg x = (1 - Z.of_nat b)%Z.
Proof. destruct b as [|[|[|b]]]; intro H; [| | |lia]; eexists; split; reflexivity. Qed.
Lemma blank_split c m (r : side) : c <= m -> [S0]^^m *> r = [S0]^^c *> [S0]^^(m - c) *> r.
Proof. intro H. rewrite <- zeros_add. do 2 f_equal. lia. Qed.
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
Ltac lands_V p Hd g HV :=
  let L := fresh in pose proof (fun X => contactV p Hd X g) as L;
  unfold valueV in L; cbn [rightPair extraPairs] in L; lin3zg_core.pw; lands_hd L HV.
Ltac lands_nil L HV := lands_open HV; let Q := fresh in match goal with _ : ?X <> [] |- _ => pose proof (L X) as Q end; feed Q; destruct Q as (h9 & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL); halve HV;
  let D0 := fresh in let D1 := fresh in destruct (head_of Z h9 _ A1 A2 A0 eq_refl) as [D0 D1]; cond HV; [|cond HV]; bools;
  [assert (h9 = 0) by (apply D0; lia)|assert (h9 = 1) by (apply D1; lia)]; subst h9; clear D0 D1; [lands_end HV RL [0] Z kk c|lands_end HV RL [1] Z kk c].
Definition StepOKC (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len.
(* First land at the residue of the input register. Each branch below
   describes only the contact, with the output kind read from s'. *)
Theorem StepOKC_mk s h s' : vmk s h = Some s' -> StepOKC s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro HV.
  refine (land_norm k Hd q Iv (kOf s') mk6 h s' _). intro HH.
  destruct (bres_spec Iv) as (_ & _ & Hb). unfold vmk in HV.
  assert (Pure : forall x, pureC (isV k) (kT k) (bres Iv) = Some x -> edg x = (1 - Z.of_nat (bres Iv))%Z ->
    (if (0 <=? lval Hd q Iv)%Z then Some (k, Hd, S q, 4 * Iv + 4 - Z.of_N h)%Z else None) = Some s' ->
    LandsAll k (kOf s') Hd q Iv (N.to_nat h) (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (fun r => r) s').
  { intros x HP Hx HS. destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate].
    apply Some_inj in HS. subst s'. split; [apply Z.leb_le; exact C|]. intros X NE L E _.
    refine (lands_pure _ _ _ _ _ _ _ [x] _ _ HH NE _ _ _).
    - rewrite length_app. cbn [length]. lia.
    - rewrite Eh_snoc. lia.
    - intros l n r. apply pure_mk; [apply inOK_k; exact NE|exact HP]. }
  unfold LandsAll in Pure |- *. destruct (bres Iv) as [|[|[|[|b]]]]; [| | | |lia].
  - destruct k; exact (Pure pC eq_refl eq_refl HV).
  - destruct k.
    + exact (Pure pD eq_refl eq_refl HV).
    + lands_hd (marker_t1_g1_law Hd) HV.
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
      * lands_nil marker_V_g1_law_nilc HV.
      * lands_hd (marker_V_g1_law_hd hd) HV.
  - destruct k.
    + exact (Pure pDp eq_refl eq_refl HV).
    + destruct ((0 <=? lval Hd q Iv) && (4 <=? Z.of_N h))%Z eqn:C; [|discriminate].
      bools. apply Some_inj in HV. subst s'. split; [lia|]. intros X NE L E V.
      pose proof (hok_le Hd HH) as OK.
      destruct (jump_any false t1 Hd 0 X OK (or_intror eq_refl) NE ltac:(lia))
        as (j & EY & LY & NoB & _ & _ & Norm).
      set (Y := itw j X) in *.
      destruct (wcont_any Hd OK Y (ne_len X Y NE LY) NoB ltac:(lia)) as (Z & LZ & EZ & _ & Contact).
      exists Hd, Z, (S j), 4.
      split; [intro A; subst Z; discriminate|]. split; [exact HH|]. split; [lia|]. split.
      * apply sst_eq; [lia|]. unfold Eh in *. rewrite LZ, LY, p4S. lia.
      * intros l n r. rewrite (blank_split 4 (N.to_nat h) r) by lia.
        replace (3 * S j + n) with (3 + (3 * j + n)) by lia.
        eapply evstep_trans; [apply Norm|]. apply progress_evstep. apply Contact.
    + lands_V VMark Hd 2 HV.
  - destruct k.
    + lands_hd (marker_tE_g3_law Hd) HV.
    + lands_hd (marker_t1_g3_law Hd) HV.
    + lands_V VMark Hd 3 HV.
Qed.
Lemma StepOKC_trans s o1 a1 s1 o2 a2 s2 : StepOKC s o1 a1 s1 -> StepOKC s1 o2 a2 s2 -> StepOKC s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2). exists W2, G2, n2. split; [exact HR2|]. split; [|lia].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma vtrainC_ok hs : forall s s', vtrain s hs = Some s' -> StepOKC s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [tlenN]; lia].
  - destruct (vmk s h) as [s1|] eqn:E; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Theorem vendC_ok s o g s' : vend s o g = Some s' -> StepOKC s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro HV.
  refine (land_norm k Hd q Iv (kOf s') (endc o) g s' _). intro HH.
  destruct (bres_spec Iv) as (_ & _ & Hb). unfold vend in HV. unfold LandsAll.
  destruct k.
  - destruct ((bres Iv <? 3)%nat && (0 <=? lval Hd q Iv)%Z)%bool eqn:C; [|discriminate]. apply andb_true_iff in C as [C1 C2].
    apply Nat.ltb_lt in C1. apply Z.leb_le in C2. apply Some_inj in HV. subst s'.
    destruct (pg_digit _ C1) as (x & Pg & Ex). split; [exact C2|]. intros X NE L E _.
    destruct o; cbn [endc].
    + refine (lands_pure _ _ _ _ _ _ _ [x; pC; pD] _ _ HH NE _ _ _).
      * rewrite length_app. cbn [length]. lia.
      * rewrite Eh_app3, Ex, E. cbn [edg]. lia.
      * intros l n r. apply (pure_end Hd X _ ODd _ true l n r). unfold pureO. rewrite Pg. reflexivity.
    + refine (lands_pure _ _ _ _ _ _ _ [x; pD] _ _ HH NE _ _ _).
      * rewrite length_app. cbn [length]. lia.
      * rewrite Eh_app2, Ex, E. cbn [edg]. lia.
      * intros l n r. apply (pure_end Hd X _ ODb _ false l n r). unfold pureO. rewrite Pg. reflexivity.
  - destruct (Nat.even (bres Iv)) eqn:EV; [|discriminate].
    apply Nat.even_spec in EV. destruct EV as [d ED]. rewrite ED in *.
    destruct o; cbn [endc].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
      * lands_nil (endword_t1_Dd_nilc d) HV.
      * lands_hd (endword_t1_Dd_hd d hd) HV.
    + lands_hd (fun X => endword_t1_Db Hd X d) HV.
  - destruct o; cbn [endc].
    + destruct (bres Iv) as [|[|[|[|b]]]]; [discriminate| | | |lia].
      * lands_hd (endword_V_Dd_g1_law Hd) HV.
      * lands_V VDd Hd 2 HV.
      * lands_V VDd Hd 3 HV.
    + destruct (bres Iv) as [|[|[|[|b]]]]; [discriminate|discriminate| | |lia].
      * lands_V VDb Hd 2 HV.
      * lands_V VDb Hd 3 HV.
Qed.
Definition before_word s (obj:side->side) n (beh:side->side) m a :=
 forall W G, Rep s W G -> forall l t r, exists X H u, Rep a X H /\
 cfgS s W l t ([S0]^^(N.to_nat G) *> obj r) -[tm]->*
 cfgS a X l u ([S0]^^(N.to_nat H) *> beh r) /\
 u+clS a X+N.to_nat H+m=t+clS s W+N.to_nat G+n.
Lemma finish_word s obj n beh m a b :
 before_word s obj n beh m a -> StepOKC a beh m b -> StepOKC s obj n b.
Proof.
 intros Start Finish W G R l t r.
 destruct (Start W G R l t r) as (X & H & u & A & P & C).
 destruct (Finish X H A l u r) as (Y & I & v & B & Q & D).
 exists Y,I,v. exact (conj B (conj (evstep_trans _ _ _ _ P Q) (eq_trans D C))).
Qed.

Definition olen1 (o : sobj) : nat :=
  match o with
  | OA gs g => tlenN gs + (15 + N.to_nat g)
  | OT hs g => tlenN hs + (14 + N.to_nat g)
  end.
Fixpoint olen (os : list sobj) : nat := match os with [] => 0 | o :: t => olen1 o + olen t end.
End lin3e107_cfold.

Module lin3e190_merge.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e107_cfold.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition scene F s l n g r :=
 cfgR l n (enc (fst (phiFN F s)))
 (tc (snd (phiFN F s)) *> [S0]^^g *> r).
Definition mass F s n g := n + cellsFN F s + g.
Definition full k A W n g := n + cl k A W + g.
Definition bias q := (-4*Z.of_nat q-8)%Z.
End lin3e190_merge.
