From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma vendO B lo Kf : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ l <= 1 /\ sweepE [3] (enc B) = End Ks /\
    forall g o, oend Ks (tailOf lo) g o = option_map (pushK (stkL Kc)) (match l with 0 => d11 g o | _ => d011 g o end).
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
  pose proof (sweep_end B Kb EB) as HS.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn in H. injection H as <-. exists 1, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (stkL (0 :: pp :: K'')). repeat split; try lia; try assumption.
Qed.
Lemma walk_push Dg Kc p R Dr : R = enc Dr ->
  walk (map (fun x => 2 + x) Dg ++ stkL Kc) (repeat Tp p ++ T1 :: R) = Some (enc (2 :: rev Kc ++ rev Dg ++ p :: Dr)).
Proof.
  intro E. replace (map (fun x => 2 + x) Dg ++ stkL Kc) with (stkL (Dg ++ Kc)) by (unfold stkL; rewrite map_app, app_assoc; reflexivity).
  rewrite (walk_turn (Dg ++ Kc) p R Dr E), rev_app_distr, <- app_assoc. reflexivity.
Qed.
Ltac wp Dg Kc p R Dr := let H := fresh in pose proof (walk_push Dg Kc p R Dr eq_refl) as H; cbn [map Nat.add repeat app] in H;
  cbn [app]; rewrite H; clear H.
Lemma preVO_law Hd X : hok Hd = true -> X <> [] -> (0 <= Ew X)%Z ->
  exists j l K1c B' lo' Ks, l <= 1 /\
    AK (0 :: l :: K1c) /\ (2 * fst (st (0%nat :: l :: K1c)) = Ew X)%Z /\
    (2 * snd (st (0%nat :: l :: K1c)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K1c + 1 = 2 * length X /\ potD 1 (rev (0 :: l :: K1c)) <= length X /\
    sweepE [3] (enc (Hd ++ B')) = End Ks /\
    (forall g o, oend Ks (tailOf lo') g o = option_map (pushK (stkL (K1c ++ rev Hd))) (match l with 0 => d11 g o | _ => d011 g o end)) /\
    forall l0 n r, cfgR l0 n (regV Hd X) (tc (vtail X) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: Hd ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros HH HX HE. pose proof (hok_le Hd HH) as H0. destruct (snoc_ex X HX) as (u & y & EX).
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  assert (Hne : dg X ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd (length X) (dg X ++ [0]) (potD_dg0 X) (Inv_dg0 X HE) Hne)
    as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V Hd H0 _ _ _ P0 _ _ ED (plo_le y)) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((Hd ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev Hd)).
  { rewrite <- app_assoc, <- EB, (dsc_push Hd H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = 2 * length X + 1) by (rewrite P3, length_app, dg_len; cbn [length]; lia).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (vendO _ _ _ Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  destruct (fin_dg0 X) as [F1 F2]. rewrite <- P2, <- P7 in F1, F2.
  exists j, l, K1c, B', lo', Ks. split; [exact Hl|]. split; [exact P6|]. split; [exact F1|]. split; [exact F2|].
  split; [cbn [length] in P8; lia|]. split; [pose proof (potD_dg0 X); lia|]. split; [exact HS|]. split; [rewrite EK; exact HM|].
  intros l0 n r. specialize (R l0 n r). rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. exact R.
Qed.
Lemma dn_VDb23 l K1c e : l <= 1 -> 4 <= e <= 5 -> AK (0 :: l :: K1c) -> (14 <= fst (st (0%nat :: l :: K1c)))%Z -> (1 <= snd (st (0%nat :: l :: K1c)))%Z ->
  Inv (rev K1c ++ [l + e; 0; 2; 0]) /\ fs (rev K1c ++ [l + e; 0; 2; 0]) = (4 * fst (st (0%nat :: l :: K1c)) - 8 * Z.of_nat e - 2)%Z /\
  potD 1 (rev K1c ++ [l + e; 0; 2; 0]) <= potD 1 (rev (0 :: l :: K1c)) + e + 1.
Proof.
  intros Hl He. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec (l + e)).
  assert (HJ : J K1c [l + e; 0; 2; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb Nat.sub]. lia.
Qed.
Lemma endword_V_Db_g23 Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 -> (4 * Z.of_nat (length X) + 5 * Z.of_nat g + 18 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * Eh Hd X - 16 * Z.of_nat g - 32)%Z /\ c <= 16 * length X + 4 * g + 32 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HX Hg HE.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HS & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_VDb23 l K1c (g + 2) Hl ltac:(lia) B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev K1c ++ [l + (g + 2); 0; 2; 0]) (length X + (g + 2) + 1) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l0 n r.
  assert (EM : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') g ODb = Some (enc (2 :: Hd ++ rev K1c ++ [l + (g + 2); 0; 2; 0]), t1, 4, 0, None)).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HS, HO.
    destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [d11 d011 option_map pushK Nat.add].
    - wp [2; 0; 4] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp [2; 0; 5] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp [2; 0; 5] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp [2; 0; 6] (K1c ++ rev Hd) 0 (@nil rt) (@nil nat); rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [lpow Str_app after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem endword_V_Db_g2_law Hd X : hok Hd = true -> X <> [] -> (4 * Z.of_nat (length X) + 28 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 2) - 56)%Z /\ c <= 16 * length X + 40 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^2 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Db_g23 Hd X 2 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
Theorem endword_V_Db_g3_law Hd X : hok Hd = true -> X <> [] -> (4 * Z.of_nat (length X) + 33 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) - 68)%Z /\ c <= 16 * length X + 44 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^3 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Db_g23 Hd X 3 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
