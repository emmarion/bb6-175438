(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d25_to_s5_absorb e17_to_e54_endl e54_to_e90_res r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e90_endv.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_word lin3e86_obj
 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_endw.
Lemma walk_pushT Dg Kc : walk (map (fun x => 2 + x) Dg ++ stkL Kc) [Tp] = Some (enc (2 :: rev Kc ++ rev Dg)).
Proof.
  replace (map (fun x => 2 + x) Dg ++ stkL Kc) with (stkL (Dg ++ Kc)) by (unfold stkL; rewrite map_app, app_assoc; reflexivity).
  rewrite walk_Tp, rev_app_distr. reflexivity.
Qed.
Lemma Eh_k Hd X Z a : length Z = a + length X -> (Eh Hd Z - 4 ^ Z.of_nat a * Eh Hd X = Ew Z - 4 ^ Z.of_nat a * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, !Nat2Z.inj_succ, Nat2Z.inj_add, !Z.pow_succ_r, Z.pow_add_r by lia. ring. Qed.
(* With 2d blanks before either end word, d = 1 increments the first
   stack digit and d = 0 leaves the stack unchanged. *)
Definition gap_tail d (K : list nat) :=
  match d, K with 1, b :: K' => S b :: K' | _, _ => K end.
Lemma even_end d K L o : d <= 1 -> (d = 1 -> K <> []) ->
  oend (stkL (0 :: K ++ L)) t1 (2 * d) o = o1z (stkL (d :: gap_tail d K ++ L)) o.
Proof. intros H NE. destruct d as [|[|d]]; [reflexivity| |lia]. destruct K; [contradiction (NE eq_refl eq_refl)|reflexivity]. Qed.
Definition db_body d K := rev (gap_tail d K) ++ [d; 0; 2; 0; 0].
Lemma db_contact d K : d <= 1 -> (d = 1 -> K <> []) -> AK (0 :: K) ->
  (4 * Z.of_nat d <= fst (st (0%nat :: K)))%Z -> (1 <= snd (st (0%nat :: K)))%Z ->
  let B := db_body d K in
  (forall Hd D, sweepE [3] (enc (Hd ++ D)) = End (stkL (0 :: K ++ rev Hd)) ->
    ocontact (enc (2 :: Hd ++ D)) t1 (2 * d) ODb = Some (enc (2 :: Hd ++ B), t11, 4, 0, None)) /\
  length B = length K + 5 /\ Inv (B ++ [0; 0]) /\
  fs (B ++ [0; 0]) = (64 * fst (st (0%nat :: K)) + 74 - 64 * Z.of_nat d)%Z /\
  potD 1 (B ++ [0; 0]) <= potD 1 (rev (0 :: K)) + 2 * (length K + 3) + d.
Proof.
  intros G NE HAK F Snd. unfold db_body. split.
  - intros Hd D ES. change (enc (2 :: Hd ++ D)) with (Tp :: T1 :: enc (Hd ++ D)).
    cbn [ocontact]. rewrite ES, (even_end _ _ _ _ G NE). cbn [o1z d1z option_map pushK].
    wp [0] (d :: gap_tail d K ++ rev Hd) 2 [T0; T0] [0; 0].
    cbn [rev]. rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
  - split; [rewrite length_app, length_rev; destruct d as [|[|d]]; [| |lia]; destruct K; reflexivity|].
    destruct d as [|[|d]]; [| |lia]; cbn [gap_tail].
    + digp K K [0; 0; 2; 0; 0; 0; 0].
    + destruct K as [|b K']; [contradiction (NE eq_refl eq_refl)|]. cbn [gap_tail].
      pose proof (hf_spec b). pose proof (hf_spec (S b)). digp K' (S b :: K') [1; 0; 2; 0; 0; 0; 0].
Qed.
Theorem endword_t1_Db Hd X d : hok Hd = true -> d <= 1 ->
  (Z.of_nat (length X) + 8 * Z.of_nat d <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh Hd Z + Z.of_nat c = 64 * (Eh Hd X - 2 * Z.of_nat d) + 152)%Z /\ c <= 32 * length X + 68 + 4 * d /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^(2 * d) *> Db *> [S0]^^c *> r) -[tm]->*
                  cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH G HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K & D & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (NE : d = 1 -> K <> []) by (intros -> ->; destruct X; cbn in HE, B4; lia).
  destruct (db_contact d K G NE B1 ltac:(lia) ltac:(lia)) as (Contact & Len & I1 & I2 & I3).
  destruct (finish_body true tE Hd (db_body d K) 0 (5 * length X + 6 + d) (3 + length X)
              (or_introl eq_refl) HH ltac:(lia) I1 ltac:(cbn [bodyD];lia)
              ltac:(cbn [bodyD];rewrite length_app;cbn [length];lia) ltac:(lia) ltac:(cbn [bodyD];lia))
    as (Z & k & cf & _ & A1 & A2 & A3 & A4 & A5 & R). cbn [bodyD] in A4.
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 3 A3) as HK; change (4 ^ Z.of_nat 3)%Z with 64%Z in HK; lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  rewrite lin3b1_jump.zeros_add. eapply evstep_trans.
  - apply progress_evstep. exact (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (Contact Hd D B6)).
  - replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
(* At gap two or three all three contacts consume four cells and leave
   the same potential bound. The budget alone also covers the minimum needed to append the digits. *)
Inductive VPiece := VMark | VDb | VDd.
Definition extraPairs p := match p with VMark => 0 | VDb => 1 | VDd => 2 end.
Definition rightPair p := match p with VDd => true | _ => false end.
Definition endTail p := match p with VMark => tE | _ => t1 end.
Definition pieceCells p := match p with VMark => mk6 | VDb => Db | VDd => Dd end.
Definition suffixV p l g := match p with
  | VMark => [l + (g + 3); 0]
  | VDb => [l + (g + 2); 0; 2; 0]
  | VDd => [l + (g + 2); 0; 0; 0] end.
Definition valueV p (g : nat) (x : Z) :=
  (4 ^ Z.of_nat (extraPairs p) * (x - 4 * Z.of_nat g - 8) + if rightPair p then 16 else 0)%Z.

Lemma downV p l K g : l <= 1 -> 2 <= g <= 3 -> AK (0 :: l :: K) ->
  (2 * Z.of_nat g + 6 <= fst (st (0%nat :: l :: K)))%Z -> (1 <= snd (st (0%nat :: l :: K)))%Z ->
  let D := bodyD (rightPair p) (rev K ++ suffixV p l g) 2 in
  Inv D /\ (4 + 2 * fs D = valueV p g (2 * fst (st (0%nat :: l :: K))))%Z /\
  potD 1 D <= potD 1 (rev (0 :: l :: K)) + g + 3.
Proof.
  intros Hl Hg HA HF HS. destruct p; unfold valueV; cbn [bodyD rightPair suffixV extraPairs]; lin3zg_core.pw.
  - pose proof (hf_spec (l + (g + 3))). digp K K [l + (g + 3); 0].
  - pose proof (hf_spec (l + (g + 2))). digp K K [l + (g + 2); 0; 2; 0].
  - pose proof (hf_spec (l + (g + 2))). digp K K [l + (g + 2); 0; 0; 0; 2; 0].
Qed.

Lemma touchV p Hd l K B lo Ks g : l <= 1 -> 2 <= g <= 3 ->
  sweepE [3] (enc (Hd ++ B)) = End Ks -> Vend lo l Ks (K ++ rev Hd) ->
  forall a n r, cfgR a n (enc (2 :: Hd ++ B)) (tc (tailOf lo) *> [S0]^^g *> pieceCells p *> [S0]^^4 *> r) -[tm]->+
    cfgR a (3 + n) (enc (2 :: Hd ++ rev K ++ suffixV p l g)) (tc (tipD (rightPair p) (endTail p) 2) *> r).
Proof.
  intros Hl Hg HS HV a n r. change (enc (2 :: Hd ++ B)) with (Tp :: T1 :: enc (Hd ++ B)).
  destruct p.
  - apply mcontact_sound. cbn [mcontact]. rewrite HS, (vend_m _ _ _ _ g Hl HV),
      (v2W_walk l g _ Hl ltac:(lia)), rev_app_distr, rev_involutive, <- app_assoc.
    destruct g as [|[|[|[|g]]]]; try lia; reflexivity.
  - apply (ocontact_sound _ _ g ODb _ t1 4 0 None a n r).
    cbn [ocontact]. rewrite HS, (vend_o _ _ _ _ _ _ Hl HV).
    pose proof (walk_push [2; 0; l + (g + 2)] (K ++ rev Hd) 0 [] [] eq_refl) as W.
    rewrite rev_app_distr, rev_involutive, <- !app_assoc in W.
    destruct l as [|[|l]], g as [|[|[|[|g]]]]; try lia; cbn [map Nat.add app repeat] in W;
      cbn [d11 d011 option_map pushK app]; rewrite W; reflexivity.
  - apply (ocontact_sound _ _ g ODd _ t0011 4 0 None a n r).
    cbn [ocontact]. rewrite HS, (vend_o _ _ _ _ _ _ Hl HV).
    pose proof (walk_pushT [0; 0; 0; l + (g + 2)] (K ++ rev Hd)) as W.
    rewrite rev_app_distr, rev_involutive, <- !app_assoc in W.
    destruct l as [|[|l]], g as [|[|[|[|g]]]]; try lia; cbn [map Nat.add app] in W;
      cbn [d11 d011 option_map pushK app]; rewrite W; reflexivity.
Qed.

Theorem contactV p Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 ->
  (Z.of_nat (16 * length X + 4 * g + 20 + 12 * extraPairs p) <= valueV p g (Ew X))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = extraPairs p + length X /\
    (Eh Hd Z + Z.of_nat c = valueV p g (Eh Hd X))%Z /\ c <= 16 * length X + 4 * g + 20 + 12 * extraPairs p /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> pieceCells p *> [S0]^^c *> r) -[tm]->*
      cfgR l (3 * k + n) (rin (rightPair p) Hd Z) (tc (tin (rightPair p) (endTail p) Z) *> r).
Proof.
  intros HH HX Hg HB.
  assert (HE : (4 * Z.of_nat g + 12 <= Ew X)%Z).
  { assert (1 <= length X) by (destruct X; [congruence|cbn; lia]).
    destruct p; unfold valueV in HB; cbn [rightPair extraPairs] in HB; lin3zg_core.pw; lia. }
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K & B & lo & Ks & Hl & A & F & S & L & P & HS & HV & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (downV p l K g Hl Hg A ltac:(lia) ltac:(lia)) as (I & E & M). rewrite F in E.
  destruct (finish_body (rightPair p) (endTail p) Hd (rev K ++ suffixV p l g) 2
              (length X + g + 3) (extraPairs p + length X) ltac:(destruct p; auto) HH ltac:(lia) I ltac:(lia)
              ltac:(destruct p; cbn [rightPair bodyD suffixV extraPairs]; rewrite !length_app, length_rev; cbn [length]; lia)
              ltac:(lia) ltac:(lia)) as (Z & k & cf & _ & U & J & LZ & EZ & C & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact U|]. split; [exact J|]. split; [exact LZ|]. split.
  - pose proof (Eh_k Hd X Z _ LZ). unfold valueV in *. rewrite Nat2Z.inj_add. lia.
  - split; [lia|]. intros a n r. eapply evstep_trans; [apply R1|]. rewrite lin3b1_jump.zeros_add.
    eapply evstep_trans; [apply progress_evstep; apply (touchV p Hd l K B lo Ks g Hl Hg HS HV)|].
    replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
End lin3e90_endv.
