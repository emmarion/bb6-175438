(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand b2_to_s3_walk e17_to_e54_endl e54_to_e90_res r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e90_endv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e17_any lin3e82_word lin3e86_obj lin3e90_dig lin3e90_inv
 lin3e90_pair lin3e90_mark lin3e90_endw.
Definition db_body d K := rev (gap_tail d K) ++ [d; 0; 2; 0; 0].
Lemma down_db d K q : d <= 1 -> (d = 1 -> K <> []) -> AK (0 :: K) -> (4 * Z.of_nat d <= fst (st (0%nat :: K)))%Z -> (1 <= snd (st (0%nat :: K)))%Z ->
  length K = 2 * q -> ds K <= 3 * q -> let D := db_body d K ++ [0; 0] in
  (Inv D /\ fs D = (64 * fst (st (0%nat :: K)) + 74 - 64 * Z.of_nat d)%Z) /\ length D = 2 * q + 7 /\ within (5 * q + 6) D.
Proof.
  intros G NE HA H1 H2 L P. unfold db_body. destruct d as [|[|d]]; [| |lia]; cbn [gap_tail].
  - split; [dig K K [0; 0; 2; 0; 0; 0; 0]|]. split; [rewrite !length_app, length_rev; cbn [length]; lia|count].
  - destruct K as [|b K]; [contradiction (NE eq_refl eq_refl)|]. pose proof (hf_spec b). pose proof (hf_spec (S b)).
    split; [dig K (S b :: K) [1; 0; 2; 0; 0; 0; 0]|]. split; [rewrite !length_app, length_rev; cbn [length] in *; lia|count].
Qed.
Theorem endword_t1_Db d Hd X : d <= 1 -> hok Hd = true -> (Z.of_nat (length X) + 8 * Z.of_nat d <= Ew X)%Z ->
  Kept false t1 true tE Hd X (fun r => [S0]^^(2 * d) *> Db *> r) 3 (64 * (Eh Hd X - 2 * Z.of_nat d) + 152) (32 * length X + 68 + 4 * d).
Proof.
  intros G HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K & D & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU. assert (NE : d = 1 -> K <> []) by (intros -> ->; destruct X; cbn in HE, B4; lia).
  destruct (down_db d K (length X) G NE B1 ltac:(lia) ltac:(lia) B4 B5) as ([I1 I2] & I3 & I4).
  apply (kept false t1 true tE Hd X _ (db_body d K) 0 (5 * length X + 6) 3 4 (1 + j)); cbn [bodyD]; try assumption; try lia; [left; reflexivity|].
  intros l n r. eapply evstep_trans; [apply R1|]. apply progress_evstep. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia.
    exact (even_touch d K Hd D (fun r => Db *> [S0]^^4 *> r) (Str_app (tc t11)) [0; d] 2 [0; 0] G NE B6 (fun L l r => t1_Db l _ r) l _ r).
Qed.
(* At gap two or three all three contacts consume four cells and need
   the same number of passes after it. The budget alone also covers the minimum needed to append the digits. *)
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

Lemma downV p l K g : 2 <= g <= 3 -> AK (0 :: l :: K) ->
  (2 * Z.of_nat g + 6 <= fst (st (0%nat :: l :: K)))%Z -> (1 <= snd (st (0%nat :: l :: K)))%Z ->
  let D := bodyD (rightPair p) (rev K ++ suffixV p l g) 2 in
  Inv D /\ (4 + 2 * fs D = valueV p g (2 * fst (st (0%nat :: l :: K))))%Z.
Proof.
  intros Hg HA HF HS. destruct p; unfold valueV; cbn [bodyD rightPair suffixV extraPairs]; lin3zg_core.pw.
  - pose proof (hf_spec (l + (g + 3))). dig K K [l + (g + 3); 0].
  - pose proof (hf_spec (l + (g + 2))). dig K K [l + (g + 2); 0; 2; 0].
  - pose proof (hf_spec (l + (g + 2))). dig K K [l + (g + 2); 0; 0; 0; 2; 0].
Qed.
(* The new digits leave everything in place: only one pass has to read. *)
Lemma withinV p l K g q : ds (l :: K) <= 3 * q -> (forall k, settled (k + 2) 0 (0 :: l :: K)) ->
  within (q + g + 3) (bodyD (rightPair p) (rev K ++ suffixV p l g) 2).
Proof.
  intros HD HK. apply within_tame.
  - intro k. destruct (HK k) as (_ & _ & _ & _ & S).
    destruct p; cbn [bodyD rightPair suffixV]; rewrite <- ?app_assoc; cbn [app]; (apply (settled_tame (k + 2)); [lia| |repeat split; intros; first [discriminate|lia]]).
    + exact S.
    + exact (settled_shift _ _ _ S).
    + exact (settled_shift _ _ _ (settled_shift _ _ _ S)).
  - destruct p; cbn [bodyD rightPair suffixV]; rewrite ?ds_app, ds_rev; cbn [ds] in *; lia.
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
  - apply (touch_walk _ _ _ _ _ _ HS). eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HV)|].
    eapply evstep_trans; [exact (v_Db l g _ _ _ Hl Hg)|].
    pose proof (push_run [2; 0; l + (g + 2)] (K ++ rev Hd) 0 [] a (3 + n) (tc t1 *> r)) as W.
    rewrite rev_app_distr, rev_involutive, <- !app_assoc in W. exact W.
  - apply (touch_walk _ _ _ _ _ _ HS). eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HV)|].
    eapply evstep_trans; [exact (v_Dd l g _ _ _ Hl Hg)|].
    pose proof (walk_soundr _ _ _ (base a (3 + n)) (tc t0011 *> r) (walk_Tp ([0; 0; 0; l + (g + 2)] ++ K ++ rev Hd)) (ex_intro _ [] (or_intror eq_refl))) as W.
    rewrite !rev_app_distr, rev_involutive, <- !app_assoc in W. exact W.
Qed.

Theorem contactV p g Hd X : hok Hd = true -> X <> [] -> 2 <= g <= 3 ->
  (Z.of_nat (16 * length X + 4 * g + 20 + 12 * extraPairs p) <= valueV p g (Ew X))%Z ->
  Kept true t1 (rightPair p) (endTail p) Hd X (fun r => [S0]^^g *> pieceCells p *> r) (extraPairs p)
    (valueV p g (Eh Hd X)) (16 * length X + 4 * g + 20 + 12 * extraPairs p).
Proof.
  intros HH HX Hg HB. assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  assert (HE : (4 * Z.of_nat g + 12 <= Ew X)%Z) by (destruct p; unfold valueV in HB; cbn [rightPair extraPairs] in HB; lin3zg_core.pw; lia).
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K & B & lo & Ks & Hl & A & F & S & L & P & SK & HS & HV & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (downV p l K g Hg A ltac:(lia) ltac:(lia)) as (I & E). rewrite F in E.
  apply (kept true t1 (rightPair p) (endTail p) Hd X _ (rev K ++ suffixV p l g) 2 (length X + g + 3) (extraPairs p) 4 (1 + j));
    [destruct p; auto|exact HH|lia|lia|exact I|unfold valueV in *; lia|exact (withinV p l K g _ P SK)| |lia|lia|].
  - destruct p; cbn [rightPair bodyD suffixV extraPairs]; rewrite !length_app, length_rev; cbn [length]; lia.
  - intros a n r. eapply evstep_trans; [apply R1|]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia.
    apply progress_evstep, (touchV p Hd l K B lo Ks g Hl Hg HS HV).
Qed.
End lin3e90_endv.
