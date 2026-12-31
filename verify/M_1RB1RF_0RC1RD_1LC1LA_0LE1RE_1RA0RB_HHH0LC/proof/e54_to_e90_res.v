(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e17_to_e54_endl r_to_t_count lin3d14_kappa.
From L3 Require lin3e66_t1w lin3e82_word lin3e86_obj lin3e90_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e88_dec.
Import lin3k_phi lin3e17_any.
Local Open Scope nat_scope.
Lemma dg_snoc w x : dg (w ++ [x]) = dg w ++ [phi_ x; plo x].
Proof. rewrite dg_app. cbn [dg]. rewrite app_nil_r, pdig_hl. reflexivity. Qed.
End lin3e88_dec.

Module lin3e88_pure.
Import lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3c3_marker lin3e17_any lin3e82_word lin3e88_dec.
Local Open Scope nat_scope.
Definition pg (g : nat) : option ps := match g with 0 => Some pC | 1 => Some pD | 2 => Some pDp | _ => None end.
Definition pureC (v : bool) (T : tailT) (g : nat) : option ps :=
  if v then match g with 0 => Some pC | _ => None end
  else match T with tE => pg g | t1 => match g with 0 => Some pC | _ => None end | _ => None end.
Lemma idw_pure v T Hd X g x : pureC v T g = Some x -> inOK v T X ->
  exists z, idw (tin v T X) g = Some (z, tin v T (X ++ [x])) /\ rin v Hd X ++ z = rin v Hd (X ++ [x]).
Proof.
  intros HP HI. destruct v; cbn [rin tin inOK pureC] in *.
  - destruct g; [|discriminate]. injection HP as <-. destruct (snoc_ex X HI) as (u & y & ->).
    unfold vtail, regV, vbody. rewrite !removelast_snoc, !last_snoc, dg_snoc.
    destruct y; eexists; (split; [reflexivity|]); cbn [plo tailOf idw phi_]; rewrite <- ?app_assoc; cbn [enc]; rewrite ?enc_app; cbn [enc dt repeat app];
      rewrite <- ?app_assoc; cbn [app]; reflexivity.
  - destruct HI as [->| ->]; cbn [pureC] in HP.
    + cbn [idw]. destruct g as [|[|[|g]]]; cbn [pg] in HP; try discriminate; injection HP as <-;
        eexists; (split; [reflexivity|]); unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt repeat app]; rewrite <- !app_assoc; reflexivity.
    + destruct g; [|discriminate]. injection HP as <-. eexists. split; [reflexivity|].
      unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt repeat app]; rewrite <- !app_assoc; reflexivity.
Qed.
Lemma snoc3 (X : list ps) a b c : X ++ [a; b; c] = (X ++ [a; b]) ++ [c].
Proof. rewrite <- app_assoc. reflexivity. Qed.
(* Close behind an even register the end word Dd or Db is the
   beginning of the next register: nothing moves. *)
Definition pureEnd (v : bool) (x : ps) : list ps := if v then [x; pC; pD] else [x; pD].
Lemma pure_end (v : bool) Hd X g x l n r : pg g = Some x ->
  cfgR l n (regP Hd X) (tc tE *> [S0]^^g *> (if v then Dd else Db) *> r) =
  cfgR l n (rin v Hd (X ++ pureEnd v x)) (tc (tin v t1 (X ++ pureEnd v x)) *> r).
Proof.
  intro H. transitivity (cfgR l n (regP Hd X ++ dt g ++ (if v then [T0; T0; T0] else [T0; T1; T0])) (tc (if v then t011 else t1) *> r)).
  { unfold cfgR, CHr. rewrite !rs_app, rs_dt. destruct v; reflexivity. }
  assert (E : regP Hd X ++ dt g ++ (if v then [T0; T0; T0] else [T0; T1; T0]) = rin v Hd (X ++ pureEnd v x) /\
    (if v then t011 else t1) = tin v t1 (X ++ pureEnd v x)).
  { destruct g as [|[|[|g]]]; cbn [pg] in H; try discriminate; injection H as <-; destruct v; cbn [rin tin pureEnd]; split.
    all: try reflexivity.
    all: try (unfold regP; rewrite dg_app, <- ?app_assoc, ?enc_app; cbn [dg pdig enc dt repeat app]; rewrite <- ?app_assoc; reflexivity).
    all: rewrite snoc3; unfold regP, regV, vbody, vtail;
         rewrite ?removelast_snoc, ?last_snoc; try reflexivity; rewrite dg_app, <- ?app_assoc; cbn [enc]; rewrite ?enc_app;
         cbn [dg pdig phi_ plo tailOf enc dt repeat app]; rewrite <- ?app_assoc; reflexivity. }
  destruct E as [-> ->]. reflexivity.
Qed.
End lin3e88_pure.

Module lin3e88_law.
Import lin3s7_blk lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e17_any lin3e82_word.
Local Open Scope nat_scope.
Definition hdc (c : bool) (Hd : list nat) : list nat := if c then [1] else Hd.
Lemma inOK_len v T (w w' : list ps) : inOK v T w -> w <> [] -> length w' = length w -> inOK v T w'.
Proof. destruct v; cbn [inOK]; intros H Hne L; [exact (ne_len w w' Hne L)|exact H]. Qed.
Lemma round_hd v T Hd w l n r : Forall (fun d => d <= 1) Hd -> inOK v T w -> w <> [] -> (cyo w = true -> Hd = [0]) ->
  cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(if snd (rnd w) then 4 else 0) *> r) -[tm]->+
  cfgR l (3 + n) (rin v (hdc (cyo w) Hd) (rw w)) (tc (tin v T (rw w)) *> r).
Proof.
  intros HH HI Hne HC. unfold cyo, rw in *.
  pose proof (bridgeR (if v then None else Some T) Hd w HH ltac:(destruct v; [destruct w; [congruence|cbn; lia]|exact HI])) as B.
  destruct (rnd w) as [[w1 c1] e]. cbn [fst snd] in *.
  replace (addLast c1 (2 :: Hd)) with (2 :: hdc c1 Hd) in B by (destruct c1; [rewrite (HC eq_refl)|]; reflexivity).
  destruct v; exact (roundT_sound _ _ _ _ _ l n r B).
Qed.
(* The available head bit pays for at most one carry. The value drops
   by the exact count of zeros read, and every round adds three cells
   to the left counter. This holds in either register encoding. *)
Lemma runs_word i w (a : bool) : w <> [] -> cc i w <= (if a then 1 else 0) ->
  let ck := readW i w in
  exists c, c = (1 <=? cc i w) /\ (c = true -> a = true) /\
    (Ew (itw i w) = Ew w + b2z c * 4 ^ Z.of_nat (S (length w)) - Z.of_nat ck)%Z /\
    forall v T Hd, Forall (fun d => d <= 1) Hd -> inOK v T w -> (c = true -> Hd = [0]) ->
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^ck *> r) -[tm]->*
        cfgR l (3 * i + n) (rin v (hdc c Hd) (itw i w)) (tc (tin v T (itw i w)) *> r).
Proof.
  intros NE Ca ck. destruct (itw_law i w) as [V _]. unfold ck.
  assert (Run : forall v T Hd, Forall (fun d => d <= 1) Hd -> inOK v T w -> (1 <= cc i w -> Hd = [0]) -> cc i w <= 1 ->
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(readW i w) *> r) -[tm]->*
      cfgR l (3 * i + n) (rin v (hdc (1 <=? cc i w) Hd) (itw i w)) (tc (tin v T (itw i w)) *> r)).
  { clear a ck Ca V. revert w NE. induction i as [|i IH]; intros w NE v T Hd HH HI HC C1 l n r; [apply evstep_refl|]. cbn [cc readW itw] in *. rewrite zeros_add.
    eapply evstep_trans; [apply progress_evstep, (round_hd v T Hd w l n _ HH HI NE); intro Y; rewrite Y in HC; apply HC; lia|].
    replace (3 * S i + n) with (3 * i + (3 + n)) by lia. pose proof (rw_length w) as L.
    specialize (IH (rw w) (ne_len w _ NE L) v T (hdc (cyo w) Hd) ltac:(destruct (cyo w); [repeat constructor|exact HH]) (inOK_len _ _ _ _ HI NE L)).
    destruct (cyo w); [assert (Z : cc i (rw w) = 0) by lia; rewrite Z in *; exact (IH ltac:(lia) ltac:(lia) _ _ _)|exact (IH HC C1 _ _ _)]. }
  exists (1 <=? cc i w). split; [reflexivity|]. destruct (cc i w) as [|[|m]]; [| |destruct a; lia]; cbn [Nat.leb b2z] in *.
  - split; [discriminate|]. split; [lia|]. intros v T Hd HH HI _. exact (Run v T Hd HH HI ltac:(lia) ltac:(lia)).
  - split; [intros _; destruct a; [reflexivity|lia]|]. split; [lia|]. intros v T Hd HH HI HC. exact (Run v T Hd HH HI (fun _ => HC eq_refl) (le_n 1)).
Qed.
(* A word of any letters becomes a word of the register in at most one round for each letter. A round reads at most four cells. The head digit 0 pays a carry if there is one; from a value of at least 0 there is none. *)
Theorem word_settles v T Hd a W : Forall (fun d => d <= 1) Hd -> (a = true -> Hd = [0]) -> inOK v T W -> W <> [] ->
  (a = false -> (0 <= Ew W)%Z) ->
  exists c Z k ck, (c = true -> a = true) /\ okG Z /\ length Z = length W /\
    (Ew Z = Ew W + b2z c * 4 ^ Z.of_nat (S (length W)) - Z.of_nat ck)%Z /\ ck <= 4 * k /\ k <= length W /\
    forall l n r, cfgR l n (rin v Hd W) (tc (tin v T W) *> [S0]^^ck *> r) -[tm]->*
                  cfgR l (3 * k + n) (rin v (hdc c Hd) Z) (tc (tin v T Z) *> r).
Proof.
  intros HH HA HI NE HE. pose proof (readW_le (length W) W) as H.
  destruct (runs_word (length W) W a NE (one_carry W a HE)) as (c & _ & HC & E & R).
  exists c, (itw (length W) W), (length W), (readW (length W) W). split; [exact HC|]. split; [exact (settle W)|]. repeat (split; [first [assumption|apply itw_length|exact (le_n _)]|]). exact (R v T Hd HH HI (fun c1 => HA (HC c1))).
Qed.
Theorem norm_run v T Hd W : hok Hd = true -> inOK v T W -> W <> [] -> (0 <= Ew W)%Z ->
  exists Z k ck, okG Z /\ length Z = length W /\ (Ew Z = Ew W - Z.of_nat ck)%Z /\
    ck <= 4 * k /\ k <= 3 * length W /\
    forall l n r, cfgR l n (rin v Hd W) (tc (tin v T W) *> [S0]^^ck *> r) -[tm]->*
                  cfgR l (3 * k + n) (rin v Hd Z) (tc (tin v T Z) *> r).
Proof.
  intros HH HI NE HE. assert (L : 1 <= length W) by (destruct W; [congruence|cbn [length]; lia]). destruct (word_settles v T Hd false W (hok_le Hd HH) ltac:(discriminate) HI NE ltac:(lia)) as ([|] & Z & k & ck & HC & A1 & A3 & A4 & A5 & A6 & R); [discriminate (HC eq_refl)|].
  cbn [b2z] in *. exists Z, k, ck. repeat (split; [first [assumption|lia]|]). exact R.
Qed.
End lin3e88_law.

Module lin3e90_run.
Import lin3k_phi lin3e17_any lin3e90_dig lin3e90_inv List ListNotations.
Local Open Scope nat_scope.
Lemma dsc_push A : Forall (fun x => x <= 1) A -> forall K D, dsc K (A ++ D) = dsc (rev A ++ K) D.
Proof.
  induction 1 as [|a A Ha HA IH]; intros K D; [reflexivity|]. cbn [app dsc]. apply Nat.leb_le in Ha. rewrite Ha, IH.
  cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma dsc_app A : forall K B,
  dsc K (A ++ B) = match dsc K A with DEnd K2 => dsc K2 B | DTurn D' => DTurn (D' ++ B) | DFail => DFail end.
Proof.
  induction A as [|a A IH]; intros K B; [reflexivity|]. cbn [app dsc]. destruct (a <=? 1); [apply IH|].
  destruct K as [|p K']; [reflexivity|]. destruct (1 <=? p).
  - rewrite <- app_assoc. reflexivity.
  - destruct K' as [|pp K'']; [reflexivity|]. destruct (a <=? 3); [apply IH|]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma st_end0 K3 b : st (0 :: S b :: K3) = (Z.sub (fst (st (0 :: b :: K3))) 2, Z.add (snd (st (0 :: b :: K3))) 2).
Proof. cbn [st]. unfold step. destruct (st K3) as [s t]. cbn [fst snd]. f_equal; lia. Qed.
Lemma st_end1 K2 f : st (f :: K2) = (Z.sub (fst (st (S f :: K2))) 1, Z.add (snd (st (S f :: K2))) 1).
Proof. cbn [st]. unfold step. destruct (st K2) as [s t]. cbn [fst snd]. f_equal; lia. Qed.
Theorem round_safe D0 D : Forall (fun x => x <= 1) D0 -> Inv D -> (2 <= fs D)%Z ->
  exists D' c, dround (D0 ++ D) = Some (D0 ++ D', c) /\ Inv D' /\ (2 * fs D' = 2 * fs D - Z.of_nat c)%Z /\
    length D' = length D /\ (forall m, within m D -> PF D' \/ (1 <= m /\ within (m - 1) D')) /\ c <= 4.
Proof.
  intros H0 HI HF. assert (Hne : D <> []) by (intro E; subst; cbn in HF; lia).
  unfold dround. rewrite (dsc_push D0 H0 [] D), app_nil_r.
  pose proof (scan (rev D0) D [] (conj I HI)) as HS. cbn [app rev st length ds] in HS. fold (fin D) in HS.
  destruct (dsc (rev D0) D) as [Dt|Ke|]; [| |contradiction].
  - destruct HS as (D1 & E1 & E2 & E3 & E4 & E5 & E6). exists D1, 0. rewrite E1, rev_involutive.
    unfold fs. rewrite E3. split; [reflexivity|]. split; [exact E2|]. split; [lia|]. split; [exact E4|]. split; [|lia].
    intros m (k & e & T & L & He & W). right. split; [lia|]. exists k, e. split; [exact (E6 k T I I)|]. repeat split; lia.
  - destruct HS as (K1 & E1 & E2 & E3 & E4 & E5 & E6). subst Ke.
    destruct K1 as [|f K2]; [destruct D; [congruence|discriminate]|]. destruct (E6 0 (tame0 D) I I) as [[B1 B2] _].
    assert (READ : forall K c, (forall k, settled (k + 2) 0 (f :: K2) -> settled (k + 2) 0 (0 :: K)) -> length K = length K2 -> ds K <= f + ds K2 + 1 ->
      AK (0 :: K) -> st (0 :: K) = (fst (fin D) - Z.of_nat c / 2, snd (fin D) + Z.of_nat c / 2)%Z -> c = 2 \/ c = 4 ->
      exists D' c', Some (rev (0 :: K ++ rev D0), c) = Some (D0 ++ D', c') /\ Inv D' /\ (2 * fs D' = 2 * fs D - Z.of_nat c')%Z /\
        length D' = length D /\ (forall m, within m D -> PF D' \/ (1 <= m /\ within (m - 1) D')) /\ c' <= 4).
    { intros K c SK LK UK HA HV Hc. exists (rev (0 :: K)), c.
      split; [change (0 :: K ++ rev D0) with ((0 :: K) ++ rev D0); rewrite rev_app_distr, rev_involutive; reflexivity|].
      destruct (J_unzip (0 :: K) [] (conj HA I)) as [I1 I2]. rewrite app_nil_r in I1, I2. cbn [stD] in I2.
      unfold fs. rewrite I2, HV. cbn [fst snd]. split; [exact I1|]. split; [destruct Hc; subst c; lia|].
      split; [rewrite length_rev; cbn [length] in *; lia|]. split; [|lia].
      intros m (k & e & T & L & He & W). destruct (settled_end (k + 2) K (SK k (proj2 (E6 k T I I)))) as [T' P].
      destruct (le_lt_dec e 1) as [E|E]; [left; apply P; cbn [length] in *; lia|right].
      split; [lia|]. exists (k + 2), (e - 1). split; [exact T'|]. rewrite length_rev, ds_rev. cbn [length ds] in *. repeat split; lia. }
    cbn [app length ds] in *. rewrite <- E3 in *. unfold fs in HF. rewrite <- E3 in HF.
    destruct f as [|f].
    + destruct K2 as [|b K3]; [exfalso; cbn in HF; lia|]. cbn [app].
      apply (READ (S b :: K3) 4); [|reflexivity|cbn [ds]; lia|exact (AK_end0 K3 b E2 HF)|exact (st_end0 K3 b)|right; reflexivity].
      intros k (S1 & S2 & S3 & S4 & S5). cbn [settled Nat.even]. repeat split; first [exact S5|lia|discriminate].
    + assert (f = 0) by lia. subst f.
      apply (READ K2 2); [|reflexivity|lia|exact (AK_end1 K2 0 E2)|exact (st_end1 K2 0)|left; reflexivity].
      intros k (S1 & S2 & S3). repeat split; [lia|lia|exact S3].
Qed.
Lemma alt_parse : forall n K1, length K1 <= n -> alt true K1 ->
  exists Hd W, rev K1 = Hd ++ dg W /\ length Hd <= 1 /\ length Hd + 2 * length W = length K1.
Proof.
  induction n as [|n IH]; intros K1 Hn HA.
  - destruct K1; [|cbn in Hn; lia]. exists (@nil nat), (@nil ps). cbn. repeat split; lia.
  - destruct K1 as [|b [|a K2]].
    + exists (@nil nat), (@nil ps). cbn. repeat split; lia.
    + exists [b], (@nil ps). cbn. repeat split; lia.
    + cbn [alt negb] in HA. destruct HA as (Hb & Ha & HA).
      destruct (IH K2 ltac:(cbn in Hn; lia) HA) as (Hd & W & E & L1 & L2).
      assert (HX : exists x, pdig x = [a; b])
        by (destruct a as [|[|a]]; destruct b as [|[|[|b]]]; try lia;
            [exists pC|exists pD|exists pDp|exists pA|exists pB|exists pBp]; reflexivity).
      destruct HX as [x Hx]. exists Hd, (W ++ [x]).
      split; [cbn [rev]; rewrite E, dg_app; cbn [dg]; rewrite Hx, app_nil_r, <- !app_assoc; reflexivity|].
      split; [exact L1|]. rewrite length_app. cbn [length]. lia.
Qed.
Lemma PF_form D : PF D -> exists Hd W, D = Hd ++ dg W ++ [0] /\ length Hd <= 1 /\ length Hd + 2 * length W + 1 = length D.
Proof.
  intros (K1 & E & HA). destruct (alt_parse (length K1) K1 (le_n _) HA) as (Hd & W & E2 & L1 & L2).
  assert (HL : length D = S (length K1)) by (rewrite <- (length_rev D), E; reflexivity).
  exists Hd, W. apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. cbn [rev] in E. rewrite E2 in E.
  split; [rewrite E, <- app_assoc; reflexivity|]. split; [exact L1|lia].
Qed.
Lemma stD_pair x s t : stD (s, t) (pdig x) = (4 * s + 3 - edg x, 4 * t + edg x)%Z.
Proof. destruct x; cbn [pdig stD edg]; unfold step; cbn [fst snd]; f_equal; lia. Qed.
Lemma stD_dg W : forall s t,
  (4 * snd (stD (s, t) (dg W)) = 4 * 4 ^ Z.of_nat (length W) * t + Ew W /\
   4 * fst (stD (s, t) (dg W)) = 4 * 4 ^ Z.of_nat (length W) * s + 4 * 4 ^ Z.of_nat (length W) - 4 - Ew W)%Z.
Proof.
  induction W as [|x v IH]; intros s t.
  - cbn [dg stD length Ew fst snd]. change (4 ^ Z.of_nat 0)%Z with 1%Z. lia.
  - cbn [dg]. rewrite stD_app, stD_pair. destruct (IH (4 * s + 3 - edg x) (4 * t + edg x))%Z as [A B].
    cbn [length Ew]. rewrite !p4S. split; lia.
Qed.
End lin3e90_run.

Module lin3e90_pair.
Import lin3s7_blk Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e17_any lin3e82_word lin3e88_dec lin3e88_law
 lin3e90_dig lin3e90_inv lin3e90_run List ListNotations.
Local Open Scope nat_scope.
Inductive tch (D0 : list nat) : list nat -> list nat -> nat -> Prop :=
| tch0 D : tch D0 D D 0
| tchS D D1 D2 j : dsc (rev D0) D = DTurn (D0 ++ D1) -> length D1 = length D -> tch D0 D1 D2 j -> tch D0 D D2 (S j).
(* Every turn takes 3 off the digit sum. Return the final stack directly,
   with the value and length of the original digits. *)
Theorem preT D0 : Forall (fun d => d <= 1) D0 -> forall D, Inv D -> D <> [] ->
  exists j D' K, tch D0 D D' j /\ D' <> [] /\ dsc [] (D0 ++ D') = DEnd (K ++ rev D0) /\
    AK K /\ st K = fin D /\ length K = length D /\ ds K <= ds D /\ (forall k, tame k D -> settled (k + 2) 0 K).
Proof.
  intros H0 D. remember (ds D) as m eqn:Hm. revert D Hm. induction m as [m IH] using lt_wf_ind. intros D -> HI Hne.
  pose proof (scan (rev D0) D [] (conj I HI)) as HS.
  cbn [app rev st length ds] in HS. fold (fin D) in HS.
  destruct (dsc (rev D0) D) as [Dt|Ke|] eqn:ES; [| |contradiction].
  - destruct HS as (D1 & E & I1 & V & L & Drop & T1). rewrite rev_involutive in E. subst Dt.
    assert (N:D1<>[]) by (intros ->;destruct D;[contradiction|discriminate]).
    destruct (IH (ds D1) ltac:(lia) D1 eq_refl I1 N) as (j & D' & K & T & NE & EndK & OK & F & LK & C & SK).
    exists (S j),D',K. split;[econstructor;eassumption|]. rewrite <-V.
    repeat (split; [assumption || lia|]). intros k Tk. exact (SK k (T1 k Tk I I)).
  - destruct HS as (K & -> & OK & F & L & C & SK).
    exists 0,D,K. rewrite (dsc_push D0 H0 [] D),app_nil_r,ES.
    split;[constructor|]. repeat (split; [assumption || reflexivity || lia|]). intros k Tk. exact (proj2 (SK k Tk I I)).
Qed.
Lemma dturn_sound D D' T : dsc [] D = DTurn D' -> roundT (enc (2 :: D)) T = Some (enc (2 :: D'), T, 0).
Proof.
  intro H. pose proof (dsc_sw D []) as HS. rewrite H in HS. destruct HS as (K1 & W & E1 & E2).
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbv [roundT rest]. change (stkL []) with [3] in E1. rewrite E1, E2. reflexivity.
Qed.
Lemma tch_P D0 T : Forall (fun x => x <= 1) D0 -> forall D D' j, tch D0 D D' j -> forall l n r,
  cfgR l n (enc (2 :: D0 ++ D)) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ D')) (tc T *> r).
Proof.
  intros H0 D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros l n r; [apply evstep_refl|].
  assert (E' : dsc [] (D0 ++ D) = DTurn (D0 ++ D1)) by (rewrite (dsc_push D0 H0 [] D), app_nil_r; exact E).
  eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r (dturn_sound _ _ T E'))|].
  replace (3 * S j + n) with (3 * j + (3 + n)) by lia. apply IH.
Qed.
Lemma app_split_tail {A} (P : list A) : forall C D E, P ++ D = C ++ E -> length E <= length D -> exists B, D = B ++ E /\ C = P ++ B.
Proof.
  induction P as [|a P IH]; intros C D E H L; [exists C; split; [exact H|reflexivity]|].
  destruct C as [|c C].
  - exfalso. apply (f_equal (@length A)) in H. cbn [app length] in H. rewrite length_app in H. lia.
  - cbn [app] in H. injection H as <- H. destruct (IH C D E H L) as (B & E1 & E2). exists B. split; [exact E1|]. cbn [app]. f_equal. exact E2.
Qed.
Lemma vturn B lo D' : lo <= 2 -> dsc [] (B ++ [lo]) = DTurn D' ->
  exists B' lo', D' = B' ++ [lo'] /\ (lo' <= 2 /\ (lo' = 1 -> lo = 1)) /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', 0).
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|K2|] eqn:EB; [| |discriminate].
  - injection H as <-. exists Dt, lo. split; [reflexivity|]. split; [split; [exact Hl|auto]|]. apply dturn_sound; exact EB.
  - pose proof (dsc_sw B []) as HS. rewrite EB in HS. change (stkL []) with [3] in HS.
    destruct lo as [|[|[|lo]]]; [discriminate|discriminate| |lia].
    cbn [dsc Nat.leb] in H. destruct K2 as [|p K']; [discriminate|]. destruct p as [|p].
    + cbn [Nat.leb] in H. destruct K'; discriminate.
    + cbn [Nat.leb Nat.sub] in H. rewrite Nat.sub_0_r in H. injection H as <-. exists (rev K' ++ [p]), 0.
      split; [rewrite <- app_assoc; reflexivity|]. split; [lia|].
      change (enc (2 :: B)) with (Tp :: T1 :: enc B). cbv [roundT rest]. rewrite HS.
      change (stkL (S p :: K')) with (S (S (S p)) :: stkL K'). cbn [endT tailOf Nat.leb Nat.sub]. rewrite Nat.sub_0_r.
      pose proof (walk_turn K' p [] [] eq_refl) as HW. cbn [enc] in HW. rewrite HW. reflexivity.
Qed.
Lemma tch_V D0 : Forall (fun x => x <= 1) D0 -> forall D D' j, tch D0 D D' j -> forall B lo, D = B ++ [lo; 0] -> lo <= 2 ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ (lo' <= 2 /\ (lo' = 1 -> lo = 1)) /\ forall l n r,
    cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B lo EB Hl.
  - exists B, lo. split; [exact EB|]. split; [split; [exact Hl|auto]|]. intros l n r. apply evstep_refl.
  - subst D. assert (E' : dsc [] (((D0 ++ B) ++ [lo]) ++ [0]) = DTurn (D0 ++ D1)).
    { rewrite <- !app_assoc. cbn [app]. rewrite (dsc_push D0 H0 [] (B ++ [lo; 0])), app_nil_r. exact E. }
    rewrite dsc_app in E'. destruct (dsc [] ((D0 ++ B) ++ [lo])) as [Dv|Kv|] eqn:EV; try discriminate. injection E' as E'.
    destruct (vturn (D0 ++ B) lo Dv Hl EV) as (Bv & lo' & -> & Hl' & HR).
    rewrite <- app_assoc in E'. cbn [app] in E'.
    destruct (app_split_tail D0 Bv D1 [lo'; 0] (eq_sym E') ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & E2).
    subst Bv. destruct (IH B1 lo' E1 (proj1 Hl')) as (B' & lo2 & F1 & F2 & R).
    exists B', lo2. split; [exact F1|]. split; [lia|]. intros l n r.
    eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r HR)|].
    replace (3 * S j + n) with (3 * j + (3 + n)) by lia. apply R.
Qed.
(* After a nonempty scan the top digit is a bit. The first coordinate
   of st then determines it by parity, independently of all the turns. *)
Lemma end_bit K D k R : D <> [] -> dsc K D = DEnd (k :: R) -> k <= 1.
Proof.
  induction D as [|d D _] using rev_ind; [contradiction|].
  intros _ E. rewrite dsc_app in E.
  destruct (dsc K D) as [|S|]; try discriminate.
  cbn [dsc] in E. destruct (Nat.leb_spec d 1); [injection E; lia|].
  destruct S as [|[|p] [|q T]]; try discriminate.
  cbn [Nat.leb] in E. destruct (Nat.leb_spec d 3); [injection E; lia|discriminate].
Qed.
Lemma sweep_end D K : dsc [] D = DEnd K -> sweepE [3] (enc D) = End (stkL K).
Proof. intro H. pose proof (dsc_sw D []) as HS. rewrite H in HS. exact HS. Qed.
(* the end of a V word: the last digit is taken from the stack or it is a 2 which merges *)
Definition Vend (lo l : nat) (Ks Kc : list nat) : Prop := (lo = l /\ Ks = stkL Kc) \/ (lo = 2 /\ l = 0 /\ exists pp K, Kc = 1 :: S pp :: K /\ Ks = stkL (0 :: pp :: K)).
Lemma vend B lo Kf : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ (l <= 1 /\ (l = 1 -> lo = 1)) /\ sweepE [3] (enc B) = End Ks /\ Vend lo l Ks Kc.
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
  pose proof (sweep_end B Kb EB) as HS.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, (stkL Kb). repeat split; try lia; try assumption. left; split; reflexivity.
  - cbn in H. injection H as <-. exists 1, Kb, (stkL Kb). repeat split; try lia; try assumption. left; split; reflexivity.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (stkL (0 :: pp :: K'')). repeat split; try lia; try assumption. right; eauto 6.
Qed.
(* The last digit of an ordinary word determines the low bit left on the stack. *)
Lemma preP_core D0 B x T : Forall (fun d => d <= 1) D0 -> Nat.even x = true -> Inv (B ++ [x]) ->
  exists j K2 D', AK (0 :: K2) /\ st (0 :: K2) = fin (B ++ [x]) /\ length K2 = length B /\ ds K2 <= ds (B ++ [x]) /\
    sweepE [3] (enc (D0 ++ D')) = End (stkL (0 :: K2 ++ rev D0)) /\
    forall l n r, cfgR l n (enc (2 :: D0 ++ B ++ [x])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ D')) (tc T *> r).
Proof.
  intros H0 Hx HI. assert (Hne : B ++ [x] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 H0 (B ++ [x]) HI Hne) as (j & D' & K & Tch & NE & E & A & F & L & C & _).
  rewrite length_app in L. cbn [length] in L. destruct K as [|k K2]; [cbn [length] in L; lia|].
  assert (k = 0).
  { pose proof (end_bit [] (D0++D') k (K2++rev D0) ltac:(intro Z;apply app_eq_nil in Z;tauto) E).
    unfold fin in F. rewrite stD_app in F. apply (f_equal (@fst Z Z)) in F. cbn [stD st step fst] in F.
    apply Nat.even_spec in Hx. destruct Hx as [q Hq]. lia. }
  subst k. exists j,K2,D'. split;[exact A|]. split;[exact F|]. split;[cbn [length] in L;lia|].
  split;[exact C|]. split;[exact (sweep_end _ _ E)|]. exact (tch_P D0 T H0 _ _ _ Tch).
Qed.
Lemma preV_end D0 B lo : Forall (fun x => x <= 1) D0 -> lo <= 2 -> Inv (B ++ [lo; 0]) ->
  exists j l K1c B' lo' Ks, (l <= 1 /\ (l = 1 -> lo = 1)) /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    ds (l :: K1c) <= ds (B ++ [lo; 0]) /\ (forall k, tame k (B ++ [lo; 0]) -> settled (k + 2) 0 (0 :: l :: K1c)) /\ sweepE [3] (enc (D0 ++ B')) = End Ks /\ Vend lo' l Ks (K1c ++ rev D0) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo HI.
  assert (Hne : B ++ [lo; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 H0 (B ++ [lo; 0]) HI Hne) as (j & D' & K & Tch & _ & E & A & F & L & C & SK).
  destruct (tch_V D0 H0 _ _ _ Tch _ _ eq_refl Hlo) as (B' & lo' & -> & Hl' & R).
  rewrite app_assoc in E. destruct (vend _ _ _ (proj1 Hl') E) as (l & Kc & Ks & EK & Hl & HS & HV).
  rewrite length_app in L. cbn [length] in L.
  destruct K as [|k [|k2 K1c]]; [cbn [length] in L; lia|cbn [length] in L; lia|].
  cbn [app] in EK. injection EK as -> -> <-.
  exists j,l,K1c,B',lo',Ks. split;[lia|]. split;[exact A|]. split;[exact F|].
  split;[cbn [length] in L;lia|]. exact (conj C (conj SK (conj HS (conj HV R)))).
Qed.
Lemma wt Kc p R Dr (T : tailT) (c : nat) : R = enc Dr ->
  omap3 (walk (stkL Kc) (repeat Tp p ++ T1 :: R)) T c = Some (enc (2 :: rev Kc ++ p :: Dr), T, c).
Proof. intro E. rewrite (walk_turn Kc p R Dr E). reflexivity. Qed.
Definition vdg (l g : nat) : list nat := match g with 1 => [l + 2] | 2 => [l + 5; 0] | _ => [l + 6; 0] end.
Definition vT (g : nat) : tailT := match g with 1 => t1 | _ => tE end.
Definition vc (g : nat) : nat := match g with 1 => 0 | _ => 4 end.
Lemma v2W_walk l g Kc : l <= 1 -> 1 <= g <= 3 ->
  match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end
  = Some (enc (2 :: rev Kc ++ vdg l g), vT g, vc g).
Proof.
  intros Hl Hg. destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [tailOf v2W vdg vT vc Nat.add].
  - exact (wt Kc 2 [] [] t1 0 eq_refl).
  - exact (wt Kc 5 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 6 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 3 [] [] t1 0 eq_refl).
  - exact (wt Kc 6 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 7 [T0] [0] tE 4 eq_refl).
Qed.
Lemma pdig_ab x : exists a b, pdig x = [a; b] /\ a <= 1 /\ b <= 2.
Proof. destruct x; cbn [pdig]; do 2 eexists; (split; [reflexivity|lia]). Qed.
Lemma ds_dg X : ds (dg X) <= 3 * length X.
Proof. induction X as [|x v IH]; [cbn; lia|]. cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb). cbn [app ds length]. lia. Qed.
(* The digits of letters are in place in front of an odd number of digits. *)
Lemma tame_dg X k E : Nat.even (length E) = false -> tame k E -> tame k (dg X ++ E).
Proof.
  intros HE T. induction X as [|x v IH]; [exact T|]. cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb).
  cbn [app tame length]. split; [intros; exact Ha|]. split; [|exact IH].
  rewrite length_app, lin3d14_kappa.dg_len', Nat.add_comm, Nat.even_add_mul_2, HE. discriminate.
Qed.
Lemma AD_dg X : forall s t, (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z -> AD (s, t) (dg X).
Proof.
  induction X as [|x v IH]; intros s t Hs Ht H; [exact I|].
  cbn [Ew length] in H. pose proof (Ew_ub v) as HU.
  set (P := (4 ^ Z.of_nat (S (length v)))%Z) in *.
  assert (HT : (0 <= 4 * t + edg x)%Z) by nia.
  cbn [dg]. apply AD_app. split.
  - destruct x; cbn [pdig AD edg] in *; unfold step, hf; cbn [fst snd Nat.div2 Z.of_nat]; repeat split; lia.
  - rewrite stD_pair. apply IH; [destruct x; cbn [edg]; lia|exact HT|].
    unfold P in H. rewrite p4S in H. lia.
Qed.
Lemma fin_dg0 X : (2 * fst (fin (dg X ++ [0%nat])) = Ew X /\ 2 * snd (fin (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  unfold fin. rewrite stD_app. destruct (stD_dg X 0 0) as [A B]. destruct (stD (0, 0)%Z (dg X)) as [s t].
  cbn [stD fst snd] in *. unfold step. cbn [fst snd]. lia.
Qed.
Lemma Inv_dg0 X : (0 <= Ew X)%Z -> Inv (dg X ++ [0]).
Proof.
  intro H. unfold Inv. apply AD_app. split; [apply AD_dg; lia|].
  destruct (stD_dg X 0 0) as [A B]. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (stD (0, 0)%Z (dg X)) as [s t]. cbn [AD fst snd] in *. split; [change (hf 0) with 0%Z; lia|exact I].
Qed.
Lemma ds_dg0 X : ds (dg X ++ [0]) <= 3 * length X.
Proof. pose proof (ds_dg X). rewrite ds_app. cbn [ds]. lia. Qed.
Lemma walk_Tp K : walk (stkL K) [Tp] = Some (enc (2 :: rev K)).
Proof. rewrite (walk_stkL K [Tp] eq_refl). cbn [tl0]. rewrite app_nil_r. reflexivity. Qed.
Lemma vround_sound B lo D' c : lo <= 2 -> dround (B ++ [lo; 0]) = Some (D', c) ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', c).
Proof.
  intros Hl H. unfold dround in H. change (B ++ [lo; 0]) with (B ++ [lo] ++ [0]) in H. rewrite app_assoc, dsc_app in H.
  destruct (dsc [] (B ++ [lo])) as [Dv|Kv|] eqn:EV; [| |discriminate].
  - injection H as <- <-. destruct (vturn B lo Dv Hl EV) as (B' & lo' & -> & [Hl' _] & HR).
    exists B', lo'. split; [rewrite <- app_assoc; reflexivity|]. split; [exact Hl'|exact HR].
  - assert (E : dsc [] (B ++ [lo; 0]) = DEnd (0 :: Kv)).
    { change [lo; 0] with ([lo] ++ [0]). rewrite app_assoc, dsc_app, EV. reflexivity. }
    destruct (vend _ _ _ Hl E) as (l & K & Ks & A & [L _] & HS & V). injection A as ->.
    injection H as <- <-. exists (rev K), (S l).
    split; [cbn [rev]; rewrite <- app_assoc; reflexivity|]. split; [lia|].
    change (enc (2 :: B)) with (Tp :: T1 :: enc B). cbv [roundT rest]. rewrite HS.
    destruct V as [[-> ->]|[-> [-> [pp [R [-> ->]]]]]].
    + destruct l as [|[|l]]; [| |lia]; cbn [tailOf endT]; rewrite walk_Tp; reflexivity.
    + change (stkL (0 :: pp :: R)) with (2 :: S (S pp) :: stkL R). cbn [tailOf endT Nat.leb Nat.eqb].
      change (3 :: S (S (S pp)) :: stkL R) with (stkL (1 :: S pp :: R)). rewrite walk_Tp. reflexivity.
Qed.
(* In the V register the last two digits are carried by the tail.
   In the ordinary register the whole digit list stays on the left. *)
Definition bodyD (v : bool) (B : list nat) lo := if v then B ++ [lo; 0] else B.
Definition tipD (v : bool) T lo := if v then tailOf lo else T.
Lemma body_round v T Hd B lo D' c : T = tE \/ T = t1 -> lo <= 2 ->
  length D' = length (bodyD v B lo) ->
  dround (Hd ++ bodyD v B lo) = Some (Hd ++ D', c) ->
  exists B' lo', D' = bodyD v B' lo' /\ lo' <= 2 /\
    roundT (enc (2 :: Hd ++ B)) (tipD v T lo) = Some (enc (2 :: Hd ++ B'), tipD v T lo', c).
Proof.
  destruct v; cbn [bodyD tipD]; intros HT Hl L E.
  - rewrite app_assoc in E.
    destruct (vround_sound (Hd ++ B) lo _ c Hl E) as (Bv & lo' & A & H & R).
    destruct (app_split_tail Hd Bv D' [lo'; 0] A ltac:(rewrite L, length_app; cbn [length]; lia))
      as (B' & -> & ->). exists B', lo'. auto.
  - exists D', lo. split; [reflexivity|]. split; [exact Hl|]. apply dround_sound; assumption.
Qed.
Theorem gnorm v T Hd : T = tE \/ T = t1 -> Forall (fun x => x <= 1) Hd ->
  forall m B lo, lo <= 2 -> within m (bodyD v B lo) -> Inv (bodyD v B lo) ->
  (2 * (Z.of_nat m + 1) <= fs (bodyD v B lo))%Z ->
  exists k c B' lo', 1 <= k <= m + 1 /\ c <= 4 * k /\
    PF (bodyD v B' lo') /\ Inv (bodyD v B' lo') /\ length (bodyD v B' lo') = length (bodyD v B lo) /\
    (2 * fs (bodyD v B' lo') = 2 * fs (bodyD v B lo) - Z.of_nat c)%Z /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->+
                  cfgR l (3 * k + n) (enc (2 :: Hd ++ B')) (tc (tipD v T lo') *> r).
Proof.
  intros HT HH m. induction m as [m IH] using lt_wf_ind. intros B lo Hl Hm HI HF.
  destruct (round_safe Hd _ HH HI ltac:(lia)) as (D1 & c1 & E1 & E2 & E3 & E4 & E5 & E6).
  destruct (body_round v T Hd B lo _ _ HT Hl E4 E1) as (B1 & lo1 & -> & Hl1 & HR).
  destruct (E5 m Hm) as [Done|[Hm1 Rest]].
  - exists 1, c1, B1, lo1. repeat split; try assumption; try lia.
    intros l n r. exact (roundT_sound _ _ _ _ _ l n r HR).
  - destruct (IH (m - 1) ltac:(lia) B1 lo1 Hl1 Rest E2 ltac:(lia))
      as (k & c & B' & lo' & Hk & Hc & P1 & P2 & P3 & P4 & R).
    exists (S k), (c1 + c), B', lo'. repeat split; try assumption; try lia.
    intros l n r. rewrite lin3b1_jump.zeros_add.
    eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l n _ HR)|].
    replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R.
Qed.
Lemma plo_le y : plo y <= 2. Proof. destruct y; cbn; lia. Qed.
Lemma regV_form X : X <> [] ->
  exists B lo, dg X ++ [0] = B ++ [lo; 0] /\ lo <= 2 /\ S (length B) = 2 * length X /\ (forall Hd, regV Hd X = enc (2 :: Hd ++ B)) /\ vtail X = tailOf lo.
Proof.
  intro HX. destruct (snoc_ex X HX) as (u & y & ->). exists (dg u ++ [phi_ y]), (plo y). unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc, dg_snoc, !length_app, lin3d14_kappa.dg_len'.
  split; [rewrite <- !app_assoc; reflexivity|]. split; [apply plo_le|]. split; [cbn [length]; lia|]. split; reflexivity.
Qed.
Lemma body_word v T Hd B lo W : W <> [] -> bodyD v B lo = dg W ++ [0] ->
  enc (2 :: Hd ++ B) = rin v Hd W /\ tipD v T lo = tin v T W.
Proof.
  intros NE E. destruct v; cbn [bodyD tipD rin tin] in *.
  - destruct (regV_form W NE) as (B' & lo' & ED & _ & _ & EV & ET). rewrite ED in E.
    change (B ++ [lo] ++ [0] = B' ++ [lo'] ++ [0]) in E. rewrite !app_assoc in E.
    apply app_inv_tail in E. apply app_inj_tail in E as [-> ->]. split; symmetry; auto.
  - subst B. split; reflexivity.
Qed.
Theorem finish_body v T Hd B lo m q : T = tE \/ T = t1 -> hok Hd = true -> lo <= 2 ->
  Inv (bodyD v B lo) -> within m (bodyD v B lo) -> length (bodyD v B lo) = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) <= 2 * fs (bodyD v B lo))%Z ->
  exists Z k c, okG Z /\ length Z = q /\
    (Ew Z = 2 * fs (bodyD v B lo) - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->*
                  cfgR l (3 * k + n) (rin v Hd Z) (tc (tin v T Z) *> r).
Proof.
  intros HT HH Hl HI Hm HL Hq HF.
  destruct (gnorm v T Hd HT (hok_le Hd HH) m B lo Hl Hm HI ltac:(lia))
    as (k1 & c1 & B' & lo' & Hk & Hc & P1 & P2 & P3 & P4 & R).
  destruct (PF_form _ P1) as (Hd2 & W & EW & L1 & L2).
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]).
  subst Hd2. cbn [app length] in EW, L2. rewrite EW in P4.
  assert (LW : length W = q) by lia.
  assert (NE : W <> []) by (intros ->; cbn in LW; lia).
  destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  destruct (norm_run v T Hd W HH ltac:(destruct v; assumption) NE ltac:(lia))
    as (Z & k & c & A1 & A3 & A4 & A5 & A6 & R2).
  exists Z, (k1 + k), (c1 + c). split; [exact A1|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (body_word v T Hd B' lo' W NE EW) as [Body Tail]. rewrite Body, Tail.
  replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. apply R2.
Qed.
Theorem finish T Hd Dn m q : T = tE \/ T = t1 -> hok Hd = true -> Inv Dn -> within m Dn -> length Dn = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) <= 2 * fs Dn)%Z ->
  exists Z k c, okG Z /\ length Z = q /\ (Ew Z = 2 * fs Dn - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc T *> r).
Proof.
  intros HT HH HI HM L Q F. exact (finish_body false T Hd Dn 0 m q HT HH (Nat.le_0_l _) HI HM L Q F).
Qed.
Ltac hfs := change (hf 0) with 0%Z in *; change (hf 1) with 0%Z in *; change (hf 2) with 1%Z in *; change (hf 3) with 1%Z in *; change (hf 7) with 3%Z in *; change (hf 8) with 4%Z in *.
(* The digits F behind the stack K after a contact: Inv and the sums, from the stack K0 which stays; K is K0 or one digit on K0. *)
Ltac dig K0 K F := rewrite <- ?app_assoc; cbn [app AK st] in *; let E := fresh in destruct (st K0) as [s t] eqn:E; unfold step in *; cbn [fst snd] in *;
  let I1 := fresh in let I2 := fresh in destruct (J_unzip K F) as [I1 I2];
  [split; [cbn [AK]; rewrite ?E; cbn [fst]; hfs; first [tauto|split; [lia|tauto]]|cbn [st]; rewrite E; cbn [AD]; unfold step; cbn [fst snd]; hfs; repeat split; lia]|];
  split; [exact I1|]; unfold fs; rewrite I2; cbn [st]; rewrite E; cbn [stD]; unfold step; cbn [fst snd]; first [lia|f_equal; lia].
(* The bound m of gnorm for a register on q letters after any contact in the proof: it is back in form after at most m + 1 = 3 q + 8 passes. *)
Definition passes (q : nat) : nat := 3 * q + 7.
Ltac count := apply within_len; unfold passes; rewrite ?ds_app, ?ds_rev, ?length_app, ?length_rev, ?lin3d14_kappa.dg_len' in *; cbn [ds length] in *; lia.
End lin3e90_pair.

Module lin3e90_mark.
Import lin3s7_blk Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e17_any lin3e82_word lin3e90_dig lin3e90_inv
 lin3e90_pair List ListNotations.
Local Open Scope nat_scope.
Lemma Eh_k Hd X Z a : length Z = a + length X -> (Eh Hd Z - 4 ^ Z.of_nat a * Eh Hd X = Ew Z - 4 ^ Z.of_nat a * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, !Nat2Z.inj_succ, Nat2Z.inj_add, !Z.pow_succ_r, Z.pow_add_r by lia. ring. Qed.
(* A contact that keeps the head digits: the new word has e digits more and the value V, less the c <= M blanks which the register uses behind the object. *)
Definition Kept v T v' T' Hd X (obj : side -> side) e V M := exists Z k c, okG Z /\ length Z = e + length X /\ (Eh Hd Z + Z.of_nat c = V)%Z /\ c <= M /\
  forall l n r, cfgR l n (rin v Hd X) (tc (tin v T X) *> obj ([S0]^^c *> r)) -[tm]->* cfgR l (3 * k + n) (rin v' Hd Z) (tc (tin v' T' Z) *> r).
(* It is enough to know the digits D which the contact leaves behind the head; a is the number of blanks used until then. *)
Theorem kept v T v' T' Hd X obj B lo m e a j V M : let D := bodyD v' B lo in T' = tE \/ T' = t1 -> hok Hd = true -> lo <= 2 -> 1 <= e + length X ->
  Inv D -> (V = 4 ^ Z.of_nat e * Eh Hd X - 4 ^ Z.of_nat e * Ew X + 2 * fs D + Z.of_nat a)%Z -> within m D -> length D = 2 * (e + length X) + 1 ->
  (4 * (Z.of_nat m + 1) <= 2 * fs D)%Z -> a + 4 * (m + 1) + 12 * (e + length X) <= M ->
  (forall l n r, cfgR l n (rin v Hd X) (tc (tin v T X) *> obj ([S0]^^a *> r)) -[tm]->* cfgR l (3 * j + n) (enc (2 :: Hd ++ B)) (tc (tipD v' T' lo) *> r)) ->
  Kept v T v' T' Hd X obj e V M.
Proof.
  intros D HT HH Hlo LX HI HV Hm HL HR HM Run.
  destruct (finish_body v' T' Hd B lo m (e + length X) HT HH Hlo HI Hm HL LX HR) as (Z & k & c & A1 & A3 & A4 & A5 & R).
  pose proof (Eh_k Hd X Z e A3). exists Z, (k + j), (a + c). repeat (split; [first [assumption|unfold D in *; lia]|]).
  intros l n r. rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply Run|].
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply R.
Qed.
Lemma preP_law Hd X T : hok Hd = true -> (0 <= Ew X)%Z ->
  exists j K2 D',
    AK (0 :: K2) /\ (2 * fst (st (0%nat :: K2)) = Ew X)%Z /\ (2 * snd (st (0%nat :: K2)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K2 = 2 * length X /\ ds K2 <= 3 * length X /\
    sweepE [3] (enc (Hd ++ D')) = End (stkL (0 :: K2 ++ rev Hd)) /\
    forall l n r, cfgR l n (regP Hd X) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: Hd ++ D')) (tc T *> r).
Proof.
  intros HH HE. destruct (preP_core Hd (dg X) 0 T (hok_le Hd HH) eq_refl (Inv_dg0 X HE)) as (j & K2 & D' & A1 & A2 & A3 & A4 & A5 & R).
  destruct (fin_dg0 X) as [F1 F2]. rewrite <- A2 in F1, F2. rewrite lin3d14_kappa.dg_len' in A3. pose proof (ds_dg0 X). exists j, K2, D'. repeat (split; [assumption || lia|]). exact R.
Qed.
Lemma vend_m lo l Ks Kc g : l <= 1 -> Vend lo l Ks Kc ->
  mend Ks (tailOf lo) g = match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end.
Proof. intros Hl [[-> ->]|(-> & -> & pp & K & -> & ->)]; [destruct l as [|[|l]]; [| |lia]|]; reflexivity. Qed.
Lemma preV_core D0 B lo g : Forall (fun x => x <= 1) D0 -> lo <= 2 -> 1 <= g <= 3 -> Inv (B ++ [lo; 0]) ->
  exists j l K1c B' lo', (l <= 1 /\ (l = 1 -> lo = 1)) /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    ds (l :: K1c) <= ds (B ++ [lo; 0]) /\
    mcontact (enc (2 :: D0 ++ B')) (tailOf lo') g = Some (enc (2 :: D0 ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo Hg HI. destruct (preV_end D0 B lo H0 Hlo HI) as (j & l & K1c & B' & lo' & Ks & A2 & A3 & A4 & A5 & A6 & _ & HS & HV & R).
  exists j, l, K1c, B', lo'. repeat (split; [assumption|]). split; [|exact R].
  change (enc (2 :: D0 ++ B')) with (Tp :: T1 :: enc (D0 ++ B')). cbn [mcontact].
  rewrite HS, (vend_m _ _ _ _ g (proj1 A2) HV), (v2W_walk l g _ (proj1 A2) Hg), rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
Qed.
(* The digits F behind a register that stays as it is *)
Lemma digits_app A F : Inv A -> AD (fin A) F -> Inv (A ++ F) /\ fs (A ++ F) = fst (stD (fin A) F).
Proof. intros HA HF. unfold Inv, fs, fin in *. rewrite stD_app. split; [apply AD_app; split; assumption|reflexivity]. Qed.
Theorem marker_tE_g3_law Hd X : hok Hd = true -> (4 * Z.of_nat (length X) + 8 <= Ew X)%Z ->
  Kept false tE false tE Hd X (fun r => [S0]^^3 *> mk6 *> r) 1 (4 * (Eh Hd X - 3) + 4) (16 * length X + 24).
Proof.
  intros HH HE. destruct (fin_dg0 X) as [F1 F2]. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (digits_app (dg X ++ [0]) [3; 0] (Inv_dg0 X ltac:(lia))) as (I1 & I2); [cbn [AD]; unfold step, hf; cbn [fst snd Nat.div2]; repeat split; lia|].
  rewrite <- app_assoc in I1, I2. cbn [app stD] in I1, I2. unfold step in I2. cbn [fst snd] in I2.
  apply (kept false tE false tE Hd X _ (dg X ++ [0; 3; 0]) 0 (length X + 2) 1 0 0); cbn [bodyD]; try assumption; try lia; [left; reflexivity| | |].
  - apply within_tame; [|pose proof (ds_dg X); rewrite ds_app; cbn [ds]; lia]. intro k. apply tame_dg; [reflexivity|]. repeat split; intros; first [discriminate|lia].
  - rewrite length_app, lin3d14_kappa.dg_len'. cbn [length]. lia.
  - intros l n r. cbn [rin tin tipD]. rewrite (mark_ident (regP Hd X) tE 3 (dt 3 ++ [T0]) tE l n _ eq_refl).
    unfold regP. change (dt 3 ++ [T0]) with (enc [3; 0]). rewrite <- enc_app. cbn [app]. rewrite <- !app_assoc. apply evstep_refl.
Qed.
End lin3e90_mark.

Module lin3e90_endw.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e17_any lin3e82_word lin3e86_obj lin3e90_dig lin3e90_inv lin3e90_pair
 lin3e90_mark.
Local Open Scope nat_scope.
Lemma vend_s lo l Ks Kc L R : Vend lo l Ks Kc -> CBr L Ks [] (tc (tailOf lo) *> R) -[tm]->* CBr L (stkL Kc) [] (tc (tailOf l) *> R).
Proof.
  intros [[-> ->]|(-> & -> & pp & K & -> & ->)]; [apply evstep_refl|]. change (tc (tailOf 2) *> R) with ([S0;S0] *> (tc (tailOf 0) *> R)).
  change (stkL (0 :: pp :: K)) with (2 :: (2 + pp) :: stkL K). apply st_merge_end.
Qed.
Lemma walk_push Dg Kc p R Dr : R = enc Dr ->
  walk (map (fun x => 2 + x) Dg ++ stkL Kc) (repeat Tp p ++ T1 :: R) = Some (enc (2 :: rev Kc ++ rev Dg ++ p :: Dr)).
Proof.
  intro E. replace (map (fun x => 2 + x) Dg ++ stkL Kc) with (stkL (Dg ++ Kc)) by (unfold stkL; rewrite map_app, app_assoc; reflexivity).
  rewrite (walk_turn (Dg ++ Kc) p R Dr E), rev_app_distr, <- app_assoc. reflexivity.
Qed.
(* The digits pushed by the end word come back above the stack. *)
Lemma push_run Dg Kc p Dr l m r :
  CHr (base l m) (map (fun x => 2 + x) Dg ++ stkL Kc) (repeat Tp p ++ T1 :: enc Dr) r -[tm]->*
  cfgR l m (enc (2 :: rev Kc ++ rev Dg ++ p :: Dr)) r.
Proof. exact (walk_soundr _ _ _ (base l m) r (walk_push Dg Kc p _ Dr eq_refl) (rep_sPO p _)). Qed.
(* With 2d blanks before either end word, d = 1 increments the first
   stack digit and d = 0 leaves the stack unchanged. *)
Definition gap_tail d (K : list nat) :=
  match d, K with 1, b :: K' => S b :: K' | _, _ => K end.
Lemma even_gap d K L l R : d <= 1 -> (d = 1 -> K <> []) ->
  CBr l (stkL (0 :: K ++ L)) [] (tc t1 *> [S0]^^(2 * d) *> R) -[tm]->* CBr l (stkL (d :: gap_tail d K ++ L)) [] (tc t1 *> R).
Proof.
  intros H NE. destruct d as [|[|d]]; [apply evstep_refl| |lia]. destruct K; [contradiction (NE eq_refl eq_refl)|apply st_merge1].
Qed.
(* The contact of an object behind 2d blanks: Dg are the digits pushed on the stack, p and Dr the digits in front of them, beh the tape left behind.
   With them the contact alone, run for any stack, gives the new digits of the register. *)
Lemma even_touch d K Hd D (obj beh : side -> side) Dg p Dr : d <= 1 -> (d = 1 -> K <> []) -> sweepE [3] (enc (Hd ++ D)) = End (stkL (0 :: K ++ rev Hd)) ->
  (forall L l r, CBr l (stkL (d :: L)) [] (tc t1 *> obj r) -[tm]->* CHr l (map (fun x => 2 + x) Dg ++ stkL L) (repeat Tp p ++ T1 :: enc Dr) (beh r)) ->
  forall l n r, cfgR l n (enc (2 :: Hd ++ D)) (tc t1 *> [S0]^^(2 * d) *> obj r) -[tm]->+
    cfgR l (3 + n) (enc (2 :: Hd ++ rev (gap_tail d K) ++ rev Dg ++ p :: Dr)) (beh r).
Proof.
  intros G NE ES Contact l n r. apply (touch_walk _ _ _ _ _ _ ES). eapply evstep_trans; [exact (even_gap d K _ _ _ G NE)|].
  eapply evstep_trans; [apply Contact|]. eapply evstep_trans; [exact (push_run Dg (gap_tail d K ++ rev Hd) p Dr _ _ _)|].
  rewrite rev_app_distr, rev_involutive, <- !app_assoc. apply evstep_refl.
Qed.
(* The marker behind an odd gap *)
Lemma down_odd d K : d <= 1 -> (d = 1 -> K <> []) -> AK (0 :: K) -> (4 * Z.of_nat d <= fst (st (0%nat :: K)))%Z -> (3 <= snd (st (0%nat :: K)) + 2 * Z.of_nat d)%Z ->
  Inv (rev (gap_tail d K) ++ [2 + d; 0; 0]) /\ fs (rev (gap_tail d K) ++ [2 + d; 0; 0]) = (4 * fst (st (0%nat :: K)) + 10 - 4 * Z.of_nat d)%Z.
Proof.
  intros G NE HA H1 H2. destruct d as [|[|d]]; [| |lia]; cbn [gap_tail Nat.add]; [dig K K [2; 0; 0]|].
  destruct K as [|b K]; [contradiction (NE eq_refl eq_refl)|]. pose proof (hf_spec b). pose proof (hf_spec (S b)). dig K (S b :: K) [3; 0; 0].
Qed.
Theorem marker_t1_odd d Hd X : d <= 1 -> hok Hd = true -> (Ew X + 8 <= 4 * 4 ^ Z.of_nat (length X) + 8 * Z.of_nat d)%Z -> (8 * Z.of_nat (length X) + 1 + 2 * Z.of_nat d <= Ew X)%Z ->
  Kept false t1 false t1 Hd X (fun r => [S0]^^(2 * d + 1) *> mk6 *> r) 1 (4 * (Eh Hd X - 1 - 2 * Z.of_nat d) + 28) (32 * length X + 28).
Proof.
  intros G HH HU HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K & D & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HX. rewrite p4S in HX.
  assert (LX : 1 <= length X) by (destruct X; cbn [Ew length] in *; lia). assert (NE : K <> []) by (intros ->; cbn [length] in B4; lia).
  destruct (down_odd d K G (fun _ => NE) B1 ltac:(lia) ltac:(lia)) as (I1 & I2).
  assert (L : length (gap_tail d K) = length K /\ ds (gap_tail d K) <= S (ds K)) by (destruct d as [|[|d]]; [| |lia]; destruct K; cbn [gap_tail length ds]; lia).
  apply (kept false t1 false t1 Hd X _ (rev (gap_tail d K) ++ [2 + d; 0; 0]) 0 (5 * length X + 2) 1 4 (1 + j)); cbn [bodyD]; try assumption; try lia; [right; reflexivity|count| |].
  - rewrite length_app, length_rev. cbn [length]. lia.
  - intros l n r. rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply R1|]. apply progress_evstep. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia.
    exact (even_touch d K Hd D (fun r => [S0]^^1 *> mk6 *> [S0]^^4 *> r) (Str_app (tc t1)) [] (2 + d) [0; 0] G (fun _ => NE) B6 (fun L l r => t1_mark d l _ r G) l _ r).
Qed.
Lemma preVO_law Hd X : hok Hd = true -> X <> [] -> (0 <= Ew X)%Z ->
  exists j l K1c B' lo' Ks, l <= 1 /\
    AK (0 :: l :: K1c) /\ (2 * fst (st (0%nat :: l :: K1c)) = Ew X)%Z /\
    (2 * snd (st (0%nat :: l :: K1c)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K1c + 1 = 2 * length X /\ ds (l :: K1c) <= 3 * length X /\ (forall k, settled (k + 2) 0 (0 :: l :: K1c)) /\
    sweepE [3] (enc (Hd ++ B')) = End Ks /\
    Vend lo' l Ks (K1c ++ rev Hd) /\
    forall l0 n r, cfgR l0 n (regV Hd X) (tc (vtail X) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: Hd ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros HH HX HE. destruct (regV_form X HX) as (B & lo & ED & Hlo & LB & EV & ET). pose proof (Inv_dg0 X HE) as S1. pose proof (ds_dg0 X) as S2.
  assert (S3 : forall k, tame k (dg X ++ [0])) by (intro k; apply tame_dg; [reflexivity|repeat split; intros; lia]).
  destruct (fin_dg0 X) as [F1 F2]. rewrite ED in S1, S2, S3, F1, F2.
  destruct (preV_end Hd B lo (hok_le Hd HH) Hlo S1) as (j & l & K1c & B' & lo' & Ks & [Hl _] & A1 & A2 & A3 & A4 & A5 & HS & HV & R). rewrite <- A2 in F1, F2.
  exists j, l, K1c, B', lo', Ks. rewrite EV, ET. repeat (split; [first [assumption|lia|exact (fun k => A5 k (S3 k))]|]). exact R.
Qed.
End lin3e90_endw.

Module lin3e90_v1.
Import lin3k_phi lin3e17_any lin3e82_word lin3e90_inv lin3e90_run lin3e90_pair List ListNotations.
Local Open Scope nat_scope.
Lemma st_string X s t : (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z ->
  AD (s, t) (dg X ++ [0]) /\ (2 * fst (stD (s, t) (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z /\
  (2 * snd (stD (s, t) (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * s + 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  intros Hs Ht H. destruct (stD_dg X s t) as [A B]. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite stD_app. split; [apply AD_app; split; [apply AD_dg; assumption|]|].
  - destruct (stD (s, t) (dg X)) as [s' t']. cbn [AD fst snd] in *. change (hf 0) with 0%Z. split; [nia|exact I].
  - destruct (stD (s, t) (dg X)) as [s' t']. cbn [stD fst snd] in *. unfold step. cbn [fst snd]. lia.
Qed.
(* The register with its head: a digit h moves h or 1 - h scales from one sum to the other. *)
Lemma head_string Hd X : hok Hd = true -> (0 <= Ew X)%Z ->
  Inv (Hd ++ dg X ++ [0]) /\ ds (Hd ++ dg X ++ [0]) <= 3 * length X + length Hd /\
  (2 * fst (fin (Hd ++ dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat (length Hd) - hv Hd) + Ew X)%Z /\
  (2 * snd (fin (Hd ++ dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * hv Hd + 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  intros HH HE. pose proof (ds_dg0 X) as HP. destruct (fin_dg0 X) as [F1 F2].
  destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [app length hv].
  - split; [exact (Inv_dg0 X HE)|]. split; [lia|]. split; lia.
  - destruct (st_string X 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
    unfold Inv, fin. cbn [AD stD ds]. change (step (0, 0)%Z 0) with (0, 1)%Z. change (hf 0) with 0%Z. cbn [fst].
    split; [split; [lia|exact A]|]. split; [lia|]. split; lia.
  - destruct (st_string X 1 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
    unfold Inv, fin. cbn [AD stD ds]. change (step (0, 0)%Z 1) with (1, 0)%Z. change (hf 1) with 0%Z. cbn [fst].
    split; [split; [lia|exact A]|]. split; [lia|]. split; lia.
Qed.
Lemma dn_v1 l K1c : AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z ->
  Inv (rev K1c ++ [l + 2]) /\ (2 * fs (rev K1c ++ [(l + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 3)%Z.
Proof. intros HA H1. pose proof (hf_spec (l + 2)). dig K1c K1c [l + 2]. Qed.
End lin3e90_v1.

Module lin3e90_endd.
Local Open Scope nat_scope.
Ltac h01 h := destruct h as [|[|h]]; [| |lia]; [change (Z.of_nat 0) with 0%Z in *|change (Z.of_nat 1) with 1%Z in *].
(* the three heads, with their numbers *)
Ltac heads3 Hd HH := destruct (lin3e82_word.hok_cases Hd HH) as [->|[->| ->]]; cbn [length lin3e82_word.hv app] in *;
  change (Z.of_nat 0) with 0%Z in *; change (Z.of_nat 1) with 1%Z in *.
End lin3e90_endd.

Module lin3e93_hd0.
Import lin3s7_blk Individual62 lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e17_any lin3e82_word lin3e88_norm lin3e88_law lin3e90_inv
 lin3e90_run lin3e90_pair lin3e90_endd List ListNotations.
Local Open Scope nat_scope.
(* The number of rounds after which a word has read 4 m blanks and has no mark B' left. *)
Fixpoint seek (f m : nat) (w : list ps) : nat :=
  match f with O => 0 | S f' => let '(x, _, e) := rnd w in
    if e then match m with O => 0 | S m' => S (seek f' m' x) end else S (seek f' m x) end.
Definition reads (m : nat) (w : list ps) : nat := seek (S (2 * m + N.to_nat (nfrz w))) m w.
Lemma seek_reads f : forall m w, 2 * m + N.to_nat (nfrz w) < f -> readW (seek f m w) w = 4 * m /\ ~ In pBp (itw (seek f m w) w).
Proof.
  induction f as [|f IH]; intros m w F; [lia|]. cbn [seek].
  destruct (rnd w) as [[x c] e] eqn:E. assert (X : rw w = x) by (unfold rw; rewrite E; reflexivity).
  destruct (rnd_law _ _ _ _ E) as (_ & _ & [(-> & Hb & _)|(-> & HF & _)]).
  - destruct m as [|m]; [split; [reflexivity|exact Hb]|]. pose proof (nfrz_rw w) as H. rewrite X in H.
    destruct (IH m x ltac:(lia)) as (C & B). cbn [readW itw]. rewrite E, X. cbn [snd]. split; [lia|exact B].
  - destruct (IH m x ltac:(lia)) as (C & B). cbn [readW itw]. rewrite E, X. split; assumption.
Qed.
Theorem jump_any v T Hd m w : Forall (fun d => d <= 1) Hd -> inOK v T w -> w <> [] ->
  (4 * Z.of_nat m <= Ew w)%Z ->
  exists k, (Ew (itw k w) = Ew w - 4 * Z.of_nat m)%Z /\ length (itw k w) = length w /\
    ~ In pBp (itw k w) /\ (okG w -> okG (itw k w)) /\
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(4 * m) *> r) -[tm]->*
      cfgR l (3 * k + n) (rin v Hd (itw k w)) (tc (tin v T (itw k w)) *> r).
Proof.
  intros HH HI NE HE. destruct (seek_reads _ m w (Nat.lt_succ_diag_r _)) as (Hk & B). set (k := seek _ m w) in *.
  destruct (runs_word k w false NE (carries k w false ltac:(cbn [b2z]; lia))) as (c & _ & HC & E & R).
  destruct c; [discriminate (HC eq_refl)|]. cbn [b2z hdc] in E, R.
  exists k. split; [lia|]. split; [apply itw_length|]. split; [exact B|]. split; [apply okG_itw|].
  rewrite <- Hk. exact (R v T Hd HH HI ltac:(discriminate)).
Qed.
Theorem tailnorm v T h W : h <= 1 -> inOK v T W -> W <> [] ->
  (h = 1 -> (0 <= Ew W)%Z) ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ length Z = length W /\
    (Ew Z + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h') = Ew W + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h) - Z.of_nat c)%Z /\
    c <= 4 * S (length W) /\
    forall l n r, cfgR l n (rin v [h] W) (tc (tin v T W) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (rin v [h'] Z) (tc (tin v T Z) *> r).
Proof.
  intros Hh HI NE HE. assert (L : 1 <= length W) by (destruct W; [congruence|cbn [length]; lia]).
  destruct (word_settles v T [h] (h =? 0) W ltac:(constructor; [exact Hh|constructor]) ltac:(intro A; apply Nat.eqb_eq in A; congruence) HI NE) as (c & Z & k & ck & HC & A1 & A3 & A4 & A5 & A6 & R).
  { intro A. apply Nat.eqb_neq in A. apply HE. lia. }
  exists (if c then 1 else h), Z, k, ck. split; [destruct c; lia|]. repeat (split; [assumption|]).
  split; [destruct c; [apply Nat.eqb_eq in HC; [|reflexivity]; subst h|]; cbn [b2z] in A4; lia|]. split; [lia|]. destruct c; exact R.
Qed.
Lemma fs_hd h W : h <= 1 -> (2 * fs ([h] ++ dg W ++ [0])%nat = 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h) + Ew W)%Z.
Proof.
  intro Hh. unfold fs, fin. cbn [app stD]. unfold step. cbn [fst snd].
  destruct (stD_dg W (Z.of_nat h + 2 * 0) (1 - Z.of_nat h + 2 * 0)) as [A A']. rewrite stD_app.
  destruct (stD (Z.of_nat h + 2 * 0, 1 - Z.of_nat h + 2 * 0)%Z (dg W)) as [s' t']. cbn [stD fst snd] in *. unfold step. cbn [fst snd].
  rewrite p4S. h01 h; lia.
Qed.
Theorem finish2c T Dn m q : T = tE \/ T = t1 -> Inv Dn -> within m Dn -> length Dn = 2 * q + 2 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) <= 2 * fs Dn)%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ length Z = q /\
    (Ew Z = 2 * fs Dn - Z.of_nat c - 4 * 4 ^ Z.of_nat q * (1 - Z.of_nat h))%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc T *> r).
Proof.
  intros HT HI Hm HL Hq HF.
  destruct (gnorm false T [] HT ltac:(constructor) m Dn 0 (Nat.le_0_l _) Hm HI ltac:(cbn [bodyD]; lia))
    as (k1 & c1 & D' & lo & Hk & Hc & P1 & P2 & P3 & P4 & R).
  cbn [bodyD tipD] in P1, P2, P3, P4, R.
  destruct (PF_form D' P1) as (Hd2 & W & -> & L1 & L2).
  destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [lia| |lia]. assert (LW : length W = q) by lia.
  assert (Hh : h <= 1). { unfold Inv in P2. cbn [app AD] in P2. destruct P2 as [P2 _]. cbn [fst] in P2. pose proof (hf_spec h). destruct h as [|[|h]]; try lia. }
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  pose proof (fs_hd h W Hh) as A.
  destruct (tailnorm false T h W Hh HT HWne ltac:(intros ->; lia)) as (h' & Z & k & c & B0 & B1 & B3 & B4 & B5 & R2).
  rewrite LW, p4S in *.
  exists h', Z, (k1 + k), (c1 + c). split; [exact B0|]. split; [exact B1|]. split; [exact B3|].
  split; [lia|]. split; [lia|].
  intros l n r. rewrite zeros_add. eapply evstep_trans; [apply progress_evstep; apply R|].
  replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact (R2 l (3 * k1 + n) r).
Qed.
(* The parity of the number of digits decides whether the new register has a head digit (w = 1) or none. *)
Theorem finish_head T Dn m q w : T = tE \/ T = t1 -> Inv Dn -> within m Dn -> length Dn = 2 * q + 1 + w -> w <= 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) <= 2 * fs Dn)%Z ->
  exists Hd Z k c, hok Hd = true /\ length Hd = w /\ okG Z /\ length Z = q /\
    (Eh Hd Z + Z.of_nat c = 2 * fs Dn - 4 * 4 ^ Z.of_nat q * Z.of_nat w)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc T *> r).
Proof.
  intros HT HI HM L W Q F. unfold Eh. destruct w as [|[|w]]; [| |lia].
  - destruct (finish T [] Dn m q HT eq_refl HI HM ltac:(lia) Q F) as (Z & k & c & A1 & A3 & A4 & A5 & R).
    exists (@nil nat), Z, k, c. repeat (split; [first [assumption|reflexivity|cbn [hv]; lia]|]). exact R.
  - destruct (finish2c T Dn m q HT HI HM ltac:(lia) Q F) as (h & Z & k & c & Hh & A1 & A3 & A4 & A5 & R).
    exists [h], Z, k, c. split; [apply Nat.leb_le, Hh|]. split; [reflexivity|]. repeat (split; [assumption|]).
    split; [cbn [hv]; rewrite A3, p4S; h01 h; lia|]. split; [exact A5|exact R].
Qed.
(* A V register X, with one head digit or none, in front of some objects.
   Vstep: one pass over the word B ++ [lo] turns it into the digits Dn, whose first sum is half of the old second sum plus K, for every object of the family i.
   V_law: the register behind that pass: a head digit is used up, and without one a new one appears;  V_laws: the same for one object and every register. *)
Definition Vstep {I : Type} (obj beh : I -> side -> side) (N : I -> nat) (T : tailT) (K : Z) (M : nat) (B : list nat) (lo : nat) : Prop :=
  exists j Dn, Inv Dn /\ (2 * fs Dn = snd (fin (B ++ [lo; 0%nat])) + K)%Z /\ length Dn = length B + 1 /\ within M Dn /\
    forall i l n r, cfgR l n (enc (2 :: B)) (tc (tailOf lo) *> obj i r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: Dn)) (tc T *> [S0]^^(N i) *> beh i r).
Section VLaw.
Context {I : Type}.
Variables (obj beh : I -> side -> side) (N : I -> nat) (T : tailT) (K : Z) (b : nat) (X : list ps).
Hypothesis HT : T = tE \/ T = t1.
Hypothesis HE : (0 <= Ew X)%Z.
Hypothesis ST : forall B lo, lo <= 2 -> Inv (B ++ [lo; 0]) -> ds (B ++ [lo; 0]) <= 3 * length X + 1 -> (Ew X <= 2 * fst (fin (B ++ [lo; 0%nat])))%Z ->
  (0 <= snd (fin (B ++ [lo; 0%nat])))%Z -> length B = b -> Vstep obj beh N T K (passes (length X)) B lo.
Theorem V_law Hd : S b = 2 * length X + length Hd -> hok Hd = true -> 2 <= length X + length Hd ->
  (Ew X + 8 * (Z.of_nat (passes (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (hv Hd + 1) + 2 * K - 2)%Z ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' + length Hd = 1 /\ okG Z /\ S (length Z) = length X + length Hd /\
    (2 * (Eh Hd' Z + Z.of_nat c) = - Eh Hd X + 2 * K - 2 + 2 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))%Z /\ c <= 4 * (passes (length X) + 1) + 12 * length X /\
    forall i, c <= N i -> forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> obj i r) -[tm]->* cfgR l (3 * k + n) (regP Hd' Z) (tc T *> [S0]^^(N i - c) *> beh i r).
Proof.
  intros Eb HH LX HS. assert (HX : X <> []) by (intros ->; heads3 Hd HH; lia). destruct (regV_form X HX) as (B & lo & ED & Hlo & LB & EV & ET).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)) as PX.
  destruct (lin3e90_v1.head_string Hd X HH HE) as (S1 & S2 & S3 & S4). rewrite ED, app_assoc in S1, S2, S3, S4.
  destruct (ST (Hd ++ B) lo Hlo S1 ltac:(heads3 Hd HH; lia) ltac:(heads3 Hd HH; lia) ltac:(heads3 Hd HH; lia) ltac:(rewrite length_app; lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite length_app in F3.
  destruct (finish_head T Dn (passes (length X)) (length X - 1 + length Hd) (1 - length Hd) HT F1 F4 ltac:(heads3 Hd HH; lia) ltac:(lia) ltac:(lia) ltac:(heads3 Hd HH; lia))
    as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R).
  exists Hd', Z, (k + j), c. split; [exact A0|]. split; [heads3 Hd HH; lia|]. split; [exact A2|]. split; [lia|].
  split; [rewrite A5; unfold Eh; rewrite p4S; pose proof (p4S (length X - 1)) as EP; replace (S (length X - 1)) with (length X) in EP by (clear - HX; destruct X; [congruence|cbn; lia]); heads3 Hd HH; rewrite ?Nat.add_0_r; lia|].
  split; [heads3 Hd HH; lia|].
  intros i Hc l n r. rewrite EV, ET. eapply evstep_trans; [exact (R1 i l n r)|].
  replace (N i) with (c + (N i - c)) at 1 by lia. rewrite zeros_add.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l (3 * j + n) _).
Qed.
End VLaw.
(* The law for one object that leaves N blanks on the side tE, from its pass at every register;
   e : what the pass needs of the first sum. *)
Definition VLaws (obj beh : side -> side) (N : nat) (e K : Z) : Prop := forall Hd X, hok Hd = true -> 2 <= length X + length Hd -> (e <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (passes (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (hv Hd + 1) + 2 * K - 2)%Z ->
  4 * (passes (length X) + 1) + 12 * length X <= N ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' + length Hd = 1 /\ okG Z /\ S (length Z) = length X + length Hd /\
    (2 * (Eh Hd' Z + Z.of_nat c) = - Eh Hd X + 2 * K - 2 + 2 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))%Z /\ c <= 4 * (passes (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> obj r) -[tm]->* cfgR l (3 * k + n) (regP Hd' Z) (tc tE *> [S0]^^(N - c) *> beh r).
Theorem V_laws obj beh N e K : (0 <= e)%Z ->
  (forall q B lo, lo <= 2 -> Inv (B ++ [lo; 0]) -> ds (B ++ [lo; 0]) <= 3 * q + 1 -> length B <= 2 * q -> (e <= 2 * fst (fin (B ++ [lo; 0%nat])))%Z ->
    (0 <= snd (fin (B ++ [lo; 0%nat])))%Z -> Vstep (fun _ : unit => obj) (fun _ => beh) (fun _ => N) tE K (passes q) B lo) ->
  VLaws obj beh N e K.
Proof.
  intros He ST Hd X HH LX HE HS HN. assert (length Hd <= 1) by (heads3 Hd HH; lia).
  destruct (V_law _ _ _ tE K (2 * length X + length Hd - 1) X (or_introl eq_refl) ltac:(lia) ltac:(intros; apply ST; lia || assumption) Hd ltac:(lia) HH LX HS)
    as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R).
  exists Hd', Z, k, c. repeat (split; [assumption|]). exact (R tt ltac:(lia)).
Qed.
End lin3e93_hd0.

Module lin3e54_wake0.
Import lin3r_rules lin3r_round lin3t_round.
Lemma c_contact7z : forall l r, l {{B}}> [1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma contact7z l K Y r :
  CBr l K [] ([S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (2%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  exact (c_contact7z (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
End lin3e54_wake0.

Module lin3zg_core.
(* One touch of an object gives the new register.
   Touches T T' aft obj beh N : one touch of the object: the digits become `aft`, the side T becomes T', N blanks and `beh` stand behind.
   Down e aft o1 o2 u M : what `aft` does: 2 + 2 e new digits, the first sum is 2 * 4^e * snd + u, and `passes` is enough for them.
   touch_core : from Down the new register for every object which is touched with this `aft`: a head digit is used up, and without one a new one appears.
   word_law : the law of one word from the core. *)
Import lin3s7_blk Individual62 lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e82_word lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1
 lin3e90_endd lin3e93_hd0 List ListNotations.
Local Open Scope nat_scope.
Definition Touches (T T' : tailT) (aft : list nat -> list nat) (obj beh : side -> side) (N : nat) : Prop := forall D K l n r, K <> [] -> sweepE [3] (enc D) = End (stkL (0 :: K)) ->
  cfgR l n (enc (2 :: D)) (tc T *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: aft K)) (tc T' *> [S0]^^N *> beh r).
Definition Down (e : nat) (aft : list nat -> list nat) (o1 o2 u : Z) : Prop := forall K q, K <> [] -> length K <= 2 * q + 1 -> AK (0 :: K) ->
  (o1 <= fst (st (0%nat :: K)))%Z -> (o2 <= snd (st (0%nat :: K)))%Z -> ds K <= 3 * q + 1 ->
  (Inv (aft K) /\ fs (aft K) = (2 * 4 ^ Z.of_nat e * snd (st (0%nat :: K)) + u)%Z) /\ length (aft K) = length K + 2 + 2 * e /\ within (passes q) (aft K).
Ltac pw := change (4 ^ Z.of_nat 0)%Z with 1%Z in *; change (4 ^ Z.of_nat 1)%Z with 4%Z in *; change (4 ^ Z.of_nat 2)%Z with 16%Z in *.
(* K0, K, F as for dig *)
Ltac grows K0 K F := pw; split; [dig K0 K F|split; [rewrite length_app, length_rev; cbn [length]; lia|count]].
Section Core.
Variables (T T' : tailT) (aft : list nat -> list nat) (e : nat) (o1 o2 u : Z).
Hypothesis HT : T' = tE \/ T' = t1.
Hypothesis DN : Down e aft o1 o2 u.
Local Notation F := (4 ^ Z.of_nat e)%Z.
Theorem touch_core Hd X : hok Hd = true -> 1 <= length X + length Hd -> (0 <= Ew X)%Z -> (2 * o1 <= Ew X)%Z -> (2 * o2 <= 4 * 4 ^ Z.of_nat (length X) * (hv Hd + 1) - 2 - Ew X)%Z ->
  (2 * F * Ew X + 4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + (12 + 12 * Z.of_nat e + 4 * F - 2 * u) <= 8 * F * 4 ^ Z.of_nat (length X) * (hv Hd + 1))%Z ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' + length Hd = 1 /\ okG Z /\ length Z = e + length X + length Hd /\
    (Eh Hd' Z + Z.of_nat c = -2 * F * Eh Hd X + (2 * u - 4 * F) + 4 * F * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))%Z /\ c <= 4 * (passes (length X) + 1) + 12 * length X + 12 + 12 * e /\
    forall obj beh N, Touches T T' aft obj beh N -> c <= N ->
    forall l n r, cfgR l n (regP Hd X) (tc T *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP Hd' Z) (tc T' *> [S0]^^(N - c) *> beh r).
Proof.
  intros HH LX HE HO H2 HS. destruct (head_string Hd X HH HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as PX.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core [] (Hd ++ dg X) 0 T ltac:(constructor) eq_refl S1) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  cbn [app rev] in B6, R1. rewrite app_nil_r in B6. rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + length Hd) by (rewrite B3, length_app, lin3d14_kappa.dg_len'; lia).
  assert (LH : length Hd <= 1) by (clear - HH; heads3 Hd HH; lia).
  assert (NE : K2 <> []) by (intros ->; cbn [length] in LK; lia). pose proof (f_equal (Z.mul F) S4) as S5.
  destruct (DN K2 (length X) NE ltac:(clear - LK LH;lia) B1 ltac:(clear - HO S3 HH PX; heads3 Hd HH; lia) ltac:(clear - H2 S4 HH; heads3 Hd HH; lia) ltac:(clear - B4 S2 LH;lia)) as ([I1 I2] & I4 & I3).
  destruct (finish_head T' (aft K2) (passes (length X)) (e + length X + length Hd) (1 - length Hd) HT I1 I3 ltac:(clear - I4 LK LH;lia) ltac:(clear;lia) ltac:(clear - LX;lia)
    ltac:(rewrite I2; clear - HS S5 HH; heads3 Hd HH; lia)) as (Hd' & Z & k & cf & A0 & A1 & A2 & A4 & A5 & A6 & R).
  assert (EF : (4 ^ Z.of_nat (e + length X) = F * 4 ^ Z.of_nat (length X))%Z) by (rewrite Nat2Z.inj_add; apply Z.pow_add_r; lia).
  exists Hd', Z, (k + 1 + j), cf. split; [exact A0|]. split; [clear - A1 LH;lia|]. split; [exact A2|]. split; [exact A4|].
  split; [rewrite A5, I2; unfold Eh; rewrite p4S; clear - S5 EF HH; heads3 Hd HH; rewrite ?Nat.add_0_r; lia|]. split; [clear - A6 LH;lia|].
  intros obj beh N TOUCH HR l n r. replace (regP Hd X) with (enc (2 :: (Hd ++ dg X) ++ [0])) by (rewrite <- app_assoc; reflexivity). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' K2 l (3 * j + n) r NE B6)|].
  replace N with (cf + (N - cf)) at 1 by lia. rewrite lin3b1_jump.zeros_add.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Core.
(* The law of a word that is touched on the side T and leaves that side behind it;
   e : what the touch needs of the first sum, u : its shift of the new first sum. *)
Definition TouchLaws (T : tailT) (e u : Z) (obj beh : side -> side) (N : nat) : Prop := forall Hd X, hok Hd = true -> 1 <= length X + length Hd -> (e <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + (16 - 2 * u) <= 8 * 4 ^ Z.of_nat (length X) * (hv Hd + 1))%Z ->
  4 * (passes (length X) + 1) + 12 * length X + 12 <= N ->
  exists Hd' Z k c, hok Hd' = true /\ length Hd' + length Hd = 1 /\ okG Z /\ length Z = length X + length Hd /\
    (Eh Hd' Z + Z.of_nat c = -2 * Eh Hd X + 2 * u - 4 + 4 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))%Z /\ c <= 4 * (passes (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP Hd X) (tc T *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP Hd' Z) (tc T *> [S0]^^(N - c) *> beh r).
Theorem touch_laws T aft o1 o2 e u obj beh N : T = tE \/ T = t1 -> Down 0 aft o1 o2 u -> (0 <= e)%Z -> (2 * o1 <= e)%Z -> (2 * o2 + u <= 6)%Z ->
  Touches T T aft obj beh N -> TouchLaws T e u obj beh N.
Proof.
  intros HT DN E0 E1 E2 TOUCH Hd X HH LX HE HS HR. pose proof (p4pos (length X)).
  destruct (touch_core T T aft 0 o1 o2 u HT DN Hd X HH LX ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pw; lia)) as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R).
  exists Hd', Z, k, c. repeat (split; [first [assumption|pw; lia]|]). intros. apply (R _ _ _ TOUCH). lia.
Qed.
(* A contact that turns the register: a head digit is used up, and without one a new one appears; else as Kept. *)
Definition Turned T T' Hd X (obj : side -> side) e V M := exists Hd' Z k c, hok Hd' = true /\ length Hd' + length Hd = 1 /\ okG Z /\ length Z = e + length X + length Hd /\
  (Eh Hd' Z + Z.of_nat c = V)%Z /\ c <= M /\ forall l n r, cfgR l n (regP Hd X) (tc T *> obj ([S0]^^c *> r)) -[tm]->* cfgR l (3 * k + n) (regP Hd' Z) (tc T' *> r).
(* T, T2 : the sides before and after;  DN : Down for the word;  TO : its touch with 4 + N blanks behind it, for every N *)
Ltac word_run R TO c := intros l n r; let H := fresh in pose proof (R _ _ c (TO c) (le_n c) l n r) as H; rewrite Nat.sub_diag in H; apply progress_evstep; exact H.
Ltac word_law Hd X T T2 DN TO := intros HH; intros; pose proof (Ew_ub X) as HU; rewrite p4S in HU; pose proof (p4pos (length X));
  destruct (touch_core T T2 _ _ _ _ _ ltac:(first [left; reflexivity|right; reflexivity]) DN Hd X HH ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(heads3 Hd HH; lia) ltac:(pw; lia))
    as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R);
  pw; exists Hd', Z, k, (4 + c); repeat (split; [first [assumption|lia]|]); word_run R TO c.
End lin3zg_core.

Module lin3zg_touch.
(* A register touches any object, for every residue g of the blank in front of it (the core: lin3zg_core).
   Wakes Y far beh N : the object woken behind c = 0 or 1 blanks;  touch_wakes : then it is touched at every residue g <= 3 (aftE).
   touchE : the laws on the side tE, frozen words, V words and words with a one behind are instances.
   life_wakes : one life of the object gives Wakes and Dies;  frozen_life : the frozen word has both.
   Dies, touch_dies, down1, touch1 : the same on the side t1 at the residues 1 and 3 (g = 1 + 2 c), where the object dies in one life of the small register. *)
(* the side tE: the blank g = c or 2 + c *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3e17_any lin3e51_blife lin3e51_wake lin3e51_wakef
 lin3e54_wake0 lin3e66_t1w lin3e90_dig lin3e90_inv lin3e90_endw lin3zg_core.
Local Open Scope nat_scope.
Definition aftE (g : nat) (K : list nat) : list nat := match g with
  | 0 | 1 => rev K ++ [0; g]
  | S (S c) => match K with [] => [] | b :: K3 => rev (S b :: K3) ++ [1; c] end end.
Definition oE (g : nat) : Z := match g with 0 | 1 => 0 | _ => 4 end.
Lemma downE g : g <= 3 -> Down 0 (aftE g) (oE g) 0 (Z.of_nat g).
Proof.
  intros Hg K P NE LK (HZ & HA) H1 H2 HP. destruct g as [|[|g]]; [| |destruct K as [|b K]; [congruence|]; destruct HA as [HB HA]; pose proof (hf_spec b); pose proof (hf_spec (S b));
    destruct g as [|[|g]]; [| |lia]]; cbn [st aftE oE length] in *;
  [grows K K [0; 0]|grows K K [0; 1]|grows K (S b :: K) [1; 0]|grows K (S b :: K) [1; 1]].
Qed.
Theorem touchE g obj beh N : g <= 3 -> Touches tE tE (aftE g) obj beh N -> TouchLaws tE (2 * oE g) (Z.of_nat g) obj beh N.
Proof.
  intros Hg TOUCH. assert (HO : (0 <= oE g)%Z) by (destruct g as [|[|g']]; cbn [oE]; lia).
  apply (touch_laws tE (aftE g) (oE g) 0); [left; reflexivity|exact (downE g Hg)|lia|lia|lia|exact TOUCH].
Qed.
(* an object that wakes behind 0 or 1 blanks is touched at every residue *)
Definition Wakes (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall c D l m r, c <= 1 -> D <> [] ->
  CBr (base l m) (stk D) [] ([S0]^^c *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l m (enc (inc_head (D ++ [c]))) ([S0]^^N *> beh r).
Lemma touch_wakes g Y far beh N : g <= 3 -> Wakes Y far beh N -> Touches tE tE (aftE g) (fun r => [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh N.
Proof.
  intros Hg W D K l n r NE HS. apply (touch_walk _ _ _ _ _ _ HS).
  assert (C : g <= 1 \/ exists c, g = 2 + c /\ c <= 1) by (destruct (le_lt_dec g 1); [left; assumption|right; exists (g - 2); lia]).
  destruct C as [C|(c & -> & C)].
  - rewrite stkL_stk. eapply evstep_trans; [apply (W g (1 :: rev (0 :: K)) l (3 + n) r C); discriminate|].
    replace (aftE g K) with (rev (0 :: K) ++ [g]) by (cbn [rev]; rewrite <- app_assoc; destruct g as [|[|g']]; [reflexivity|reflexivity|lia]). apply evstep_refl.
  - destruct K as [|b K3]; [congruence|]. cbn [aftE Nat.add].
    change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
    eapply evstep_trans; [apply st_merge_end|].
    change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (W c (1 :: rev (1 :: S b :: K3)) l (3 + n) r C); discriminate|].
    cbn [inc_head app rev]. rewrite <- !app_assoc. apply evstep_refl.
Qed.
(* the side t1, g = 1 + 2 c *)
Definition Dies (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall L r,
  CBr L [] [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* CHr L [] (enc [2]) ([S0]^^N *> beh r).
(* One life of the woken object, from the contact to the results of its stack, gives both laws. *)
Definition OneLife (Y : list rt) (far beh : side -> side) (N : nat) : Prop := exists K W z,
  (forall l r, CBr (base l 2) [3] Y (far r) -[tm]->* CHr l K W (z r)) /\ forall r, stack_result K W (z r) ([S0]^^N *> beh r).
Lemma life_wakes Y far beh N : OneLife Y far beh N -> Wakes Y far beh N /\ Dies Y far beh N.
Proof.
  intros (K & W & z & Life & Res). split.
  - intros c D l m r Hc _. assert (C : c = 0 \/ c = 1) by lia.
    destruct C as [-> | ->].
    + eapply evstep_trans; [apply contact7z|]. eapply evstep_trans; [apply Life|]. exact (result_digit _ _ _ _ (base l m) D 0 (Res r)).
    + eapply evstep_trans; [apply contact7|]. eapply evstep_trans; [apply Life|]. exact (result_digit _ _ _ _ (base l m) D 1 (Res r)).
  - intros L r. eapply evstep_trans; [exact (contact7 L [] Y _)|]. eapply evstep_trans; [apply Life|]. exact (result_digit _ _ _ _ L [] 1 (Res r)).
Qed.
(* The word of a stopped register has one life, whatever its ending is, and leaves the train of its kind. *)
Lemma word_life v T p Y U N g : T = tE \/ T = t1 -> (v = true -> 1 <= p) -> encF (ladder v T p) (2 * Lp p - 1) = (Tp :: T1 :: Y, U) ->
  N + rl (Tp :: T1 :: Y) + tlen U = 8 * Lp p + 4 * p + 3 + closing v T ->
  OneLife Y (fun r => tc U *> [S0]^^(N + g) *> r) (train (endW v T) p g) (6 * Lp p).
Proof.
  intros HT Hv E HN. do 3 eexists.
  exact (conj (fun l r => first_life v T p Y U HT Hv E l N g r HN) (fun r => result_dies v T p ([S0]^^g *> r) Hv)).
Qed.
Lemma frozen_life p N g : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  let far := fun r => [S0]^^(N + g) *> r in let beh := fun r => train Short p g r in
  Wakes (fzr p) far beh (6 * Lp p) /\ Dies (fzr p) far beh (6 * Lp p).
Proof.
  intro HN. refine (life_wakes _ _ _ _ (word_life false tE p _ tE N g (or_introl eq_refl) ltac:(discriminate) (f_equal2 pair (eq_sym (fzr_eq p)) eq_refl) _)).
  cbn [closing tlen tc length]. lia.
Qed.
Definition aft1 (c : nat) (K : list nat) : list nat := rev (gap_tail c K) ++ [7 + c; 0].
Lemma stack_dies c Y far beh N D l m r : c <= 1 -> 6 <= N -> Dies Y far beh N -> D <> [] ->
  CBr (base l m) (2 + c :: stk D) [] ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l m (enc (inc_head D ++ [7 + c; 0])) (tc t1 *> [S0]^^(N - 6) *> beh r).
Proof.
  intros Hc HN W HD. unfold CBr. cbn [rs].
  eapply evstep_trans; [apply tail_erase|].
  eapply evstep_trans; [exact (W (ls (base l m) (2 + c :: stk D) <* [S0]) r)|].
  assert (E1 : CHr (ls (base l m) (2 + c :: stk D) <* [S0]) [] (enc [2]) ([S0]^^N *> beh r) = cfgR (ls (base l m) (stk D)) (2 + c) (enc [2]) ([S0]^^6 *> [S0]^^(N - 6) *> beh r)).
  { unfold cfgR, CHr. rewrite <- zeros_add. replace (6 + (N - 6)) with N by lia. reflexivity. }
  rewrite E1. eapply evstep_trans; [exact (two_die (base l m) (stk D) (2 + c) _)|].
  assert (HW2 : walk (stk D) (repeat Tp (2 + c) ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) = Some (enc (inc_head D) ++ repeat Tp (6 + c) ++ [T1; T0])).
  { destruct c as [|[|c]]; [| |lia]; rewrite walk_stk by (try reflexivity; exact HD); reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW2 (ex_intro _ _ (or_intror eq_refl)))|].
  replace (enc (inc_head D ++ [7 + c; 0])) with (enc (inc_head D) ++ repeat Tp (6 + c) ++ [T1; T0])
    by (rewrite !enc_app; destruct c as [|[|c]]; [reflexivity|reflexivity|lia]).
  apply evstep_refl.
Qed.
Lemma touch_dies c Y far beh N : c <= 1 -> 6 <= N -> Dies Y far beh N -> Touches t1 t1 (aft1 c) (fun r => [S0]^^(1 + 2 * c) *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh (N - 6).
Proof.
  intros Hc HN W D K l n r NE HS. apply (touch_walk _ _ _ _ _ _ HS). replace (1 + 2 * c) with (2 * c + 1) by lia. rewrite lin3b1_jump.zeros_add, <- (app_nil_r K).
  eapply evstep_trans; [exact (even_gap c K [] _ _ Hc (fun _ => NE))|]. rewrite !app_nil_r.
  change (stkL (c :: gap_tail c K)) with (2 + c :: stkL (gap_tail c K)). rewrite stkL_stk.
  exact (stack_dies c Y far beh N (1 :: rev (gap_tail c K)) l (3 + n) r Hc HN W ltac:(discriminate)).
Qed.
Lemma down1 c : c <= 1 -> Down 0 (aft1 c) 4 7 (2 * Z.of_nat c - 14).
Proof.
  intros Hc [|b K] P NE LK; [congruence|]. intros (_ & HB & HA) H1 H2 HP. unfold aft1. cbn [st length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
  destruct c as [|[|c]]; [| |lia]; cbn [gap_tail Nat.add]; [grows K (b :: K) [7; 0]|grows K (S b :: K) [8; 0]].
Qed.
Theorem touch1 c Y far beh N : c <= 1 -> Dies Y far beh N ->
  TouchLaws t1 8 (2 * Z.of_nat c - 14) (fun r => [S0]^^(1 + 2 * c) *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh (N - 6).
Proof.
  intros Hc W. destruct (le_lt_dec 6 N) as [HN|HN]; [|intros ? ?; intros; lia].
  apply (touch_laws t1 (aft1 c) 4 7); [right; reflexivity|exact (down1 c Hc)|lia|lia|lia|exact (touch_dies c Y far beh N Hc HN W)].
Qed.
End lin3zg_touch.

Module lin3e90_res.
Import Individual62 lin3t_round lin3k_phi lin3d28_dd lin3e17_any lin3e82_word lin3e86_obj lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark
 lin3e90_v1 lin3e90_endw List ListNotations.
Local Open Scope nat_scope.
Lemma dn_v1b l K1c : (2 * snd (fin (rev K1c ++ [(l + 2)%nat])) = fst (st (0%nat :: l :: K1c)) - 4)%Z.
Proof.
  unfold fin. rewrite stD_app. assert (E : stD (0, 0)%Z (rev K1c) = st K1c).
  { clear. induction K1c as [|d K IH]; [reflexivity|]. cbn [rev st]. rewrite stD_app, IH. reflexivity. }
  rewrite E. cbn [st stD]. destruct (st K1c) as [s t]. unfold step. cbn [fst snd]. lia.
Qed.
Lemma dn_res K : AK K -> (0 <= fst (st K))%Z -> (1 <= snd (st K))%Z ->
  Inv (rev K ++ [0; 2; 0]) /\ fs (rev K ++ [0; 2; 0]%nat) = (8 * snd (st K) - 2)%Z.
Proof. intros HA H1 H2. dig K K [0; 2; 0]. Qed.
Theorem endword_V_Dd_g1_law Hd X : hok Hd = true -> X <> [] -> (12 <= Ew X)%Z ->
  (4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + 48 <= 4 * Ew X)%Z ->
  Kept true t1 false tE Hd X (fun r => [S0]^^1 *> Dd *> r) 1 (4 * (Eh Hd X - 1) - 28) (4 * (passes (length X) + 1) + 12 * length X + 16).
Proof.
  intros HH HX HE HS. pose proof (hok_le Hd HH) as H0.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & _ & HSw & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_v1 l K1c B1 ltac:(lia)) as (I1 & I2). pose proof (dn_v1b l K1c) as I4.
  assert (Hne1 : rev K1c ++ [l + 2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd H0 (rev K1c ++ [l + 2]) I1 Hne1) as (j2 & D2 & K & P0 & _ & E2 & P6 & P7 & P8 & P9 & _).
  assert (LK : length K = 2 * length X) by (rewrite P8, length_app, length_rev; cbn [length]; lia).
  unfold fs in I2.
  destruct (dn_res K P6 ltac:(rewrite P7; (clear - B3 HU I2;lia)) ltac:(rewrite P7; (clear - B2 HE I4;lia))) as (J1 & J2).
  apply (kept true t1 false tE Hd X _ (rev K ++ [0; 2; 0]) 0 (passes (length X)) 1 4 (1 + j2 + 1 + j)); cbn [bodyD]; rewrite ?J2, ?P7; try assumption; try lia; [left; reflexivity|count| |].
  { rewrite length_app, length_rev. cbn [length]. lia. }
  intros l0 n r. eapply evstep_trans; [apply R1|].
  eapply evstep_trans.
  { apply progress_evstep, (touch_walk _ _ _ _ _ _ HSw).
    eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HO)|]. eapply evstep_trans; [exact (v_Dd1 l _ _ _ Hl)|].
    exact (push_run [] _ (l + 2) [] _ _ _). }
  rewrite rev_app_distr, rev_involutive, <- !app_assoc.
  eapply evstep_trans; [exact (tch_P Hd t1 H0 _ _ _ P0 l0 (3 + (3 * j + n)) (Dd1 *> [S0]^^4 *> r))|].
  replace (3 * (1 + j2 + 1 + j) + n) with (3 + (3 * j2 + (3 + (3 * j + n)))) by lia. apply progress_evstep, (touch_walk _ _ _ _ _ _ (sweep_end _ _ E2)).
  eapply evstep_trans; [apply t1_Dd1|]. eapply evstep_trans; [exact (push_run [0] (K ++ rev Hd) 2 [0] _ _ _)|].
  rewrite rev_app_distr, rev_involutive, <- !app_assoc. apply evstep_refl.
Qed.
End lin3e90_res.
