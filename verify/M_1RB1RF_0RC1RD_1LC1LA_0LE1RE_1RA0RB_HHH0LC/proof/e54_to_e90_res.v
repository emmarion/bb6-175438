(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e17_to_e54_endl r_to_t_count.
From L3 Require lin3e66_t1w lin3e82_word lin3e86_obj lin3e90_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e88_dec.
Import lin3s7_blk lin3k_phi lin3s7_cells lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm.
Local Open Scope nat_scope.
Lemma dg_len w : length (dg w) = 2 * length w.
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [dg]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Lemma dg_snoc w x : dg (w ++ [x]) = dg w ++ [phi_ x; plo x].
Proof. rewrite dg_app. cbn [dg]. rewrite app_nil_r, pdig_hl. reflexivity. Qed.
End lin3e88_dec.

Module lin3e86_ogo.
Import lin3r_round lin3t_round lin3c3_marker lin3e86_obj.
Definition oid (g : nat) (o : eobj) : option (list rt * tailT) :=
  match o with
  | ODd => Some (dgt g ++ [T0; T0; T0], t011)
  | ODb => Some (dgt g ++ [T0; T1; T0], t1)
  | _ => None
  end.
Lemma oid_ident X g o Z T' l n r : oid g o = Some (Z, T') ->
  cfgR l n X (tc tE *> [S0]^^g *> ocells o *> r) = cfgR l n (X ++ Z) (tc T' *> r).
Proof.
  intro H. destruct o; try discriminate; cbn [oid] in H; inversion H; subst; unfold cfgR, CHr; rewrite !rs_app, rs_dgt; reflexivity.
Qed.
End lin3e86_ogo.

Module lin3e88_pure.
Import lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_any lin3e82_word lin3e86_obj lin3e86_ogo lin3e88_norm
 lin3e88_dec.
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
        eexists; (split; [reflexivity|]); unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt dgt repeat app]; rewrite <- !app_assoc; reflexivity.
    + destruct g; [|discriminate]. injection HP as <-. eexists. split; [reflexivity|].
      unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt dgt repeat app]; rewrite <- !app_assoc; reflexivity.
Qed.
Definition pureO (o : eobj) (g : nat) : option (list ps * bool) :=
  match o, pg g with
  | ODd, Some x => Some ([x; pC; pD], true)
  | ODb, Some x => Some ([x; pD], false)
  | _, _ => None
  end.
Lemma snoc3 (X : list ps) a b c : X ++ [a; b; c] = (X ++ [a; b]) ++ [c].
Proof. rewrite <- app_assoc. reflexivity. Qed.
Lemma oid_pure Hd X g o S vo : pureO o g = Some (S, vo) ->
  exists Zr T', oid g o = Some (Zr, T') /\ regP Hd X ++ Zr = rin vo Hd (X ++ S) /\ T' = tin vo t1 (X ++ S) /\ S <> [].
Proof.
  unfold pureO. intro H. destruct o; try discriminate; destruct g as [|[|[|g]]]; cbn [pg] in H; try discriminate;
    injection H as <- <-; cbn [oid rin tin]; eexists; eexists; (split; [reflexivity|]); (split; [|split; [|discriminate]]).
  all: try reflexivity.
  all: try (unfold regP; rewrite dg_app, <- ?app_assoc, ?enc_app; cbn [dg pdig enc dt dgt repeat app]; rewrite <- ?app_assoc; reflexivity).
  all: rewrite snoc3; unfold regP, regV, vbody, vtail;
            rewrite ?removelast_snoc, ?last_snoc; try reflexivity; rewrite dg_app, <- ?app_assoc; cbn [enc]; rewrite ?enc_app;
            cbn [dg pdig phi_ plo tailOf enc dt dgt repeat app]; rewrite <- ?app_assoc; cbn [app]. all: try reflexivity.
Qed.
Lemma cellsW_le w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
End lin3e88_pure.

Module lin3e88_law.
Import lin3s7_blk lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure.
Local Open Scope nat_scope.
Definition cyo (w : list ps) : bool := snd (fst (rnd w)).
Definition hdc (c : bool) (Hd : list nat) : list nat := if c then [1] else Hd.
Lemma inOK_len v T (w w' : list ps) : inOK v T w -> w <> [] -> length w' = length w -> inOK v T w'.
Proof. destruct v; cbn [inOK]; intros H Hne L; [exact (ne_len w w' Hne L)|exact H]. Qed.
Lemma round_hd v T Hd w l n r : Forall (fun d => d <= 1) Hd -> inOK v T w -> w <> [] -> (cyo w = true -> Hd = [0]) ->
  cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(if snd (rnd w) then 4 else 0) *> r) -[tm]->+
  cfgR l (3 + n) (rin v (hdc (cyo w) Hd) (rw w)) (tc (tin v T (rw w)) *> r).
Proof.
  intros HH HI Hne HC. unfold cyo, rw in *. destruct (rnd w) as [[w1 c1] e] eqn:E. cbn [fst snd] in *.
  destruct v; cbn [rin tin inOK] in *.
  - destruct (snoc_ex w Hne) as (u & x & EW).
    pose proof (bridgeV Hd u x HH) as HB. rewrite <- EW, E in HB.
    assert (EB : enc (vbodyc c1 Hd w1) = regV (hdc c1 Hd) w1).
    { destruct c1; [rewrite (HC eq_refl)|]; reflexivity. }
    rewrite EB in HB. change (enc (vbody Hd w)) with (regV Hd w) in HB.
    exact (roundT_sound _ _ _ _ _ l n r HB).
  - pose proof (bridge Hd w T HH HI) as HB. rewrite E in HB.
    assert (EB : enc (addLast c1 (2 :: Hd) ++ dg w1 ++ [0]) = regP (hdc c1 Hd) w1).
    { destruct c1; [rewrite (HC eq_refl)|]; reflexivity. }
    rewrite EB in HB. exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
(* Each round either reads four zeros or removes a marked digit.
   In a reading round it can add at most one marked digit. *)
Fixpoint readW i w : nat :=
  match i with
  | 0 => 0
  | S j => (if snd (rnd w) then 4 else 0) + readW j (rw w)
  end.
Lemma readW_le i : forall w, readW i w <= 4 * i.
Proof.
  induction i as [|i IH]; intro w; cbn [readW]; [lia|].
  specialize (IH (rw w)). destruct (snd (rnd w)); lia.
Qed.
(* The available head bit pays for at most one carry. The value drops
   by the exact count of zeros read, and every round adds three cells
   to the left counter. This holds in either register encoding. *)
Lemma runs_word i : forall w a, w <> [] ->
  (Z.of_nat (readW i w) <= Ew w + b2z a * 4 ^ Z.of_nat (S (length w)))%Z ->
  let ck := readW i w in
  exists c, (c = true -> a = true) /\
    (Ew (itw i w) = Ew w + b2z c * 4 ^ Z.of_nat (S (length w)) - Z.of_nat ck)%Z /\
    (cellsW (itw i w) + b2n c + N.of_nat (3 * i) = cellsW w + N.of_nat ck)%N /\
    forall v T Hd, Forall (fun d => d <= 1) Hd -> inOK v T w -> (c = true -> Hd = [0]) ->
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^ck *> r) -[tm]->*
        cfgR l (3 * i + n) (rin v (hdc c Hd) (itw i w)) (tc (tin v T (itw i w)) *> r).
Proof.
  induction i as [|i IH]; intros w a NE B; cbv zeta.
  - exists false. cbn [itw readW b2z b2n hdc]. split; [discriminate|].
    split; [lia|]. split; [lia|]. intros. apply evstep_refl.
  - destruct (rnd w) as [[x c] e] eqn:E.
    destruct (rnd_law _ _ _ _ E) as (L & V & C).
    assert (X : rw w = x) by (unfold rw; rewrite E; reflexivity).
    assert (Y : cyo w = c) by (unfold cyo; rewrite E; reflexivity).
    assert (CA : c = true -> a = true).
    { destruct a; [reflexivity|]. cbn [b2z] in B.
      rewrite (no_carry w x c e NE ltac:(lia) E). discriminate. }
    cbn [readW itw] in B |- *. rewrite E, X in B |- *. cbn [snd] in B |- *.
    destruct (IH x (if c then false else a) (ne_len w x NE L)) as (d & DA & V' & C' & R).
    { rewrite L. destruct c, a, e; try congruence; cbn [b2z] in *; lia. }
    exists (c || d). split; [destruct c; [exact CA|exact DA]|].
    split.
    { rewrite L in V'. destruct c, d, e; try discriminate (DA eq_refl); cbn [b2z orb] in *; lia. }
    split.
    { destruct C as [(-> & _ & C)|(-> & _ & C)];
      destruct c, d; try discriminate (DA eq_refl); cbn [b2n orb] in *; lia. }
    intros v T Hd HH HI HC l n r. rewrite zeros_add.
    pose proof (round_hd v T Hd w l n ([S0]^^(readW i x) *> r) HH HI NE
      ltac:(rewrite Y; intro Hc; apply HC; rewrite Hc; reflexivity)) as R0.
    rewrite Y, X, E in R0. cbn [snd] in R0.
    eapply evstep_trans; [apply progress_evstep; exact R0|].
    replace (3 * S i + n) with (3 * i + (3 + n)) by lia.
    specialize (R v T (hdc c Hd) ltac:(destruct c; [repeat constructor|exact HH]) (inOK_len _ _ _ _ HI NE L)).
    destruct c; [assert (d = false) by (destruct d; [discriminate (DA eq_refl)|reflexivity]); subst d|].
    + exact (R ltac:(discriminate) _ _ _).
    + exact (R HC _ _ _).
Qed.
Theorem norm_run v T Hd W : hok Hd = true -> inOK v T W -> W <> [] -> (12 * Z.of_nat (length W) <= Ew W)%Z ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\ (Ew Z = Ew W - Z.of_nat ck)%Z /\
    ck <= 4 * k /\ k <= 3 * length W /\ (N.of_nat (3 * k) + cellsW Z = cellsW W + N.of_nat ck)%N /\
    forall l n r, cfgR l n (rin v Hd W) (tc (tin v T W) *> [S0]^^ck *> r) -[tm]->*
                  cfgR l (3 * k + n) (rin v Hd Z) (tc (tin v T Z) *> r).
Proof.
  intros HH HI NE HE. destruct (reach_pos W NE) as (i & K & O & J).
  pose proof (readW_le i W) as H.
  destruct (runs_word i W false NE ltac:(cbn [b2z]; lia)) as (c & HC & E & C & R).
  destruct c; [discriminate (HC eq_refl)|]. cbn [b2z b2n hdc] in *.
  exists (itw i W), i, (readW i W). split; [exact O|]. split; [exact J|]. split; [apply itw_length|].
  split; [lia|]. split; [exact H|]. split; [exact K|]. split; [lia|]. exact (R v T Hd (hok_le Hd HH) HI ltac:(discriminate)).
Qed.
End lin3e88_law.

Module lin3e90_run.
Import Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e90_dig lin3e90_inv List Arith ZArith Bool ListNotations.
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
    (2 * snd (fin D') = 2 * snd (fin D) + Z.of_nat c)%Z /\ length D' = length D /\
    (potD 1 D' + 1 <= potD 1 D \/ PF D') /\ c <= 4.
Proof.
  intros H0 HI HF. assert (Hne : D <> []) by (intro E; subst; cbn in HF; lia).
  unfold dround. rewrite (dsc_push D0 H0 [] D), app_nil_r.
  pose proof (scan (rev D0) D [] Hne (conj I HI)) as HS. cbn [app rev st length] in HS. fold (fin D) in HS.
  destruct (dsc (rev D0) D) as [Dt|Ke|]; [| |contradiction].
  - destruct HS as (D1 & E1 & E2 & E3 & E4 & E5). exists D1, 0. rewrite E1, rev_involutive.
    unfold fs. rewrite E3. repeat split; try assumption; try lia.
  - destruct HS as (K1 & E1 & E2 & E3 & E4 & E5 & E6). subst Ke.
    destruct K1 as [|f K2]; [destruct D; [congruence|discriminate]|]. cbn [app]. unfold fs in *. rewrite <- E3 in *.
    destruct f as [|f].
    + destruct K2 as [|b K3]; [exfalso; cbn in HF; lia|]. cbn [app].
      exists (rev (0 :: S b :: K3)), 4.
      split; [f_equal; f_equal; change (0 :: S b :: K3 ++ rev D0) with ((0 :: S b :: K3) ++ rev D0);
              rewrite rev_app_distr, rev_involutive; reflexivity|].
      pose proof (AK_end0 K3 b E2 HF) as HA.
      destruct (J_unzip (0 :: S b :: K3) [] (conj HA I)) as [I1 I2]. rewrite app_nil_r in I1, I2. cbn [stD] in I2.
      rewrite I2, st_end0. cbn [fst snd]. split; [exact I1|]. split; [lia|]. split; [lia|].
      split; [rewrite length_rev; cbn [length] in *; lia|]. split; [|lia].
      pose proof (pot_end0 K3 b) as HP. destruct E6 as [E6|E6]; [left; lia|right].
      exists (S b :: K3). rewrite rev_involutive. split; [reflexivity|].
      destruct (E6 I) as (_ & G1 & G2). cbn [alt negb]. split; [lia|exact G2].
    + exists (rev (f :: K2)), 2.
      split; [f_equal; f_equal; change (f :: K2 ++ rev D0) with ((f :: K2) ++ rev D0);
              rewrite rev_app_distr, rev_involutive; reflexivity|].
      pose proof (AK_end1 K2 f E2) as HA.
      destruct (J_unzip (f :: K2) [] (conj HA I)) as [I1 I2]. rewrite app_nil_r in I1, I2. cbn [stD] in I2.
      rewrite I2, st_end1. cbn [fst snd]. split; [exact I1|]. split; [lia|]. split; [lia|].
      split; [rewrite length_rev; cbn [length] in *; lia|]. split; [|lia].
      pose proof (pot_end1 K2 f) as HP. left. lia.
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
Import lin3s7_blk Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word
 lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Inductive tch (D0 : list nat) : list nat -> list nat -> nat -> Prop :=
| tch0 D : tch D0 D D 0
| tchS D D1 D2 j : dsc (rev D0) D = DTurn (D0 ++ D1) -> length D1 = length D -> tch D0 D1 D2 j -> tch D0 D D2 (S j).
(* The scan decreases the potential on every turn. Return its final
   stack directly, with the value and length of the original digits. *)
Theorem preT D0 : Forall (fun d => d <= 1) D0 ->
  forall m D, potD 1 D <= m -> Inv D -> D <> [] ->
  exists j D' K, tch D0 D D' j /\ j <= m /\ D' <> [] /\ dsc [] (D0 ++ D') = DEnd (K ++ rev D0) /\
    AK K /\ st K = fin D /\ length K = length D /\ potD 1 (rev K) <= m.
Proof.
  intros H0 m. induction m as [m IH] using lt_wf_ind. intros D Hm HI Hne.
  pose proof (scan (rev D0) D [] Hne (conj I HI)) as HS.
  cbn [app rev st length] in HS. fold (fin D) in HS.
  destruct (dsc (rev D0) D) as [Dt|Ke|] eqn:ES; [| |contradiction].
  - destruct HS as (D1 & E & I1 & V & L & Drop). rewrite rev_involutive in E. subst Dt.
    assert (N:D1<>[]) by (intros ->;destruct D;[contradiction|discriminate]).
    destruct (IH (potD 1 D1) ltac:(lia) D1 (le_n _) I1 N) as (j & D' & K & T & A).
    exists (S j),D',K. split;[econstructor;eassumption|]. rewrite <-V.
    destruct A as (Hj & NE & EndK & OK & F & LK & C). repeat split;assumption || lia.
  - destruct HS as (K & -> & OK & F & L & C & _).
    exists 0,D,K. rewrite (dsc_push D0 H0 [] D),app_nil_r,ES.
    split;[constructor|]. repeat split;assumption || lia.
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
Lemma preP_core D0 B x m T : Forall (fun d => d <= 1) D0 -> Nat.even x = true -> Inv (B ++ [x]) -> potD 1 (B ++ [x]) <= m ->
  exists j K2 D', j <= m /\ AK (0 :: K2) /\ st (0 :: K2) = fin (B ++ [x]) /\ length K2 = length B /\ potD 1 (rev (0 :: K2)) <= m /\
    sweepE [3] (enc (D0 ++ D')) = End (stkL (0 :: K2 ++ rev D0)) /\
    forall l n r, cfgR l n (enc (2 :: D0 ++ B ++ [x])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ D')) (tc T *> r).
Proof.
  intros H0 Hx HI Hm. assert (Hne : B ++ [x] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 H0 m (B ++ [x]) Hm HI Hne) as (j & D' & K & Tch & Hj & NE & E & A & F & L & C).
  rewrite length_app in L. cbn [length] in L. destruct K as [|k K2]; [cbn [length] in L; lia|].
  assert (k = 0).
  { pose proof (end_bit [] (D0++D') k (K2++rev D0) ltac:(intro Z;apply app_eq_nil in Z;tauto) E).
    unfold fin in F. rewrite stD_app in F. apply (f_equal (@fst Z Z)) in F. cbn [stD st step fst] in F.
    apply Nat.even_spec in Hx. destruct Hx as [q Hq]. lia. }
  subst k. exists j,K2,D'. split;[exact Hj|]. split;[exact A|]. split;[exact F|]. split;[cbn [length] in L;lia|].
  split;[exact C|]. split;[exact (sweep_end _ _ E)|]. exact (tch_P D0 T H0 _ _ _ Tch).
Qed.
Lemma preV_end D0 B lo m : Forall (fun x => x <= 1) D0 -> lo <= 2 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m ->
  exists j l K1c B' lo' Ks, (l <= 1 /\ (l = 1 -> lo = 1)) /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: l :: K1c)) <= m /\ sweepE [3] (enc (D0 ++ B')) = End Ks /\ Vend lo' l Ks (K1c ++ rev D0) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo HI Hm.
  assert (Hne : B ++ [lo; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 H0 m (B ++ [lo; 0]) Hm HI Hne) as (j & D' & K & Tch & _ & _ & E & A & F & L & C).
  destruct (tch_V D0 H0 _ _ _ Tch _ _ eq_refl Hlo) as (B' & lo' & -> & Hl' & R).
  rewrite app_assoc in E. destruct (vend _ _ _ (proj1 Hl') E) as (l & Kc & Ks & EK & Hl & HS & HV).
  rewrite length_app in L. cbn [length] in L.
  destruct K as [|k [|k2 K1c]]; [cbn [length] in L; lia|cbn [length] in L; lia|].
  cbn [app] in EK. injection EK as -> -> <-.
  exists j,l,K1c,B',lo',Ks. split;[lia|]. split;[exact A|]. split;[exact F|].
  split;[cbn [length] in L;lia|]. exact (conj C (conj HS (conj HV R))).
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
Lemma potD_pair a b R pos : a <= 1 -> b <= 2 -> R <> [] -> Nat.even (length R) = false ->
  potD pos (a :: b :: R) <= 1 + potD (S (S pos)) R.
Proof.
  intros Ha Hb HR HE. rewrite potD_cons by discriminate. rewrite (potD_cons _ b R HR). cbn [length]. rewrite evS, HE. cbn [negb].
  replace (a - 1) with 0 by lia. lia.
Qed.
Lemma potD_dg X : forall pos E, E <> [] -> Nat.even (length E) = false -> potD pos (dg X ++ E) <= length X + potD (pos + 2 * length X) E.
Proof.
  induction X as [|x v IH]; intros pos E HE HV.
  - cbn [dg app length]. replace (pos + 2 * 0) with pos by lia. lia.
  - cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb). cbn [app].
    assert (HR : dg v ++ E <> []) by (intro E0; apply app_eq_nil in E0; tauto).
    assert (HL : Nat.even (length (dg v ++ E)) = false) by (rewrite length_app, dg_len, Nat.add_comm, Nat.even_add_mul_2; exact HV).
    pose proof (potD_pair a b _ pos Ha Hb HR HL) as H1. specialize (IH (S (S pos)) E HE HV). cbn [length].
    replace (pos + 2 * S (length v)) with (S (S pos) + 2 * length v) by lia. lia.
Qed.
Fixpoint exs (K : list nat) : nat := match K with [] => 0 | d :: K' => (d - 1) + exs K' end.
Lemma exs_potK K : forall hi, exs K <= potK hi K.
Proof. induction K as [|d K IH]; intro hi; [cbn; lia|]. cbn [exs potK length]. specialize (IH (negb hi)). destruct hi; nia. Qed.
Lemma potK_exs K : forall hi, potK hi K <= 2 * length K * exs K.
Proof. induction K as [|d K IH]; intro hi; [cbn; lia|]. cbn [exs potK length]. specialize (IH (negb hi)). destruct hi; nia. Qed.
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
Lemma potD_dg0 X : potD 1 (dg X ++ [0]) <= length X.
Proof. pose proof (potD_dg X 1 [0] ltac:(discriminate) eq_refl) as H. cbn [potD] in H. lia. Qed.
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
  forall m B lo, lo <= 2 -> potD 1 (bodyD v B lo) <= m -> Inv (bodyD v B lo) ->
  (2 * (Z.of_nat m + 1) <= fs (bodyD v B lo))%Z ->
  exists k c B' lo', 1 <= k <= m + 1 /\ c <= 4 * k /\ lo' <= 2 /\
    PF (bodyD v B' lo') /\ Inv (bodyD v B' lo') /\ length (bodyD v B' lo') = length (bodyD v B lo) /\
    (2 * fs (bodyD v B' lo') = 2 * fs (bodyD v B lo) - Z.of_nat c)%Z /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->+
                  cfgR l (3 * k + n) (enc (2 :: Hd ++ B')) (tc (tipD v T lo') *> r).
Proof.
  intros HT HH m. induction m as [m IH] using lt_wf_ind. intros B lo Hl Hm HI HF.
  destruct (round_safe Hd _ HH HI ltac:(lia)) as (D1 & c1 & E1 & E2 & E3 & _ & E4 & E5 & E6).
  destruct (body_round v T Hd B lo _ _ HT Hl E4 E1) as (B1 & lo1 & -> & Hl1 & HR).
  destruct E5 as [Drop|Done].
  - destruct (IH (potD 1 (bodyD v B1 lo1)) ltac:(lia) B1 lo1 Hl1 (le_n _) E2 ltac:(lia))
      as (k & c & B' & lo' & Hk & Hc & Hl' & P1 & P2 & P3 & P4 & R).
    exists (S k), (c1 + c), B', lo'. repeat split; try assumption; try lia.
    intros l n r. rewrite lin3b1_jump.zeros_add.
    eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l n _ HR)|].
    replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R.
  - exists 1, c1, B1, lo1. repeat split; try assumption; try lia.
    intros l n r. exact (roundT_sound _ _ _ _ _ l n r HR).
Qed.
Lemma plo_le y : plo y <= 2. Proof. destruct y; cbn; lia. Qed.
Lemma regV_form X : X <> [] ->
  exists B lo, dg X ++ [0] = B ++ [lo; 0] /\ lo <= 2 /\ S (length B) = 2 * length X /\ (forall Hd, regV Hd X = enc (2 :: Hd ++ B)) /\ vtail X = tailOf lo.
Proof.
  intro HX. destruct (snoc_ex X HX) as (u & y & ->). exists (dg u ++ [phi_ y]), (plo y). unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc, dg_snoc, !length_app, dg_len.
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
  Inv (bodyD v B lo) -> potD 1 (bodyD v B lo) <= m -> length (bodyD v B lo) = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs (bodyD v B lo))%Z ->
  exists Z k c, k <= m + 1 + 3 * q /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\
    (Ew Z = 2 * fs (bodyD v B lo) - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->*
                  cfgR l (3 * k + n) (rin v Hd Z) (tc (tin v T Z) *> r).
Proof.
  intros HT HH Hl HI Hm HL Hq HF.
  destruct (gnorm v T Hd HT (hok_le Hd HH) m B lo Hl Hm HI ltac:(lia))
    as (k1 & c1 & B' & lo' & Hk & Hc & _ & P1 & P2 & P3 & P4 & R).
  destruct (PF_form _ P1) as (Hd2 & W & EW & L1 & L2).
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]).
  subst Hd2. cbn [app length] in EW, L2. rewrite EW in P4.
  assert (LW : length W = q) by lia.
  assert (NE : W <> []) by (intros ->; cbn in LW; lia).
  destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  destruct (norm_run v T Hd W HH ltac:(destruct v; assumption) NE ltac:(lia))
    as (Z & k & c & A1 & A2 & A3 & A4 & A5 & A6 & _ & R2).
  exists Z, (k1 + k), (c1 + c). split; [lia|].
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (body_word v T Hd B' lo' W NE EW) as [Body Tail]. rewrite Body, Tail.
  replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. apply R2.
Qed.
Theorem finish T Hd Dn m q : T = tE \/ T = t1 -> hok Hd = true -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs Dn)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs Dn - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc T *> r).
Proof.
  intros HT HH HI HM L Q F. destruct (finish_body false T Hd Dn 0 m q HT HH (Nat.le_0_l _) HI HM L Q F)
    as (Z & k & c & _ & R). exists Z, k, c. exact R.
Qed.
(* new digits F behind the stack K *)
Lemma grow K F P : AK K -> AD (st K) F -> F <> [] -> exs K <= P ->
  Inv (rev K ++ F) /\ fin (rev K ++ F) = stD (st K) F /\ potD 1 (rev K ++ F) <= 2 * length K * P + potD (S (length K)) F.
Proof.
  intros HA HF NE HP. destruct (J_unzip K F (conj HA HF)) as [I1 I2]. split; [exact I1|]. split; [exact I2|].
  rewrite pot_zip by exact NE. apply Nat.add_le_mono_r. eapply Nat.le_trans; [apply potK_exs|]. apply Nat.mul_le_mono_l, HP.
Qed.
Ltac hfs := change (hf 0) with 0%Z in *; change (hf 1) with 0%Z in *; change (hf 2) with 1%Z in *; change (hf 3) with 1%Z in *; change (hf 7) with 3%Z in *; change (hf 8) with 4%Z in *.
(* the digits F behind the stack K after a contact: Inv, the sums and the potential from the stack before it (HP : its potential is at most P) *)
Ltac dig K F P HP := rewrite pot_zip1 in HP; cbn [AK st potK negb length] in *; pose proof (exs_potK K true); pose proof (exs_potK K false);
  let E := fresh in destruct (st K) as [s t] eqn:E; unfold step in *; cbn [fst snd] in *;
  let I1 := fresh in let I2 := fresh in let I3 := fresh in
  destruct (grow K F P ltac:(tauto) ltac:(rewrite E; cbn [AD]; unfold step; cbn [fst snd]; hfs; repeat split; lia) ltac:(discriminate) ltac:(lia)) as (I1 & I2 & I3);
  rewrite E in I2; cbn [stD] in I2; unfold step in I2; cbn [fst snd] in I2; cbn [potD length Nat.even Nat.sub] in I3;
  split; [exact I1|]; split; [unfold fs; rewrite ?I2; cbn [fst snd]; first [lia|f_equal; lia]|first [lia|nia]].
(* the same when the potential is compared directly;  K : the stack that stays, K0 or one digit on K0 *)
Ltac digp K0 K F := rewrite <- ?app_assoc; cbn [app AK st] in *; let E := fresh in destruct (st K0) as [s t] eqn:E; unfold step in *; cbn [fst snd] in *;
  let I1 := fresh in let I2 := fresh in destruct (J_unzip K F) as [I1 I2];
  [split; [cbn [AK]; rewrite ?E; cbn [fst]; first [tauto|split; [lia|tauto]]|cbn [st]; rewrite E; cbn [AD]; unfold step; cbn [fst snd]; hfs; repeat split; lia]|];
  split; [exact I1|]; split; [unfold fs; rewrite I2; cbn [st]; rewrite E; cbn [stD]; unfold step; cbn [fst snd]; lia
    |rewrite pot_zip by discriminate; rewrite pot_zip1; cbn [length Nat.even potD potK negb Nat.sub]; rewrite ?Nat.mul_0_r; lia].
End lin3e90_pair.

Module lin3e90_mark.
Import lin3s7_blk Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word lin3e88_dec
 lin3e90_dig lin3e90_inv lin3e90_pair List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma Eh_S Hd X Z : length Z = S (length X) -> (Eh Hd Z - 4 * Eh Hd X = Ew Z - 4 * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, (p4S (S (length X))). lia. Qed.
Lemma preP_law Hd X T : hok Hd = true -> (0 <= Ew X)%Z ->
  exists j K2 D',
    AK (0 :: K2) /\ (2 * fst (st (0%nat :: K2)) = Ew X)%Z /\ (2 * snd (st (0%nat :: K2)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K2 = 2 * length X /\ potD 1 (rev (0 :: K2)) <= length X /\
    sweepE [3] (enc (Hd ++ D')) = End (stkL (0 :: K2 ++ rev Hd)) /\
    forall l n r, cfgR l n (regP Hd X) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: Hd ++ D')) (tc T *> r).
Proof.
  intros HH HE. destruct (preP_core Hd (dg X) 0 (length X) T (hok_le Hd HH) eq_refl (Inv_dg0 X HE) (potD_dg0 X)) as (j & K2 & D' & _ & A1 & A2 & A3 & A4 & A5 & R).
  destruct (fin_dg0 X) as [F1 F2]. rewrite <- A2 in F1, F2. rewrite dg_len in A3. exists j, K2, D'. repeat (split; [assumption|]). exact R.
Qed.
Lemma vend_m lo l Ks Kc g : l <= 1 -> Vend lo l Ks Kc ->
  mend Ks (tailOf lo) g = match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end.
Proof. intros Hl [[-> ->]|(-> & -> & pp & K & -> & ->)]; [destruct l as [|[|l]]; [| |lia]|]; reflexivity. Qed.
Lemma preV_core D0 B lo g m : Forall (fun x => x <= 1) D0 -> lo <= 2 -> 1 <= g <= 3 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m ->
  exists j l K1c B' lo', (l <= 1 /\ (l = 1 -> lo = 1)) /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: l :: K1c)) <= m /\
    mcontact (enc (2 :: D0 ++ B')) (tailOf lo') g = Some (enc (2 :: D0 ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo Hg HI Hm. destruct (preV_end D0 B lo m H0 Hlo HI Hm) as (j & l & K1c & B' & lo' & Ks & A2 & A3 & A4 & A5 & A6 & HS & HV & R).
  exists j, l, K1c, B', lo'. repeat (split; [assumption|]). split; [|exact R].
  change (enc (2 :: D0 ++ B')) with (Tp :: T1 :: enc (D0 ++ B')). cbn [mcontact].
  rewrite HS, (vend_m _ _ _ _ g (proj1 A2) HV), (v2W_walk l g _ (proj1 A2) Hg), rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
Qed.
Lemma dn_tEg3 X : (2 <= Ew X)%Z ->
  Inv (dg X ++ [0; 3; 0]) /\ (2 * fs (dg X ++ [0; 3; 0]%nat) = 4 * Ew X - 8)%Z /\ potD 1 (dg X ++ [0; 3; 0]) <= length X + 2.
Proof.
  intro HE. destruct (fin_dg0 X) as [F1 F2]. pose proof (Inv_dg0 X ltac:(lia)) as HI. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  change (dg X ++ [0; 3; 0]) with (dg X ++ [0] ++ [3; 0]). rewrite app_assoc. unfold Inv, fs, fin in *.
  rewrite stD_app. destruct (stD (0, 0)%Z (dg X ++ [0])) as [s t] eqn:ES. cbn [fst snd] in *. split; [|split].
  - apply AD_app. split; [exact HI|]. rewrite ES. cbn [AD]. unfold step, hf. cbn [fst snd Nat.div2]. repeat split; lia.
  - cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite <- app_assoc. pose proof (potD_dg X 1 [0; 3; 0] ltac:(discriminate) eq_refl) as H.
    cbn [app potD length Nat.even Nat.sub] in *. lia.
Qed.
Lemma dn_t1g1 K2 : AK (0 :: K2) -> (3 <= snd (st (0%nat :: K2)))%Z -> (-2 <= fst (st (0%nat :: K2)))%Z ->
  Inv (rev K2 ++ [2; 0; 0]) /\ fs (rev K2 ++ [2; 0; 0]) = (4 * fst (st (0%nat :: K2)) + 10)%Z /\
  potD 1 (rev K2 ++ [2; 0; 0]) = potD 1 (rev (0 :: K2)) + 2 * S (length K2).
Proof. intros. digp K2 K2 [2; 0; 0]. Qed.
Lemma dn_t1g3 b K3 : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  Inv (rev (S b :: K3) ++ [3; 0; 0]) /\ fs (rev (S b :: K3) ++ [3; 0; 0]) = (4 * fst (st (0%nat :: b :: K3)) + 6)%Z /\
  potD 1 (rev (S b :: K3) ++ [3; 0; 0]) <= potD 1 (rev (0 :: b :: K3)) + 1 + 4 * (length K3 + 2).
Proof. intros. pose proof (hf_spec b). pose proof (hf_spec (S b)). digp K3 (S b :: K3) [3; 0; 0]. Qed.
Theorem marker_tE_g3_law Hd X : hok Hd = true -> (4 * Z.of_nat (length X) + 8 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) + 4)%Z /\ c <= 16 * length X + 24 /\
    forall l n r, cfgR l n (regP Hd X) (tc tE *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HE. destruct (dn_tEg3 X ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish tE Hd (dg X ++ [0; 3; 0]) (length X + 2) (S (length X)) (or_introl eq_refl) HH I1 I3
              ltac:(rewrite length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. rewrite (mark_ident (regP Hd X) tE 3 (dgt 3 ++ [T0]) tE l n ([S0]^^c *> r) eq_refl).
  replace (regP Hd X ++ dgt 3 ++ [T0]) with (enc (2 :: Hd ++ dg X ++ [0; 3; 0])); [apply R|].
  unfold regP. change (dgt 3 ++ [T0]) with (enc [3; 0]). rewrite <- enc_app. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem marker_t1_g1_law Hd X : hok Hd = true -> (Ew X + 8 <= 4 * 4 ^ Z.of_nat (length X))%Z -> (8 * Z.of_nat (length X) + 1 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 1) + 28)%Z /\ c <= 32 * length X + 28 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HU HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  destruct (dn_t1g1 K2 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev K2 ++ [2; 0; 0]) (5 * length X + 2) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : mcontact (enc (2 :: Hd ++ D')) t1 1 = Some (enc (2 :: Hd ++ rev K2 ++ [2; 0; 0]), t1, 4)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [mcontact]. rewrite B6.
    change (stkL (0 :: K2 ++ rev Hd)) with (2 :: stkL (K2 ++ rev Hd)). cbn [mend].
    rewrite (wt (K2 ++ rev Hd) 2 [T0; T0] [0; 0] t1 4 eq_refl), rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
  rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem marker_t1_g3_law Hd X : hok Hd = true -> (12 * Z.of_nat (length X) + 6 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) + 28)%Z /\ c <= 48 * length X + 40 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in B4; lia|]. cbn [length] in B4.
  destruct (dn_t1g3 b K3 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev (S b :: K3) ++ [3; 0; 0]) (9 * length X + 5) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : mcontact (enc (2 :: Hd ++ D')) t1 3 = Some (enc (2 :: Hd ++ rev (S b :: K3) ++ [3; 0; 0]), t1, 4)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [mcontact]. rewrite B6.
    change (stkL (0 :: (b :: K3) ++ rev Hd)) with (2 :: S (S b) :: stkL (K3 ++ rev Hd)). cbn [mend].
    change (S (S (S b)) :: stkL (K3 ++ rev Hd)) with (stkL (S b :: K3 ++ rev Hd)).
    rewrite (wt (S b :: K3 ++ rev Hd) 3 [T0; T0] [0; 0] t1 4 eq_refl).
    change (S b :: K3 ++ rev Hd) with ((S b :: K3) ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
  rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
End lin3e90_mark.

Module lin3e90_endw.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_word lin3e86_obj lin3e90_dig lin3e90_inv
 lin3e90_pair lin3e90_mark.
Local Open Scope nat_scope.
Lemma vend_o lo l Ks Kc g o : l <= 1 -> Vend lo l Ks Kc -> oend Ks (tailOf lo) g o = option_map (pushK (stkL Kc)) (match l with 0 => d11 g o | _ => d011 g o end).
Proof. intros Hl [[-> ->]|(-> & -> & pp & K & -> & ->)]; [destruct l as [|[|l]]; [| |lia]|]; reflexivity. Qed.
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
    Vend lo' l Ks (K1c ++ rev Hd) /\
    forall l0 n r, cfgR l0 n (regV Hd X) (tc (vtail X) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: Hd ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros HH HX HE. destruct (regV_form X HX) as (B & lo & ED & Hlo & LB & EV & ET). pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2.
  destruct (fin_dg0 X) as [F1 F2]. rewrite ED in S1, S2, F1, F2.
  destruct (preV_end Hd B lo (length X) (hok_le Hd HH) Hlo S1 S2) as (j & l & K1c & B' & lo' & Ks & [Hl _] & A1 & A2 & A3 & A4 & HS & HV & R). rewrite <- A2 in F1, F2.
  exists j, l, K1c, B', lo', Ks. rewrite EV, ET. repeat (split; [first [assumption|lia]|]). exact R.
Qed.
End lin3e90_endw.

Module lin3e90_v1.
Import lin3s7_blk Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word lin3e88_dec lin3e90_inv lin3e90_run
 lin3e90_pair lin3e90_mark List Arith NArith ZArith Bool ListNotations.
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
Lemma hd1_string h X : h <= 1 -> (0 <= Ew X)%Z ->
  Inv ([h] ++ dg X ++ [0]) /\ potD 1 ([h] ++ dg X ++ [0]) <= length X /\
  (2 * fst (fin ([h] ++ dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h) + Ew X)%Z /\
  (2 * snd (fin ([h] ++ dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * Z.of_nat h + 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  intros Hh HE.
  assert (HPot : potD 1 ([h] ++ dg X ++ [0]) <= length X).
  { cbn [app]. rewrite potD_cons by (intro E; apply app_eq_nil in E; destruct E; discriminate).
    replace (length (dg X ++ [0])) with (1 + 2 * length X) by (rewrite length_app, dg_len; cbn [length]; lia).
    rewrite Nat.even_add_mul_2. cbn [Nat.even].
    pose proof (potD_dg X 2 [0] ltac:(discriminate) eq_refl) as H. cbn [potD] in H. lia. }
  destruct h as [|[|h]]; [| |lia].
  - destruct (st_string X 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
    unfold Inv, fin. cbn [app AD stD]. change (step (0, 0)%Z 0) with (0, 1)%Z. change (hf 0) with 0%Z. cbn [fst].
    split; [split; [lia|exact A]|]. split; [exact HPot|]. change (Z.of_nat 0) with 0%Z. split; lia.
  - destruct (st_string X 1 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
    unfold Inv, fin. cbn [app AD stD]. change (step (0, 0)%Z 1) with (1, 0)%Z. change (hf 1) with 0%Z. cbn [fst].
    split; [split; [lia|exact A]|]. split; [exact HPot|]. change (Z.of_nat 1) with 1%Z. split; lia.
Qed.
Lemma dn_v1 l K1c P : l <= 1 -> AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z -> potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv (rev K1c ++ [l + 2]) /\ (2 * fs (rev K1c ++ [(l + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 3)%Z /\
  potD 1 (rev K1c ++ [l + 2]) <= 2 * length K1c * P + 6 * (length K1c + 1).
Proof. intros Hl HA H1 HP. pose proof (hf_spec (l + 2)). dig K1c [l + 2] P HP. Qed.
Definition mq (q : nat) : nat := 4 * q * q + 12 * q + 6.
Theorem marker_V_g1_law_hd h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mq (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1) + 4)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) + 3 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mq (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc t1 *> r).
Proof.
  intros Hh HX HE HS. destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  rewrite ED, app_assoc in S1, S2, S3, S4.
  destruct (preV_core [] ([h] ++ B) lo 1 (length X) ltac:(constructor) Hlo ltac:(lia) S1 S2)
    as (j & l & K1c & B' & lo' & [Hl _] & B1 & B2 & B3 & B4 & EM & R1).
  assert (LK : length K1c = 2 * length X).
  { rewrite B3. cbn [app length]. lia. }
  rewrite <- B2 in S3, S4.
  assert (S3' : (6 <= fst (st (0%nat :: l :: K1c)))%Z) by (destruct h as [|[|h]]; [| |lia]; [change (Z.of_nat 0) with 0%Z in *|change (Z.of_nat 1) with 1%Z in *]; lia).
  destruct (dn_v1 l K1c (length X) Hl B1 S3' B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K1c ++ [l + 2]) <= mq (length X)) by (unfold mq; rewrite LK in I3; nia).
  destruct (finish t1 [] (rev K1c ++ [l + 2]) (mq (length X)) (length X) (or_intror eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; lia|]. split; [lia|].
  intros l0 n r. specialize (R1 l0 n ([S0]^^1 *> mk6 *> [S0]^^c *> r)). cbn [app] in R1.
  rewrite EV, ET. eapply evstep_trans; [exact R1|].
  cbn [vdg vT vc] in EM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^c *> r) EM) as RC. cbn [lpow Str_app] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l0 (3 + (3 * j + n)) r).
Qed.
End lin3e90_v1.

Module lin3e90_endd.
Import lin3r_rules.
Local Open Scope nat_scope.
Definition md (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 1.
Ltac h01 h := destruct h as [|[|h]]; [| |lia]; [change (Z.of_nat 0) with 0%Z in *|change (Z.of_nat 1) with 1%Z in *].
End lin3e90_endd.

Module lin3e93_hd0.
Import lin3s7_blk Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_cells lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm
 lin3e88_dec lin3e88_pure lin3e88_law lin3e90_inv lin3e90_run lin3e90_pair lin3e90_endd List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
(* Seek exactly m reads and then clear any pending zero-cost rounds.
   The rank 2*m + nfrz falls in both cases. *)
Lemma seek_reads f : forall m w, 2 * m + N.to_nat (nfrz w) < f ->
  exists i, readW i w = 4 * m /\ ~ In pBp (itw i w).
Proof.
  induction f as [|f IH]; intros m w F; [lia|].
  destruct (rnd w) as [[x c] e] eqn:E.
  assert (X : rw w = x) by (unfold rw; rewrite E; reflexivity).
  destruct (rnd_law _ _ _ _ E) as (_ & _ & [(-> & Hb & _)|(-> & HF & _)]).
  - destruct m as [|m]; [exists 0; split; [reflexivity|exact Hb]|].
    pose proof (nfrz_rw w) as H. rewrite X in H.
    destruct (IH m x ltac:(lia)) as (i & C & B).
    exists (S i). cbn [readW itw]. rewrite E, X. cbn [snd]. split; [lia|exact B].
  - destruct (IH m x ltac:(lia)) as (i & C & B).
    exists (S i). cbn [readW itw]. rewrite E, X. split; assumption.
Qed.
Theorem jump_any v T Hd m w : Forall (fun d => d <= 1) Hd -> inOK v T w -> w <> [] ->
  (4 * Z.of_nat m <= Ew w)%Z ->
  exists k, (Ew (itw k w) = Ew w - 4 * Z.of_nat m)%Z /\ length (itw k w) = length w /\
    ~ In pBp (itw k w) /\ (okG w -> okG (itw k w)) /\
    (N.of_nat (3 * k) + cellsW (itw k w) = cellsW w + 4 * N.of_nat m)%N /\
    forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(4 * m) *> r) -[tm]->*
      cfgR l (3 * k + n) (rin v Hd (itw k w)) (tc (tin v T (itw k w)) *> r).
Proof.
  intros HH HI NE HE. destruct (seek_reads _ m w (Nat.lt_succ_diag_r _)) as (k & Hk & B).
  destruct (runs_word k w false NE ltac:(cbn [b2z]; lia)) as (c & HC & E & C & R).
  destruct c; [discriminate (HC eq_refl)|]. cbn [b2z b2n hdc] in E, C, R.
  exists k. split; [lia|]. split; [apply itw_length|]. split; [exact B|]. split; [apply okG_itw|].
  split; [lia|]. rewrite <- Hk. exact (R v T Hd HH HI ltac:(discriminate)).
Qed.
Theorem tailnorm v T h W : h <= 1 -> inOK v T W -> W <> [] ->
  (12 * Z.of_nat (length W) <= Ew W + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h))%Z ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\
    (Ew Z + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h') = Ew W + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h) - Z.of_nat c)%Z /\
    c <= 12 * length W /\
    forall l n r, cfgR l n (rin v [h] W) (tc (tin v T W) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (rin v [h'] Z) (tc (tin v T Z) *> r).
Proof.
  intros Hh HI NE HE. destruct (reach_pos W NE) as (i & K & O & J).
  pose proof (readW_le i W) as H.
  destruct (runs_word i W (h =? 0) NE) as (c & HC & E & _ & R).
  { destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb b2z]; lia. }
  assert (Hc : c = true -> h = 0) by (intro C; apply Nat.eqb_eq, HC; exact C).
  exists (if c then 1 else h), (itw i W), i, (readW i W).
  split; [destruct c; lia|]. split; [exact O|]. split; [exact J|]. split; [apply itw_length|].
  split.
  { destruct c; [rewrite (Hc eq_refl)|]; cbn [b2z] in E; lia. }
  split; [lia|].
  assert (HH : Forall (fun d => d <= 1) [h]) by (constructor; [exact Hh|constructor]).
  specialize (R v T [h] HH HI ltac:(intro C; rewrite (Hc C); reflexivity)).
  destruct c; exact R.
Qed.
Lemma fs_hd h W : h <= 1 -> (2 * fs ([h] ++ dg W ++ [0])%nat = 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h) + Ew W)%Z.
Proof.
  intro Hh. unfold fs, fin. cbn [app stD]. unfold step. cbn [fst snd].
  destruct (stD_dg W (Z.of_nat h + 2 * 0) (1 - Z.of_nat h + 2 * 0)) as [A A']. rewrite stD_app.
  destruct (stD (Z.of_nat h + 2 * 0, 1 - Z.of_nat h + 2 * 0)%Z (dg W)) as [s' t']. cbn [stD fst snd] in *. unfold step. cbn [fst snd].
  rewrite p4S. h01 h; lia.
Qed.
Theorem finish2c T Dn m q : T = tE \/ T = t1 -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 2 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs Dn)%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\
    (Ew Z = 2 * fs Dn - Z.of_nat c - 4 * 4 ^ Z.of_nat q * (1 - Z.of_nat h))%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc T *> r).
Proof.
  intros HT HI Hm HL Hq HF.
  destruct (gnorm false T [] HT ltac:(constructor) m Dn 0 (Nat.le_0_l _) Hm HI ltac:(cbn [bodyD]; lia))
    as (k1 & c1 & D' & lo & Hk & Hc & _ & P1 & P2 & P3 & P4 & R).
  cbn [bodyD tipD] in P1, P2, P3, P4, R.
  destruct (PF_form D' P1) as (Hd2 & W & -> & L1 & L2).
  destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [lia| |lia]. assert (LW : length W = q) by lia.
  assert (Hh : h <= 1). { unfold Inv in P2. cbn [app AD] in P2. destruct P2 as [P2 _]. cbn [fst] in P2. pose proof (hf_spec h). destruct h as [|[|h]]; try lia. }
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  pose proof (fs_hd h W Hh) as A.
  destruct (tailnorm false T h W Hh HT HWne ltac:(lia)) as (h' & Z & k & c & B0 & B1 & B2 & B3 & B4 & B5 & R2).
  rewrite LW, p4S in *.
  exists h', Z, (k1 + k), (c1 + c). split; [exact B0|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
  split; [lia|]. split; [lia|].
  intros l n r. rewrite zeros_add. eapply evstep_trans; [apply progress_evstep; apply R|].
  replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact (R2 l (3 * k1 + n) r).
Qed.
End lin3e93_hd0.

Module lin3e54_wake0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e51_blife
 lin3e51_wake.
Lemma c_contact7z : forall l r, l {{B}}> [1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma contact7z l K Y r :
  CBr l K [] ([S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (2%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7z (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
Section WK0.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12.
Lemma life_walk0 D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(6 * Lp p) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD.
  eapply evstep_trans; [apply contact7z|].
  eapply evstep_trans; [exact (Blife_core p Y Hp EY _ N g r HN)|].
  exact (result_digit _ _ _ _ (base l m) D 0 (result_B p ([S0]^^g *> r))).
Qed.
End WK0.
End lin3e54_wake0.

Module lin3zg_core.
(* One touch of an object gives the new register.
   Touches T T' aft obj beh N : one touch of the object: the digits become `aft`, the side T becomes T', N blanks and `beh` stand behind.
   Down e aft o1 o2 u M : what `aft` does: 2 + 2 e new digits, the first sum is 2 * 4^e * snd + u, the potential stays below M.
   touch_core_hd, touch_core_nil : from Down the new register, one head digit or none, for every object which is touched with this `aft`.
   grows : the tactic which proves Down with grow.   word_hd, word_nil : the law of one word from the core. *)
Import lin3s7_blk Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv
 lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Definition Touches (T T' : tailT) (aft : list nat -> list nat) (obj beh : side -> side) (N : nat) : Prop := forall D K l n r, K <> [] -> sweepE [3] (enc D) = End (stkL (0 :: K)) ->
  cfgR l n (enc (2 :: D)) (tc T *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: aft K)) (tc T' *> [S0]^^N *> beh r).
Definition Down (e : nat) (aft : list nat -> list nat) (o1 o2 u : Z) (M : nat -> nat) : Prop := forall K P, K <> [] -> length K <= 2 * P + 1 -> AK (0 :: K) ->
  (o1 <= fst (st (0%nat :: K)))%Z -> (o2 <= snd (st (0%nat :: K)))%Z -> potD 1 (rev (0 :: K)) <= P ->
  Inv (aft K) /\ fs (aft K) = (2 * 4 ^ Z.of_nat e * snd (st (0%nat :: K)) + u)%Z /\ length (aft K) = length K + 2 + 2 * e /\ potD 1 (aft K) <= M P.
Ltac pw := change (4 ^ Z.of_nat 0)%Z with 1%Z in *; change (4 ^ Z.of_nat 1)%Z with 4%Z in *; change (4 ^ Z.of_nat 2)%Z with 16%Z in *.
(* K : the part of the stack that stays, K0 or one digit on K0;  L, B : bounds of its length and of exs K;  leaves the bound of the potential, linear in L * B *)
Ltac grows K0 K F HA HP L B := rewrite pot_zip1 in HP; cbn [potK negb length] in HP; pose proof (exs_potK K0 true); pose proof (exs_potK K0 false);
  let E := fresh in destruct (st K0) as [s t] eqn:E; unfold step in *; cbn [fst snd] in *;
  let I1 := fresh in let I2 := fresh in let I3 := fresh in
  destruct (grow K F B ltac:(cbn [AK]; rewrite ?E; cbn [fst]; hfs; repeat split; first [exact HA|lia]) ltac:(cbn [st]; rewrite E; cbn [AD]; unfold step; cbn [fst snd]; hfs; repeat split; lia)
    ltac:(discriminate) ltac:(cbn [exs]; lia)) as (I1 & I2 & I3);
  split; [exact I1|]; split; [unfold fs; rewrite I2; cbn [st]; rewrite E; cbn [stD]; unfold step; cbn [fst snd]; pw; lia|]; split; [rewrite length_app, length_rev; cbn [length]; lia|];
  eapply Nat.le_trans; [exact I3|]; cbn [potD length Nat.even Nat.sub];
  let Q := fresh in assert (Q : 2 * length K * B <= 2 * L * B) by (apply Nat.mul_le_mono_r; cbn [length]; lia); cbn [length] in Q.
Section Core.
Variables (T T' : tailT) (aft : list nat -> list nat) (e : nat) (o1 o2 u : Z) (M : nat -> nat).
Hypothesis HT : T' = tE \/ T' = t1.
Hypothesis DN : Down e aft o1 o2 u M.
Local Notation F := (4 ^ Z.of_nat e)%Z.
Theorem touch_core_hd h X : h <= 1 -> (0 <= Ew X)%Z -> (2 * o1 <= Ew X)%Z -> (2 * o2 <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1) - 2 - Ew X)%Z ->
  (2 * F * Ew X + 4 * (Z.of_nat (M (length X)) + 1) + 12 * Z.of_nat (length X) + (12 + 12 * Z.of_nat e + 4 * F - 2 * u) <= 8 * F * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + e + length X /\
    (Eh [] Z + Z.of_nat c = -2 * F * Eh [h] X + (2 * u - 4 * F) + 8 * F * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (M (length X) + 1) + 12 * length X + 12 + 12 * e /\
    forall obj beh N, Touches T T' aft obj beh N -> c <= N ->
    forall l n r, cfgR l n (regP [h] X) (tc T *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [] Z) (tc T' *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hh HE HO H2 HS. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4).
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core [] ([h] ++ dg X) 0 (length X) T ltac:(constructor) eq_refl S1 S2) as (j & K2 & D' & _ & B1 & B2 & B3 & B4 & B6 & R1).
  cbn [app rev] in B6, R1. rewrite app_nil_r in B6. rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (NE : K2 <> []) by (intros ->; cbn [length] in LK; lia). pose proof (f_equal (Z.mul F) S4) as S5.
  destruct (DN K2 (length X) NE ltac:(clear - LK;lia) B1 ltac:(h01 h; (clear - HO S3;lia)) ltac:(h01 h; (clear - H2 S4;lia)) B4) as (I1 & I2 & I4 & I3).
  destruct (finish T' [] (aft K2) (M (length X)) (1 + e + length X) HT eq_refl I1 I3 ltac:(clear - I4 LK;lia) ltac:(clear;lia) ltac:(rewrite I2; h01 h; (clear - HS S5;lia))) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A4, I2, !p4S; h01 h; (clear - S5;lia)|]. split; [lia|].
  intros obj beh N TOUCH HR l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' K2 l (3 * j + n) r NE B6)|].
  replace N with (cf + (N - cf)) at 1 by lia. rewrite lin3b1_jump.zeros_add.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem touch_core_nil X : 1 <= length X -> (0 <= Ew X)%Z -> (2 * o1 <= Ew X)%Z -> (2 * o2 <= 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z ->
  (2 * F * Ew X + 4 * (Z.of_nat (M (length X)) + 1) + 32 * Z.of_nat (length X) + (8 + 32 * Z.of_nat e + 4 * F - 2 * u) <= 8 * F * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = e + length X /\
    (Eh [h] Z + Z.of_nat c = -2 * F * Eh [] X + (2 * u - 4 * F) + 4 * F * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (M (length X) + 1) + 32 * length X + 8 + 32 * e /\
    forall obj beh N, Touches T T' aft obj beh N -> c <= N ->
    forall l n r, cfgR l n (regP [] X) (tc T *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [h] Z) (tc T' *> [S0]^^(N - c) *> beh r).
Proof.
  intros LX HE HO H2 HS. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  destruct (preP_core [] (dg X) 0 (length X) T ltac:(constructor) eq_refl S1 S2) as (j & K2 & D' & _ & B1 & B2 & B3 & B4 & B6 & R1).
  cbn [app rev] in B6, R1. rewrite app_nil_r in B6. rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  assert (NE : K2 <> []) by (intros ->; cbn [length] in LK; lia). pose proof (f_equal (Z.mul F) S4) as S5.
  destruct (DN K2 (length X) NE ltac:(lia) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I4 & I3).
  destruct (finish2c T' (aft K2) (M (length X)) (e + length X) HT I1 I3 ltac:(clear - I4 LK;lia) ltac:(clear - LX;lia) ltac:(rewrite I2; clear - HS S5;lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  assert (EF : (4 ^ Z.of_nat (e + length X) = F * 4 ^ Z.of_nat (length X))%Z) by (rewrite Nat2Z.inj_add; apply Z.pow_add_r; lia).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A4, I2, A3, !p4S, EF; h01 h; (clear - S5;lia)|]. split; [lia|].
  intros obj beh N TOUCH HR l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' K2 l (3 * j + n) r NE B6)|].
  replace N with (cf + (N - cf)) at 1 by (clear - HR;lia). rewrite lin3b1_jump.zeros_add.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Core.
(* T, T2 : the sides before and after;  DN : Down for the word;  TO : its touch with 4 + N blanks behind it, for every N *)
Ltac word_run R TO c := intros l n r; let H := fresh in pose proof (R _ _ c (TO c) (le_n c) l n r) as H; rewrite Nat.sub_diag in H; apply progress_evstep; exact H.
Ltac word_hd h X T T2 DN TO := intros Hh HE HS; pose proof (Ew_ub X) as HU; rewrite p4S in HU; pose proof (p4pos (length X));
  destruct (touch_core_hd T T2 _ _ _ _ _ _ ltac:(first [left; reflexivity|right; reflexivity]) DN h X Hh ltac:(lia) ltac:(lia) ltac:(h01 h; lia) ltac:(pw; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R);
  pw; exists Z, k, (4 + c); repeat (split; [first [assumption|lia]|]); word_run R TO c.
Ltac word_nil X T T2 DN TO := intros; assert (LX : 1 <= length X) by (destruct X; cbn in *; lia); pose proof (Ew_ub X) as HU; rewrite p4S in HU; pose proof (p4pos (length X));
  destruct (touch_core_nil T T2 _ _ _ _ _ _ ltac:(first [left; reflexivity|right; reflexivity]) DN X LX ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pw; lia)) as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & R);
  pw; exists h, Z, k, (4 + c); repeat (split; [first [assumption|lia]|]); word_run R TO c.
End lin3zg_core.

Module lin3zg_touch.
(* A register touches any object, for every residue g of the blank in front of it (the core: lin3zg_core).
   Wakes Y far beh N : the object woken behind c = 0 or 1 blanks;  touch_wakes : then it is touched at every residue g <= 3 (aftE).
   touchE_hd, touchE_nil : the four laws on the side tE, frozen words, V words and words with a one behind are instances.
   frozen_wakes : the frozen word wakes.
   Dies, touch_dies, down1, touch1_hd, touch1_nil : the same on the side t1 at the residues 1 and 3 (g = 1 + 2 c), where the object dies in one life of the small register. *)
(* the side tE: the blank g = c or 2 + c *)
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_word lin3c2_coll
 lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e66_t1w lin3e90_dig lin3e90_inv lin3e90_endd lin3zg_core.
Local Open Scope nat_scope.
Definition aftE (g : nat) (K : list nat) : list nat := match g with
  | 0 | 1 => rev K ++ [0; g]
  | S (S c) => match K with [] => [] | b :: K3 => rev (S b :: K3) ++ [1; c] end end.
Definition mE (g q : nat) : nat := match g with 0 => 2 * (2 * q + 1) * q | _ => 2 * (2 * q + 1) * (q + 1) + 4 * q * q + 4 * q + 8 end.
Definition oE (g : nat) : Z := match g with 0 | 1 => 0 | _ => 4 end.
Lemma downE g : g <= 3 -> Down 0 (aftE g) (oE g) 0 (Z.of_nat g) (mE g).
Proof.
  intros Hg K P NE LK (HZ & HA) H1 H2 HP. destruct g as [|[|g]]; [| |destruct K as [|b K]; [congruence|]; destruct HA as [HB HA]; pose proof (hf_spec b); pose proof (hf_spec (S b));
    destruct g as [|[|g]]; [| |lia]]; cbn [st aftE oE length] in *;
  [grows K K [0; 0] HA HP (2 * P + 1) P|grows K K [0; 1] HA HP (2 * P + 1) P|grows K (S b :: K) [1; 0] HA HP (2 * P + 1) (P + 1)|grows K (S b :: K) [1; 1] HA HP (2 * P + 1) (P + 1)];
  cbn [mE]; lia.
Qed.
Section Side.
Variables (g : nat) (obj beh : side -> side) (N : nat).
Hypothesis Hg : g <= 3.
Hypothesis TOUCH : Touches tE tE (aftE g) obj beh N.
Theorem touchE_hd h X : h <= 1 -> (2 * oE g <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE g (length X)) + 1) + 12 * Z.of_nat (length X) + (16 - 2 * Z.of_nat g) <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mE g (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat g) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE g (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> obj r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hh HE HS HR. assert (HO : (0 <= oE g)%Z) by (destruct g as [|[|g']]; cbn [oE]; lia). pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)).
  destruct (touch_core_hd tE tE (aftE g) 0 (oE g) 0 (Z.of_nat g) (mE g) (or_introl eq_refl) (downE g Hg) h X Hh ltac:(lia) ltac:(lia) ltac:(h01 h; lia) ltac:(pw; lia)) as (Z & k & c0 & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c0. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, (R _ _ _ TOUCH). lia.
Qed.
Theorem touchE_nil X : 1 <= length X -> (2 * oE g <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE g (length X)) + 1) + 32 * Z.of_nat (length X) + (12 - 2 * Z.of_nat g) <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mE g (length X) + 1) + 32 * length X + 8 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - Z.of_nat g) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE g (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> obj r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros LX HE HS HR. assert (HO : (0 <= oE g)%Z) by (destruct g as [|[|g']]; cbn [oE]; lia). pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)).
  destruct (touch_core_nil tE tE (aftE g) 0 (oE g) 0 (Z.of_nat g) (mE g) (or_introl eq_refl) (downE g Hg) X LX ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pw; lia)) as (h & Z & k & c0 & A0 & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, k, c0. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, (R _ _ _ TOUCH). lia.
Qed.
End Side.
(* residue 0, where the step is a real one *)
Section Zero.
Variables (obj beh : side -> side) (N : nat).
Hypothesis TOUCH : Touches tE tE (aftE 0) obj beh N.
Theorem touch0_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mE 0 (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hh HE HS HR. pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)).
  destruct (touch_core_hd tE tE (aftE 0) 0 0 0 0 (mE 0) (or_introl eq_refl) (downE 0 (Nat.le_0_l 3)) h X Hh ltac:(lia) ltac:(lia) ltac:(h01 h; lia) ltac:(pw; lia)) as (Z & k & c0 & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c0. repeat (split; [first [assumption|lia]|]). intros. apply (R _ _ _ TOUCH). lia.
Qed.
End Zero.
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
    change (tc tE *> [S0]^^(S (S c)) *> [S1]^^7 *> rs (T1 :: Y) (far r)) with ([S0; S0] *> [S0]^^c *> [S1]^^7 *> rs (T1 :: Y) (far r)).
    eapply evstep_trans; [apply st_merge_end|].
    change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (W c (1 :: rev (1 :: S b :: K3)) l (3 + n) r C); discriminate|].
    cbn [inc_head app rev]. rewrite <- !app_assoc. apply evstep_refl.
Qed.
Lemma frozen_wakes p N g : 1 <= p -> N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  Wakes (fzr p) (fun r => [S0]^^(N + g) *> r) (fun r => trainR (dts p) (Db *> [S0]^^g *> r)) (6 * Lp p).
Proof.
  intros Hp HN [|[|c]] D l m r Hc HD; [exact (life_walk0 p (fzr p) Hp (fzr_eq p) N g HN D l m r HD)|exact (life_walk p (fzr p) Hp (fzr_eq p) N g HN D l m r HD)|lia].
Qed.
(* the side t1, g = 1 + 2 c *)
Definition Dies (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall L r,
  CBr L [] [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* CHr L [] (enc [2]) ([S0]^^N *> beh r).
Lemma frozen_dies p N g : 1 <= p -> N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  Dies (fzr p) (fun r => [S0]^^(N + g) *> r) (fun r => trainR (dts p) (Db *> [S0]^^g *> r)) (6 * Lp p).
Proof.
  intros Hp HN L r. eapply evstep_trans; [exact (contact7 L [] _ _)|].
  eapply evstep_trans; [exact (Blife_core p (fzr p) Hp (fzr_eq p) _ N g r HN)|].
  exact (result_digit _ _ _ _ L [] 1 (result_B p ([S0]^^g *> r))).
Qed.
Definition aft1 (c : nat) (K : list nat) : list nat := match K with [] => [] | b :: K3 => rev (c + b :: K3) ++ [7 + c; 0] end.
Lemma stack_dies c Y far beh N D l m r : c <= 1 -> 6 <= N -> Dies Y far beh N -> D <> [] ->
  CBr (base l m) (2 + c :: stk D) [] ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l m (enc (inc_head D ++ [7 + c; 0])) (tc t1 *> [S0]^^(N - 6) *> beh r).
Proof.
  intros Hc HN W HD. unfold CBr. cbn [rs].
  change ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) with ([S1;S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)).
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
  intros Hc HN W D [|b K3] l n r NE HS; [congruence|]. apply (touch_walk _ _ _ _ _ _ HS). cbn [aft1].
  destruct c as [|[|c]]; [| |lia].
  - change (stkL (0 :: b :: K3)) with (2 :: stkL (b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (stack_dies 0 Y far beh N (1 :: rev (b :: K3)) l (3 + n) r Hc HN W); discriminate|].
    apply evstep_refl.
  - change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
    change (tc t1 *> [S0]^^(1 + 2 * 1) *> [S1]^^7 *> rs (T1 :: Y) (far r)) with ([S1;S0;S0] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)).
    eapply evstep_trans; [apply st_merge1|].
    change (3 :: S (2 + b) :: stkL K3) with (3 :: stkL (S b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (stack_dies 1 Y far beh N (1 :: rev (S b :: K3)) l (3 + n) r Hc HN W); discriminate|].
    apply evstep_refl.
Qed.
Lemma down1 c : c <= 1 -> Down 0 (aft1 c) 4 7 (2 * Z.of_nat c - 14) (mE 1).
Proof.
  intros Hc [|b K] P NE LK; [congruence|]. intros (_ & HB & HA) H1 H2 HP. cbn [st aft1 length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
  destruct c as [|[|c]]; [| |lia]; cbn [Nat.add]; [grows K (b :: K) [7; 0] HA HP (2 * P + 1) (P + 1)|grows K (S b :: K) [8; 0] HA HP (2 * P + 1) (P + 1)]; cbn [mE]; lia.
Qed.
Section Side1.
Variables (c : nat) (Y : list rt) (far beh : side -> side) (N : nat).
Hypothesis Hc : c <= 1.
Hypothesis W : Dies Y far beh N.
Local Notation g := (1 + 2 * c).
Theorem touch1_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 1 (length X)) + 1) + 12 * Z.of_nat (length X) + (44 - 4 * Z.of_nat c) <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mE 1 (length X) + 1) + 12 * length X + 18 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat g) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 1 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(N - 6 - c) *> beh r).
Proof.
  intros Hh HE HS HR. pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)).
  destruct (touch_core_hd t1 t1 (aft1 c) 0 4 7 (2 * Z.of_nat c - 14) (mE 1) (or_intror eq_refl) (down1 c Hc) h X Hh ltac:(lia) ltac:(lia) ltac:(h01 h; lia) ltac:(pw; lia)) as (Z & k & c0 & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c0. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, (R _ _ _ (touch_dies c Y far beh N Hc ltac:(lia) W)). lia.
Qed.
Theorem touch1_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 1 (length X)) + 1) + 32 * Z.of_nat (length X) + (40 - 4 * Z.of_nat c) <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mE 1 (length X) + 1) + 32 * length X + 14 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - Z.of_nat g) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 1 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(N - 6 - c) *> beh r).
Proof.
  intros LX HE HS HR. pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)).
  destruct (touch_core_nil t1 t1 (aft1 c) 0 4 7 (2 * Z.of_nat c - 14) (mE 1) (or_intror eq_refl) (down1 c Hc) X LX ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pw; lia)) as (h & Z & k & c0 & A0 & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, k, c0. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, (R _ _ _ (touch_dies c Y far beh N Hc ltac:(lia) W)). lia.
Qed.
End Side1.
End lin3zg_touch.

Module lin3e93_frz.
Import lin3r_rules lin3d25_train lin3e50_btrain lin3e51_wake.
Local Open Scope nat_scope.
Definition fbehind (p g : nat) (r : side) : side := trainR (dts p) (Db *> [S0]^^g *> r).
Definition mf (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 4 * q * q + 4 * q + 8.
End lin3e93_frz.

Module lin3e90_res.
Import lin3s7_blk Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e15_psi lin3e17_any lin3e82_word lin3e86_obj
 lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endw List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma dn_v1b l K1c : (2 * snd (fin (rev K1c ++ [(l + 2)%nat])) = fst (st (0%nat :: l :: K1c)) - 4)%Z.
Proof.
  unfold fin. rewrite stD_app. assert (E : stD (0, 0)%Z (rev K1c) = st K1c).
  { clear. induction K1c as [|d K IH]; [reflexivity|]. cbn [rev st]. rewrite stD_app, IH. reflexivity. }
  rewrite E. cbn [st stD]. destruct (st K1c) as [s t]. unfold step. cbn [fst snd]. lia.
Qed.
Lemma exs_rev K : K <> [] -> exs K <= potD 1 (rev K).
Proof.
  destruct K as [|f K']; [congruence|]. intros _. rewrite pot_zip1. pose proof (exs_potK K' false). cbn [exs]. nia.
Qed.
Lemma dn_res K P : AK K -> K <> [] -> (0 <= fst (st K))%Z -> (1 <= snd (st K))%Z -> potD 1 (rev K) <= P ->
  Inv (rev K ++ [0; 2; 0]) /\ fs (rev K ++ [0; 2; 0]%nat) = (8 * snd (st K) - 2)%Z /\ potD 1 (rev K ++ [0; 2; 0]) <= 2 * length K * P + 1.
Proof.
  intros HA Hne H1 H2 HP. assert (HJ : J K [0; 2; 0]).
  { split; [exact HA|]. destruct (st K) as [s t]. cbn [AD fst snd] in *. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z.
    cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st K) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. cbn [length Nat.even potD Nat.sub]. rewrite ?Nat.mul_0_r.
    pose proof (potK_exs K false) as Q1. pose proof (exs_rev K Hne) as Q2.
    assert (Q3 : 2 * length K * exs K <= 2 * length K * P) by (apply Nat.mul_le_mono_l; lia). lia.
Qed.
Definition mr (q : nat) : nat := 4 * q * (4 * q * q + 12 * q) + 1.
Theorem endword_V_Dd_g1_law Hd X : hok Hd = true -> X <> [] -> (12 <= Ew X)%Z ->
  (4 * (Z.of_nat (mr (length X)) + 1) + 12 * Z.of_nat (length X) + 48 <= 4 * Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 1) - 28)%Z /\ c <= 4 * (mr (length X) + 1) + 12 * length X + 16 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE HS. pose proof (hok_le Hd HH) as H0.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HSw & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  assert (EM1 : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') 1 ODd = Some (enc (2 :: Hd ++ rev K1c ++ [l + 2]), t1, 0, 0, Some (ODd1, 0))).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HSw, (vend_o _ _ _ _ _ _ Hl HO).
    destruct l as [|[|l]]; [| |lia]; cbn [d11 d011 option_map pushK Nat.add].
    - wp (@nil nat) (K1c ++ rev Hd) 2 (@nil rt) (@nil nat). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp (@nil nat) (K1c ++ rev Hd) 3 (@nil rt) (@nil nat). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  destruct (dn_v1 l K1c (length X) Hl B1 ltac:(lia) B5) as (I1 & I2 & I3). pose proof (dn_v1b l K1c) as I4.
  assert (Hm1 : potD 1 (rev K1c ++ [l + 2]) <= 4 * length X * length X + 12 * length X) by nia.
  assert (Hne1 : rev K1c ++ [l + 2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd H0 _ (rev K1c ++ [l + 2]) Hm1 I1 Hne1) as (j2 & D2 & K & P0 & _ & _ & E2 & P6 & P7 & P8 & P9).
  assert (LK : length K = 2 * length X) by (rewrite P8, length_app, length_rev; cbn [length]; lia).
  assert (HKne : K <> []) by (intro E; subst K; cbn in LK; lia).
  assert (EM2 : ocontact (enc (2 :: Hd ++ D2)) t1 0 ODd1 = Some (enc (2 :: Hd ++ rev K ++ [0; 2; 0]), tE, 4, 0, None)).
  { change (enc (2 :: Hd ++ D2)) with (Tp :: T1 :: enc (Hd ++ D2)). cbn [ocontact]. rewrite (sweep_end _ _ E2).
    cbn [oend o1 o1z d1z option_map pushK]. wp [0] (K ++ rev Hd) 2 [T0] [0].
    rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  unfold fs in I2.
  destruct (dn_res K (4 * length X * length X + 12 * length X) P6 HKne ltac:(rewrite P7; (clear - B3 HU I2;lia)) ltac:(rewrite P7; (clear - B2 HE I4;lia)) P9) as (J1 & J2 & J3).
  assert (Hm2 : potD 1 (rev K ++ [0; 2; 0]) <= mr (length X)) by (unfold mr; rewrite LK in J3; nia).
  destruct (finish tE Hd (rev K ++ [0; 2; 0]) (mr (length X)) (S (length X)) (or_introl eq_refl) HH J1 Hm2
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - LK;lia)) ltac:(clear - LX;lia) ltac:(rewrite J2, P7; (clear - B2 HS I4;lia))) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j2 + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); rewrite J2, P7 in A4; lia|]. split; [lia|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^(4 + cf) *> r) EM1) as RC1. cbn [after] in RC1.
  eapply evstep_trans; [apply progress_evstep; exact RC1|].
  eapply evstep_trans; [exact (tch_P Hd t1 H0 _ _ _ P0 l0 (3 + (3 * j + n)) (ocells ODd1 *> [S0]^^(4 + cf) *> r))|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) ([S0]^^cf *> r) EM2) as RC2. cbn [after] in RC2.
  rewrite lin3b1_jump.zeros_add. eapply evstep_trans; [apply progress_evstep; exact RC2|].
  replace (3 * (k + 1 + j2 + 1 + j) + n) with (3 * k + (3 + (3 * j2 + (3 + (3 * j + n))))) by lia. apply (R l0 _ r).
Qed.
End lin3e90_res.
