(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure e12_to_e17_bval e90_dig_to_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e82_tok.
Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count lin3b1_jump lin3c3_marker lin3d14_kappa.
Definition Wt (X : list rt) (T : tailT) : Z := (fst (QT X T) - Z.of_nat (rl X + tlen T))%Z.
Definition vn (T : tailT) : nat := match T with tE | t1 => 0 | _ => 2 end.
Definition Nd (X : list rt) (T : tailT) : nat := ndig X + vn T.
Lemma snd_qf X : forall q e, snd (qf X (q, e)) = (e * (-2) ^ Z.of_nat (ndig X))%Z.
Proof.
  induction X as [|x X IH]; intros q e.
  - cbn. lia.
  - change (qf (x :: X) (q, e)) with (qstep x (qf X (q, e))). specialize (IH q e).
    destruct (qf X (q, e)) as [q1 e1]. cbn [snd] in IH. subst e1.
    destruct x; cbn [qstep snd ndig]; rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r by lia; lia.
Qed.
Lemma snd_pT T : snd (pT T) = ((-2) ^ Z.of_nat (vn T))%Z.
Proof. destruct T; reflexivity. Qed.
Lemma snd_QT X T : snd (QT X T) = ((-2) ^ Z.of_nat (Nd X T))%Z.
Proof.
  unfold QT, Nd. destruct (pT T) as [q e] eqn:E. rewrite snd_qf. pose proof (snd_pT T) as H. rewrite E in H. cbn [snd] in H.
  rewrite H, Nat2Z.inj_add, Z.pow_add_r by lia. lia.
Qed.
Lemma m2_inj a b : ((-2) ^ Z.of_nat a = (-2) ^ Z.of_nat b)%Z -> a = b.
Proof.
  intro H. apply (f_equal Z.abs) in H. rewrite !Z.abs_pow in H. change (Z.abs (-2)) with 2%Z in H.
  apply Z.pow_inj_r in H; lia.
Qed.
Lemma Nd_round X T Y T' c : roundT X T = Some (Y, T', c) -> Nd Y T' = Nd X T.
Proof.
  intro H. apply roundT_q in H. apply (f_equal snd) in H. unfold shiftq in H. cbn [snd] in H.
  rewrite !snd_QT in H. exact (m2_inj _ _ H).
Qed.
Lemma Wt_round X T Y T' c : roundT X T = Some (Y, T', c) -> Wt Y T' = (Wt X T - Z.of_nat c)%Z.
Proof.
  intro H. pose proof (roundT_q _ _ _ _ _ H) as Hq. pose proof (roundT_cells _ _ _ _ _ H) as Hc.
  unfold Wt. rewrite Hq. unfold shiftq. cbn [fst]. lia.
Qed.
Lemma roundT_tail X T Y T' c : roundT X T = Some (Y, T', c) -> (T = tE -> T' = tE) /\ (T = t1 -> T' = t1).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |]; [| |discriminate].
  - destruct (walk K W'); [|discriminate]. inversion H; subst. tauto.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W'); [|discriminate]. inversion H; subst.
    split; intros ->; cbn [endT] in He;
      (destruct K as [|t K]; [discriminate|]; destruct (3 <=? t);
       [inversion He; subst; reflexivity|destruct (t =? 2); [|discriminate]; destruct K; [discriminate|]; inversion He; subst; reflexivity]).
Qed.
Definition isV (T : tailT) : bool := match T with t11 | t011 | t0011 => true | _ => false end.
Definition tk (T : tailT) : nat := match T with tE => 0 | t1 => 1 | _ => 2 end.
Lemma roundT_V X T Y T' c : roundT X T = Some (Y, T', c) -> isV T = true -> isV T' = true /\ (c = 0 \/ c = 4).
Proof.
  intros H HV. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |]; [| |discriminate].
  - destruct (walk K W'); [|discriminate]. inversion H; subst. tauto.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W'); [|discriminate]. inversion H; subst.
    destruct T; try discriminate; cbn [endT] in He; try (inversion He; subst; cbn [isV]; tauto).
    destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [inversion He; subst; cbn [isV]; tauto|].
    destruct (t =? 2); [|discriminate]. destruct K; [discriminate|]. inversion He; subst. cbn [isV]. tauto.
Qed.
Lemma roundT_tk X T Y T' c : roundT X T = Some (Y, T', c) -> tk T' = tk T.
Proof.
  intro H. destruct (roundT_tail _ _ _ _ _ H) as [A B]. destruct T; try (rewrite (A eq_refl); reflexivity);
    try (rewrite (B eq_refl); reflexivity); destruct (roundT_V _ _ _ _ _ H eq_refl) as [C _]; destruct T'; try discriminate; reflexivity.
Qed.
Definition rp (j j' : nat) (a b : Q * tape) : Prop := (j' = j /\ a = b) \/ (j < j' /\ a -[tm]->+ b).
Lemma rp_trans j1 j2 j3 a b c : rp j1 j2 a b -> rp j2 j3 b c -> rp j1 j3 a c.
Proof.
  intros [[-> ->]|[H1 R1]] [[-> ->]|[H2 R2]].
  - left. split; reflexivity.
  - right. split; assumption.
  - right. split; assumption.
  - right. split; [lia|exact (progress_trans _ _ _ _ R1 R2)].
Qed.
Lemma zsplit a b (r : side) : [S0]^^(a + b) *> r = [S0]^^a *> [S0]^^b *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Definition mabs (X : list rt) (T : tailT) (g : nat) : option (list rt * tailT * nat * nat) :=
  match idw T g with
  | Some (Z, T') => Some (X ++ Z, T', 0, 0)
  | None => match mcontact X T g with Some (Y, T', c) => Some (Y, T', c, 1) | None => None end
  end.
Lemma mabs_run X T g Y T' c d l n r : mabs X T g = Some (Y, T', c, d) ->
  rp n (3 * d + n) (cfgR l n X (tc T *> [S0]^^g *> mk6 *> [S0]^^c *> r)) (cfgR l (3 * d + n) Y (tc T' *> r)).
Proof.
  unfold mabs. destruct (idw T g) as [[Z T0']|] eqn:EI.
  - intro H. inversion H; subst. left. split; [reflexivity|]. exact (mark_ident X T g Z T' l n r EI).
  - destruct (mcontact X T g) as [[[Y0 T0'] c0]|] eqn:EM; [|discriminate]. intro H. inversion H; subst.
    right. split; [lia|]. exact (mcontact_sound _ _ _ _ _ _ l n r EM).
Qed.
Fixpoint mpost (stop : list rt -> tailT -> bool) (fuel : nat) (Y : list rt) (T : tailT) (j c : nat) :
  option (list rt * tailT * nat * nat) :=
  if stop Y T then Some (Y, T, j, c) else
  match fuel with
  | O => None
  | S f => match roundT Y T with Some (Y', T', c') => mpost stop f Y' T' (S j) (c' + c) | None => None end
  end.
Lemma mpost_ok stop fuel : forall Y T j c Y' T' j' c', mpost stop fuel Y T j c = Some (Y', T', j', c') ->
  (forall l n r, rp n (3 * (j' - j) + n) (cfgR l n Y (tc T *> [S0]^^(c' - c) *> r)) (cfgR l (3 * (j' - j) + n) Y' (tc T' *> r))) /\
  j <= j' /\ c <= c' /\ stop Y' T' = true /\ Nd Y' T' = Nd Y T /\
  rl Y' + tlen T' + 3 * (j' - j) = rl Y + tlen T + (c' - c) /\
  (Wt Y' T' + Z.of_nat c' = Wt Y T + Z.of_nat c)%Z /\ tk T' = tk T.
Proof.
  induction fuel as [|f IH]; intros Y T j c Y' T' j' c' H; cbn [mpost] in H; destruct (stop Y T) eqn:ES.
  1, 3: (inversion H; subst; split;
     [intros l n r; replace (j' - j') with 0 by lia; replace (c' - c') with 0 by lia; left; split; reflexivity|];
     split; [lia|]; split; [lia|]; split; [exact ES|]; split; [reflexivity|]; split; [lia|]; split; [lia|reflexivity]).
  - discriminate.
  - destruct (roundT Y T) as [[[Y1 T1'] c1]|] eqn:ER; [|discriminate].
    destruct (IH _ _ _ _ _ _ _ _ H) as (R & Hj & Hc & HS & HN & HC & HW & HTK).
    pose proof (roundT_cells _ _ _ _ _ ER) as C1. pose proof (Wt_round _ _ _ _ _ ER) as W1. pose proof (Nd_round _ _ _ _ _ ER) as N1.
    pose proof (roundT_tk _ _ _ _ _ ER) as TK1.
    split.
    { intros l n r. apply (rp_trans n (3 + n) _ _ (cfgR l (3 + n) Y1 (tc T1' *> [S0]^^(c' - (c1 + c)) *> r))).
      - right. split; [lia|]. replace (c' - c) with (c1 + (c' - (c1 + c))) by lia. rewrite zsplit. apply roundT_sound. exact ER.
      - replace (3 * (j' - j) + n) with (3 * (j' - S j) + (3 + n)) by lia. apply R. }
    split; [lia|]. split; [lia|]. split; [exact HS|]. split; [lia|]. split; [lia|]. split; [lia|]. lia.
Qed.
End lin3e82_tok.

Module lin3e90_run.
Import Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e82_tok lin3e90_dig lin3e90_inv List Arith ZArith Bool ListNotations.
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
    cbn [length Ew]. rewrite !p4S. set (p := (4 ^ Z.of_nat (length v))%Z) in *. split; lia.
Qed.
Theorem gnorm T D0 : T = tE \/ T = t1 -> Forall (fun x => x <= 1) D0 -> forall m D, potD 1 D <= m -> Inv D ->
  (2 * (Z.of_nat m + 1) <= fs D)%Z ->
  exists k c D', 1 <= k <= m + 1 /\ c <= 4 * k /\ PF D' /\ Inv D' /\ length D' = length D /\
    (2 * fs D' = 2 * fs D - Z.of_nat c)%Z /\
    forall l n r, cfgR l n (enc (2 :: D0 ++ D)) (tc T *> [S0]^^c *> r) -[tm]->+ cfgR l (3 * k + n) (enc (2 :: D0 ++ D')) (tc T *> r).
Proof.
  intros HT H0. induction m as [|m IH]; intros D Hm HI HF;
    destruct (round_safe D0 D H0 HI ltac:(lia)) as (D1 & c1 & E1 & E2 & E3 & _ & E4 & E5 & E6);
    pose proof (dround_sound (D0 ++ D) (D0 ++ D1) c1 T HT E1) as HR.
  - destruct E5 as [E5|E5]; [lia|]. exists 1, c1, D1. repeat split; try assumption; try lia.
    intros l n r. exact (roundT_sound _ _ _ _ _ l n r HR).
  - destruct E5 as [E5|E5].
    + destruct (IH D1 ltac:(lia) E2 ltac:(lia)) as (k & c & D' & Hk & Hc & P1 & P2 & P3 & P4 & R).
      exists (S k), (c1 + c), D'. repeat split; try assumption; try lia.
      intros l n r. rewrite zsplit. eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l n _ HR)|].
      replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R.
    + exists 1, c1, D1. repeat split; try assumption; try lia.
      intros l n r. exact (roundT_sound _ _ _ _ _ l n r HR).
Qed.
End lin3e90_run.
