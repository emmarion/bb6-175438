From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e82_tok lin3e90_dig lin3e90_inv.
From Coq Require Import List Arith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
