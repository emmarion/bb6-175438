From L3 Require Import b2_to_s3_walk r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump lin3d14_kappa.
Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count lin3b1_jump lin3c3_marker lin3d14_kappa.
From Coq Require Import List Arith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
