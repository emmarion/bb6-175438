From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_word lin3e48_abse.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pb (b : N) : ps := if b =? 0 then pC else if b =? 1 then pD else pDp.
Lemma pb_cases b : b <= 2 -> (b = 0 /\ pb b = pC) \/ (b = 1 /\ pb b = pD) \/ (b = 2 /\ pb b = pDp).
Proof.
  intro H. destruct (N.eq_dec b 0) as [->|]; [left; auto|]. destruct (N.eq_dec b 1) as [->|]; [right; left; auto|].
  right; right. assert (b = 2) by lia. subst. auto.
Qed.
Lemma cells_pb X b : b <= 2 -> cellsW (X ++ [pb b]) = cellsW X + b.
Proof. intro H. rewrite cellsW_app'. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition rg (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0])%nat.
Hypothesis Jmp : forall P w X D G l n rr, okG w -> okG X -> length w = P -> length X = P -> 1 <= idx w -> 1 <= idx X ->
  (Ev w - Ev X = Z.of_N D)%Z -> 1 <= D -> D <= G ->
  idx X <= idx w /\
  cfgR l n (rg w) (tc tE *> [S0]^^(N.to_nat G) *> rr) -[tm]->+
  cfgR l (3 * N.to_nat (idx w - idx X) + n) (rg X) (tc tE *> [S0]^^(N.to_nat (G - D)) *> rr).
Fixpoint rndG (fuel : nat) (w : list ps) (g j : N) : option (list ps * N * N) :=
  if g <? 4 then Some (w, g, j) else
  match fuel with
  | O => None
  | S f => match rnd w with (w', false, e) => rndG f w' (if e then g - 4 else g) (j + 1) | _ => None end
  end.
Lemma normG_runT fuel : forall Z j k Zf j' k' l n r, normG fuel Z j k = Some (Zf, j', k') ->
  cfgR l n (rg Z) (tc tE *> [S0]^^(4 * N.to_nat (k' - k)) *> r) -[tm]->*
  cfgR l (3 * N.to_nat (j' - j) + n) (rg Zf) (tc tE *> r).
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' l n r H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; replace (k - k) with 0 by lia; replace (j - j) with 0 by lia; apply evstep_refl); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (normG_val _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hk & Hj).
  pose proof (IH _ _ _ _ _ _ l (3 + n)%nat r H) as R2.
  destruct e.
  - replace (4 * N.to_nat (k' - k))%nat with (4 + 4 * N.to_nat (k' - (k + 1)))%nat by lia. rewrite lpow_add, Str_app_assoc.
    pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - (k + 1))) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
  - pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - k)) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
Qed.
Definition SMALL : N := 256.
Definition adv (P : nat) (Tw : Z) (w : list ps) (G : N) : option (list ps * N) :=
  if G <? SMALL then
    match rndG 200 w G 0 with Some (X, b, _) => Some (X, b) | None => None end
  else
    match normG 6 w 0 0 with
    | Some (Z, _, k) =>
      let G' := G - 4 * k in
      let b := G' mod 4 in
      match candX P (Tw - Z.of_N (4 * k) - Z.of_N (G' - b)) with Some X => Some (X, b) | None => None end
    | None => None
    end.
Lemma ident_m w b l n r : b <= 2 ->
  cfgR l n (rg w) (tc tE *> [S0]^^(N.to_nat b) *> mk6 *> r) = cfgR l n (rg (w ++ [pb b])) (tc tE *> r).
Proof.
  intro H. rewrite (mark_ident (rg w) tE (N.to_nat b) (dgt (N.to_nat b) ++ [T0]) tE l n r eq_refl). f_equal.
  unfold rg. rewrite dg_app, !enc_app.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; rewrite <- ?app_assoc; reflexivity.
Qed.
End TE.
Lemma regET_phi P w : okG w -> length w = P -> enc (fst (phiFN (FE P tE) (idx w))) = rg [] w.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
