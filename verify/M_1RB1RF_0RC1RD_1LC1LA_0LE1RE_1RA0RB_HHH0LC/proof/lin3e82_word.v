From L3 Require Import c0_to_c0_closure e12_to_e17_bval e48_to_e88_norm e82_to_e90_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e48_abse lin3e82_tok.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regP (Hd : list nat) (X : list ps) : list rt := enc ((2 :: Hd) ++ dg X ++ [0]).
Definition regV (Hd : list nat) (X : list ps) : list rt := enc (vbody Hd X).
Definition hok (Hd : list nat) : bool := match Hd with [] => true | [h] => h <=? 1 | _ => false end.
Definition hv (Hd : list nat) : Z := match Hd with [h] => Z.of_nat h | _ => 0%Z end.
Definition Eh (Hd : list nat) (X : list ps) : Z := (Ew X - hv Hd * 4 ^ Z.of_nat (S (length X)))%Z.
Lemma hok_le Hd : hok Hd = true -> Forall (fun d => d <= 1) Hd.
Proof.
  destruct Hd as [|h [|h2 Hd]]; cbn [hok]; intro H; try discriminate; [constructor|].
  apply Nat.leb_le in H. constructor; [exact H|constructor].
Qed.
Definition kx (x : ps) : Z := (2 - 2 * edg x)%Z.
Fixpoint gz (w : list ps) : Z := match w with [] => 0%Z | x :: v => (kx x * 4 ^ Z.of_nat (length v) + gz v)%Z end.
Lemma gz_Ew w : (6 * gz w = 4 * 4 ^ Z.of_nat (length w) - 4 - 3 * Ew w)%Z.
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [gz Ew length]. rewrite !p4S. pose proof (p4pos (length v)).
  destruct x; unfold kx; cbn [edg]; lia.
Qed.
Lemma qf_dg w : forall q e, qf (enc (dg w)) (q, e) = (q + Z.of_N (cellsW w) + e * gz w, e * 4 ^ Z.of_nat (length w))%Z.
Proof.
  induction w as [|x v IH]; intros q e.
  - cbn. f_equal; ring.
  - cbn [dg]. rewrite enc_app, qf_app, IH. cbn [cellsW gz length]. rewrite p4S, N2Z.inj_add.
    destruct x; unfold kx; cbn [pdig enc dt repeat app qf fold_right qstep ccl edg]; f_equal; ring.
Qed.
Lemma rl_dg w : rl (enc (dg w)) = 6 * length w + N.to_nat (cellsW w).
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [dg]. rewrite enc_app, rl_app, IH. cbn [cellsW length].
  destruct x; cbn [pdig enc dt repeat app rl rtl ccl]; lia.
Qed.
Definition cV (Hd : list nat) (P : nat) : Z :=
  (match Hd with [] => -28 * 4 ^ Z.of_nat P - 18 * Z.of_nat P + 7 | _ => 44 * 4 ^ Z.of_nat P - 18 * Z.of_nat P - 2 end)%Z.
Definition hc (Hd : list nat) : nat := match Hd with [h] => 3 + h | _ => 0 end.
Lemma hok_cases Hd : hok Hd = true -> Hd = [] \/ Hd = [0] \/ Hd = [1].
Proof.
  destruct Hd as [|h [|h2 Hd]]; cbn [hok]; intro H; try discriminate; [tauto|].
  apply Nat.leb_le in H. destruct h as [|[|h]]; [tauto|tauto|lia].
Qed.
Lemma rl_regP Hd X : hok Hd = true -> rl (regP Hd X) = 6 * length X + N.to_nat (cellsW X) + 8 + hc Hd.
Proof.
  intros HH. unfold regP. rewrite !enc_app, !rl_app, rl_dg.
  destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [enc dt repeat app rl rtl hc]; lia.
Qed.
Lemma snoc_ex (X : list ps) : X <> [] -> exists w x, X = w ++ [x].
Proof. intro H. destruct (exists_last H) as (w & x & E). exists w, x. exact E. Qed.
Lemma Wt_regV Hd X : hok Hd = true -> X <> [] -> (3 * Wt (regV Hd X) (vtail X) = 3 * Eh Hd X + cV Hd (length X))%Z.
Proof.
  intros HH HX. destruct (snoc_ex X HX) as (w & x & ->).
  unfold Wt, regV, vbody, vtail, Eh, cV, QT. rewrite removelast_snoc, last_snoc, Ew_app, length_app.
  change (2 :: Hd ++ dg w ++ [phi_ x]) with ((2 :: Hd) ++ dg w ++ [phi_ x]).
  rewrite !enc_app, !qf_app, !rl_app, rl_dg. cbn [length]. replace (length w + 1) with (S (length w)) by lia.
  rewrite !p4S. pose proof (gz_Ew w) as HG. pose proof (p4pos (length w)).
  destruct x; cbn [phi_ plo tailOf pT vd enc dt repeat app qf fold_right qstep Ew edg length]; rewrite qf_dg;
    (destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [enc dt repeat app qf fold_right qstep fst snd rl rtl hv tlen tc length];
     change (4 ^ Z.of_nat 1)%Z with 4%Z; change (4 ^ Z.of_nat 0)%Z with 1%Z; lia).
Qed.
Lemma rl_regV Hd X : hok Hd = true -> X <> [] ->
  rl (regV Hd X) + tlen (vtail X) = 6 * length X + N.to_nat (cellsW X) + 4 + hc Hd.
Proof.
  intros HH HX. destruct (snoc_ex X HX) as (w & x & ->).
  unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc, length_app, cellsW_app'.
  change (2 :: Hd ++ dg w ++ [phi_ x]) with ((2 :: Hd) ++ dg w ++ [phi_ x]).
  rewrite !enc_app, !rl_app, rl_dg. cbn [length cellsW].
  destruct x; cbn [phi_ plo tailOf enc dt repeat app rl rtl tlen tc length ccl];
    (destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [enc dt repeat app rl rtl hc]; lia).
Qed.
Lemma vtail_V X : isV (vtail X) = true.
Proof. unfold vtail. destruct (plo (last X pA)) as [|[|n]]; reflexivity. Qed.
Fixpoint rteq (X Y : list rt) : bool :=
  match X, Y with
  | [], [] => true
  | x :: X', y :: Y' => (match x, y with Tp, Tp | T0, T0 | T1, T1 => true | _, _ => false end) && rteq X' Y'
  | _, _ => false
  end.
Lemma rteq_eq X : forall Y, rteq X Y = true -> X = Y.
Proof.
  induction X as [|x X IH]; intros [|y Y] H; cbn [rteq] in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite (IH Y H2). destruct x, y; try discriminate; reflexivity.
Qed.
Definition teq (S T : tailT) : bool := Nat.eqb (tlen S) (tlen T).
Lemma teq_eq S T : teq S T = true -> S = T.
Proof. destruct S, T; cbn; intro H; try discriminate; reflexivity. Qed.
Fixpoint undig (k : nat) (X : list rt) : option (list nat) :=
  match X with
  | [] => match k with O => Some [] | _ => None end
  | Tp :: X' => undig (S k) X'
  | T1 :: X' => match undig 0 X' with Some Dg => Some (S k :: Dg) | None => None end
  | T0 :: X' => match k with O => match undig 0 X' with Some Dg => Some (0 :: Dg) | None => None end | _ => None end
  end.
Definition pof (a b : nat) : option ps :=
  match a, b with
  | 1, 0 => Some lin3k_phi.pA | 1, 1 => Some pB | 1, 2 => Some pBp | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp
  | _, _ => None
  end.
Fixpoint prs (Dg : list nat) : option (list ps) :=
  match Dg with
  | [] => Some []
  | a :: Dr => match Dr with
               | b :: Ds => match pof a b, prs Ds with Some x, Some w => Some (x :: w) | _, _ => None end
               | [] => None
               end
  end.
Definition lo (T : tailT) : option nat := match T with t11 => Some 0 | t011 => Some 1 | t0011 => Some 2 | _ => None end.
Definition splitH (Dg : list nat) : option (list nat * list ps) :=
  if Nat.even (length Dg) then match prs Dg with Some Z => Some ([], Z) | None => None end
  else match Dg with h :: Dr => match prs Dr with Some Z => Some ([h], Z) | None => None end | [] => None end.
Definition cand (Y : list rt) (T : tailT) : option (list nat * list ps) :=
  match undig 0 Y with
  | Some (2 :: Dg) =>
    match lo T with
    | Some b => splitH (Dg ++ [b])
    | None => match rev_append Dg [] with 0 :: Rv => splitH (rev_append Rv []) | _ => None end
    end
  | _ => None
  end.
Definition chk (Y : list rt) (T : tailT) (Hd : list nat) (Z : list ps) : bool :=
  (okI Z && hok Hd &&
   (if isV T then (match Z with [] => false | _ => true end) && rteq Y (regV Hd Z) && teq (vtail Z) T else rteq Y (regP Hd Z)))%bool.
Definition decode (Y : list rt) (T : tailT) : option (list nat * list ps) :=
  match cand Y T with Some (Hd, Z) => if chk Y T Hd Z then Some (Hd, Z) else None | None => None end.
Definition regK (T : tailT) (Hd : list nat) (Z : list ps) : list rt := if isV T then regV Hd Z else regP Hd Z.
Lemma decode_ok Y T Hd Z : decode Y T = Some (Hd, Z) ->
  okG Z /\ (1 <= idx Z)%N /\ hok Hd = true /\ Y = regK T Hd Z /\ (isV T = true -> vtail Z = T /\ Z <> []).
Proof.
  unfold decode. destruct (cand Y T) as [[Hd0 Z0]|]; [|discriminate]. destruct (chk Y T Hd0 Z0) eqn:EC; [|discriminate].
  intro H. inversion H; subst. unfold chk in EC. apply andb_prop in EC as [EC E3]. apply andb_prop in EC as [E1 E2].
  destruct (okI_ok _ E1) as [A B]. split; [exact A|]. split; [exact B|]. split; [exact E2|]. unfold regK.
  destruct (isV T).
  - apply andb_prop in E3 as [E3 E5]. apply andb_prop in E3 as [E3 E4]. split; [exact (rteq_eq _ _ E4)|].
    intros _. split; [exact (teq_eq _ _ E5)|]. destruct Z; [discriminate|discriminate].
  - split; [exact (rteq_eq _ _ E3)|]. discriminate.
Qed.
Definition stop (Y : list rt) (T : tailT) : bool := match decode Y T with Some _ => true | None => false end.
Definition tin (v : bool) (T : tailT) (X : list ps) : tailT := if v then vtail X else T.
Definition rin (v : bool) (Hd : list nat) (X : list ps) : list rt := if v then regV Hd X else regP Hd X.
Definition inOK (v : bool) (T : tailT) (X : list ps) : Prop := if v then X <> [] else T = tE \/ T = t1.
