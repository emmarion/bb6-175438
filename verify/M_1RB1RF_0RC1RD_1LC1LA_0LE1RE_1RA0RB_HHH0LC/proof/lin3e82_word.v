From L3 Require Import b2_to_d1_level2 e17_to_e54_endl r_to_t_count.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e48_abse.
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
Lemma rl_dg w : rl (enc (dg w)) = 6 * length w + N.to_nat (cellsW w).
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [dg]. rewrite enc_app, rl_app, IH. cbn [cellsW length].
  destruct x; cbn [pdig enc dt repeat app rl rtl ccl]; lia.
Qed.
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
Lemma rl_regV_all Hd X : X <> [] ->
  rl (regV Hd X) + tlen (vtail X) = 6 * length X + N.to_nat (cellsW X) + 4 + rl (enc Hd).
Proof.
  intros HX. destruct (snoc_ex X HX) as (w & x & ->).
  unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc, length_app, cellsW_app.
  change (2 :: Hd ++ dg w ++ [phi_ x]) with ((2 :: Hd) ++ dg w ++ [phi_ x]).
  rewrite !enc_app, !rl_app, rl_dg. cbn [length cellsW].
  destruct x; cbn [phi_ plo tailOf enc dt repeat app rl rtl tlen tc length ccl];
    lia.
Qed.
Lemma rl_regV Hd X : hok Hd = true -> X <> [] ->
  rl (regV Hd X) + tlen (vtail X) = 6 * length X + N.to_nat (cellsW X) + 4 + hc Hd.
Proof.
  intros HH HX. rewrite (rl_regV_all Hd X HX).
  destruct (hok_cases Hd HH) as [->|[->| ->]]; reflexivity.
Qed.
Definition tin (v : bool) (T : tailT) (X : list ps) : tailT := if v then vtail X else T.
Definition rin (v : bool) (Hd : list nat) (X : list ps) : list rt := if v then regV Hd X else regP Hd X.
Definition inOK (v : bool) (T : tailT) (X : list ps) : Prop := if v then X <> [] else T = tE \/ T = t1.
