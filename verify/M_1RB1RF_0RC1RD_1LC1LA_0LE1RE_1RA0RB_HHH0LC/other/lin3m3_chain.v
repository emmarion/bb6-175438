From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3m3_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e0_sim7.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Lemma ident_cfg l0 n X Y T T' (w : list Sym) r : flat Y ++ tc T' = tc T ++ w ->
  cfgR l0 n X (tc T *> w *> r) = cfgR l0 n (X ++ Y) (tc T' *> r).
Proof.
  intro H. unfold cfgR, CHr. rewrite rs_app.
  assert (E : rs Y (tc T' *> r) = tc T *> w *> r).
  { rewrite rs_flat, <- Str_app_assoc, H, Str_app_assoc. reflexivity. }
  rewrite E. reflexivity.
Qed.
Fixpoint tokz (cs : list Sym) (z : nat) (acc : list rt) : option (list rt * tailT) :=
  match cs with
  | S1 :: S1 :: S1 :: cs' =>
      match z with
      | O => tokz cs' 0 (T0 :: acc)
      | S z' => tokz cs' 0 (T1 :: repeat Tp z' ++ acc)
      end
  | S0 :: cs' => tokz cs' (S z) acc
  | [] => match z with O => Some (rev acc, tE) | _ => None end
  | [S1] => match z with O => Some (rev acc, t1) | _ => None end
  | [S1; S1] => match z with
                | O => Some (rev acc, t11) | S O => Some (rev acc, t011) | S (S O) => Some (rev acc, t0011)
                | _ => None end
  | _ => None
  end.
Fixpoint sym_list_eqb (a b : list Sym) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => sym_eqb x y && sym_list_eqb a' b'
  | _, _ => false
  end.
Lemma sym_list_eqb_eq a : forall b, sym_list_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply sym_eqb_true in H1. subst. f_equal. apply IH, H2.
Qed.
Fixpoint wtake (R : list run) (acc : list Sym) : option (list Sym * N * list run) :=
  match R with
  | (S0, h) :: R' => if (8 <? h)%N then Some (acc, h, R')
                     else if (h =? 0)%N then None else wtake R' (acc ++ repeat S0 (N.to_nat h))
  | (S1, h) :: R' => if (64 <? h)%N then None else if (h =? 0)%N then None else wtake R' (acc ++ repeat S1 (N.to_nat h))
  | [] => None
  end.
Lemma repeat_lpow (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Lemma wtake_spec R : forall acc w h R', wtake R acc = Some (w, h, R') ->
  acc *> den R 0inf = w *> [S0]^^(N.to_nat h) *> den R' 0inf.
Proof.
  induction R as [|[b h0] R IH]; intros acc w h R' Hw; cbn [wtake] in Hw; [discriminate|].
  destruct b.
  - destruct (8 <? h0)%N.
    + injection Hw as <- <- <-. reflexivity.
    + destruct (h0 =? 0)%N; [discriminate|]. rewrite <- (IH _ _ _ _ Hw). cbn [den].
      rewrite Str_app_assoc, repeat_lpow. reflexivity.
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|].
    rewrite <- (IH _ _ _ _ Hw). cbn [den]. rewrite Str_app_assoc, repeat_lpow. reflexivity.
Qed.
Definition canonF (X : list rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm) && rts_eqb X (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm sm))) &&
          tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
