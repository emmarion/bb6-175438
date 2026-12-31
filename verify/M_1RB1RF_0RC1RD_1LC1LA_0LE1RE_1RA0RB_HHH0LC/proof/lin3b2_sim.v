From L3 Require Import b2_to_s3_walk r_to_t_count.
From BusyCoq Require Import Individual62.
From L3 Require lin3b1_jump.
Import lin3r_round lin3t_round lin3b1_jump lin3b2_rle.
From Coq Require Import Lia NArith Bool.

Definition pushc (b : Sym) (LL : list run) : list run :=
  match LL with
  | (b', k) :: L' => if sym_eqb b b' then (b', N.succ k) :: L' else (b, 1%N) :: LL
  | [] => [(b, 1%N)]
  end.
Lemma pushc_den b LL r : den (pushc b LL) r = b >> den LL r.
Proof.
  destruct LL as [|[b' k] L']; [reflexivity|]. unfold pushc.
  destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'.
  cbn [den]. rewrite N2Nat.inj_succ. reflexivity.
Qed.
Fixpoint rle_cells (cs : list Sym) : list run :=
  match cs with [] => [] | b :: cs' => pushc b (rle_cells cs') end.
Lemma rle_cells_den cs r : den (rle_cells cs) r = cs *> r.
Proof. induction cs as [|b cs IH]; [reflexivity|]. cbn [rle_cells Str_app]. rewrite pushc_den, IH. reflexivity. Qed.
Lemma den_app A B r : den (A ++ B) r = den A (den B r).
Proof. induction A as [|[b n] A IH]; [reflexivity|]. cbn [app den]. rewrite IH. reflexivity. Qed.
Fixpoint strip (A RR : list run) : option (list run) :=
  match A, RR with
  | [], _ => Some RR
  | (b, n) :: A', (b', n') :: R' => if sym_eqb b b' && N.eqb n n' then strip A' R' else None
  | _, _ => None
  end.
Lemma strip_spec A : forall RR R', strip A RR = Some R' -> RR = A ++ R'.
Proof.
  induction A as [|[b n] A IH]; intros RR R' H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct RR as [|[b' n'] RR]; [discriminate|].
    destruct (sym_eqb b b') eqn:E1; [|discriminate]. destruct (N.eqb_spec n n'); [|discriminate].
    apply sym_eqb_true in E1. subst. cbn. f_equal. apply IH. exact H.
Qed.
(* A gap before a further, unknown tape is finite. Only a blank
   continuation lets the last gap supply arbitrarily many zeros. *)
Definition gap (e : tapeEdge) (R : list run) : option N :=
  match e, R with
  | BlankEnd, [] | BlankEnd, [(S0, _)] => None
  | _, (S0, g) :: _ => Some g
  | _, _ => Some 0%N
  end.
Definition take_gap (e : tapeEdge) (R : list run) (u : N) : option (list run) :=
  match gap e R with
  | None => Some []
  | Some g =>
    if (u <=? g)%N then
      match R with (S0, _) :: R' => Some (pushm S0 (g - u) R') | _ => Some R end
    else None
  end.
Lemma take_gap_spec e R u R2 r : take_gap e R u = Some R2 ->
  den R (edgeTail e r) = [S0]^^(N.to_nat u) *> den R2 (edgeTail e r).
Proof.
  unfold take_gap. destruct (gap e R) as [g|] eqn:E.
  - destruct (N.leb_spec u g) as [Hu|Hu]; [|discriminate].
    destruct R as [|[[] h] R']; intro H; injection H as <-.
    + destruct e; inversion E. replace u with 0%N by lia. reflexivity.
    + assert (h = g) by (destruct e, R'; inversion E; reflexivity).
      rewrite pushm_den. cbn [den]. rewrite <- lin3b1_jump.zeros_add. f_equal. f_equal. lia.
    + destruct e; inversion E; replace u with 0%N by lia; reflexivity.
  - intro H. injection H as <-. destruct e, R as [|[[] h] [|x R']]; try discriminate;
      cbn [edgeTail den]; rewrite !zeros_inf; reflexivity.
Qed.
Definition left_split (LL : list run) : option (N * list run) :=
  match LL with
  | (S0, a) :: rest =>
      if (a =? 2)%N then match rest with (S1, n) :: L0 => Some (n, L0) | _ => Some (0%N, rest) end
      else if (2 <? a)%N then Some (0%N, (S0, a - 2)%N :: rest)
      else None
  | _ => None
  end.
Lemma left_split_spec LL n L0 : left_split LL = Some (n, L0) ->
  forall r, den LL r = base (den L0 r) (N.to_nat n).
Proof.
  unfold left_split, base. destruct LL as [|[[] a] rest]; try discriminate.
  destruct (N.eqb_spec a 2) as [Ha|Ha].
  - subst a. destruct rest as [|[[] k] L0'];
      intros H r; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a) as [Hb|Hb]; [|discriminate]. intros H r. apply Some_pair_inj in H. destruct H as [<- <-]. cbn [den].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.

(* The cells of a register in run form, written in one pass over its letters. *)
Definition push3 (R : list run) : list run := match R with (S1, k) :: r => (S1, (k + 3)%N) :: r | _ => (S1, 3%N) :: R end.
Lemma push3_den R r : den (push3 R) r = [S1; S1; S1] *> den R r.
Proof.
  destruct R as [|[[] k] R]; [reflexivity|reflexivity|]. cbn [push3 den]. rewrite N.add_comm, N2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity.
Qed.
Fixpoint runs (X : list rt) (R : list run) : list run :=
  match X with
  | [] => R
  | Tp :: X' => pushc S0 (runs X' R) | T0 :: X' => push3 (runs X' R) | T1 :: X' => pushc S0 (push3 (runs X' R)) end.
Lemma runs_den X R r : den (runs X R) r = flat X *> den R r.
Proof.
  induction X as [|x X IH]; [reflexivity|]. destruct x; cbn [runs]; rewrite ?pushc_den, ?push3_den, IH; reflexivity.
Qed.
Definition regR (X : list rt) (T : tailT) : list run := pushc S0 (runs X (rle_cells (tc T))).
Lemma regR_den X T r : den (regR X T) r = S0 >> flat X *> tc T *> r.
Proof. unfold regR. rewrite pushc_den, runs_den, rle_cells_den. reflexivity. Qed.
Definition lm_out (L0 : list run) (n : N) (X : list rt) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, regR X T ++ R2).
Lemma cfgR_eq l0 n X r : cfgR l0 n X r = (C, (base l0 n, S1, S0 >> flat X *> r)).
Proof. unfold cfgR, CHr. cbn [ls]. rewrite rs_flat. reflexivity. Qed.
Definition dmax : N := 8.
Definition qmax : N := 100000.

Lemma lm_out_display L0 n X T R2 l r :
  denoteAt (lm_out L0 n X T R2) l r = cfgR (den L0 l) (N.to_nat n) X (tc T *> den R2 r).
Proof.
  unfold lm_out, denoteAt. rewrite cfgR_eq, den_app, regR_den. reflexivity.
Qed.
