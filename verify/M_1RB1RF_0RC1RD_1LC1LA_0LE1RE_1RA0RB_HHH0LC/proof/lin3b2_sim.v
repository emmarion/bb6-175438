From L3 Require Import b2_to_e25_far2 c0_to_c0_closure.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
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
Definition rest_take (R' : list run) (u : N) : option (list run) :=
  match R' with
  | [] => Some []
  | (S0, g) :: R'' => if (u <=? g)%N then Some (pushn S0 (g - u) R'')
                      else match R'' with [] => Some [] | _ => None end
  | _ => if (u =? 0)%N then Some R' else None
  end.
Lemma rest_take_spec R' u R2 : rest_take R' u = Some R2 -> den R' 0inf = [S0]^^(N.to_nat u) *> den R2 0inf.
Proof.
  unfold rest_take. intro H. destruct R' as [|[[] g] R''].
  - injection H as <-. cbn [den]. symmetry. apply zeros_inf.
  - destruct (N.leb_spec u g).
    + injection H as <-. rewrite pushn_den. cbn [den]. rewrite app_lpow_add. f_equal. f_equal. lia.
    + destruct R''; [|discriminate]. injection H as <-. cbn [den]. rewrite !zeros_inf. reflexivity.
  - destruct (N.eqb_spec u 0); [|discriminate]. injection H as <-. subst u. reflexivity.
Qed.
Definition avail (R' : list run) : option N :=
  match R' with
  | [] => None
  | [(S0, _)] => None
  | (S0, g) :: _ => Some g
  | _ => Some 0%N
  end.
Definition left_split (LL : list run) : option (N * list run) :=
  match LL with
  | (S0, a) :: rest =>
      if (a =? 2)%N then match rest with (S1, n) :: L0 => Some (n, L0) | _ => Some (0%N, rest) end
      else if (2 <? a)%N then Some (0%N, (S0, a - 2)%N :: rest)
      else None
  | _ => None
  end.
Lemma left_split_spec LL n L0 : left_split LL = Some (n, L0) ->
  den LL 0inf = base (den L0 0inf) (N.to_nat n).
Proof.
  unfold left_split, base. destruct LL as [|[[] a] rest]; try discriminate.
  destruct (N.eqb_spec a 2) as [Ha|Ha].
  - subst a. destruct rest as [|[[] k] L0'];
      intro H; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a) as [Hb|Hb]; [|discriminate]. intro H. apply Some_pair_inj in H. destruct H as [<- <-]. cbn [den].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Definition lm_out (L0 : list run) (n : N) (X : list rt) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, rle_cells (S0 :: flat X ++ tc T) ++ R2).
Lemma cfgR_eq l0 n X r : cfgR l0 n X r = (C, (base l0 n, S1, S0 >> flat X *> r)).
Proof. unfold cfgR, CHr. cbn [ls]. rewrite rs_flat. reflexivity. Qed.
Lemma lm_out_den L0 n X T R2 :
  denote (lm_out L0 n X T R2) = cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R2 0inf).
Proof.
  unfold lm_out. rewrite denote_eq, cfgR_eq, den_app, rle_cells_den. cbn [den Str_app].
  rewrite Str_app_assoc. reflexivity.
Qed.
Lemma lm_in LL RR n L0 X T R' : left_split LL = Some (n, L0) ->
  strip (rle_cells (S0 :: flat X ++ tc T)) RR = Some R' ->
  denote (C, LL, S1, RR) = cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R' 0inf).
Proof.
  intros H1 H2. apply strip_spec in H2. subst RR.
  rewrite denote_eq, cfgR_eq, (left_split_spec _ _ _ H1), den_app, rle_cells_den. cbn [Str_app].
  rewrite Str_app_assoc. reflexivity.
Qed.
Definition dmax : N := 8.
Definition qmax : N := 100000.
Fixpoint parse_go (RR : list run) (acc : list nat) {struct RR} : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 =>
    match R1 with
    | (S1, j) :: R2 =>
      if (a <=? dmax)%N then
        let q := (j / 3)%N in let rm := (j mod 3)%N in
        if (q =? 0)%N then
          if (j =? 2)%N then
            (if (a =? 1)%N then Some (rev acc, t011, R2)
             else if (a =? 2)%N then Some (rev acc, t0011, R2) else None)
          else None
        else if (q <=? qmax)%N then
          let acc' := repeat 0%nat (N.to_nat q - 1)%nat ++ N.to_nat a :: acc in
          if (rm =? 0)%N then parse_go R2 acc'
          else if (rm =? 1)%N then Some (rev acc', t1, R2) else Some (rev acc', t11, R2)
        else None
      else Some (rev acc, tE, RR)
    | _ => Some (rev acc, tE, RR)
    end
  | _ => Some (rev acc, tE, RR)
  end.
Definition parse (RR : list run) : option (list nat * tailT) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then
                       match parse_go ((S0, a - 1)%N :: R1) [] with
                       | Some (Dg, T, _) => Some (Dg, T) | None => None end
                     else None
  | _ => None
  end.
Definition room_ok (R' : list run) : bool := match avail R' with None => true | Some g => (24 <=? g)%N end.
Definition try_round (n : N) (L0 : list run) (X : list rt) (T : tailT) (R' : list run) : option (rcfg * N) :=
  match roundT X T with
  | Some (Y, T', c) =>
    match rest_take R' (N.of_nat c) with
    | Some R2 => Some (lm_out L0 (n + 3) Y T' R2, 1%N)
    | None => None
    end
  | None => None
  end.
Definition LB (c c' : Q * tape) (k : N) : Prop := exists t, N.to_nat k <= t /\ c -[tm]->> t / c'.
Lemma try_round_sound n L0 X T R' c' k :
  try_round n L0 X T R' = Some (c', k) ->
  LB (cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R' 0inf)) (denote c') k.
Proof.
  unfold try_round. destruct (roundT X T) as [[[Y T'] c]|] eqn:E1; [|discriminate].
  destruct (rest_take R' (N.of_nat c)) as [R2|] eqn:E2; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply rest_take_spec in E2. rewrite Nat2N.id in E2. rewrite E2, lm_out_den.
  destruct (roundT_steps X T Y T' c (den L0 0inf) (N.to_nat n) (den R2 0inf) E1) as (t & Ht & Hm).
  exists t. split; [exact Ht|]. replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia. exact Hm.
Qed.
