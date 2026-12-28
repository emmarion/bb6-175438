From L3 Require Import b2_to_s3_walk r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
From Coq Require Import List Arith NArith ZArith Bool Streams.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition rd (c : Q * tape) (i : Z) : Sym :=
  match c with (_, (l, s, r)) =>
    if (i =? 0)%Z then s else if (0 <? i)%Z then Str_nth (Z.to_nat (i - 1)) r else Str_nth (Z.to_nat (- i - 1)) l end.
Lemma Str_nth_S {A} k (x : A) s : Str_nth (S k) (Cons x s) = Str_nth k s.
Proof. reflexivity. Qed.
Lemma Str_nth_tl {A} k (s : Stream A) : Str_nth k (tl s) = Str_nth (S k) s.
Proof. reflexivity. Qed.
Lemma step_rd c c' : c -[tm]-> c' -> exists d : Z, (d = 1 \/ d = -1)%Z /\ forall i, i <> 0%Z -> rd c' (i - d) = rd c i.
Proof.
  intro H. inversion H as [q q' s s' l r E|q q' s s' l r E]; subst.
  - exists (-1)%Z. split; [right; reflexivity|]. intros i Hi. unfold move_left, rd.
    destruct (Z.eqb_spec (i - -1) 0) as [E1|E1]; destruct (Z.eqb_spec i 0) as [E2|E2]; try lia.
    + assert (i = -1)%Z by lia. subst i. cbn. reflexivity.
    + destruct (Z.ltb_spec 0 (i - -1)) as [L1|L1]; destruct (Z.ltb_spec 0 i) as [L2|L2]; try lia.
      * replace (Z.to_nat (i - -1 - 1)) with (S (Z.to_nat (i - 1))) by lia. apply Str_nth_S.
      * rewrite Str_nth_tl. f_equal. lia.
  - exists 1%Z. split; [left; reflexivity|]. intros i Hi. unfold move_right, rd.
    destruct (Z.eqb_spec (i - 1) 0) as [E1|E1]; destruct (Z.eqb_spec i 0) as [E2|E2]; try lia.
    + assert (i = 1)%Z by lia. subst i. cbn. reflexivity.
    + destruct (Z.ltb_spec 0 (i - 1)) as [L1|L1]; destruct (Z.ltb_spec 0 i) as [L2|L2]; try lia.
      * rewrite Str_nth_tl. f_equal. lia.
      * replace (Z.to_nat (- (i - 1) - 1)) with (S (Z.to_nat (- i - 1))) by lia. apply Str_nth_S.
Qed.
Lemma run_rd c c' : c -[tm]->* c' ->
  exists (n d : Z), (0 <= n)%Z /\ forall i, (n < Z.abs i)%Z -> rd c' (i - d) = rd c i.
Proof.
  induction 1 as [c|c c1 c2 H1 H2 (n & d & Hn & IH)].
  - exists 0%Z, 0%Z. split; [lia|]. intros i _. f_equal. lia.
  - destruct (step_rd c c1 H1) as (d1 & Hd1 & S1).
    exists (n + 1)%Z, (d1 + d)%Z. split; [lia|]. intros i Hi.
    replace (i - (d1 + d))%Z with ((i - d1) - d)%Z by lia. rewrite IH by lia. apply S1. lia.
Qed.
Definition issq (i : nat) : bool := existsb (fun m => m * m =? i) (seq 0 (S i)).
Lemma issq_true i : issq i = true <-> exists m, m * m = i.
Proof.
  unfold issq. rewrite existsb_exists. split.
  - intros (m & _ & E). apply Nat.eqb_eq in E. eauto.
  - intros (m & E). exists m. split; [apply in_seq; nia|apply Nat.eqb_eq; exact E].
Qed.
CoFixpoint sqs (i : nat) : Stream Sym := Cons (if issq i then S1 else S0) (sqs (S i)).
Lemma sqs_nth k : forall i, Str_nth k (sqs i) = if issq (i + k) then S1 else S0.
Proof.
  induction k as [|k IH]; intro i.
  - replace (i + 0) with i by lia. reflexivity.
  - change (Str_nth (S k) (sqs i)) with (Str_nth k (sqs (S i))). rewrite IH. replace (S i + k) with (i + S k) by lia. reflexivity.
Qed.
Definition WS : Stream Sym := sqs 0.
Lemma WS_nth k : Str_nth k WS = if issq k then S1 else S0.
Proof. unfold WS. rewrite sqs_nth. reflexivity. Qed.
Lemma sq_gap m e : 1 <= e -> e <= m -> issq (m * m + e) = false.
Proof.
  intros H1 H2. destruct (issq (m * m + e)) eqn:E; [|reflexivity]. apply issq_true in E. destruct E as (t & E).
  assert (m < t) by nia. assert (t < S m) by nia. lia.
Qed.
Lemma sq_self m : issq (m * m) = true.
Proof. apply issq_true. eauto. Qed.
Lemma sq_aper (N a b : nat) : (forall k, N <= k -> Str_nth (k + a) WS = Str_nth (k + b) WS) -> a = b.
Proof.
  intro H. destruct (Nat.lt_trichotomy a b) as [L|[E|L]]; [|exact E|]; exfalso.
  - set (m := N + a + b). specialize (H (m * m - a) ltac:(unfold m; nia)).
    replace (m * m - a + a) with (m * m) in H by (unfold m; nia).
    replace (m * m - a + b) with (m * m + (b - a)) in H by (unfold m; nia).
    rewrite !WS_nth, sq_self, sq_gap in H by (unfold m; lia). discriminate.
  - set (m := N + a + b). specialize (H (m * m - b) ltac:(unfold m; nia)).
    replace (m * m - b + b) with (m * m) in H by (unfold m; nia).
    replace (m * m - b + a) with (m * m + (a - b)) in H by (unfold m; nia).
    rewrite !WS_nth, sq_self, sq_gap in H by (unfold m; lia). discriminate.
Qed.
Lemma Str_nth_app {A} (xs : list A) s : forall k, length xs <= k -> Str_nth k (xs *> s) = Str_nth (k - length xs) s.
Proof.
  induction xs as [|x xs IH]; intros k Hk; [cbn; f_equal; lia|].
  destruct k as [|k]; [cbn in Hk; lia|]. cbn [Str_app length]. rewrite Str_nth_S, IH by (cbn in Hk; lia). reflexivity.
Qed.
Definition lf (q : Q) (xs ys : list Sym) (l r : side) : Q * tape := (l <* xs) {{q}}> (ys *> r).
Lemma rd_lf_pos q xs ys l r (i : Z) : (0 <= i)%Z -> rd (lf q xs ys l r) i = Str_nth (Z.to_nat i) (ys *> r).
Proof.
  intro Hi. unfold lf, rd. destruct (Z.eqb_spec i 0) as [E|E]; [subst i; reflexivity|].
  destruct (Z.ltb_spec 0 i); [|lia]. rewrite Str_nth_tl. f_equal. lia.
Qed.
Lemma rd_lf_neg q xs ys l r (i : Z) : (i < 0)%Z -> rd (lf q xs ys l r) i = Str_nth (Z.to_nat (- i - 1)) (xs *> l).
Proof.
  intro Hi. unfold lf, rd. destruct (Z.eqb_spec i 0) as [E|E]; [lia|]. destruct (Z.ltb_spec 0 i); [lia|]. reflexivity.
Qed.
Theorem width_cons q q' xs ys xs' ys' :
  (forall l r, lf q xs ys l r -[tm]->* lf q' xs' ys' l r) -> length xs + length ys = length xs' + length ys'.
Proof.
  intro H. destruct (run_rd _ _ (H WS WS)) as (n & d & Hn & R).
  set (M := Z.to_nat n + Z.to_nat (Z.abs d) + length xs + length ys + length xs' + length ys' + 2).
  assert (ER : (Z.of_nat (length ys) = Z.of_nat (length ys') + d)%Z).
  { assert (HR : forall k, M <= k -> Str_nth (k + (Z.to_nat (Z.of_nat M - d) - length ys')) WS = Str_nth (k + (M - length ys)) WS).
    { intros k Hk. set (i := (Z.of_nat k + Z.of_nat M)%Z).
      pose proof (R i ltac:(unfold i, M in *; lia)) as E.
      rewrite !rd_lf_pos in E by (unfold i, M in *; (clear - Hk;lia)).
      rewrite !Str_nth_app in E by (unfold i, M in *; lia).
      etransitivity; [|etransitivity; [exact E|]]; f_equal; unfold i, M in *; (clear - Hk;lia). }
    apply sq_aper in HR. unfold M in *. lia. }
  assert (EL : (Z.of_nat (length xs') = Z.of_nat (length xs) + d)%Z).
  { assert (HL : forall k, M <= k -> Str_nth (k + (Z.to_nat (Z.of_nat M + d) - length xs')) WS = Str_nth (k + (M - length xs)) WS).
    { intros k Hk. set (i := (- (Z.of_nat k + Z.of_nat M) - 1)%Z).
      pose proof (R i ltac:(unfold i, M in *; lia)) as E.
      rewrite !rd_lf_neg in E by (unfold i, M in *; lia).
      rewrite !Str_nth_app in E by (unfold i, M in *; lia).
      etransitivity; [|etransitivity; [exact E|]]; f_equal; unfold i, M in *; clear;lia. }
    apply sq_aper in HL. unfold M in *. clear - HL;lia. }
  lia.
Qed.
Fixpoint lsL (L : list nat) : list Sym := match L with [] => [] | t :: L' => [S0] ++ [S1]^^t ++ lsL L' end.
Lemma ls_lsL l L : ls l L = l <* lsL L.
Proof.
  induction L as [|t L IH]; [reflexivity|]. cbn [ls lsL]. rewrite IH. rewrite !Str_app_assoc. reflexivity.
Qed.
Fixpoint lsLen (L : list nat) : nat := match L with [] => 0 | t :: L' => S t + lsLen L' end.
Lemma lsL_len L : length (lsL L) = lsLen L.
Proof. induction L as [|t L IH]; [reflexivity|]. cbn [lsL lsLen]. rewrite !length_app. rewrite lpow_length.
  transitivity (1 + (t * 1 + length (lsL L))); [reflexivity|rewrite IH; lia]. Qed.
Lemma lsLen_app A B : lsLen (A ++ B) = lsLen A + lsLen B.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app lsLen]. rewrite IH. lia. Qed.
Definition rsL (R : list rt) : list Sym := flat_map rc R.
Lemma rs_rsL R r : rs R r = rsL R *> r.
Proof. induction R as [|x R IH]; [reflexivity|]. cbn [rs rsL flat_map]. rewrite IH, Str_app_assoc. reflexivity. Qed.
Lemma rsL_len R : length (rsL R) = rl R.
Proof. induction R as [|x R IH]; [reflexivity|]. cbn [rsL flat_map rl]. rewrite length_app, rl_rc. unfold rsL in IH. rewrite IH. reflexivity. Qed.
Lemma CHr_lf l K W ys r : lin3w_wipe.CHr l K W (ys *> r) = lf C (lsL K) ([S1; S0] ++ rsL W ++ ys) l r.
Proof.
  unfold lin3w_wipe.CHr, lf. rewrite ls_lsL, rs_rsL. rewrite !Str_app_assoc. reflexivity.
Qed.
Lemma cfgR_lf l n X ys r : cfgR l n X (ys *> r) = lf C ([S0; S0] ++ [S1]^^n) ([S1; S0] ++ rsL X ++ ys) l r.
Proof.
  unfold cfgR, CHr, base, lf. cbn [ls]. rewrite rs_rsL. rewrite !Str_app_assoc. reflexivity.
Qed.
Theorem width_cfgR n X ys n' X' ys' :
  (forall l r, cfgR l n X (ys *> r) -[tm]->* cfgR l n' X' (ys' *> r)) -> n + rl X + length ys = n' + rl X' + length ys'.
Proof.
  intro H. assert (H' : forall l r, lf C ([S0; S0] ++ [S1]^^n) ([S1; S0] ++ rsL X ++ ys) l r -[tm]->*
                                    lf C ([S0; S0] ++ [S1]^^n') ([S1; S0] ++ rsL X' ++ ys') l r).
  { intros l r. rewrite <- !cfgR_lf. apply H. }
  apply width_cons in H'. rewrite !length_app, !lpow_length, !rsL_len in H'. cbn [length] in H'. lia.
Qed.
Theorem width_cfgR_CHr K n X ys W ys' :
  (forall l r, cfgR (ls l K) n X (ys *> r) -[tm]->* lin3w_wipe.CHr l K W (ys' *> r)) ->
  2 + n + rl X + length ys = rl W + length ys'.
Proof.
  intro H. assert (H' : forall l r, lf C (([S0; S0] ++ [S1]^^n) ++ lsL K) ([S1; S0] ++ rsL X ++ ys) l r -[tm]->*
                                    lf C (lsL K) ([S1; S0] ++ rsL W ++ ys') l r).
  { intros l r. rewrite <- CHr_lf. specialize (H l r). rewrite cfgR_lf, ls_lsL in H.
    unfold lf in *. rewrite Str_app_assoc. exact H. }
  apply width_cons in H'. rewrite !length_app, !lpow_length, !rsL_len in H'. cbn [length] in H'. change sym with Sym in H'. lia.
Qed.
