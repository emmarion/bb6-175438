From L3 Require Import b2_to_e25_far2.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3b2_sim.
Import lin3r_rules lin3b2_rle lin3b2_sim.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Ltac st1 := eapply multistep_S; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
Lemma start3 l r : l {{B}}> [0;1] *> r -[tm]->> 3 / ([1] *> l) {{B}}> [1] *> r.
Proof. cbn. do 3 st1. apply multistep_0. Qed.
Lemma trip l r : l {{B}}> [1;1;1] *> r -[tm]->> 3 / ([0;1;1] *> l) {{B}}> r.
Proof. cbn. do 3 st1. apply multistep_0. Qed.
Fixpoint ones (n : nat) : list Sym := match n with O => [] | S n' => 1 :: ones n' end.
Lemma ones_add a b : ones (a + b) = ones a ++ ones b.
Proof. induction a as [|a IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma rep_comm (xs : list Sym) k : concat (repeat xs k) ++ xs = xs ++ concat (repeat xs k).
Proof.
  induction k as [|k IH]; [cbn; rewrite app_nil_r; reflexivity|].
  cbn [repeat concat]. rewrite <- app_assoc, IH. reflexivity.
Qed.
Theorem trips k : forall l r, l {{B}}> ones (3 * k) *> r -[tm]->> (3 * k) / (concat (repeat [0;1;1] k) *> l) {{B}}> r.
Proof.
  induction k as [|k IH]; intros l r; [apply multistep_0|].
  replace (3 * S k) with (3 + 3 * k) by lia. rewrite ones_add.
  change (ones 3) with [1;1;1]. rewrite Str_app_assoc.
  eapply multistep_trans; [apply trip|].
  replace (concat (repeat [0;1;1] (S k)) *> l) with (concat (repeat [0;1;1] k) *> [0;1;1] *> l).
  - apply IH.
  - rewrite <- Str_app_assoc, rep_comm. reflexivity.
Qed.
Definition Vm (m : nat) : list Sym := concat (repeat [0;1;1] (S m)) ++ [1].
Theorem block3 m l r : l {{B}}> [0] *> ones (3 * S m) *> r -[tm]->> (6 + 3 * m) / (Vm m *> l) {{B}}> r.
Proof.
  replace (3 * S m) with (1 + (2 + 3 * m)) by lia. rewrite ones_add. change (ones 1) with [1].
  replace (6 + 3 * m) with (3 + 3 * S m) by lia.
  eapply multistep_trans.
  - change ([0] *> ([1] ++ ones (2 + 3 * m)) *> r) with ([0;1] *> ones (2 + 3 * m) *> r). apply start3.
  - replace ([1] *> ones (2 + 3 * m) *> r) with (ones (3 * S m) *> r)
      by (replace (3 * S m) with (1 + (2 + 3 * m)) by lia; reflexivity).
    unfold Vm. rewrite Str_app_assoc. apply trips.
Qed.
Fixpoint swp3 (fuel : nat) (R : list run) : option (list nat * N * list run) :=
  match fuel with
  | O => None
  | S f =>
    match R with
    | (S1, a) :: (S0, g) :: R' =>
      if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
        let m := N.to_nat (a / 3 - 1) in
        if N.eqb g 1 then
          match R' with
          | (S1, _) :: _ => match swp3 f R' with
                            | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                            | None => Some ([m], g, R') end
          | _ => Some ([m], g, R')
          end
        else if N.ltb 1 g then Some ([m], g, R') else None
      else None
    | _ => None
    end
  end.
Definition blocks (ms : list nat) : list Sym := concat (map (fun m => [0] ++ ones (3 * S m)) ms).
Definition outs (ms : list nat) : list Sym := concat (rev (map Vm ms)).
Definition cnt (ms : list nat) : nat := fold_right (fun m acc => 6 + 3 * m + acc)%nat 0%nat ms.
Theorem sweep3 ms : forall l r, l {{B}}> blocks ms *> r -[tm]->> cnt ms / (outs ms *> l) {{B}}> r.
Proof.
  induction ms as [|m ms IH]; intros l r; [apply multistep_0|].
  unfold blocks, outs. cbn [map concat rev fold_right cnt]. fold (blocks ms).
  rewrite !Str_app_assoc.
  eapply multistep_trans; [apply block3|].
  rewrite concat_app. cbn [concat]. rewrite app_nil_r, Str_app_assoc. apply IH.
Qed.
Lemma ones_lpow n r : ones n *> r = [1]^^n *> r.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [ones Str_app lpow]. rewrite IH. reflexivity. Qed.
Lemma blocks_cons m ms x : blocks (m :: ms) *> x = blocks [m] *> blocks ms *> x.
Proof. unfold blocks. cbn [map concat]. rewrite app_nil_r, Str_app_assoc. reflexivity. Qed.
Lemma swp3_spec fuel : forall R ms g R', swp3 fuel R = Some (ms, g, R') ->
  (1 <= g)%N /\ ms <> [] /\ forall r, [0] *> den R r = blocks ms *> [0]^^(N.to_nat g) *> den R' r.
Proof.
  induction fuel as [|f IH]; intros R ms g R' H; cbn [swp3] in H; [discriminate|].
  destruct R as [|[[] a] [|[[] g0] R1]]; try discriminate.
  destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool eqn:Ea; [|discriminate].
  apply andb_prop in Ea as [Ea1 Ea2]. apply N.ltb_lt in Ea1. apply N.eqb_eq in Ea2.
  set (m := N.to_nat (a / 3 - 1)) in *.
  assert (Ham : N.to_nat a = 3 * S m).
  { unfold m. pose proof (N.div_mod a 3 ltac:(lia)) as D. rewrite Ea2 in D. lia. }
  assert (Hb : forall X, [0] *> den ((S1, a) :: (S0, g0) :: R1) X = blocks [m] *> [0]^^(N.to_nat g0) *> den R1 X).
  { intro X. unfold blocks. cbn [map concat den]. rewrite app_nil_r, Ham, Str_app_assoc, ones_lpow. reflexivity. }
  destruct (N.eqb_spec g0 1) as [->|Hg1].
  - destruct R1 as [|[[] a1] R2]; cbn beta iota in H.
    + injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
    + injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
    + match type of H with context [swp3 ?x ?y] => destruct (swp3 x y) as [[[ms2 g2] R3]|] eqn:E end;
        cbn beta iota in H.
      * injection H as <- <- <-. destruct (IH _ _ _ _ E) as [Hg [_ HR]].
        split; [exact Hg|]. split; [discriminate|]. intro X.
        rewrite Hb, (blocks_cons m ms2). f_equal. rewrite <- HR. reflexivity.
      * injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
  - destruct (N.ltb_spec 1 g0) as [Hg|]; [|discriminate].
    injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
Qed.
Fixpoint pushVm (m : nat) (LL : list run) : list run :=
  match m with O => (S0, 1%N) :: (S1, 3%N) :: LL | S m' => (S0, 1%N) :: (S1, 2%N) :: pushVm m' LL end.
Fixpoint pushOuts (ms : list nat) (LL : list run) : list run :=
  match ms with [] => LL | m :: ms' => pushOuts ms' (pushVm m LL) end.
Lemma pushVm_den m LL X : den (pushVm m LL) X = Vm m *> den LL X.
Proof.
  unfold Vm. induction m as [|m IH]; [reflexivity|].
  cbn [pushVm den]. rewrite IH. cbn [repeat concat]. rewrite <- !Str_app_assoc. reflexivity.
Qed.
Lemma pushOuts_den ms : forall LL X, den (pushOuts ms LL) X = outs ms *> den LL X.
Proof.
  induction ms as [|m ms IH]; intros LL X; [reflexivity|].
  cbn [pushOuts]. rewrite IH, pushVm_den. unfold outs. cbn [map rev]. rewrite concat_app.
  cbn [concat]. rewrite app_nil_r, Str_app_assoc. reflexivity.
Qed.
Definition try_sweep3 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (B, LL, S0, RR) =>
    match swp3 (length RR) RR with
    | Some (ms, g, R') => Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), N.of_nat (cnt ms))
    | None => None
    end
  | _ => None
  end.
Theorem try_sweep3_sound c c' k : try_sweep3 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_sweep3]; try discriminate.
  destruct (swp3 (length RR) RR) as [[[ms g] R']|] eqn:E; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (swp3_spec _ _ _ _ _ E) as [Hg [_ HR]].
  pose proof (sweep3 ms (den LL 0inf) ([0]^^(N.to_nat g) *> den R' 0inf)) as Hrun.
  rewrite <- HR in Hrun.
  exists (cnt ms). split; [lia|].
  rewrite !denote_eq, pushOuts_den, pushn_den.
  replace (N.to_nat g) with (S (N.to_nat (g - 1))) in Hrun by lia.
  exact Hrun.
Qed.
