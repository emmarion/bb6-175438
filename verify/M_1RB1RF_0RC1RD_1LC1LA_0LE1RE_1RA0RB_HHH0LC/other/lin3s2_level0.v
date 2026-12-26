From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3c7_ovf lin3d1_sim6 lin3d1_cycle lin3d1_level2 lin3d24_leftend lin3d38_level0.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition run_eqb (a b : run) : bool := sym_eqb (fst a) (fst b) && N.eqb (snd a) (snd b).
Fixpoint runs_eqb (A B : list run) : bool :=
  match A, B with
  | [], [] => true
  | a :: A', b :: B' => run_eqb a b && runs_eqb A' B'
  | _, _ => false
  end.
Lemma runs_eqb_eq A : forall B, runs_eqb A B = true -> A = B.
Proof.
  induction A as [|[a n] A IH]; intros [|[b m] B] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. unfold run_eqb in H1. cbn in H1. apply andb_prop in H1 as [H1 H3].
  apply sym_eqb_true in H1. apply N.eqb_eq in H3. subst. f_equal. apply IH, H2.
Qed.
Definition pushm (b : Sym) (n : N) (LL : list run) : list run :=
  match n with
  | N0 => LL
  | _ => match LL with
         | (b', k) :: L' => if sym_eqb b b' then (b', (n + k)%N) :: L' else (b, n) :: LL
         | [] => [(b, n)]
         end
  end.
Lemma pushm_den b n LL r : den (pushm b n LL) r = [b]^^(N.to_nat n) *> den LL r.
Proof.
  destruct n as [|p]; [reflexivity|]. unfold pushm. destruct LL as [|[b' k] L']; [reflexivity|].
  destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'. cbn [den].
  rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Definition normM (R : list run) : list run := fold_right (fun x acc => pushm (fst x) (snd x) acc) [] R.
Lemma normM_den R r : den (normM R) r = den R r.
Proof.
  induction R as [|[b n] R IH]; [reflexivity|]. cbn [normM fold_right fst snd den].
  rewrite pushm_den. fold (normM R). rewrite IH. reflexivity.
Qed.
Definition LL0 : list run := [(S0, 2%N); (S1, 156%N)].
Definition pre0 : list run := rle_cells (S0 :: flat XP ++ tc t1).
Lemma lm_out_LL0 R : lm_out [] 156 XP t1 R = (C, LL0, S1, pre0 ++ R).
Proof. reflexivity. Qed.
Definition preB : list run := normM (pre0 ++ RR0B).
Definition preA : list run := normM (pre0 ++ RR0A ++ RRtr).
Lemma den_preB r : den preB r = den (pre0 ++ RR0B) r.
Proof. apply normM_den. Qed.
Lemma den_preA r : den preA r = den (pre0 ++ RR0A ++ RRtr) r.
Proof. apply normM_den. Qed.
Definition NBN : N := 484302324.
Definition NWN : N := Wstar.
Definition try_L0B (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip preB RR with
    | Some ((S0, g) :: Rr) =>
      if (NBN <=? g)%N then Some ((C, LL0, S1, preA ++ pushm S0 (g - NBN) Rr), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Definition outAO (g : N) (Rr : list run) : list run :=
  preB ++ normM ((S0, NBN + gD + 4)%N :: rle_cells Dw) ++ pushm S0 (g - NWN - 4) Rr.
Definition try_L0A (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip preA RR with
    | Some ((S0, g) :: Rr) =>
      if (NWN + 4 <=? g)%N then Some ((C, LL0, S1, outAO g Rr), 0%N) else None
    | _ => None
    end
    else None
  | _ => None
  end.
Definition try_L0 (c : rcfg) : option (rcfg * N) :=
  match try_L0B c with Some r => Some r | None => try_L0A c end.
Lemma LB_of_progress c c' : c -[tm]->+ c' -> LB c c' 0.
Proof.
  intro H. apply progress_evstep in H. apply multistep_evstep_iff in H. destruct H as [t Ht].
  exists t. split; [lia|exact Ht].
Qed.
Lemma Barr0_eq v : Barr0 v = (C, (den LL0 0inf, S1, den (pre0 ++ RR0B) v)).
Proof. unfold Barr0. rewrite lm_out_LL0. rewrite denoteF_eq. reflexivity. Qed.
Lemma L0B_run g Rr : (NBN <= g)%N ->
  denote (C, LL0, S1, preB ++ (S0, g) :: Rr) -[tm]->+
  denote (C, LL0, S1, preA ++ pushm S0 (g - NBN) Rr).
Proof.
  intro Hg. pose proof (level0_B ([S0]^^(N.to_nat (g - NBN)) *> den Rr 0inf)) as H.
  unfold Barr0, Aarr in H. rewrite !lm_out_LL0, !denoteF_eq in H. rewrite !denote_eq.
  rewrite !den_app, den_preB, den_preA, pushm_den.
  repeat rewrite den_app in H. repeat rewrite den_app.
  cbn [den] in H |- *. rewrite app_lpow_add in H.
  replace (NB + N.to_nat (g - NBN)) with (N.to_nat g) in H by (unfold NB, NBN in *; lia).
  exact H.
Qed.
Lemma L0A_run g Rr : (NWN + 4 <= g)%N ->
  denote (C, LL0, S1, preA ++ (S0, g) :: Rr) -[tm]->+ denote (C, LL0, S1, outAO g Rr).
Proof.
  intro Hg. pose proof (level0_AO ([S0]^^(N.to_nat (g - NWN - 4)) *> den Rr 0inf)) as H.
  unfold Barr0, Aarr in H. rewrite !lm_out_LL0, !denoteF_eq in H. rewrite !denote_eq. unfold outAO.
  rewrite !den_app, den_preB, den_preA, normM_den, pushm_den.
  repeat rewrite den_app in H. repeat rewrite den_app.
  cbn [den] in H |- *. repeat rewrite den_app. rewrite rle_cells_den.
  rewrite app_lpow_add in H.
  replace (NW + 4 + N.to_nat (g - NWN - 4)) with (N.to_nat g) in H by (unfold NW, NWN in *; lia).
  replace (N.to_nat (NBN + gD + 4)) with (NB + (gDn + 4)) by (unfold NB, NBN, gDn; lia).
  rewrite <- app_lpow_add. unfold Dw in H |- *. rewrite !Str_app_assoc. exact H.
Qed.
Theorem try_L0_sound c c' k : try_L0 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold try_L0. destruct (try_L0B c) as [[c1 k1]|] eqn:EB.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. revert EB.
    destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_L0B]; try discriminate.
    destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
    destruct (strip preB RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
    destruct (N.leb_spec NBN g) as [Hg|]; [|discriminate].
    intro H. apply Some_pair_inj in H. destruct H as [<- <-].
    apply strip_spec in E. subst RR. apply LB_of_progress, L0B_run, Hg.
  - destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_L0A]; try discriminate.
    destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
    destruct (strip preA RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
    destruct (N.leb_spec (NWN + 4) g) as [Hg|]; [|discriminate].
    intro H. apply Some_pair_inj in H. destruct H as [<- <-].
    apply strip_spec in E. subst RR. apply LB_of_progress, L0A_run, Hg.
Qed.
