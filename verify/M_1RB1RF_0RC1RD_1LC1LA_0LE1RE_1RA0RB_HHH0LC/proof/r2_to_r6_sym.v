(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk d18_to_d26_hand e0_to_e0_fastphi e1b_to_e1b_sim8 r_to_t_count.
From L3 Require lin3d38_level0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s2_level0.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3c7_ovf lin3d1_sim6 lin3d1_cycle lin3d1_level2 lin3d24_leftend lin3d38_level0.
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
End lin3s2_level0.

Module lin3s3_ret.
Import lin3r_rules lin3r_round lin3b2_rle lin3d1_cycle lin3d24_leftend lin3s2_level0.
Fixpoint stackN (Tk : list N) : list run :=
  match Tk with [] => [] | t :: Tk' => (S0, 1%N) :: (S1, t) :: stackN Tk' end.
Lemma stackN_den Tk L r : den (stackN Tk ++ L) r = ls (den L r) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; [reflexivity|]. cbn [stackN app den map ls]. rewrite IH. reflexivity.
Qed.
Definition KAR : list run := stackN KA_N.
Lemma KAR_den r : den KAR r = ls r KA.
Proof. unfold KAR. pose proof (stackN_den KA_N [] r) as H. rewrite app_nil_r in H. exact H. Qed.
(* A token occupies two runs. The return rule stops at the saved stack KAR.
   The walk rule reads to the first non-token. *)
Fixpoint parseStack (stop : list run -> bool) (LL : list run) : list N * list run :=
  if stop LL then ([], LL) else
  match LL with
  | (S0, o) :: (S1, t) :: L' =>
    if (N.eqb o 1 && N.leb 2 t)%bool then
      let '(Tk, Lr) := parseStack stop L' in (t :: Tk, Lr)
    else ([], LL)
  | _ => ([], LL)
  end.
Lemma parseStack_spec stop : forall LL Tk Lr, parseStack stop LL = (Tk, Lr) ->
  LL = stackN Tk ++ Lr /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  fix IH 1. intros [|[[] o] [|[[] t] L']] Tk Lr H; cbn [parseStack] in H;
    destruct (stop _); try (injection H as <- <-; split; [reflexivity|constructor]).
  destruct (N.eqb o 1 && N.leb 2 t)%bool eqn:E; [|injection H as <- <-; split; [reflexivity|constructor]].
  apply andb_prop in E as [E1 E2]. apply N.eqb_eq in E1. apply N.leb_le in E2. subst o.
  destruct (parseStack stop L') as [Tk' Lr'] eqn:E3. injection H as <- <-.
  destruct (IH _ _ _ E3) as [-> HF]. split; [reflexivity|]. cbn [map]. constructor; [lia|exact HF].
Qed.
Fixpoint retV (Tk : list N) (V : list run) : list run :=
  match Tk with
  | [] => V
  | t :: Tk' => retV Tk' (pushm S0 (t - 2) (pushm S1 3 V))
  end.
Lemma rs_tl0_wstep (t : nat) W r : 2 <= t -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (wstep t W)) r = [0]^^(t - 2) *> [1;1;1] *> rs (tl0 W) r.
Proof.
  intros Ht HW. unfold wstep. destruct (t - 2) as [|m] eqn:Em.
  - cbn [repeat app tl0 rs rc lpow Str_app]. reflexivity.
  - cbn [repeat app tl0]. rewrite rs_repP. cbn [rs rc].
    change ([0; 1; 1; 1] *> rs (tl0 W) r) with ([0]^^1 *> [1; 1; 1] *> rs (tl0 W) r).
    rewrite app_lpow_add. rewrite Nat.add_1_r. reflexivity.
Qed.
Lemma retV_den Tk : forall W V r, Forall (le 2) (map N.to_nat Tk) -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 W) r = den V 0inf ->
  rs (tl0 (lin3w_episodes.fw (map N.to_nat Tk) W)) r = den (retV Tk V) 0inf.
Proof.
  induction Tk as [|t Tk IH]; intros W V r HF HW HV; [exact HV|].
  inversion HF as [|x y Ht HF']; subst.
  cbn [map retV]. change (lin3w_episodes.fw (N.to_nat t :: map N.to_nat Tk) W)
    with (lin3w_episodes.fw (map N.to_nat Tk) (wstep (N.to_nat t) W)).
  apply IH; [exact HF'| |].
  - unfold wstep. destruct (N.to_nat t - 2); reflexivity.
  - rewrite rs_tl0_wstep by assumption. rewrite !pushm_den, HV.
    replace (N.to_nat (t - 2)) with (N.to_nat t - 2) by lia. reflexivity.
Qed.
Lemma ls_app3 l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
End lin3s3_ret.

Module lin3s11_tape.
Import lin3b2_rle lin3b2_sim lin3b1_jump.
Inductive titem : Type :=
  | TRun (r : run)
  | TReg (p0 M : nat).
Fixpoint regRuns (p0 M : nat) : list run :=
  match M with
  | O => []
  | S M' => (S0, (6 * LpN p0)%N) :: (S1, 6%N) :: regRuns (Nat.pred p0) M'
  end.
Fixpoint matI (Z : list titem) : list run :=
  match Z with
  | [] => []
  | TRun r :: Z' => r :: matI Z'
  | TReg p0 M :: Z' => regRuns p0 M ++ matI Z'
  end.
Definition scfg : Type := (rcfg * list titem)%type.
Definition appR (c : rcfg) (X : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL, s, RR ++ X).
Definition sden (c : scfg) : Q * tape := let '(c0, Z) := c in denote (appR c0 (matI Z)).
Theorem sden_eq q LL s RR Z :
  sden ((q, LL, s, RR), Z) = (q, (den LL 0inf, s, den RR (den (matI Z) 0inf))).
Proof. cbn [sden appR]. rewrite denote_eq, den_app. reflexivity. Qed.
Theorem sden_nil c : sden (c, []) = denote c.
Proof. destruct c as [[[q LL] s] RR]. cbn [sden appR matI]. rewrite app_nil_r. reflexivity. Qed.
Fixpoint trainS (p0 M : nat) (z : side) : side :=
  match M with
  | O => z
  | S M' => [S0]^^(N.to_nat (6 * LpN p0)) *> [S1]^^6 *> trainS (Nat.pred p0) M' z
  end.
Theorem regRuns_den p0 M z : den (regRuns p0 M) z = trainS p0 M z.
Proof.
  revert p0. induction M as [|M IH]; intro p0; [reflexivity|].
  cbn [regRuns den trainS]. rewrite IH. reflexivity.
Qed.
Theorem gap_pow q : (6 * LpN q + 2 = 2 ^ N.of_nat (2 * q + 3))%N.
Proof.
  pose proof (lin3e0_fastphi.LpN_q q) as H.
  replace (N.of_nat (2 * q + 3)) with (1 + 2 * N.of_nat (S q))%N by lia.
  rewrite N.pow_add_r, N.pow_mul_r. change (2 ^ 2)%N with 4%N. lia.
Qed.
Definition unfold1 (Z : list titem) : option (list run * list titem) :=
  match Z with
  | [] => None
  | TRun r :: Z' => Some ([r], Z')
  | TReg _ O :: Z' => Some ([], Z')
  | TReg p0 (S M) :: Z' =>
    Some ([(S0, (6 * LpN p0)%N); (S1, 6%N)], match M with O => Z' | _ => TReg (Nat.pred p0) M :: Z' end)
  end.
Theorem unfold1_spec Z rs Z' : unfold1 Z = Some (rs, Z') -> matI Z = rs ++ matI Z'.
Proof.
  destruct Z as [|[r|p0 [|M]] Z]; cbn [unfold1]; intro H; try discriminate; injection H as <- <-; [reflexivity..|].
  destruct M as [|M]; reflexivity.
Qed.
Theorem fold1_spec p0 M Z :
  (S0, (6 * LpN (S p0))%N) :: (S1, 6%N) :: matI (TReg p0 M :: Z) = matI (TReg (S p0) (S M) :: Z).
Proof. reflexivity. Qed.
Theorem sden_unfold c Z rs Z' : unfold1 Z = Some (rs, Z') -> sden (c, Z) = sden (appR c rs, Z').
Proof.
  intro H. destruct c as [[[q LL] s] RR]. cbn [sden appR]. rewrite (unfold1_spec _ _ _ H), app_assoc. reflexivity.
Qed.
End lin3s11_tape.

Module lin3s14_ltape.
Import lin3r_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s2_level0 lin3s3_ret lin3s3_walk lin3s11_tape.
Definition tok (q : nat) : N := N.shiftl 1 (N.of_nat (2 * q + 3)).
Lemma tok_eq q : tok q = (6 * LpN q + 2)%N.
Proof. unfold tok. rewrite N.shiftl_1_l. symmetry. apply gap_pow. Qed.
Fixpoint toksN (a m : nat) : list N :=
  match m with O => [] | S m' => 2%N :: tok a :: toksN (S a) m' end.
Lemma toksN_add m1 : forall a m2, toksN a (m1 + m2) = toksN a m1 ++ toksN (a + m1) m2.
Proof.
  induction m1 as [|m1 IH]; intros a m2; cbn [toksN Nat.add app]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. replace (S a + m1)%nat with (a + S m1)%nat by lia. reflexivity.
Qed.
Lemma toksN_ge2 a m : Forall (le 2) (map N.to_nat (toksN a m)).
Proof.
  revert a. induction m as [|m IH]; intro a; cbn [toksN map]; [constructor|].
  constructor; [cbn; lia|]. constructor; [|apply IH].
  rewrite tok_eq. lia.
Qed.
Lemma stackN_app T1 T2 : stackN (T1 ++ T2) = stackN T1 ++ stackN T2.
Proof. induction T1 as [|t T1 IH]; [reflexivity|]. cbn [app stackN]. rewrite IH. reflexivity. Qed.
Inductive litem : Type :=
  | LRuns (l : list run)
  | LTok (a m : nat).
Fixpoint matL (ZL : list litem) : list run :=
  match ZL with
  | [] => []
  | LRuns l :: ZL' => l ++ matL ZL'
  | LTok a m :: ZL' => stackN (toksN a m) ++ matL ZL'
  end.
Definition appL (c : rcfg) (X : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL ++ X, s, RR).
Definition lscfg : Type := (scfg * list litem)%type.
Definition sdenL (c : lscfg) : Q * tape := let '((c0, Z), ZL) := c in sden (appL c0 (matL ZL), Z).
Theorem sdenL_eq q LL s RR Z ZL :
  sdenL (((q, LL, s, RR), Z), ZL) = (q, (den LL (den (matL ZL) 0inf), s, den RR (den (matI Z) 0inf))).
Proof. cbn [sdenL appL]. rewrite sden_eq, den_app. reflexivity. Qed.
Theorem sdenL_nil c Z : sdenL ((c, Z), []) = sden (c, Z).
Proof. destruct c as [[[q LL] s] RR]. cbn [sdenL appL matL]. rewrite app_nil_r. reflexivity. Qed.
Lemma appL_app c X Y : appL (appL c X) Y = appL c (X ++ Y).
Proof. destruct c as [[[q LL] s] RR]. cbn [appL]. rewrite app_assoc. reflexivity. Qed.
Lemma retV_app T1 : forall T2 V, retV (T1 ++ T2) V = retV T2 (retV T1 V).
Proof. induction T1 as [|t T1 IH]; intros T2 V; [reflexivity|]. cbn [app retV]. apply IH. Qed.
Theorem retV_den_gen Tk : forall V z, den (retV Tk V) z = den (retV Tk []) (den V z).
Proof.
  induction Tk as [|t Tk IH]; intros V z; [reflexivity|]. cbn [retV].
  rewrite IH, (IH (pushm S0 (t - 2) (pushm S1 3 []))). f_equal.
  rewrite !pushm_den. reflexivity.
Qed.
(* Returning the token stack reconstructs the register, run for run. *)
Theorem retV_toks m : forall a, retV (toksN a m) [] = regRuns (a + m - 1) m.
Proof.
  induction m as [|m IH]; intro a; [reflexivity|].
  replace (S m) with (m+1) at 1 by lia. rewrite toksN_add,retV_app,IH.
  replace (a + S m - 1) with (a+m) by lia.
  cbn [toksN retV regRuns]. rewrite tok_eq.
  replace (6 * LpN (a+m) + 2 - 2)%N with (6 * LpN (a+m))%N by lia.
  replace (a+m-1) with (Nat.pred (a+m)) by lia.
  assert (P:(1<=LpN (a+m))%N) by (generalize (a+m);intros [|q];cbn [LpN];lia).
  destruct (6 * LpN (a+m))%N eqn:E;[lia|]. destruct m;reflexivity.
Qed.
Theorem walk_gen Tk Lr a Rr : Tk <> [] -> Forall (le 2) (map N.to_nat Tk) -> (2 <= a)%N ->
  LB (denote (C, stackN Tk ++ Lr, S1, (S0, a) :: Rr)) (denote (C, Lr, S1, pushm S0 2 (retV Tk (pushm S0 (a - 2) Rr)))) 0.
Proof.
  intros HT HF Ha.
  set (r := den (pushm S0 (a - 2) Rr) 0inf).
  pose proof (lin3w_wipe.walk2_sound (map N.to_nat Tk) [Tp] (den Lr 0inf) r eq_refl) as H.
  rewrite walk2_all in H by exact HF. cbn [fst snd] in H.
  apply multistep_evstep_iff in H. destruct H as [t Ht].
  assert (E1 : denote (C, stackN Tk ++ Lr, S1, (S0, a) :: Rr) =
               lin3w_wipe.CHr (den Lr 0inf) (map N.to_nat Tk) [Tp] r).
  { rewrite denote_eq, stackN_den. unfold lin3w_wipe.CHr.
    unfold r. rewrite pushm_den. cbn [den rs rc].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite <- app_lpow_add. reflexivity. }
  rewrite E1. exists t. split; [lia|].
  unfold lin3w_wipe.CHr in Ht. cbn [ls] in Ht.
  rewrite denote_eq. rewrite pushm_den.
  rewrite (lin3w_wipe.rs_tl0r _ r (lin3d38_level0.startsPO'_fw (map N.to_nat Tk) [Tp] eq_refl)) in Ht.
  rewrite (retV_den Tk [Tp] (pushm S0 (a - 2) Rr) r HF eq_refl) in Ht by (cbn [tl0 rs]; reflexivity).
  unfold lin3w_wipe.CHr. exact Ht.
Qed.
End lin3s14_ltape.

Module lin3s3_vdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
Definition XV (p s : nat) : list rt := enc (fst (phiVO p s)).
Definition TV (p s : nat) : tailT := snd (phiVO p s).
Lemma vshed_out_split p : 1 <= p -> exists Y,
  enc (fst (endF (FVO (S p)))) = T1 :: T0 :: T1 :: Y /\ Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\
  snd (endF (FVO (S p))) = TV p (2 * Lp p - 1).
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5.
  assert (EB : blk (S p) (Lp (S p) - 1) = pA :: blk p (Lp p - 2)).
  { cbn [Lp]. replace (4 * Lp p + 1 - 1) with (4 * Lp p) by lia.
    rewrite (blkS_A p) by lia. f_equal. f_equal. lia. }
  destruct (blk_split p (Lp p - 2) Hp) as (w & x & Hw).
  exists (T0 :: enc (dg w ++ [phi_ x])).
  unfold endF, XV, TV, phiVO, phiVO_hw. cbn [fst snd].
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia.
  cbn [fst snd]. rewrite EB, Hw.
  replace (pA :: w ++ [x]) with ((pA :: w) ++ [x]) by reflexivity.
  rewrite removelast_snoc, last_snoc.
  split; [|split].
  - cbn [dg pdig app enc dt repeat]. reflexivity.
  - unfold vbody. rewrite removelast_snoc, last_snoc. reflexivity.
  - cbn [Nat.eqb snd]. unfold vtail. rewrite !last_snoc. reflexivity.
Qed.
Lemma ms_of_progress c c' : c -[tm]->+ c' -> exists t, c -[tm]->> t / c'.
Proof. intro H. apply progress_evstep in H. apply multistep_evstep_iff in H. exact H. Qed.
Theorem vstep p s0 l0 n : 1 <= p -> s0 <= 2 * Lp (S p) ->
  exists t, S s0 <= t /\
  cfgR l0 n (XV (S p) s0) (tc (TV (S p) s0) *> 0inf) -[tm]->> t /
  cfgR (ls l0 [2; 6 + 3 * s0 + n]) 2 (XV p (2 * Lp p - 2)) (tc (TV p (2 * Lp p - 2)) *> 0inf).
Proof.
  intros Hp Hs.
  assert (HF : famOK (FVO (S p))) by (cbn; lia).
  destruct (phi_life_end (FVO (S p)) s0 0 l0 n 0inf HF ltac:(cbn [maxS]; exact Hs)) as (t1 & Ht1 & H1).
  rewrite zeros_inf in H1. cbn [phiF] in H1. cbn [lpow Str_app] in H1.
  destruct (vshed_out_split p Hp) as (Y & HY1 & HY2 & HY3).
  pose proof (Lp_ge5 p Hp) as H5.
  destruct (conjVO p (2 * Lp p - 1) Hp ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  fold (XV p (2 * Lp p - 1)) in Hc. fold (TV p (2 * Lp p - 1)) in Hc. rewrite <- HY2, <- HY3 in Hc.
  pose proof (shedT_sound l0 (3 * S s0 + n) Y _ _ _ c 0inf Hc) as H2.
  rewrite zeros_inf in H2. rewrite <- HY1 in H2.
  destruct (ms_of_progress _ _ H2) as [t2 Ht2].
  exists (t1 + t2). split; [lia|].
  eapply multistep_trans; [exact H1|].
  rewrite lin3d26_debris.shed_base_ls in Ht2.
  replace (3 + (3 * S s0 + n)) with (6 + 3 * s0 + n) in Ht2 by lia.
  exact Ht2.
Qed.
Definition vKN p k := lin3s14_ltape.toksN (S p) k.
Lemma vKN_snoc k p : vKN p (S k) = vKN p k ++ [2%N; lin3s14_ltape.tok (S (p + k))].
Proof. unfold vKN. replace (S k) with (k+1) by lia. rewrite lin3s14_ltape.toksN_add. reflexivity. Qed.
Lemma tok_nat q : N.to_nat (lin3s14_ltape.tok q) = 6 + 3 * (2 * Lp q - 2) + 2.
Proof. rewrite lin3s14_ltape.tok_eq, LpN_eq. pose proof (Lp_pos q). lia. Qed.
Lemma ls_app4 l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Theorem vdesc k : forall p s0 l0 n, 1 <= p -> s0 <= 2 * Lp (S (p + k)) ->
  exists t, S s0 <= t /\
  cfgR l0 n (XV (S (p + k)) s0) (tc (TV (S (p + k)) s0) *> 0inf) -[tm]->> t /
  cfgR (ls l0 (map N.to_nat (vKN p k) ++ [2; 6 + 3 * s0 + n])) 2
       (XV p (2 * Lp p - 2)) (tc (TV p (2 * Lp p - 2)) *> 0inf).
Proof.
  induction k as [|k IH]; intros p s0 l0 n Hp Hs.
  - rewrite Nat.add_0_r in *. cbn [vKN map app]. exact (vstep p s0 l0 n Hp Hs).
  - replace (S (p + S k)) with (S (S (p + k))) in * by lia.
    destruct (vstep (S (p + k)) s0 l0 n ltac:(lia) Hs) as (t1 & Ht1 & H1).
    destruct (IH p (2 * Lp (S (p + k)) - 2) (ls l0 [2; 6 + 3 * s0 + n]) 2 Hp ltac:(lia)) as (t2 & _ & H2).
    exists (t1 + t2). split; [lia|]. eapply multistep_trans; [exact H1|].
    rewrite vKN_snoc, map_app. cbn [map]. rewrite tok_nat.
    change (N.to_nat 2) with 2.
    rewrite <- app_assoc, ls_app4. cbn [app]. rewrite ls_app4 in H2.
    replace (ls (ls l0 [2; 6 + 3 * s0 + n]) [2; 6 + 3 * (2 * Lp (S (p + k)) - 2) + 2])
      with (ls l0 ([2; 6 + 3 * (2 * Lp (S (p + k)) - 2) + 2] ++ [2; 6 + 3 * s0 + n]))
      by (rewrite ls_app4; reflexivity).
    cbn [app] in *. exact H2.
Qed.
Definition vfin : nat := 1.
Definition XVfin : list rt := Eval vm_compute in XV vfin (2 * Lp vfin - 2).
Definition TVfin : tailT := Eval vm_compute in TV vfin (2 * Lp vfin - 2).
Lemma XVfin_eq : XV vfin (2 * Lp vfin - 2) = XVfin. Proof. vm_compute. reflexivity. Qed.
Lemma TVfin_eq : TV vfin (2 * Lp vfin - 2) = TVfin. Proof. vm_compute. reflexivity. Qed.
Definition try_vdesc (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some [] =>
          match decodeW Dg T with
          | Some (FVO P1, s) =>
            if (Nat.leb 2 P1 && N.leb s (maxSN (FVO P1)) &&
                list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 (FVO P1) s)) &&
                tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 (FVO P1) s)))%bool then
              let K := (vKN vfin (P1 - 2) ++ [2%N; (6 + 3 * s + n)%N]) in
              Some (lm_out (stackN K ++ L0) 2 XVfin TVfin [], (s + 1)%N)
            else None
          | _ => None
          end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_vdesc_sound c c' k : try_vdesc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] sy] RR]. destruct q, sy; cbn [try_vdesc]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|x R']|] eqn:E2; try discriminate.
  destruct (decodeW Dg T) as [[[P0 T0|P0 T0|P0|P1] s]|]; try discriminate.
  destruct (Nat.leb 2 P1 && N.leb s (maxSN (FVO P1)) &&
            list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 (FVO P1) s)) &&
            tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 (FVO P1) s)))%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [EC E6]. apply andb_prop in EC as [EC E5]. apply andb_prop in EC as [E3 E4].
  apply Nat.leb_le in E3. apply N.leb_le in E4. apply list_nat_eqb_eq in E5. apply tail_eqb_eq in E6.
  rewrite lin3e1b_fastphi2.phiFNW2_eq in E5, E6.
  rewrite maxSN_eq in E4. cbn [maxS] in E4.
  rewrite <- (N2Nat.id s) in E5, E6. rewrite phiFN_eq in E5, E6. cbn [phiF] in E5, E6.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  pose proof (lm_in LL RR n L0 (enc Dg) T [] E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). cbn [den].
  rewrite lm_out_den. rewrite <- XVfin_eq, <- TVfin_eq. cbn [den].
  rewrite stackN_den.
  set (p := vfin). set (k0 := P1 - 2).
  assert (EP : P1 = S (p + k0)) by (unfold p, k0, vfin; lia).
  rewrite EP in E4, E5, E6.
  destruct (vdesc k0 p (N.to_nat s) (den L0 0inf) (N.to_nat n) ltac:(unfold p, vfin; lia) ltac:(lia))
    as (t & Ht & Hrun).
  exists t. split; [lia|].
  unfold XV, TV in Hrun. rewrite <- E5, <- E6 in Hrun.
  rewrite map_app in *. cbn [map] in *.
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia.
  change (N.to_nat 2) with 2 in *.
  exact Hrun.
Qed.
End lin3s3_vdesc.

Module lin3s3_fdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
Theorem fstep q T s n G l0 r Y' T' c : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T = Some (Y', T', c) ->
  usedF (FO q T) s s + usedEnd (FO q T) + c <= G ->
  Y' = enc (phiO (q - 1) (2 * Lp (q - 1) - 2)) /\ T' = T /\
  cfgR l0 n (enc (phiO q s)) (tc T *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)))
       (tc T *> [S0]^^(G - (usedF (FO q T) s s + usedEnd (FO q T) + c)) *> r).
Proof.
  intros HT Hq Hs HR HG.
  set (p := q - 1). assert (Eq : q = S p) by (unfold p; lia). rewrite Eq in *.
  replace (S p - 1) with p in * by lia. fold p in HR.
  assert (Hp : 1 <= p) by lia. pose proof (Lp_ge5 p Hp) as H5.
  destruct (conjO p (2 * Lp p - 1) T HT ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc0 by lia.
  rewrite HR in Hc0. injection Hc0 as EY ET Ec. subst Y' T' c0.
  split; [reflexivity|]. split; [reflexivity|].
  set (b := usedF (FO (S p) T) s s + usedEnd (FO (S p) T) + c) in *.
  set (g := G - b).
  assert (EG : G = usedF (FO (S p) T) s s + usedEnd (FO (S p) T) + (c + g)) by (unfold g, b in *; lia).
  rewrite EG.
  assert (HF : famOK (FO (S p) T)) by (cbn; exact HT).
  destruct (phi_life_end (FO (S p) T) s (c + g) l0 n r HF ltac:(cbn [maxS]; exact Hs)) as (t1 & _ & H1).
  cbn [phiF endF fst snd] in H1.
  destruct (shed_out_split p) as (Y & HY1 & HY2).
  rewrite <- HY2 in HR.
  pose proof (shedT_sound l0 (3 * S s + n) Y _ T T c ([S0]^^g *> r) HR) as H2.
  eapply evstep_trans; [apply (without_counter _ _ _ _ H1)|].
  rewrite zeros_add, HY1. apply progress_evstep in H2.
  rewrite lin3d26_debris.shed_base_ls in H2.
  replace (3 + (3 * S s + n)) with (6 + 3 * s + n) in H2 by lia.
  replace (G - b) with g by reflexivity. exact H2.
Qed.
Definition phiOF (q : nat) (x : N) : list nat := lin3e1b_fastphi2.phiONW2 q x.
Lemma phiOF_eq q x : phiOF q (N.of_nat x) = phiO q x.
Proof.
  unfold phiOF. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO q tE) (N.of_nat x)) as E.
  rewrite phiFN_eq in E. cbn [lin3e1b_fastphi2.phiFNW2 phiF] in E. injection E as E. exact E.
Qed.
Definition usedEndF (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T (enc (1 :: 0 :: dg (blkFast q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF_eq q T : usedEndF q T = usedEnd (FO q T).
Proof.
  unfold usedEndF, usedEnd. cbn [phiF endF fst snd].
  change 0%N with (N.of_nat 0). rewrite phiOF_eq.
  rewrite blkFast_eq, lin3e0_fastphi.LpF_eq, LpN_eq. pose proof (Lp_pos q).
  replace (N.of_nat (Lp q) - 1)%N with (N.of_nat (Lp q - 1)) by lia. rewrite blkN_eq. reflexivity.
Qed.
Definition flevel (q : nat) (T : tailT) (s G : N) : option N :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) =>
    let b := (usedFN (FO q T) s s + N.of_nat (usedEndF q T) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
Lemma flevel_spec q T s G b l0 n r : T = tE \/ T = t1 -> 2 <= q -> (s <= 2 * LpN q)%N ->
  flevel q T s G = Some b -> (b <= G)%N /\
  cfgR l0 n (enc (phiO q (N.to_nat s))) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * N.to_nat s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)))
       (tc T *> [S0]^^(N.to_nat (G - b)) *> r).
Proof.
  intros HT Hq Hs H. unfold flevel in H.
  assert (EX : phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1) = phiO (q - 1) (2 * Lp (q - 1) - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp (q - 1)) - 1)%N with (N.of_nat (2 * Lp (q - 1) - 1)) by lia. apply phiOF_eq. }
  rewrite EX in H.
  destruct (roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T) as [[[Y' T'] c]|] eqn:ER; [|discriminate].
  destruct (N.leb_spec (usedFN (FO q T) s s + N.of_nat (usedEndF q T) + N.of_nat c) G) as [Hb|]; [|discriminate].
  injection H as <-. split; [exact Hb|].
  rewrite LpN_eq in Hs.
  pose proof (usedFN_eq (FO q T) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU.
  rewrite EU, usedEndF_eq in Hb |- *.
  destruct (fstep q T (N.to_nat s) n (N.to_nat G) l0 r Y' T' c HT Hq ltac:(lia) ER ltac:(lia)) as (_ & _ & Hrun).
  replace (N.to_nat (G - (N.of_nat (usedF (FO q T) (N.to_nat s) (N.to_nat s)) + N.of_nat (usedEnd (FO q T)) + N.of_nat c)))
    with (N.to_nat G - (usedF (FO q T) (N.to_nat s) (N.to_nat s) + usedEnd (FO q T) + c)) by lia.
  exact Hrun.
Qed.
Fixpoint fdesc (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel q T s G with
      | Some b => fdesc f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N
                        (2%N :: (6 + 3 * s + n)%N :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Theorem fdesc_sound fuel : forall q T s n G acc q' s' n' G' acc' l0 r, T = tE \/ T = t1 -> 1 <= q ->
  (s <= 2 * LpN q)%N ->
  fdesc fuel q T s n G acc = (q', s', n', G', acc') ->
  cfgR (ls l0 (map N.to_nat acc)) (N.to_nat n) (enc (phiO q (N.to_nat s))) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->*
  cfgR (ls l0 (map N.to_nat acc')) (N.to_nat n') (enc (phiO q' (N.to_nat s'))) (tc T *> [S0]^^(N.to_nat G') *> r).
Proof.
  induction fuel as [|f IH]; intros q T s n G acc q' s' n' G' acc' l0 r HT Hq Hs H; cbn [fdesc] in H.
  - injection H as <- <- <- <- <-. apply evstep_refl.
  - destruct (Nat.leb_spec 2 q) as [H2|H2]; [|injection H as <- <- <- <- <-; apply evstep_refl].
    destruct (flevel q T s G) as [b|] eqn:EF; [|injection H as <- <- <- <- <-; apply evstep_refl].
    destruct (flevel_spec q T s G b (ls l0 (map N.to_nat acc)) (N.to_nat n) r HT H2 Hs EF) as [Hb Hrun].
    eapply evstep_trans; [exact Hrun|].
    assert (ES : N.to_nat (2 * lin3e0_fastphi.LpF (q - 1) - 2) = 2 * Lp (q - 1) - 2)
      by (rewrite lin3e0_fastphi.LpF_eq, LpN_eq; lia).
    specialize (IH (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N (2%N :: (6 + 3 * s + n)%N :: acc) q' s' n' G' acc' l0 r HT ltac:(lia)
                  ltac:(rewrite lin3e0_fastphi.LpF_eq; lia) H).
    rewrite ES in IH. cbn [map] in IH.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) in IH by lia.
    change (N.to_nat 2) with 2 in IH. exact IH.
Qed.
Definition fdesc_out (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FO q Tq, s) =>
    if (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (phiOF q s))%bool then
      match fdesc q q T s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (enc (phiOF q' s')) T
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Definition try_fdesc (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => fdesc_out n L0 Dg T G (Some Rt)
        | Some [] => fdesc_out n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma fdesc_bounds fuel : forall q T s n G acc q' s' n' G' acc', 1 <= q -> (s <= 2 * LpN q)%N ->
  fdesc fuel q T s n G acc = (q', s', n', G', acc') -> 1 <= q' /\ (s' <= 2 * LpN q')%N.
Proof.
  induction fuel as [|f IH]; intros q T s n G acc q' s' n' G' acc' Hq Hs H; cbn [fdesc] in H.
  - injection H as <- <- <- <- <-. split; assumption.
  - destruct (Nat.leb_spec 2 q); [|injection H as <- <- <- <- <-; split; assumption].
    destruct (flevel q T s G) as [b|]; [|injection H as <- <- <- <- <-; split; assumption].
    apply (IH (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N _ _ _ _ _ _ ltac:(lia)
             ltac:(rewrite lin3e0_fastphi.LpF_eq; lia) H).
Qed.
Lemma fdesc_out_sound n L0 Dg T G Rt c' k R0 : T = tE \/ T = t1 ->
  fdesc_out n L0 Dg T G Rt = Some (c', k) ->
  den R0 0inf = [S0]^^(N.to_nat G) *> den (match Rt with Some Rr => Rr | None => [] end) 0inf ->
  LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R0 0inf)) (denote c') k.
Proof.
  intros HT H HR0. unfold fdesc_out in H.
  destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (phiOF q s))%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [EC E5]. apply andb_prop in EC as [E3 E4].
  apply Nat.leb_le in E3. apply N.leb_le in E4. apply list_nat_eqb_eq in E5.
  destruct (fdesc q q T s n G []) as [[[[q' s'] n'] G'] acc'] eqn:ED.
  destruct (Nat.ltb q' q); [|discriminate].
  apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite lm_out_den. rewrite stackN_den. rewrite HR0.
  destruct (fdesc_bounds q q T s n G [] q' s' n' G' acc' ltac:(lia) E4 ED) as [Hq' Hs'].
  pose proof (fdesc_sound q q T s n G [] q' s' n' G' acc' (den L0 0inf)
                (den (match Rt with Some Rr => Rr | None => [] end) 0inf) HT ltac:(lia) E4 ED) as R.
  cbn [map ls] in R.
  rewrite E5. rewrite <- (N2Nat.id s), phiOF_eq. rewrite <- (N2Nat.id s'), phiOF_eq.
  apply multistep_evstep_iff in R. destruct R as [t Ht]. exists t. split; [lia|].
  destruct Rt as [Rr|].
  - rewrite pushn_den. exact Ht.
  - cbn [den] in Ht |- *. rewrite !zeros_inf in Ht |- *. rewrite (zeros_inf (N.to_nat G')) in Ht. exact Ht.
Qed.
Theorem try_fdesc_sound c c' k : try_fdesc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_fdesc]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|discriminate].
  assert (HT : T = tE \/ T = t1).
  { apply orb_prop in ET as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. }
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  intro H. apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T R' E1 E2)).
  destruct R' as [|[[] G] Rt]; try discriminate.
  - apply (fdesc_out_sound n L0 Dg T _ None c' k [] HT H). cbn [den]. rewrite zeros_inf. reflexivity.
  - apply (fdesc_out_sound n L0 Dg T G (Some Rt) c' k _ HT H). reflexivity.
Qed.
End lin3s3_fdesc.

Module lin3r2_halt.
Import lin3r_rules.
Definition Dpat (c : Q * tape) : Prop :=
  exists l r, c = (D, (l, S1, Cons S0 (Cons S1 (Cons S0 r)))).
Lemma Dpat_halts : forall l r,
  halts_in tm (D, (l, S1, Cons S0 (Cons S1 (Cons S0 r)))) 3.
Proof.
  intros l r. eexists. split.
  - eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    apply multistep_0.
  - reflexivity.
Qed.
End lin3r2_halt.

Module lin3r6_sym.
Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3s3_walk lin3r2_halt.
Record env := mkEnv { ex : nat -> N; eG : nat -> list N; eT : nat -> list N }.
Definition trainToks (G : list N) : list N := flat_map (fun g => [2%N; g]) G.
Definition img1 (t : nat) (r : side) : side := [0]^^(t - 2) *> [1;1;1] *> r.
Fixpoint imgS (K : list nat) (r : side) : side :=
  match K with [] => r | t :: K' => imgS K' (img1 t r) end.
Fixpoint imgR (H : list N) (d : N) (r : side) : side :=
  match H with [] => r | h :: H' => [0]^^(N.to_nat (h - 2 - d)) *> [1]^^6 *> imgR H' 0 r end.
Record bnds := mkB { bx : list (nat * N); bg : list (nat * N); bt : list nat }.
Definition wfE (Bd : bnds) (e : env) : Prop :=
  Forall (fun p => (snd p <= ex e (fst p))%N) (bx Bd) /\
  Forall (fun p => eG e (fst p) <> [] /\ Forall (fun g => (snd p <= g)%N) (eG e (fst p))) (bg Bd) /\
  Forall (fun v => Forall (fun t => (2 <= t)%N) (eT e v)) (bt Bd).
Fixpoint lookupB (LI : list (nat * N)) (v : nat) : option N :=
  match LI with [] => None | (w, b) :: LI' => if Nat.eqb w v then Some b else lookupB LI' v end.
Lemma lookupB_In LI v b : lookupB LI v = Some b -> In (v, b) LI.
Proof.
  induction LI as [|[w c] LI IH]; cbn [lookupB]; [discriminate|].
  destruct (Nat.eqb_spec w v) as [->|]; intro H; [injection H as ->; left; reflexivity|right; auto].
Qed.
Lemma wf_x Bd e v b : wfE Bd e -> lookupB (bx Bd) v = Some b -> (b <= ex e v)%N.
Proof.
  intros [H _] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_g Bd e v b : wfE Bd e -> lookupB (bg Bd) v = Some b -> eG e v <> [] /\ Forall (fun g => (b <= g)%N) (eG e v).
Proof.
  intros [_ [H _]] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_t Bd e v : wfE Bd e -> existsb (Nat.eqb v) (bt Bd) = true -> Forall (fun t => (2 <= t)%N) (eT e v).
Proof.
  intros [_ [_ H]] Hl. apply existsb_exists in Hl. destruct Hl as [w [Hw Ew]].
  apply Nat.eqb_eq in Ew. subst w. rewrite Forall_forall in H. exact (H _ Hw).
Qed.
Lemma lpow2 (b : Sym) n (r : side) : 2 <= n -> [b]^^n *> r = [b; b] *> [b]^^(n - 2) *> r.
Proof. intro H. replace n with (S (S (n - 2))) at 1 by lia. reflexivity. Qed.
Lemma imgR_peek H d r lb : H <> [] -> Forall (fun g => (lb <= g)%N) H -> (d + 7 <= lb)%N ->
  imgR H d r = [S0; S0] *> imgR H (d + 2) r.
Proof.
  intros HH HF Hd. destruct H as [|h H']; [congruence|]. inversion HF; subst. cbn [imgR].
  rewrite (lpow2 S0 (N.to_nat (h - 2 - d))) by lia.
  replace (N.to_nat (h - 2 - d) - 2) with (N.to_nat (h - 2 - (d + 2))) by lia. reflexivity.
Qed.
Lemma imgS_app Ai Bd r : imgS (Ai ++ Bd) r = imgS Bd (imgS Ai r).
Proof. revert r. induction Ai as [|t Ai IH]; intro r; [reflexivity|]. cbn [app imgS]. apply IH. Qed.
Lemma rs_tl0_fw K : forall W r, Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (lin3w_episodes.fw K W)) r = imgS K (rs (tl0 W) r).
Proof.
  induction K as [|t K IH]; intros W r HF HW; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst.
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (lin3r_round.wstep t W)).
  rewrite IH; [|exact HF'|unfold lin3r_round.wstep; destruct (t - 2); reflexivity].
  cbn [imgS]. f_equal. rewrite rs_tl0_wstep by assumption. reflexivity.
Qed.
Lemma walk_sym K l r : Forall (le 2) K ->
  (C, (ls l K, S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> imgS K r)).
Proof.
  intro HF.
  pose proof (lin3w_wipe.walk2_sound K [Tp] l r eq_refl) as H.
  rewrite walk2_all in H by exact HF. cbn [fst snd] in H.
  unfold lin3w_wipe.CHr in H. cbn [ls rs rc Str_app] in H.
  rewrite (lin3w_wipe.rs_tl0r _ r (lin3d38_level0.startsPO'_fw K [Tp] eq_refl)) in H.
  rewrite (rs_tl0_fw K [Tp] r HF eq_refl) in H. cbn [tl0 rs] in H. exact H.
Qed.
Lemma ls_cons1 l t K : ls l (t :: K) = [S0] *> [S1]^^t *> ls l K.
Proof.
  pose proof (stackN_den [N.of_nat t] [] (ls l K)) as H. cbn [stackN app den map] in H.
  rewrite Nat2N.id in H. cbn [ls] in H |- *. rewrite <- H. reflexivity.
Qed.
Lemma ls_app6 l Ai Bd : ls l (Ai ++ Bd) = ls (ls l Bd) Ai.
Proof. induction Ai as [|t Ai IH]; cbn [ls app]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma imgS_train G r : imgS (map N.to_nat (trainToks G)) r = imgR (rev G) 0 r.
Proof.
  induction G as [|g G IH] using rev_ind; [reflexivity|].
  unfold trainToks. rewrite flat_map_app, map_app, imgS_app. fold (trainToks G). rewrite IH.
  rewrite rev_app_distr. cbn [rev app flat_map map imgS imgR img1].
  replace (N.to_nat (g - 2 - 0)) with (N.to_nat g - 2) by lia.
  reflexivity.
Qed.
Lemma run_noDpat c n c' c'' : c -[tm]->> n / c' -> c' -[tm]->> 4 / c'' ->
  forall i ci, i <= n -> c -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Hn H4 i ci Hi Hci HD.
  assert (Hall : c -[tm]->> (n + 4) / c'') by (eapply multistep_trans; eassumption).
  destruct (rewind_split' i (n + 4 - i) tm (n + 4) c c'' Hall ltac:(lia)) as [cm [Hm1 Hm2]].
  pose proof (multistep_deterministic tm i c ci cm Hci Hm1) as <-.
  destruct HD as [l [r ->]]. pose proof (Dpat_halts l r) as [ch [Hh Hhalt]].
  destruct (rewind_split' 3 (n + 4 - i - 3) tm (n + 4 - i) _ c'' Hm2 ltac:(lia)) as [cm3 [Ha Hb]].
  pose proof (multistep_deterministic tm 3 _ ch cm3 Hh Ha) as <-.
  exact (halted_no_multistep tm ch c'' (n + 4 - i - 3) ltac:(lia) Hhalt Hb).
Qed.
End lin3r6_sym.
