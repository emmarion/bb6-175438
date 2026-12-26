From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e111_marg lin3e758_atom lin3xb8_zeron lin3xu4_word.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep.
From L3 Require Import lin3e683_rank lin3v07_zero lin3w58_frzn lin3w58_life lin3f79_pot lin3f79_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ vmk vend lval mfZ mf0Z.
(* lin3xw2_tail: WHAT STANDS BEHIND THE FIRST BLANK ON ANY RUNG OF THE LADDER, once for both kinds of register (K1, KE): markers ms, the refrozen word fzB w with gap Y, then the train of the older word of size P.
   vtl       : the fold;  vtl_okL : StepOKL (run, count of cells, law of the value);  First, first_join : an event that turns one object into another, and its composition.
   No level, no route, no register margin.  Not a statement that the machine never halts. *)
(* the frozen word met on KE at ANY residue: 0 by lin3v07_zero / lin3xb8_zeron, odd by lin3w58_frzn *)
Definition vfrzA (s : sst) (p : nat) (g : N) : option sst :=
  let '(_, Hd, _, Iv) := s in
  if Nat.eqb (bres Iv) 0 then match Hd with [] => lin3xb8_zeron.vfrz0n s p g | _ => vfrz0 s p g end else vfrzN s p g.
Definition vtl (a : sst) (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) : option sst :=
  match vtrain a ms with None => None | Some b =>
  match vfrzA b w Y with None => None | Some c =>
  match vtrain c (dtsN w) with None => None | Some d =>
  match vend d false (Y - bnE w) with None => None | Some u =>
  match vtrain u (dtsN P) with None => None | Some v => vend v false g end end end end end.
Definition tailO (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) (r : side) : side :=
  trainR (List.map N.to_nat ms) (fzB w ([S0]^^(N.to_nat Y) *> fbehind P (N.to_nat g) r)).
Definition tailC (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) : nat := tlenN ms + length (fzBL w (N.to_nat Y)) + length (fbL P (N.to_nat g)).
Section Law.
Local Open Scope Z_scope.
Lemma mfZ_pos q : 0 <= mfZ (Z.of_nat q).
Proof. rewrite mf_Z. lia. Qed.
Lemma cellsN p g : (bnE p <= g)%N -> Z.of_nat (length (fzBL p (N.to_nat g))) <= 14 + Z.of_N (g - bnE p) + 16 * Z.of_N (6 * LpN p) + 1000.
Proof.
  intro H. pose proof (frz_room0 p) as HN. unfold fzBL. rewrite !length_app, flat_len, !lpow_length. cbn [length rl rtl] in *.
  pose proof (lin3d18_late.Lp_ge p). rewrite LpN_eq. unfold bnE in *. lia.
Qed.
Lemma vfrzN_law s p g s1 W G : vfrzN s p g = Some s1 -> Rep s W G ->
  16 * ivS s1 + Z.of_nat (length (fzBL p (N.to_nat g))) <= 16 * ivS s + Z.of_nat (length (fbL p (N.to_nat (g - bnE p)))) + Phi s1 - Phi s.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzN in H. destruct k; try discriminate H.
  destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len.
  pose proof (mfZ_pos q) as MP.
  destruct (nchk p g && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate].
  apply andb_true_iff in C0 as [C0 OD]. unfold nchk in C0. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg. pose proof (cellsN p g Hg) as CL.
  assert (B1 : 1 <= Z.of_nat (bres Iv)) by (destruct (bres Iv); [discriminate OD|lia]).
  cbv zeta in H. destruct Hd as [|hd [|x Hd]]; [| |cbn [hok] in HH; discriminate HH]; brk H; props; getS H s1; fin2 HH q.
Qed.
End Law.
Lemma vfrzA_ok s p g s1 : vfrzA s p g = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (List.map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g - bnE p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g - bnE p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g)).
Proof.
  destruct s as [[[k Hd] q] Iv]. unfold vfrzA. destruct (Nat.eqb (bres Iv) 0); [destruct Hd as [|hd Hd]|]; intro H.
  - exact (lin3xb8_zeron.vfrz0n_ok _ p g s1 H).
  - exact (vfrz0_ok _ p g s1 H).
  - exact (vfrzN_ok _ p g s1 H).
Qed.
Lemma vfrzA_law s p g s1 W G : vfrzA s p g = Some s1 -> Rep s W G ->
  (16 * ivS s1 + Z.of_nat (length (fzBL p (N.to_nat g))) <= 16 * ivS s + Z.of_nat (length (fbL p (N.to_nat (g - bnE p)))) + Phi s1 - Phi s)%Z.
Proof.
  destruct s as [[[k Hd] q] Iv]. unfold vfrzA. destruct (Nat.eqb (bres Iv) 0); [destruct Hd as [|hd Hd]|]; intro H.
  - exact (lin3xu4_word.vfrz0n_law _ p g s1 W G H).
  - exact (lin3xu4_word.vfrz0_law _ p g s1 W G H).
  - exact (vfrzN_law _ p g s1 W G H).
Qed.
Lemma vfrzA_rank s p g s1 : vfrzA s p g = Some s1 -> rank s <= rank s1.
Proof.
  destruct s as [[[k Hd] q] Iv]. unfold vfrzA. destruct (Nat.eqb (bres Iv) 0); [destruct Hd as [|hd Hd]|]; intro H.
  - unfold lin3xb8_zeron.vfrz0n in H. destruct k; try discriminate H. price_branches H.
  - unfold vfrz0 in H. destruct k; try discriminate H. destruct Hd; [|discriminate H]. price_branches H.
  - unfold vfrzN in H. destruct k; try discriminate H. destruct Hd as [|x [|y hd]]; price_branches H.
Qed.
Lemma wordN_okL s p g d u : (exists s1, vfrzA s p g = Some s1 /\ vtrain s1 (dtsN p) = Some d) -> vend d false (g - bnE p) = Some u ->
  StepOKL s (fun r => fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) u.
Proof.
  intros (s1 & E1 & E2) E3.
  pose proof (StepOKL_trans s1 _ _ d _ _ u (vtrainC_okL (dtsN p) s1 d E2) (vendC_okL d false (g - bnE p) u E3)) as B.
  intros W G HR l n r. destruct (vfrzA_ok s p g s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof (vfrzA_law s p g s1 W G E1 HR) as F1.
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|exact R2].
  - rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. unfold Law in *. split; lia.
Qed.
(* the last two steps apart: they carry the rank *)
Lemma vtl_split a ms w Y P g t : vtl a ms w Y P g = Some t -> exists u v,
  StepOKL a (fun r => trainR (List.map N.to_nat ms) (fzB w ([S0]^^(N.to_nat Y) *> r))) (tlenN ms + length (fzBL w (N.to_nat Y))) u /\
  rank a <= rank u /\ vtrain u (dtsN P) = Some v /\ vend v false g = Some t.
Proof.
  unfold vtl. intro H.
  destruct (vtrain a ms) as [b|] eqn:E1; [|discriminate]. destruct (vfrzA b w Y) as [c|] eqn:E2; [|discriminate].
  destruct (vtrain c (dtsN w)) as [d|] eqn:E3; [|discriminate]. destruct (vend d false (Y - bnE w)) as [u|] eqn:E4; [|discriminate].
  destruct (vtrain u (dtsN P)) as [v|] eqn:E5; [|discriminate]. exists u, v.
  split; [exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL ms a b E1) (wordN_okL b w Y d u (ex_intro _ c (conj E2 E3)) E4))|].
  split; [|split; [exact E5|exact H]].
  pose proof (train_rank _ _ _ E1) as T1. pose proof (train_rank _ _ _ E3) as T3. pose proof (end_rank _ _ _ _ E4) as T4.
  pose proof (vfrzA_rank _ _ _ _ E2) as T2.
  lia.
Qed.
Theorem vtl_okL a ms w Y P g t : vtl a ms w Y P g = Some t -> StepOKL a (tailO ms w Y P g) (tailC ms w Y P g) t.
Proof.
  intro H. destruct (vtl_split _ _ _ _ _ _ _ H) as (u & v & S1 & _ & E5 & E6).
  pose proof (StepOKL_trans _ _ _ _ _ _ _ S1 (StepOKL_trans u _ _ v _ _ t (vtrainC_okL (dtsN P) u v E5) (vendC_okL v false g t E6))) as B.
  intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - unfold tailO, fbehind. rewrite <- lin3e51_wakef.dts_dtsN. exact R2.
  - unfold tailC. rewrite fbL_len. change (length (endc false)) with 14 in Q2, L2.
    unfold Law in *. split; lia.
Qed.
Definition First (s : sst) (obj : side -> side) (A : nat) (beh : side -> side) (B : nat) (a : sst) : Prop := forall W G, Rep s W G ->
  (forall l n r, exists W' G' n', Rep a W' G' /\ cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS a W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
     n' + clS a W' + N.to_nat G' + B = n + clS s W + N.to_nat G + A) /\
  (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z.
Theorem first_join s obj A beh B a t : First s obj A beh B a -> StepOKL a beh B t -> StepOKL s obj A t.
Proof.
  intros F S W G HR l n r. destruct (F W G HR) as (R & L). destruct (R l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  destruct (S W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|exact R2].
  - unfold Law in *. split; lia.
Qed.
