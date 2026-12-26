From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s4_guard lin3s4_sim lin3s5_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s7_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
From L3 Require Import lin3s8_chain.
Definition cstepStep3G (fu fc : nat) (F : fam) (s : N) (R : list run) : option (N * nat * fam * N * list run) :=
  match R with
  | (S0, _) :: R1 => if lin3s4_guard.rshort 64 R1 then lin3s5_chain.cstepStep3 fu fc F s R else None
  | _ => None
  end.
Lemma cstepStep3G_sound fu fc F s R inc z F2 s2 R2 l0 n : famOK F -> (s <= maxSN F)%N ->
  cstepStep3G fu fc F s R = Some (inc, z, F2, s2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  intros HF Hs. unfold cstepStep3G. destruct R as [|[[] G] R1]; try discriminate.
  destruct (lin3s4_guard.rshort 64 R1); [|discriminate]. apply lin3s5_chain.cstepStep3_sound; assumption.
Qed.
Fixpoint chainLoop9 (fu fc fuel : nat) (F : fam) (s : N) (f : option fstate) (n : N) (R : list run) (st : nat)
  : fam * N * N * list run * nat :=
  match fuel with
  | O => (F, s, n, R, st)
  | S fl =>
    match chO F f R with
    | Some (inc, F2, s2, f2, R2) => chainLoop9 fu fc fl F2 s2 (Some f2) (n + inc)%N R2 (S st)
    | None =>
      match cstepStep3G fu fc F s R with
      | Some (inc, _, F2, s2, R2) => chainLoop9 fu fc fl F2 s2 (anaC F2 s2) (n + inc)%N R2 (S st)
      | None => (F, s, n, R, st)
      end
    end
  end.
Theorem chainLoop9_sound fu fc fuel : forall F s f n R st F' s' n' R' st' l0, famOK F -> (s <= maxSN F)%N ->
  CInv F s f -> chainLoop9 fu fc fuel F s f n R st = (F', s', n', R', st') ->
  cfgR l0 (N.to_nat n) (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat n') (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den R' 0inf).
Proof.
  induction fuel as [|fl IH]; intros F s f n R st F' s' n' R' st' l0 HF Hs Hc H; cbn [chainLoop9] in H.
  - injection H as <- <- <- <- <-. apply evstep_refl.
  - destruct (chO F f R) as [[[[[inc F2] s2] f2] R2]|] eqn:EC.
    + destruct (chO_sound F s f R inc F2 s2 f2 R2 l0 (N.to_nat n) Hc EC) as (HF2 & Hs2 & Hc2 & R1).
      eapply evstep_trans; [exact R1|].
      replace (N.to_nat inc + N.to_nat n)%nat with (N.to_nat (n + inc)) by lia.
      exact (IH _ _ (Some f2) _ _ _ _ _ _ _ _ l0 HF2 Hs2 Hc2 H).
    + destruct (cstepStep3G fu fc F s R) as [[[[[inc z] F2] s2] R2]|] eqn:E.
      * destruct (cstepStep3G_sound fu fc F s R inc z F2 s2 R2 l0 (N.to_nat n) HF Hs E) as (HF2 & Hs2 & R1).
        eapply evstep_trans; [exact R1|].
        replace (N.to_nat inc + N.to_nat n)%nat with (N.to_nat (n + inc)) by lia.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ l0 HF2 Hs2 (anaC_ok F2 s2) H).
      * injection H as <- <- <- <- <-. apply evstep_refl.
Qed.
Definition try_chain9F (fu fc fuel : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if tail_eqb T tE then
        match decodeW Dg T with
        | Some (Fm, sm) =>
          if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm) &&
              list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 Fm sm)) && tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool
          then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some Rr =>
            let '(F', s', n', R', st) := chainLoop9 fu fc fuel Fm sm (anaC Fm sm) n Rr 0 in
            match st with
            | O => None
            | _ => let PS := lin3e1b_fastphi2.phiFNW2 F' s' in Some (lm_out L0 n' (enc (fst PS)) (snd PS) R', 0%N)
            end
          | None => None
          end
          else None
        | None => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_chain9F_sound fu fc fuel c c' k : try_chain9F fu fc fuel c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_chain9F]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T tE); [|discriminate].
  destruct (decodeW Dg T) as [[Fm sm]|]; [|discriminate].
  destruct (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm) &&
            list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 Fm sm)) && tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool
    eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [HF Hs].
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E3. apply tail_eqb_eq in E4. rewrite lin3e1b_fastphi2.phiFNW2_eq in E3, E4.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [Rr|] eqn:E5; [|discriminate].
  destruct (chainLoop9 fu fc fuel Fm sm (anaC Fm sm) n Rr 0) as [[[[F' s'] n'] R'] st] eqn:EL.
  destruct st as [|st]; [discriminate|].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  pose proof (chainLoop9_sound fu fc fuel Fm sm _ n Rr 0 F' s' n' R' (S st) (den L0 0inf) HF Hs (anaC_ok Fm sm) EL) as Hr.
  rewrite <- E3, <- E4 in Hr.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T _ E1 E5)).
  rewrite lm_out_den, lin3e1b_fastphi2.phiFNW2_eq.
  apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Definition try_chain9 (c : rcfg) : option (rcfg * N) :=
  try_chain9F lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK c.
Theorem try_chain9_sound c c' k : try_chain9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. exact (try_chain9F_sound lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK c c' k). Qed.
Definition try_chain9V := lin3s4_guard.guardedW try_chain9.
Theorem try_chain9V_sound : lin3s4_sim.MSound try_chain9V.
Proof. exact (lin3s4_guard.guardedW_sound _ try_chain9_sound). Qed.
