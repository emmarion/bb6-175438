From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_shift lin3b2_walk lin3b2_fast lin3e0_cost lin3e0_sim lin3e0_fastphi lin3e0_sim7 lin3e1b_fastphi2 lin3e1b_sim8 lin3e1b_cost2.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition pow4 (d : N) : N := N.shiftl 1 (2 * d).
Lemma pow4_eq d : pow4 d = (4 ^ d)%N.
Proof. unfold pow4. rewrite N.shiftl_mul_pow2, N.mul_1_l, N.pow_mul_r. reflexivity. Qed.
Definition jlb2F (d k : N) (P : nat) : N :=
  N.max k (39 * d * k - (3 * (9 * d + 4 * LpF P + pow4 (d + 2)) + 84 * d * pow4 d))%N.
Lemma jlb2F_eq d k P : jlb2F d k P = jlb2N d k P.
Proof. unfold jlb2F, jlb2N, TEbN. rewrite !pow4_eq, LpF_eq. reflexivity. Qed.
Definition dchoose2 (P : nat) (k : N) : N := N.min ((N.log2 k - 15) / 2) (N.of_nat P - 1).
Definition jcount9 (Fm : fam) (k : N) : N :=
  let d := dchoose2 (famP Fm) k in
  if Nat.leb (N.to_nat d + 1) (famP Fm) then N.max (jcount Fm k) (jlb2F d k (famP Fm)) else jcount Fm k.
Definition try_jump9 (n : N) (L0 : list run) (Dg : list nat) (X : list rt) (T : tailT) (R' : list run)
  : option (rcfg * N) :=
  if room_ok R' then
  match decodeW Dg T with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? maxSNW Fm)%N then
    let PS := phiFNW2 Fm s in
    if list_nat_eqb Dg (fst PS) then if tail_eqb T (snd PS) then
      match choose8 Fm s (cellsP PS) R' with
      | Some (k, PSk, u) =>
        if (k <=? s)%N then
          match rest_take R' u with
          | Some R2 => Some (lm_out L0 (n + 3 * k) (enc (fst PSk)) (snd PSk) R2, jcount9 Fm k)
          | None => None
          end
        else None
      | None => None
      end
    else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump9_sound n L0 Dg T R' c' k :
  try_jump9 n L0 Dg (enc Dg) T R' = Some (c', k) ->
  LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R' 0inf)) (denote c') k.
Proof.
  unfold try_jump9. destruct (room_ok R'); [|discriminate].
  destruct (decodeW Dg T) as [[Fm s]|]; [|discriminate].
  cbv zeta. rewrite maxSNW_eq, phiFNW2_eq.
  destruct (0 <? s)%N; [|discriminate].
  destruct (famOKb Fm) eqn:E0; [|discriminate]. apply famOKb_sound in E0.
  destruct (s <=? maxSN Fm)%N eqn:E1; [|discriminate]. apply N.leb_le in E1.
  destruct (list_nat_eqb Dg (fst (phiFN Fm s))) eqn:E2; [|discriminate]. apply list_nat_eqb_eq in E2.
  destruct (tail_eqb T (snd (phiFN Fm s))) eqn:E3; [|discriminate]. apply tail_eqb_eq in E3.
  destruct (choose8 Fm s (cellsP (phiFN Fm s)) R') as [[[k0 PSk] u]|] eqn:Ec; [|discriminate].
  apply choose8_spec in Ec. destruct Ec as [-> ->].
  rewrite <- usedFN_from.
  destruct (k0 <=? s)%N eqn:E4; [|discriminate]. apply N.leb_le in E4.
  destruct (rest_take R' (usedFN Fm s k0)) as [R2|] eqn:E5; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply rest_take_spec in E5. rewrite E5, lm_out_den, E2, E3.
  replace (N.to_nat (n + 3 * k0)) with (3 * N.to_nat k0 + N.to_nat n) by lia.
  unfold jcount9. destruct (Nat.leb_spec (N.to_nat (dchoose2 (famP Fm) k0) + 1) (famP Fm)) as [Hd2|Hd2].
  - destruct (N.max_spec (jcount Fm k0) (jlb2F (dchoose2 (famP Fm) k0) k0 (famP Fm))) as [[_ ->]|[_ ->]].
    + rewrite jlb2F_eq. apply LB_LBs.
      pose proof (phi_jump_N_cost2 Fm s k0 (usedFN Fm s k0) (dchoose2 (famP Fm) k0) (den L0 0inf) (N.to_nat n)
                    (den R2 0inf) E0 E1 E4 (N.le_refl _) Hd2) as H.
      rewrite N.sub_diag in H. cbn [N.to_nat lpow Str_app] in H. exact H.
    + (unfold jcount; destruct (Nat.leb_spec (N.to_nat (dchoose (famP Fm) k0) + 1) (famP Fm)) as [Hd|Hd];
   [apply LB_LBs;
    pose proof (phi_jump_N_cost Fm s k0 (usedFN Fm s k0) (dchoose (famP Fm) k0) (den L0 0inf) (N.to_nat n)
                  (den R2 0inf) E0 E1 E4 (N.le_refl _) Hd) as H;
    rewrite N.sub_diag in H; cbn [N.to_nat lpow Str_app] in H; exact H
   |destruct (phi_jump_N Fm s k0 (usedFN Fm s k0) (den L0 0inf) (N.to_nat n) (den R2 0inf) E0 E1 E4 (N.le_refl _))
      as (t & Ht & Hm);
    rewrite N.sub_diag in Hm; cbn [N.to_nat lpow Str_app] in Hm;
    exists t; split; [exact Ht|exact Hm]]).
  - (unfold jcount; destruct (Nat.leb_spec (N.to_nat (dchoose (famP Fm) k0) + 1) (famP Fm)) as [Hd|Hd];
   [apply LB_LBs;
    pose proof (phi_jump_N_cost Fm s k0 (usedFN Fm s k0) (dchoose (famP Fm) k0) (den L0 0inf) (N.to_nat n)
                  (den R2 0inf) E0 E1 E4 (N.le_refl _) Hd) as H;
    rewrite N.sub_diag in H; cbn [N.to_nat lpow Str_app] in H; exact H
   |destruct (phi_jump_N Fm s k0 (usedFN Fm s k0) (den L0 0inf) (N.to_nat n) (den R2 0inf) E0 E1 E4 (N.le_refl _))
      as (t & Ht & Hm);
    rewrite N.sub_diag in Hm; cbn [N.to_nat lpow Str_app] in Hm;
    exists t; split; [exact Ht|exact Hm]]).
Qed.
Definition at_lm9 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL, parse7 RR with
    | Some (n, L0), Some (Dg, T) =>
      let X := enc Dg in
      match strip (rle_cells (S0 :: flat X ++ tc T)) RR with
      | Some R' =>
        match try_jump9 n L0 Dg X T R' with
        | Some r => Some r
        | None => match try_round n L0 X T R' with
                  | Some r => Some r
                  | None => try_sweep n L0 X T R'
                  end
        end
      | None => None
      end
    | _, _ => None
    end
  | _ => None
  end.
Lemma at_lm9_sound c c' k : at_lm9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [at_lm9]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  intro H. unfold LB. pose proof (lm_in LL RR n L0 (enc Dg) T R' E1 E2) as HE.
  unfold denote at 1. unfold denote at 1 in HE. rewrite HE.
  fold (LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R' 0inf)) (denote c') k). revert H.
  destruct (try_jump9 n L0 Dg (enc Dg) T R') as [[c1 k1]|] eqn:E3.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply (try_jump9_sound _ _ _ _ _ _ _ E3).
  - destruct (try_round n L0 (enc Dg) T R') as [[c1 k1]|] eqn:E4.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply (try_round_sound _ _ _ _ _ _ _ E4).
    + apply try_sweep_sound.
Qed.
Definition move9 (c : rcfg) : option (rcfg * N) :=
  match at_lm9 c with
  | Some r => Some r
  | None =>
    match walk_move c with
    | Some r => Some r
    | None => if is_wc c then macro c else
              match shift c with Some r => Some r | None => macro c end
    end
  end.
Lemma move9_sound c c' k : move9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold move9. destruct (at_lm9 c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply at_lm9_sound. exact E.
  - destruct (walk_move c) as [[c1 k1]|] eqn:EW.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply walk_move_sound. exact EW.
    + destruct (is_wc c).
      * intro H. exists (N.to_nat k). split; [lia|]. apply macro_sound. exact H.
      * destruct (shift c) as [[c2 k2]|] eqn:E2.
        -- intro H. apply Some_pair_inj in H. destruct H as [<- <-].
           exists (N.to_nat k2). split; [lia|]. apply shift_sound. exact E2.
        -- intro H. exists (N.to_nat k). split; [lia|]. apply macro_sound. exact H.
Qed.
