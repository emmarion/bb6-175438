From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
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
Fixpoint vKN (p k : nat) : list N :=
  match k with
  | O => []
  | S k' => 2%N :: (6 * lin3e0_fastphi.LpF (S p) + 2)%N :: vKN (S p) k'
  end.
Lemma vKN_snoc k : forall p, vKN p (S k) = vKN p k ++ [2%N; (6 * lin3e0_fastphi.LpF (S (p + k)) + 2)%N].
Proof.
  induction k as [|k IH]; intro p.
  - cbn [vKN app]. rewrite Nat.add_0_r. reflexivity.
  - change (vKN p (S (S k))) with (2%N :: (6 * lin3e0_fastphi.LpF (S p) + 2)%N :: vKN (S p) (S k)).
    rewrite IH. cbn [vKN app]. replace (S p + k) with (p + S k) by lia. reflexivity.
Qed.
Lemma LpF_nat q : N.to_nat (6 * lin3e0_fastphi.LpF q + 2) = 6 + 3 * (2 * Lp q - 2) + 2.
Proof.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq. pose proof (Lp_pos q). lia.
Qed.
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
    pose proof (Lp_pos (S (p + k))) as HL.
    destruct (IH p (2 * Lp (S (p + k)) - 2) (ls l0 [2; 6 + 3 * s0 + n]) 2 Hp ltac:(lia)) as (t2 & _ & H2).
    exists (t1 + t2). split; [lia|]. eapply multistep_trans; [exact H1|].
    rewrite vKN_snoc, map_app. cbn [map]. rewrite LpF_nat.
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
