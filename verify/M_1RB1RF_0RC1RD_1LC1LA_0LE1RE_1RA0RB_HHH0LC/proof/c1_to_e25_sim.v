(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d20_to_d39_inst d28_to_d44_partial
 d40_to_r20_jumpc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s4_traing.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_lock
 lin3d25_comp lin3d25_train lin3d25_window lin3d44_partial lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s2_train.
Lemma usedW_eq F s k : lin3m3_child.usedW F s k = usedFN F s k.
Proof. unfold lin3m3_child.usedW, usedFN, cellsFN, cellsP. rewrite !lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Lemma blk_fast2 P n : lin3e1b_fastphi2.blkW2 P (N.of_nat n) = blk P n.
Proof. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq, blkN_eq. reflexivity. Qed.
End lin3s4_traing.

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
End lin3s3_vdesc.

Module lin3s5_absorb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_fast lin3e0_sim7 lin3c3_marker.
Definition usedP (F : fam) (s k : N) (c0 : nat) : N :=
  (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) - N.of_nat c0)%N.
Definition fuL : nat := 100000.
Definition cellsQ (PS : list nat * tailT) : nat := (lin3s5_child.cellsD (fst PS) + tlen (snd PS))%nat.
Lemma cellsQ_eq PS : cellsQ PS = cellsP PS.
Proof.
  destruct PS as [D T]. unfold cellsQ, cellsP. cbn [fst snd].
  pose proof (lin3s5_child.cellsD_eq D) as E. unfold cellsP in E. cbn [fst snd tlen tc length] in E.
  rewrite E. lia.
Qed.
End lin3s5_absorb.

Module lin3s5_vdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret lin3s3_vdesc.
Theorem fstepV p s n G l0 r Y' T' c : 1 <= p -> s <= 2 * Lp (S p) ->
  roundT (XV p (2 * Lp p - 1)) (TV p (2 * Lp p - 1)) = Some (Y', T', c) ->
  usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + c <= G ->
  cfgR l0 n (XV (S p) s) (tc (TV (S p) s) *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (XV p (2 * Lp p - 2))
       (tc (TV p (2 * Lp p - 2)) *> [S0]^^(G - (usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + c)) *> r).
Proof.
  intros Hp Hs HR HG.
  assert (HF : famOK (FVO (S p))) by (cbn; lia).
  pose proof (Lp_ge5 p Hp) as H5.
  destruct (conjVO p (2 * Lp p - 1) Hp ltac:(lia)) as [c0 Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  fold (XV p (2 * Lp p - 1)) in Hc. fold (TV p (2 * Lp p - 1)) in Hc.
  rewrite HR in Hc. injection Hc as EY ET Ec. subst c0.
  set (b := usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + c) in *.
  set (g := G - b).
  assert (EG : G = usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + (c + g)) by (unfold g, b in *; lia).
  rewrite EG.
  destruct (phi_life_end (FVO (S p)) s (c + g) l0 n r HF ltac:(cbn [maxS]; exact Hs)) as (t1 & _ & H1).
  cbn [phiF] in H1.
  destruct (vshed_out_split p Hp) as (Y & HY1 & HY2 & HY3).
  rewrite <- HY2, <- HY3 in HR.
  pose proof (shedT_sound l0 (3 * S s + n) Y _ _ _ c ([S0]^^g *> r) HR) as H2.
  eapply evstep_trans; [apply (without_counter _ _ _ _ H1)|].
  rewrite zeros_add, HY1. apply progress_evstep in H2.
  rewrite lin3d26_debris.shed_base_ls in H2.
  replace (3 + (3 * S s + n)) with (6 + 3 * s + n) in H2 by lia.
  rewrite EY, ET in H2.
  replace (G - b) with g by reflexivity. exact H2.
Qed.
Definition XVF (p : nat) (s : N) : list rt := enc (fst (lin3e1b_fastphi2.phiVONW2 p s)).
Definition TVF (p : nat) (s : N) : tailT := snd (lin3e1b_fastphi2.phiVONW2 p s).
Lemma phiVONW2_eq p s : lin3e1b_fastphi2.phiVONW2 p (N.of_nat s) = phiVO p s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FVO p) (N.of_nat s)) as E.
  rewrite phiFN_eq in E. cbn [lin3e1b_fastphi2.phiFNW2 phiF] in E. exact E.
Qed.
Lemma XVF_eq p s : XVF p (N.of_nat s) = XV p s.
Proof. unfold XVF, XV. rewrite phiVONW2_eq. reflexivity. Qed.
Lemma TVF_eq p s : TVF p (N.of_nat s) = TV p s.
Proof. unfold TVF, TV. rewrite phiVONW2_eq. reflexivity. Qed.
Definition endFV (q : nat) : list nat :=
  let w := lin3e1b_fastphi2.blkW2 q (lin3e0_fastphi.LpF q - 1) in
  (1 :: 0 :: dg (removelast w) ++ [phi_ (last w pA)])%nat.
Definition usedEndV (q : nat) : nat := cdiff (XVF q 0) (TVF q 0) (enc (endFV q)) (TVF q 0).
Lemma usedEndV_eq q : usedEndV q = usedEnd (FVO q).
Proof.
  unfold usedEndV, usedEnd, endFV. cbn [phiF endF fst snd].
  change 0%N with (N.of_nat 0). rewrite XVF_eq, TVF_eq. unfold XV, TV.
  pose proof (Lp_pos q) as HL.
  replace (lin3e0_fastphi.LpF q - 1)%N with (N.of_nat (Lp q - 1))
    by (rewrite lin3e0_fastphi.LpF_eq, LpN_eq; lia).
  rewrite lin3s4_traing.blk_fast2. reflexivity.
Qed.
Definition usedWQ (F : fam) (s k : N) : N :=
  (3 * k + N.of_nat (lin3s5_absorb.cellsQ (lin3e1b_fastphi2.phiFNW2 F (s - k))) -
   N.of_nat (lin3s5_absorb.cellsQ (lin3e1b_fastphi2.phiFNW2 F s)))%N.
Lemma usedWQ_eq F s k : usedWQ F s k = lin3m3_child.usedW F s k.
Proof. unfold usedWQ, lin3m3_child.usedW. rewrite !lin3s5_absorb.cellsQ_eq. reflexivity. Qed.
Definition usedEndVQ (q : nat) : nat :=
  let PS0 := lin3e1b_fastphi2.phiVONW2 q 0 in
  (3 + lin3s5_child.cellsD (endFV q) + tlen (snd PS0) - (lin3s5_child.cellsD (fst PS0) + tlen (snd PS0)))%nat.
Lemma usedEndVQ_eq q : usedEndVQ q = usedEndV q.
Proof.
  unfold usedEndVQ, usedEndV, cdiff, XVF, TVF.
  rewrite !(lin3s5_child.cellsD_eq). unfold cellsP. cbn [fst snd tlen tc length]. rewrite !Nat.add_0_r. reflexivity.
Qed.
Definition vflevel (q : nat) (s G : N) : option N :=
  match roundT (XVF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1)) (TVF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1)) with
  | Some (_, _, c) =>
    let b := (usedWQ (FVO q) s s + N.of_nat (usedEndVQ q) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
Lemma vflevel_spec q s G b l0 n r : 2 <= q -> (s <= 2 * LpN q)%N ->
  vflevel q s G = Some b -> (b <= G)%N /\
  cfgR l0 n (XV q (N.to_nat s)) (tc (TV q (N.to_nat s)) *> [S0]^^(N.to_nat G) *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * N.to_nat s + n]) 2 (XV (q - 1) (2 * Lp (q - 1) - 2))
       (tc (TV (q - 1) (2 * Lp (q - 1) - 2)) *> [S0]^^(N.to_nat (G - b)) *> r).
Proof.
  intros Hq Hs H. unfold vflevel in H.
  pose proof (Lp_pos (q - 1)) as HL.
  assert (ES : (2 * lin3e0_fastphi.LpF (q - 1) - 1)%N = N.of_nat (2 * Lp (q - 1) - 1))
    by (rewrite lin3e0_fastphi.LpF_eq, LpN_eq; lia).
  rewrite ES, XVF_eq, TVF_eq in H.
  destruct (roundT (XV (q - 1) (2 * Lp (q - 1) - 1)) (TV (q - 1) (2 * Lp (q - 1) - 1))) as [[[Y' T'] c]|] eqn:ER;
    [|discriminate].
  rewrite usedWQ_eq, usedEndVQ_eq, lin3s4_traing.usedW_eq in H.
  destruct (N.leb_spec (usedFN (FVO q) s s + N.of_nat (usedEndV q) + N.of_nat c) G) as [Hb|]; [|discriminate].
  injection H as <-. split; [exact Hb|].
  rewrite LpN_eq in Hs.
  pose proof (usedFN_eq (FVO q) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU.
  rewrite EU, usedEndV_eq in Hb |- *.
  set (p := q - 1) in *. assert (Eq : q = S p) by (unfold p; lia). rewrite Eq in *.
  pose proof (fstepV p (N.to_nat s) n (N.to_nat G) l0 r Y' T' c ltac:(lia) ltac:(lia) ER ltac:(lia)) as Hrun.
  replace (N.to_nat (G - (N.of_nat (usedF (FVO (S p)) (N.to_nat s) (N.to_nat s)) + N.of_nat (usedEnd (FVO (S p))) + N.of_nat c)))
    with (N.to_nat G - (usedF (FVO (S p)) (N.to_nat s) (N.to_nat s) + usedEnd (FVO (S p)) + c)) by lia.
  replace (S p - 1) with p by lia. exact Hrun.
Qed.
Fixpoint vdescF (fuel q : nat) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match vflevel q s G with
      | Some b => vdescF f (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N
                        (2%N :: (6 + 3 * s + n)%N :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Theorem vdescF_sound fuel : forall q s n G acc q' s' n' G' acc' l0 r, 1 <= q -> (s <= 2 * LpN q)%N ->
  vdescF fuel q s n G acc = (q', s', n', G', acc') ->
  cfgR (ls l0 (map N.to_nat acc)) (N.to_nat n) (XV q (N.to_nat s)) (tc (TV q (N.to_nat s)) *> [S0]^^(N.to_nat G) *> r)
  -[tm]->*
  cfgR (ls l0 (map N.to_nat acc')) (N.to_nat n') (XV q' (N.to_nat s')) (tc (TV q' (N.to_nat s')) *> [S0]^^(N.to_nat G') *> r).
Proof.
  induction fuel as [|f IH]; intros q s n G acc q' s' n' G' acc' l0 r Hq Hs H; cbn [vdescF] in H.
  - injection H as <- <- <- <- <-. apply evstep_refl.
  - destruct (Nat.leb_spec 2 q) as [H2|H2]; [|injection H as <- <- <- <- <-; apply evstep_refl].
    destruct (vflevel q s G) as [b|] eqn:EF; [|injection H as <- <- <- <- <-; apply evstep_refl].
    destruct (vflevel_spec q s G b (ls l0 (map N.to_nat acc)) (N.to_nat n) r H2 Hs EF) as [Hb Hrun].
    eapply evstep_trans; [exact Hrun|].
    pose proof (Lp_pos (q - 1)) as HL.
    assert (ES : N.to_nat (2 * lin3e0_fastphi.LpF (q - 1) - 2) = 2 * Lp (q - 1) - 2)
      by (rewrite lin3e0_fastphi.LpF_eq, LpN_eq; lia).
    specialize (IH (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N (2%N :: (6 + 3 * s + n)%N :: acc)
                  q' s' n' G' acc' l0 r ltac:(lia) ltac:(rewrite lin3e0_fastphi.LpF_eq; lia) H).
    rewrite ES in IH. cbn [map] in IH.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) in IH by lia.
    change (N.to_nat 2) with 2 in IH. exact IH.
Qed.
Lemma vdescF_bounds fuel : forall q s n G acc q' s' n' G' acc', 1 <= q -> (s <= 2 * LpN q)%N ->
  vdescF fuel q s n G acc = (q', s', n', G', acc') -> 1 <= q' /\ (s' <= 2 * LpN q')%N.
Proof.
  induction fuel as [|f IH]; intros q s n G acc q' s' n' G' acc' Hq Hs H; cbn [vdescF] in H.
  - injection H as <- <- <- <- <-. split; assumption.
  - destruct (Nat.leb_spec 2 q); [|injection H as <- <- <- <- <-; split; assumption].
    destruct (vflevel q s G) as [b|]; [|injection H as <- <- <- <- <-; split; assumption].
    apply (IH (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N _ _ _ _ _ _ ltac:(lia)
             ltac:(rewrite lin3e0_fastphi.LpF_eq; lia) H).
Qed.
Definition vdesc_out (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FVO q, s) =>
    if (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
        tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool then
      match vdescF q q s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (XVF q' s') (TVF q' s')
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma vdesc_out_sound n L0 Dg T G Rt c' k R0 :
  vdesc_out n L0 Dg T G Rt = Some (c', k) ->
  den R0 0inf = [S0]^^(N.to_nat G) *> den (match Rt with Some Rr => Rr | None => [] end) 0inf ->
  LB (cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R0 0inf)) (denote c') k.
Proof.
  intros H HR0. unfold vdesc_out in H.
  destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
            tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [EC E6]. apply andb_prop in EC as [EC E5]. apply andb_prop in EC as [E3 E4].
  apply Nat.leb_le in E3. apply N.leb_le in E4. apply list_nat_eqb_eq in E5. apply tail_eqb_eq in E6.
  destruct (vdescF q q s n G []) as [[[[q' s'] n'] G'] acc'] eqn:ED.
  destruct (Nat.ltb q' q); [|discriminate].
  apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite lm_out_den. rewrite stackN_den. rewrite HR0.
  destruct (vdescF_bounds q q s n G [] q' s' n' G' acc' ltac:(lia) E4 ED) as [Hq' Hs'].
  pose proof (vdescF_sound q q s n G [] q' s' n' G' acc' (den L0 0inf)
                (den (match Rt with Some Rr => Rr | None => [] end) 0inf) ltac:(lia) E4 ED) as R.
  cbn [map ls] in R.
  assert (EDg : enc Dg = XV q (N.to_nat s)) by (rewrite E5, <- XVF_eq, N2Nat.id; reflexivity).
  assert (ET : T = TV q (N.to_nat s)) by (rewrite E6, <- TVF_eq, N2Nat.id; reflexivity).
  rewrite EDg, ET.
  rewrite <- (N2Nat.id s'), XVF_eq, TVF_eq.
  apply multistep_evstep_iff in R. destruct R as [t Ht]. exists t. split; [lia|].
  destruct Rt as [Rr|].
  - rewrite pushn_den. exact Ht.
  - cbn [den] in Ht |- *. rewrite !zeros_inf in Ht |- *. rewrite (zeros_inf (N.to_nat G')) in Ht. exact Ht.
Qed.
Definition try_vdesc2 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => vdesc_out n L0 Dg T G (Some Rt)
        | Some [] => vdesc_out n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_vdesc2_sound c c' k : try_vdesc2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_vdesc2]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  intro H. apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T R' E1 E2)).
  destruct R' as [|[[] G] Rt]; try discriminate.
  - apply (vdesc_out_sound n L0 Dg T _ None c' k [] H). cbn [den]. rewrite zeros_inf. reflexivity.
  - apply (vdesc_out_sound n L0 Dg T G (Some Rt) c' k _ H). reflexivity.
Qed.
End lin3s5_vdesc.

Module lin3c1_cfast2.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7.
Definition WOvN2 (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++
  flat (enc (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvN2_eq Pb : WOvN2 Pb = lin3m3_ovf.WOvN Pb.
Proof. unfold WOvN2, lin3m3_ovf.WOvN. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Lemma phiONW2_phiON P s : lin3e1b_fastphi2.phiONW2 P s = phiON P s.
Proof.
  unfold lin3e1b_fastphi2.phiONW2, phiON. rewrite !lin3e1b_fastphi2.blkW2_eq, !lin3e0_fastphi.blkW_fast,
    !lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
Definition usedOv2 (Pb : nat) (rho : N) : N :=
  (lin3s5_vdesc.usedWQ (FE Pb tE) rho rho + N.of_nat (lin3m3_ovf.cOvN Pb))%N.
Lemma usedOv2_eq Pb rho : usedOv2 Pb rho = lin3m3_ovf.usedOv Pb rho.
Proof. unfold usedOv2, lin3m3_ovf.usedOv. rewrite lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. reflexivity. Qed.
Definition try_bcovf2 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              N.ltb rho (lin3e0_fastphi.LpF Pb))%bool then
          match lin3m3_ovf.blankfix (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) (usedOv2 Pb rho) with
          | Some ((S0, G0) :: Rt) =>
            let u := usedOv2 Pb rho in
            if (u <=? G0)%N then
              Some ((C, L0, S1, (S0, 5 + 3 * rho + n)%N :: rle_cells (WOvN2 Pb) ++ pushn S0 (G0 - u) Rt), 0%N)
            else None
          | _ => None
          end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_bcovf2_eq c : try_bcovf2 c = lin3m3_ovf.try_bcovf c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_bcovf2 lin3m3_ovf.try_bcovf].
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try reflexivity.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            N.ltb rho (lin3e0_fastphi.LpF Pb))%bool; [|reflexivity].
  rewrite usedOv2_eq, WOvN2_eq. reflexivity.
Qed.
End lin3c1_cfast2.

Module lin3s6_fdesc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc.
Definition usedEndF6 (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T
        (enc (1 :: 0 :: dg (lin3e1b_fastphi2.blkW2 q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF6_eq q T : usedEndF6 q T = usedEndF q T.
Proof. unfold usedEndF6, usedEndF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Definition flevel6 (q : nat) (T : tailT) (s G : N) : option N :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) =>
    let b := (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat (usedEndF6 q T) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
End lin3s6_fdesc.

Module lin3s9_fresh.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc lin3s7_blk lin3s7_cells.
Local Open Scope N_scope.
Lemma LpN_le_S p : LpN p <= LpN (S p).
Proof. rewrite LpN_S. lia. Qed.
Lemma LpN_mono j : forall p, LpN p <= LpN (j + p)%nat.
Proof.
  induction j as [|j IH]; intro p; [cbn; lia|].
  replace (S j + p)%nat with (S (j + p)) by lia. specialize (IH p). pose proof (LpN_le_S (j + p)). lia.
Qed.
Lemma blk_top1 p k : k + 1 <= LpN p -> blkN (S p) (LpN (S p) - k) = pA :: blkN p (LpN p - (k + 1)).
Proof.
  intro H. cbn [blkN]. rewrite LpN_S. set (l := LpN p) in *.
  repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
  f_equal. f_equal. lia.
Qed.
Theorem blk_top j : forall p k, k + N.of_nat j <= LpN p ->
  blkN (j + p) (LpN (j + p) - k) = repeat pA j ++ blkN p (LpN p - (k + N.of_nat j)).
Proof.
  induction j as [|j IH]; intros p k H.
  - cbn [repeat app Nat.add]. f_equal. lia.
  - replace (S j + p)%nat with (S (j + p)) by lia.
    pose proof (LpN_mono j p).
    rewrite blk_top1 by lia. rewrite (IH p (k + 1)) by lia.
    cbn [repeat app]. f_equal. f_equal. f_equal. lia.
Qed.
Lemma cellsW_top j w : cellsW (repeat pA j ++ w) = N.of_nat j + cellsW w.
Proof. rewrite cellsW_app, cellsW_rep. cbn [ccl]. lia. Qed.
Lemma usedEnd0 q T : lin3s6_fdesc.usedEndF6 q T = 0%nat.
Proof.
  unfold lin3s6_fdesc.usedEndF6, cdiff, phiOF, lin3e1b_fastphi2.phiONW2.
  rewrite N.eqb_refl. cbn [enc]. rewrite !rl_app. cbn [dt repeat app rl rtl]. lia.
Qed.
Lemma cellsW_le w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma LpN_ge p : N.of_nat p + 1 <= LpN p.
Proof. induction p as [|p IH]; [cbn; lia|]. rewrite LpN_S. lia. Qed.
Definition sF (q : nat) : N := 2 * LpN q - 2.
Lemma cellsD_cons d D : lin3s5_child.cellsD (d :: D) = (d + 3 + lin3s5_child.cellsD D)%nat.
Proof. reflexivity. Qed.
Theorem usedWQ_fresh q T : (1 <= q)%nat ->
  lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q) + cellsW (blkN q (LpN q - 3))
  = 3 * sF q + 2 + cellsW (blkN q (LpN q - 1)).
Proof.
  intro Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold lin3s5_vdesc.usedWQ, lin3s5_absorb.cellsQ. cbn [lin3e1b_fastphi2.phiFNW2 fst snd].
  replace (sF (S p) - sF (S p)) with 0 by lia.
  unfold lin3e1b_fastphi2.phiONW2. rewrite N.eqb_refl.
  rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (sF (S p)) 0) as [E|_]; [unfold sF in E; lia|].
  destruct (N.leb_spec (sF (S p)) (LpN (S p))) as [E|_]; [unfold sF in E; lia|].
  replace (sF (S p) - LpN (S p) - 1) with (LpN (S p) - 3) by (unfold sF; lia).
  rewrite !lin3e1b_fastphi2.blkW2_eq, !lin3e0_fastphi.blkW_fast, !blkFast_eq.
  rewrite !cellsD_cons, !lin3s7_cells.cellsD_app, !cellsD_cons.
  pose proof (lin3s7_cells.cellsD_dg (blkN (S p) (LpN (S p) - 1))) as E1.
  pose proof (lin3s7_cells.cellsD_dg (blkN (S p) (LpN (S p) - 3))) as E2.
  rewrite !blkN_length in E1, E2. cbn [lin3s5_child.cellsD] in *.
  pose proof (cellsW_le (blkN (S p) (LpN (S p) - 3))) as E3. rewrite blkN_length in E3.
  pose proof (LpN_ge (S p)). unfold sF. lia.
Qed.
Lemma rnd_top_end j w : snd (rnd (repeat pA j ++ w)) = snd (rnd w).
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [repeat app].
  rewrite rnd_cons by discriminate. cbn [snd]. exact IH.
Qed.
Theorem round_fresh q T : (T = tE \/ T = t1) -> (1 <= q)%nat ->
  exists Y T', roundT (enc (phiOF q (2 * lin3e0_fastphi.LpF q - 1))) T =
               Some (Y, T', if snd (rnd (blkN q (LpN q - 2))) then 4%nat else 0%nat).
Proof.
  intros HT Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold phiOF, lin3e1b_fastphi2.phiONW2. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p) - 1) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p) - 1) (LpN (S p))) as [E|_]; [lia|].
  replace (2 * LpN (S p) - 1 - LpN (S p) - 1) with (LpN (S p) - 2) by lia.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq.
  pose proof (bridge [0%nat] (blkN (S p) (LpN (S p) - 2)) T ltac:(repeat constructor) HT) as B.
  cbn [app] in B. rewrite B.
  destruct (rnd (blkN (S p) (LpN (S p) - 2))) as [[w' c] e]. cbn [snd]. eauto.
Qed.
Local Close Scope N_scope.
Fixpoint findp (fuel p q : nat) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then
             if N.leb (N.of_nat (3 + (q - p))) (LpN p) then Some p else findp f (S p) q
           else None
  end.
Lemma findp_spec fuel : forall p q p', findp fuel p q = Some p' ->
  (p <= p')%nat /\ (p' < q)%nat /\ (N.of_nat (3 + (q - p')) <= LpN p')%N.
Proof.
  induction fuel as [|f IH]; intros p q p' H; cbn [findp] in H; [discriminate|].
  destruct (Nat.ltb_spec p q); [|discriminate].
  destruct (N.leb_spec (N.of_nat (3 + (q - p))) (LpN p)).
  - injection H as <-. split; [lia|]. split; assumption.
  - destruct (IH _ _ _ H) as (G1 & G2 & G3). split; [lia|]. split; assumption.
Qed.
Local Open Scope N_scope.
Definition freshB (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let lp := LpN p in
  let cA := j + cellsW (blkN p (lp - (1 + j))) in
  let cB := j + cellsW (blkN p (lp - (3 + j))) in
  let c := if snd (rnd (blkN p (lp - (2 + (j - 1))))) then 4 else 0 in
  (N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + cA - cB + c).
Lemma shiftl_LpN q : N.shiftl 1 (N.of_nat (2 * q + 3)) = 6 * LpN q + 2.
Proof.
  rewrite N.shiftl_1_l. induction q as [|q IH]; [reflexivity|].
  rewrite LpN_S. replace (N.of_nat (2 * S q + 3)) with (N.of_nat (2 * q + 3) + 2) by lia.
  rewrite N.pow_add_r. lia.
Qed.
Theorem freshB_eq q T p G : (T = tE \/ T = t1) -> findp 64 1 q = Some p ->
  lin3s6_fdesc.flevel6 q T (sF q) G = (if freshB q p <=? G then Some (freshB q p) else None).
Proof.
  intros HT Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold lin3s6_fdesc.flevel6.
  destruct (round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & ER). rewrite ER.
  rewrite usedEnd0. pose proof (usedWQ_fresh q T ltac:(lia)) as EU.
  assert (Eq : q = ((q - p) + p)%nat) by lia.
  assert (Eq1 : (q - 1)%nat = ((q - 1 - p) + p)%nat) by lia.
  pose proof (blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (blk_top (q - p) p 3 ltac:(lia)) as EB.
  pose proof (blk_top (q - 1 - p) p 2 ltac:(lia)) as EC.
  rewrite <- Eq in EA, EB. rewrite <- Eq1 in EC.
  rewrite EA, EB, !cellsW_top in EU. rewrite EC, rnd_top_end.
  assert (EF : freshB q p = lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q) + N.of_nat 0 +
                N.of_nat (if snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))) then 4 else 0)).
  { unfold freshB. rewrite shiftl_LpN.
    replace (2 + (N.of_nat (q - p) - 1)) with (2 + N.of_nat (q - 1 - p)) by lia.
    replace (1 + N.of_nat (q - p)) with (N.of_nat (q - p) + 1) in * by lia.
    replace (3 + N.of_nat (q - p)) with (N.of_nat (q - p) + 3) in * by lia.
    replace (1 + N.of_nat (q - p)) with (N.of_nat (q - p) + 1) by lia.
    unfold sF in *. pose proof (LpN_pos q).
    set (U := lin3s5_vdesc.usedWQ (FO q T) (2 * LpN q - 2) (2 * LpN q - 2)) in *.
    change (N.of_nat 0) with 0. change (N.of_nat 4) with 4.
    destruct (snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p)))))); [change (N.of_nat 4) with 4 | change (N.of_nat 0) with 0]; lia. }
  replace (N.of_nat (q - 1 - p) + 2) with (2 + N.of_nat (q - 1 - p)) by lia.
  rewrite <- EF. reflexivity.
Qed.
Lemma tail_or T : (tail_eqb T tE || tail_eqb T t1)%bool = true -> T = tE \/ T = t1.
Proof. intro E. apply orb_prop in E as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. Qed.
End lin3s9_fresh.

Module lin3r6_desc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_fdesc lin3c1_entry.
Definition gtok (p : nat) : nat := 6 * Lp p + 2.
Definition dtrain (q : nat) : list nat := flat_map (fun p => [2; gtok p]) (seq 2 (q - 2)).
Lemma tok_pow p : gtok p = 2 ^ (2 * p + 3).
Proof.
  unfold gtok. induction p as [|p IH]; [reflexivity|].
  cbn [Lp]. replace (2 * S p + 3) with (S (S (2 * p + 3))) by lia. rewrite !Nat.pow_succ_r'. lia.
Qed.
Lemma dtrain_S q : 2 <= q -> dtrain (S q) = dtrain q ++ [2; gtok q].
Proof.
  intro Hq. unfold dtrain. replace (S q - 2) with (S (q - 2)) by lia. rewrite seq_S, flat_map_app.
  cbn [flat_map app]. replace (2 + (q - 2)) with q by lia. reflexivity.
Qed.
Lemma ls_app_r l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; cbn [ls app]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma fstep_free q T s n l0 : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  cfgR l0 n (enc (phiO q s)) (tc T *> 0inf) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2))) (tc T *> 0inf).
Proof.
  intros HT Hq Hs.
  assert (Hp : 1 <= q - 1) by lia. pose proof (Lp_pos (q - 1)) as Hl.
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) T HT ltac:(lia)) as [c Hc].
  replace (2 * Lp (q - 1) - 1 - 1) with (2 * Lp (q - 1) - 2) in Hc by lia.
  set (b := usedF (FO q T) s s + usedEnd (FO q T) + c).
  destruct (fstep q T s n b l0 0inf _ _ c HT Hq Hs Hc (le_n b)) as (_ & _ & H).
  rewrite zeros_inf in H. fold b in H. rewrite Nat.sub_diag in H. cbn [lpow Str_app] in H.
  exact H.
Qed.
Theorem fdesc_free q : forall T s n l0, T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  cfgR l0 n (enc (phiO q s)) (tc T *> 0inf) -[tm]->*
  cfgR (ls l0 (dtrain q ++ [2; 6 + 3 * s + n])) 2 (enc (phiO 1 (2 * Lp 1 - 2))) (tc T *> 0inf).
Proof.
  induction q as [|q IH]; intros T s n l0 HT Hq Hs; [lia|].
  destruct (Nat.eq_dec q 1) as [->|Hq1].
  - exact (fstep_free 2 T s n l0 HT Hq Hs).
  - assert (Hq2 : 2 <= q) by lia.
    eapply evstep_trans; [apply (fstep_free (S q) T s n l0 HT Hq Hs)|].
    replace (S q - 1) with q by lia.
    eapply evstep_trans; [apply (IH T (2 * Lp q - 2) 2 (ls l0 [2; 6 + 3 * s + n]) HT Hq2 ltac:(lia))|].
    replace (6 + 3 * (2 * Lp q - 2) + 2) with (gtok q) by (unfold gtok; pose proof (Lp_ge5 q ltac:(lia)); lia).
    rewrite dtrain_S by exact Hq2. rewrite !ls_app_r. apply evstep_refl.
Qed.
End lin3r6_desc.

Module lin3s9_uo.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s9_fresh lin3b2_fast.
Local Open Scope N_scope.
Definition freshU (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let lp := LpN p in
  N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + (j + cellsW (blkN p (lp - (1 + j)))) - (j + cellsW (blkN p (lp - (3 + j)))).
Lemma freshU_eq q p T : findp 64 1 q = Some p -> freshU q p = lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q).
Proof.
  intro Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  pose proof (usedWQ_fresh q T ltac:(lia)) as EU.
  assert (Eq : q = ((q - p) + p)%nat) by lia.
  pose proof (blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (blk_top (q - p) p 3 ltac:(lia)) as EB.
  rewrite <- Eq in EA, EB. rewrite EA, EB, !cellsW_top in EU.
  unfold freshU. cbv zeta. rewrite shiftl_LpN. unfold sF in *. pose proof (LpN_pos q).
  set (U := lin3s5_vdesc.usedWQ (FO q T) (2 * LpN q - 2) (2 * LpN q - 2)) in *. lia.
Qed.
Local Close Scope N_scope.
Definition UoQ (P : nat) : Z :=
  match findp 64 1 P with
  | Some p => Z.of_N (freshU P p)
  | None => lin3d25_window.UoN P
  end.
Theorem UoQ_eq P : UoQ P = lin3d25_window.UoN P.
Proof.
  unfold UoQ. destruct (findp 64 1 P) as [p|] eqn:Hp; [|reflexivity].
  unfold lin3d25_window.UoN. rewrite (freshU_eq P p t1 Hp).
  rewrite lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. unfold sF. reflexivity.
Qed.
Definition freshW (P p : nat) : list nat :=
  (2 :: 0 :: dg (repeat pA (P - p) ++ blkN p (LpN p - (3 + N.of_nat (P - p))%N)) ++ [0])%nat.
Lemma phiONW2_fresh P : (1 <= P)%nat ->
  lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)%N = (2 :: 0 :: dg (blkN P (LpN P - 3)%N) ++ [0])%nat.
Proof.
  intro HP. destruct P as [|p]; [lia|].
  assert (H5 : (5 <= LpN (S p))%N) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold lin3e1b_fastphi2.phiONW2. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p) - 2) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p) - 2) (LpN (S p))) as [E|_]; [lia|].
  replace (2 * LpN (S p) - 2 - LpN (S p) - 1)%N with (LpN (S p) - 3)%N by lia.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq. reflexivity.
Qed.
Definition memOKQ (P : nat) (Dg : list nat) : bool :=
  match findp 64 1 P with
  | Some p => (Nat.leb 1 P && list_nat_eqb Dg (freshW P p))%bool
  | None => lin3s2_train.memOK P Dg
  end.
Theorem memOKQ_eq P Dg : memOKQ P Dg = lin3s2_train.memOK P Dg.
Proof.
  unfold memOKQ, lin3s2_train.memOK. destruct (findp 64 1 P) as [p|] eqn:Hp; [|reflexivity].
  destruct (findp_spec 64 1 P p Hp) as (Hp1 & HpP & HL).
  rewrite phiONW2_fresh by lia. f_equal. f_equal. unfold freshW. f_equal. f_equal. f_equal.
  assert (Eq : P = ((P - p) + p)%nat) by lia.
  pose proof (blk_top (P - p) p 3 ltac:(lia)) as EB. rewrite <- Eq in EB. rewrite EB. reflexivity.
Qed.
End lin3s9_uo.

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
Theorem regRuns_add a : forall p0 b, regRuns p0 (a + b) = regRuns p0 a ++ regRuns (p0 - a) b.
Proof.
  induction a as [|a IH]; intros p0 b; cbn [regRuns Nat.add app]; [rewrite Nat.sub_0_r; reflexivity|].
  rewrite IH. replace (Nat.pred p0 - a)%nat with (p0 - S a)%nat by lia. reflexivity.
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
Proof. unfold tok. apply lin3s9_fresh.shiftl_LpN. Qed.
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
  rewrite tok_eq. pose proof (lin3s7_blk.LpN_pos a). lia.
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
Lemma trainS_snoc M : forall p w, trainS p (S M) w = trainS p M ([S0]^^(N.to_nat (6 * LpN (p - M))) *> [S1]^^6 *> w).
Proof.
  induction M as [|M IH]; intros p w.
  - cbn [trainS]. rewrite Nat.sub_0_r. reflexivity.
  - change (trainS p (S (S M)) w) with ([S0]^^(N.to_nat (6 * LpN p)) *> [S1]^^6 *> trainS (Nat.pred p) (S M) w).
    rewrite IH. replace (Nat.pred p - M)%nat with (p - S M)%nat by lia. reflexivity.
Qed.
Theorem retV_toks m : forall a w, den (retV (toksN a m) []) w = trainS (a + m - 1) m w.
Proof.
  induction m as [|m IH]; intros a w; [reflexivity|].
  change (toksN a (S m)) with ([2%N; tok a] ++ toksN (S a) m).
  rewrite retV_app, retV_den_gen, IH.
  replace (a + S m - 1)%nat with (S a + m - 1 + 0)%nat by lia. rewrite Nat.add_0_r.
  rewrite trainS_snoc. replace (S a + m - 1 - m)%nat with a by lia. f_equal.
  cbn [retV]. rewrite !pushm_den. cbn [den]. rewrite tok_eq.
  replace (6 * LpN a + 2 - 2)%N with (6 * LpN a)%N by lia.
  change (N.to_nat (2 - 2)) with O. cbn [lpow Str_app].
  rewrite app_lpow_add. reflexivity.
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

Module lin3e51_blife.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s3_fdesc lin3r6_desc lin3d26_debris.
Lemma c_contact7 : forall l r, l {{B}}> [0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death1 : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1; 1;1;1; 1;1;1; 1;1;1; 1;1;1] *> [0]^^36 *> r -[tm]->*
  l <* [1]^^32 <* <[0;1;1;0] <* [1]^^8 <* <[0;1;1;0;1;1;1;0] {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Lemma contact7 l K Y r :
  CBr l K [] ([S0] *> [S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (3%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7 (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
Fixpoint dstk (q : nat) : list nat := match q with O => [3; 2; 8] | S q' => dstk q' ++ [2; gtok (S q')] end.
Lemma death1 l0 r : cfgR l0 2 (enc (phiO 1 8)) (tc tE *> [S0]^^36 *> r) -[tm]->* CHr l0 (dstk 1) [T1] ([S1] *> r).
Proof. exact (c_death1 l0 r). Qed.
Definition clO (q s : nat) : nat := rl (enc (phiO q s)).
Lemma dsum_dg_le w : dsum (dg w) <= 3 * length w.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [dg length]. rewrite lin3d14_kappa.dsum_app. destruct x; cbn [pdig dsum]; lia. Qed.
Lemma clO_le q s : clO q s <= 9 * q + 13.
Proof.
  unfold clO, phiO. pose proof (dsum_dg_le (blk q (Lp q - 1))) as A. pose proof (dsum_dg_le (blk q (s - 1))) as B0.
  pose proof (dsum_dg_le (blk q (s - Lp q - 1))) as C. rewrite !blk_len in *.
  destruct (s =? 0); [|destruct (s <=? Lp q)]; rewrite rl_enc; cbn [dsum length];
    rewrite ?lin3d14_kappa.dsum_app, ?length_app, ?lin3d14_kappa.dg_len', ?blk_len; cbn [dsum length]; lia.
Qed.
Lemma Lp_ge q : q + 1 <= Lp q.
Proof. induction q as [|q IH]; cbn [Lp]; lia. Qed.
Lemma level_cost q c : 2 <= q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) tE = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), tE, c) ->
  usedF (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) + usedEnd (FO q tE) + c + clO q (2 * Lp q - 2) =
  6 * Lp q + 6 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq HR. pose proof (Lp_pos q) as HL.
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q tE)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q tE) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Theorem Bdesc q : 1 <= q -> forall l0 D g r, D + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9 ->
  cfgR l0 2 (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^(D + g) *> r) -[tm]->* CHr l0 (dstk q) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  induction q as [|q IH]; intros Hq l0 D g r HD; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0].
  - assert (D = 36) by (cbn in HD; lia). subst D.
    rewrite zeros_add. exact (death1 l0 ([S0]^^g *> r)).
  - assert (Hq1 : 1 <= q) by lia. pose proof (Lp_pos q) as HL. pose proof (Lp_ge q) as HG.
    destruct (conjO q (2 * Lp q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
    replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc by lia.
    pose proof (level_cost (S q) c ltac:(lia)) as LC. replace (S q - 1) with q in LC by lia. specialize (LC Hc).
    pose proof (clO_le q (2 * Lp q - 2)) as BD.
    set (b := usedF (FO (S q) tE) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FO (S q) tE) + c) in *.
    set (D' := 8 * Lp q + 4 * q + 9 - clO q (2 * Lp q - 2)).
    assert (ED : D = b + D') by (unfold D'; cbn [Lp] in *; lia).
    destruct (fstep (S q) tE (2 * Lp (S q) - 2) 2 (D + g) l0 r _ _ c (or_introl eq_refl) ltac:(lia) ltac:(lia)
                ltac:(replace (S q - 1) with q by lia; exact Hc) ltac:(fold b; lia)) as (_ & _ & R1).
    fold b in R1. replace (S q - 1) with q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    replace (D + g - b) with (D' + g) by lia.
    pose proof (IH Hq1 (ls l0 [2; 6 + 3 * (2 * Lp (S q) - 2) + 2]) D' g r ltac:(unfold D'; lia)) as R2.
    eapply evstep_trans; [exact R2|].
    cbn [dstk]. unfold CHr. rewrite ls_app'.
    replace (6 + 3 * (2 * Lp (S q) - 2) + 2) with (gtok (S q)) by (unfold gtok; pose proof (Lp_pos (S q)); lia).
    apply evstep_refl.
Qed.
Theorem Blife p Y : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr l K [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk p ++ 3 :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  eapply evstep_trans; [apply contact7|].
  rewrite EN, <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l (3 :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls l (3 :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_app'. apply evstep_refl.
Qed.
End lin3e51_blife.

Module lin3e25_sim.
Import lin3r_rules lin3d25_train lin3b2_rle lin3e0_sim lin3s11_tape.
Fixpoint trN (gs : list N) (Y : list run) : list run :=
  match gs with [] => Y | g :: gs' => (S1, 6%N) :: (S0, g) :: trN gs' Y end.
Lemma trN_den gs : forall Y r, den (trN gs Y) r = trainR (map N.to_nat gs) (den Y r).
Proof. induction gs as [|g gs IH]; intros Y r; [reflexivity|]. cbn [trN den map trainR]. rewrite IH. reflexivity. Qed.
Definition hcN (q : nat) : list N := map Z.to_N (lin3d32_climb.hcZ q).
Lemma hcN_eq q : map N.to_nat (hcN q) = lin3d32_climb.hc q.
Proof.
  unfold hcN. rewrite <- lin3d32_climb.hcZ_eq, !map_map.
  rewrite <- (map_id (lin3d32_climb.hc q)) at 2. apply map_ext. intro a. lia.
Qed.
Definition DdR : list run := [(S1, 12%N); (S0, 1%N); (S1, 2%N)].
Lemma DdR_den Y r : den (DdR ++ Y) r = lin3d28_dd.Dd *> den Y r.
Proof. reflexivity. Qed.
End lin3e25_sim.
