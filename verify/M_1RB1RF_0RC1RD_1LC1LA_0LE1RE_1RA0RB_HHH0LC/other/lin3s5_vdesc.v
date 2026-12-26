From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris lin3e0_fastphi lin3e1b_fastphi2 lin3m3_child lin3s4_traing lin3s5_absorb lin3s5_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret lin3s3_vdesc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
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
