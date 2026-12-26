From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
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
  pose proof (Lp_pos (q - 1)) as HL.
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
    pose proof (Lp_pos (q - 1)) as HL.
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
