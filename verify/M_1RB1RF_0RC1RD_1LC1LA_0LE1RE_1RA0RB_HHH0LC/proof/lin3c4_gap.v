From L3 Require Import b2_to_e25_far2 c0_to_c0_closure.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia.
Import ListNotations.
Local Open Scope nat_scope.
Lemma roundT_c_le4 X T Y T' c : roundT X T = Some (Y, T', c) -> c <= 4.
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |]; [| |discriminate].
  - destruct (walk K W'); [|discriminate]. inversion H; subst. lia.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W'); [|discriminate]. inversion H; subst.
    destruct T; cbn [endT] in He; try (inversion He; subst; lia);
    destruct K as [|t K]; try discriminate;
    destruct (3 <=? t); try (inversion He; subst; lia);
    destruct (t =? 2); try discriminate; destruct K as [|s K]; try discriminate; inversion He; subst; lia.
Qed.
Lemma usedF_succ F s k : famOK F -> s <= maxS F -> k < s -> exists c,
  roundT (fst (encF F (s - k))) (snd (encF F (s - k))) = Some (fst (encF F (s - S k)), snd (encF F (s - S k)), c) /\
  usedF F s (S k) = usedF F s k + c /\ c <= 4.
Proof.
  intros HF Hs Hk. destruct (phiF_step F HF (s - k) ltac:(lia)) as [c Hc].
  replace (s - k - 1) with (s - S k) in Hc by lia. exists c. split; [exact Hc|].
  pose proof (roundT_cells _ _ _ _ _ Hc) as HC.
  pose proof (usedF_eq F s k HF Hs ltac:(lia)) as E1. pose proof (usedF_eq F s (S k) HF Hs ltac:(lia)) as E2.
  unfold cellsF in E1, E2. split; [lia|]. exact (roundT_c_le4 _ _ _ _ _ Hc).
Qed.
Lemma usedF_0 F s : famOK F -> s <= maxS F -> usedF F s 0 = 0.
Proof. intros HF Hs. pose proof (usedF_eq F s 0 HF Hs ltac:(lia)). replace (s - 0) with s in H by lia. lia. Qed.
Definition phiX (F : fam) (s : nat) := enc (fst (phiF F s)).
Definition phiT (F : fam) (s : nat) := snd (phiF F s).
Theorem gap_end F s G l0 n r : famOK F -> s <= maxS F -> usedF F s s + usedEnd F <= G ->
  exists t, S s <= t /\
  cfgR l0 n (phiX F s) (tc (phiT F s) *> [S0]^^G *> r) -[tm]->> t /
  cfgR l0 (3 * S s + n) (enc (fst (endF F))) (tc (snd (endF F)) *> [S0]^^(G - usedF F s s - usedEnd F) *> r).
Proof.
  intros HF Hs HG. unfold phiX, phiT.
  destruct (phi_life_end F s (G - usedF F s s - usedEnd F) l0 n r HF Hs) as [t [Ht H]].
  exists t. split; [exact Ht|].
  replace (usedF F s s + usedEnd F + (G - usedF F s s - usedEnd F)) with G in H by lia. exact H.
Qed.
Lemma ovf_pp_wipe' l K n Y' r :
  cfgR (ls l K) n (Tp :: Tp :: T1 :: Y') r -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S n)) ([S1;S1;S1;S1;S1;S1;S1] *> rs Y' r).
Proof. exact (lin3w_episodes.ovf_pp_wipe l K n Y' r). Qed.
Definition WP (P : nat) : list nat := dg (blk P (Lp P - 1)) ++ [0].
Theorem gap_ovf_debris P T s G l K n r : T = tE \/ T = t1 -> s <= Lp P - 1 ->
  usedF (FE P T) s s + usedEnd (FE P T) <= G ->
  cfgR (ls l K) n (enc (phiE P s)) (tc T *> [S0]^^G *> r) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 * S s + n)))
    ([S1;S1;S1;S1;S1;S1;S1] *> rs (enc (WP P)) (tc T *> [S0]^^(G - usedF (FE P T) s s - usedEnd (FE P T)) *> r)).
Proof.
  intros HT Hs HG.
  destruct (gap_end (FE P T) s G (ls l K) n r HT Hs HG) as [t [Ht H]].
  cbn [phiX phiT phiF fst snd endF] in H.
  eapply evstep_progress_trans; [exact (without_counter _ _ _ _ H)|].
  change (enc (3 :: dg (blk P (Lp P - 1)) ++ [0])) with (Tp :: Tp :: T1 :: enc (WP P)).
  apply ovf_pp_wipe'.
Qed.
