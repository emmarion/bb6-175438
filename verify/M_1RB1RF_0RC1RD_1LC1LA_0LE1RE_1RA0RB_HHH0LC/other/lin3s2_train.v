From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d39_inst lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition mmem (P : nat) (e : Z) : nat := Z.to_nat (2 ^ muZ P - cA P - 3 * e - 1).
Lemma comp1 P l0 (e : Z) (H : nat) r : (1 <= P)%nat -> (e <= - Tthr P)%Z -> Z.even e = true ->
  (0 <= Uout P + e)%Z -> (0 <= stepm P e H + Uout P)%Z ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> mk6 *> [S0]^^H *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + mmem P e]) 2 (enc (phiO P (2 * Lp P - 2)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout P + stepm P e H)) *> r).
Proof.
  intros HP Hc Hev HG Hh.
  set (h := Z.to_nat (stepm P e H + Uout P)).
  assert (Hhz : Z.of_nat h = (stepm P e H + Uout P)%Z) by (unfold h; rewrite Z2Nat.id; lia).
  assert (HG0 : (0 <= UO P t1 (2 * Lp P - 2) + e)%Z) by (unfold Uout in HG; lia).
  pose proof (Lp_ge5 P HP) as HL.
  destruct (comp_exact_even P (2 * Lp P - 2) e l0 2 h r HP ltac:(lia) HG0 Hc Hev)
    as (G' & H' & m & HG' & HH' & Hrun & Hm).
  assert (EG : G' = Z.to_nat (Uout P + e)) by (unfold Uout; lia). subst G'.
  assert (EH : H' = H).
  { pose proof (nextm_Hblank P e 0 h) as E. rewrite <- HH' in E. unfold stepm in Hhz.
    unfold nextm in E, Hhz. lia. }
  subst H'.
  assert (Em : m = mmem P e).
  { pose proof (kap_eq P HP) as K. unfold mmem. unfold Vreg in *. lia. }
  subst m. rewrite shed_base_ls in Hrun.
  replace (Z.to_nat (Uout P + stepm P e H)) with h by (unfold h; f_equal; lia).
  exact Hrun.
Qed.
Fixpoint stkR (acc : list N) (L : list run) : list run :=
  match acc with
  | [] => L
  | m :: acc' => (S0, 1%N) :: (S1, 2%N) :: (S0, 1%N) :: (S1, (3 + m)%N) :: stkR acc' L
  end.
Lemma stkR_cons m acc L : den (stkR (m :: acc) L) 0inf = ls (den (stkR acc L) 0inf) [2; 3 + N.to_nat m].
Proof.
  cbn [stkR den ls]. rewrite N2Nat.inj_add. reflexivity.
Qed.
Definition stepZ (U C W : Z) (e : Z) (H : N) : Z := (4 * e + (Z.of_N H - W) + C)%Z.
Definition twOK (T U C W : Z) (k : N) (e : Z) (H : N) : bool :=
  (N.eqb k 6 && Z.leb e (- T) && Z.even e && Z.leb 0 (stepZ U C W e H + U))%bool.
Fixpoint twalk (T U C W : Z) (e : Z) (R : list run) (acc : list N) {struct R} : Z * list N * list run :=
  match R with
  | (S1, k) :: R1 =>
    match R1 with
    | (S0, H) :: R2 =>
      if twOK T U C W k e H then twalk T U C W (stepZ U C W e H) R2 (Z.to_N (W - C - 3 * e - 1) :: acc)
      else (e, acc, R)
    | _ => (e, acc, R)
    end
  | _ => (e, acc, R)
  end.
Section Walk.
Variable P : nat.
Hypothesis HP : (1 <= P)%nat.
Let X := enc (phiO P (2 * Lp P - 2)).
Lemma twalk_sound (T U C W : Z) : T = Tthr P -> U = Uout P -> C = cA P -> W = (2 ^ muZ P)%Z ->
  forall R e acc L0 e' acc' R', twalk T U C W e R acc = (e', acc', R') -> (0 <= U + e)%Z ->
  (0 <= U + e')%Z /\
  cfgR (den (stkR acc L0) 0inf) 2 X (tc t1 *> [S0]^^(Z.to_nat (U + e)) *> den R 0inf) -[tm]->*
  cfgR (den (stkR acc' L0) 0inf) 2 X (tc t1 *> [S0]^^(Z.to_nat (U + e')) *> den R' 0inf).
Proof.
  intros -> -> -> ->.
  fix IH 1. intros R e acc L0 e' acc' R' Hw HU.
  destruct R as [|[[] k] R1].
  - cbn in Hw. injection Hw as <- <- <-. split; [exact HU|apply evstep_refl].
  - cbn in Hw. injection Hw as <- <- <-. split; [exact HU|apply evstep_refl].
  - destruct R1 as [|[[] H] R2].
    + cbn in Hw. injection Hw as <- <- <-. split; [exact HU|apply evstep_refl].
    + cbn [twalk] in Hw. destruct (twOK _ _ _ _ k e H) eqn:Ek.
      * unfold twOK in Ek. repeat (apply andb_prop in Ek as [Ek ?]).
        apply N.eqb_eq in Ek. subst k.
        match goal with H1 : Z.leb e _ = true, H2 : Z.even e = true, H3 : Z.leb 0 _ = true |- _ =>
          apply Z.leb_le in H1; apply Z.leb_le in H3; rename H1 into Hc; rename H2 into Hev; rename H3 into Hn end.
        assert (Est : stepZ (Uout P) (cA P) (2 ^ muZ P) e H = stepm P e (N.to_nat H)).
        { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
        rewrite Est in Hw, Hn.
        destruct (IH R2 _ _ L0 e' acc' R' Hw ltac:(lia)) as [HU' Hrun].
        split; [exact HU'|].
        eapply evstep_trans; [|exact Hrun].
        apply progress_evstep.
        rewrite stkR_cons.
        assert (Em : N.to_nat (Z.to_N (2 ^ muZ P - cA P - 3 * e - 1)) = mmem P e) by (unfold mmem; lia).
        rewrite Em.
        cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
        exact (comp1 P _ e (N.to_nat H) (den R2 0inf) HP Hc Hev HU ltac:(lia)).
      * injection Hw as <- <- <-. split; [exact HU|apply evstep_refl].
    + cbn in Hw. injection Hw as <- <- <-. split; [exact HU|apply evstep_refl].
Qed.
End Walk.
Definition pw2 (P : nat) : Z := Z.shiftl 1 (Z.of_nat (2 * P + 3)).
Lemma pw2_eq P : pw2 P = (2 ^ muZ P)%Z.
Proof. unfold pw2, muZ. rewrite Z.shiftl_1_l. reflexivity. Qed.
Definition konst (P : nat) : Z * Z * Z * Z := (TN P, UoN P, lin3d39_inst.cAN P, pw2 P).
Definition memP (Dg : list nat) : nat := Nat.div2 (length Dg - 3).
Definition memOK (P : nat) (Dg : list nat) : bool :=
  Nat.leb 1 P && list_nat_eqb Dg (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)).
Lemma memOK_eq P Dg : memOK P Dg = true -> (1 <= P)%nat /\ Dg = phiO P (2 * Lp P - 2).
Proof.
  unfold memOK. intro H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1.
  apply list_nat_eqb_eq in H2. split; [exact H1|]. rewrite H2.
  pose proof (Lp_ge5 P H1) as HL.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (2 * N.of_nat (Lp P) - 2)%N with (N.of_nat (2 * Lp P - 2)) by lia.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P t1) (N.of_nat (2 * Lp P - 2))) as E.
  rewrite phiFN_eq in E. unfold phiF, lin3e1b_fastphi2.phiFNW2 in E. injection E as E. exact E.
Qed.
Definition try_train (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      if N.eqb n 2 then
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        if memOK P Dg && tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) =>
          let '(T', U, Cc, W) := konst P in
          let '(e', acc, R') := twalk T' U Cc W (Z.of_N G - U) Rt [] in
          match acc with
          | [] => None
          | _ => Some (lm_out (stkR acc L0) 2 (enc Dg) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
          end
        | _ => None
        end
        else None
      | None => None
      end
      else None
    | None => None
    end
  | _ => None
  end.
Theorem try_train_sound c c' k : try_train c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_train]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (N.eqb_spec n 2) as [En|]; [|discriminate]. subst n.
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [[|[[] G] Rt]|] eqn:E4; try discriminate.
  unfold konst.
  destruct (twalk (TN (memP Dg)) (UoN (memP Dg)) (lin3d39_inst.cAN (memP Dg)) (pw2 (memP Dg))
              (Z.of_N G - UoN (memP Dg)) Rt []) as [[e' acc] R'] eqn:Ew.
  destruct acc as [|a acc]; [discriminate|].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  set (P := memP Dg) in *.
  rewrite TN_eq, UoN_eq, <- (lin3d39_inst.cAN_eq P HP), pw2_eq in Ew.
  destruct (twalk_sound P HP _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt _ [] L0 e' (a :: acc) R' Ew ltac:(lia))
    as [HU Hrun].
  pose proof (lm_in LL RR 2 L0 (enc Dg) t1 _ E1 E4) as HE. assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)). apply (Hx _ _ _ _ HE).
  rewrite lm_out_den, pushn_den.
  cbn [den] in Hrun |- *. rewrite <- EDg in Hrun.
  replace (N.to_nat G) with (Z.to_nat (Uout P + (Z.of_N G - Uout P))) by lia.
  rewrite UoN_eq.
  replace (N.to_nat (Z.to_N (Uout P + e'))) with (Z.to_nat (Uout P + e')) by lia.
  apply multistep_evstep_iff in Hrun. destruct Hrun as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
