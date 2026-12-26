From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3e51_wake.
From Coq Require Import List Arith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_bounce : forall l r, l {{B}}> [1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_base2 : forall l r, l <* <[1;1;0] {{B}}> [1;0] *> r -[tm]->* l <* <[1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma base2 l K R r : CBr l (2 :: K) [] ([S1] *> rs (T1 :: R) r) -[tm]->* CBr (base (ls l K) 2) [3] R r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_base2 (ls l K) ([S1;S1;S1] *> rs R r)).
Qed.
Lemma bounce8 l K R r :
  CBr l K [] ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: R) r) -[tm]->* CHr l (2 :: 2 :: K) [Tp; Tp; Tp] ([S1;S1;S1;S1] *> rs R r).
Proof.
  change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: R) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs R r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
  unfold CBr, CHr. cbn [rs rc Str_app app].
  exact (c_bounce (ls l (2 :: 2 :: K)) (rs R r)).
Qed.
Lemma phiO_split p : 2 <= p ->
  phiO p (2 * Lp p - 1) = 2 :: 0 :: 1 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0] /\
  phiO (p - 1) (2 * Lp (p - 1) - 2) = 2 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0].
Proof.
  intro Hp. destruct p as [|p]; [lia|]. replace (S p - 1) with p by lia.
  pose proof (Lp_ge5 p ltac:(lia)) as H5. unfold phiO. cbn [Lp].
  replace (2 * (4 * Lp p + 1) - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * (4 * Lp p + 1) - 1 <=? 4 * Lp p + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 2 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * (4 * Lp p + 1) - 1 - (4 * Lp p + 1) - 1) with (4 * Lp p - 1) by lia.
  replace (2 * Lp p - 2 - Lp p - 1) with (Lp p - 3) by lia.
  rewrite (blkS_A p (4 * Lp p - 1)) by lia.
  replace (4 * Lp p - 1 - 3 * Lp p - 2) with (Lp p - 3) by lia.
  split; reflexivity.
Qed.
Definition hcost (p : nat) : nat := if snd (rnd (blk (p - 1) (Lp (p - 1) - 3))) then 4 else 0.
Lemma woken_round p : 2 <= p ->
  roundT (enc (phiO (p - 1) (2 * Lp (p - 1) - 2))) t1 = Some (enc (phiO (p - 1) (2 * Lp (p - 1) - 3)), t1, hcost p).
Proof.
  intro Hp. destruct (phiO_split p Hp) as [_ E2]. rewrite E2.
  destruct p as [|p]; [lia|]. replace (S p - 1) with p in * by lia.
  pose proof (Lp_ge5 p ltac:(lia)) as H5.
  destruct (rnd_blk p (Lp p - 3) ltac:(lia)) as [e He].
  pose proof (bridge [0] (blk p (Lp p - 3)) t1 ltac:(repeat constructor) (or_intror eq_refl)) as HB. rewrite He in HB.
  unfold hcost. replace (S p - 1) with p by lia. rewrite He. cbn [snd].
  cbn [app] in HB. rewrite HB.
  unfold predw. replace (Lp p - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [addLast].
  unfold phiO.
  replace (2 * Lp p - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 3 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 3 - Lp p - 1) with (Lp p - 3 - 1) by lia. reflexivity.
Qed.
Section HAND.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Lemma Y_split : exists Z, Y = T0 :: T1 :: T0 :: Z /\ Tp :: T1 :: T0 :: Z = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)).
Proof.
  destruct (phiO_split p Hp) as [E1 E2]. rewrite E1 in EY. rewrite E2.
  exists (enc (dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0])). split; [|reflexivity].
  cbn [enc dt repeat app] in EY. injection EY as ->. reflexivity.
Qed.
Lemma hand_round1 X w1 e1 l n Z r : ~ In pBp X -> rndc false X = (w1, false, e1) ->
  cfgR l n (rgw U X) (tc t1 *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: T0 :: Z) r) -[tm]->+
  cfgR l (3 + n) (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) (tc t1 *> rs (T1 :: T0 :: Z) r).
Proof.
  intros Hb E.
  eapply progress_evstep_trans; [exact (sweep_word U HU X w1 false e1 l n _ Hb E)|].
  rewrite addLast_false.
  set (D := (1 :: U) ++ dg w1).
  eapply evstep_trans; [exact (bounce8 (base l (3 + n)) (stk (D ++ [0])) (T1 :: T0 :: Z) r)|].
  replace (2 :: 2 :: stk (D ++ [0])) with (stk (D ++ [0; 0; 0])).
  2:{ replace (D ++ [0; 0; 0]) with (((D ++ [0]) ++ [0]) ++ [0]) by (rewrite <- !app_assoc; reflexivity). rewrite !stk_snoc. reflexivity. }
  assert (HW : walk (stk (D ++ [0; 0; 0])) [Tp; Tp; Tp] = Some (enc (inc_head (D ++ [0; 0; 0])) ++ [Tp; Tp])).
  { rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l (3 + n)) _ HW (ex_intro _ [Tp; Tp] (or_intror eq_refl)))|].
  unfold cfgR, CHr, D. cbn [app inc_head]. rewrite <- !app_assoc. cbn [app].
  replace (enc (2 :: U ++ dg w1 ++ [0; 0; 0; 2])) with (enc (2 :: U ++ dg w1 ++ [0; 0; 0]) ++ [Tp; T1]).
  2:{ change (2 :: U ++ dg w1 ++ [0; 0; 0; 2]) with ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2]).
      change (2 :: U ++ dg w1 ++ [0; 0; 0]) with ((2 :: U) ++ dg w1 ++ [0; 0; 0]).
      rewrite !enc_app, <- !app_assoc. reflexivity. }
  rewrite !rs_app. apply evstep_refl.
Qed.
Lemma hand_round2 w1 w2 c2 e2 l n Z r : ~ In pBp w1 -> rndc false w1 = (w2, c2, e2) ->
  Tp :: T1 :: T0 :: Z = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) ->
  cfgR l n (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) (tc t1 *> rs (T1 :: T0 :: Z) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
  cfgR (ls (base l (3 + n)) (3 :: 3 :: 2 :: stk (addLast c2 (1 :: U) ++ dg w2))) 2
       (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> r).
Proof.
  intros Hb E EZ.
  change (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) with (Tp :: T1 :: enc (U ++ dg w1 ++ [0; 0; 0; 2])).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  set (V := addLast c2 (1 :: U) ++ dg w2).
  assert (HS : sweepE [3] (enc (U ++ dg w1 ++ [0; 0; 0; 2])) = End (2 :: 3 :: 3 :: 2 :: stk V)).
  { rewrite !enc_app. change [3] with (stk [1]). rewrite sw01 by exact HU. cbn [app].
    rewrite (sw_pairs w1 (1 :: U) _) by (discriminate || exact Hb). rewrite E. fold V.
    assert (HVn : V <> []).
    { unfold V. intro Hn. apply app_eq_nil in Hn. destruct Hn as [Hn _]. revert Hn. apply addLast_ne. discriminate. }
    destruct (exists_last HVn) as [V' [v0 ->]]. rewrite stk_snoc.
    reflexivity. }
  eapply evstep_trans; [apply (sweepE_end _ [3] _ _ _ HS)|].
  eapply evstep_trans; [exact (base2 (base l (3 + n)) (3 :: 3 :: 2 :: stk V) (T0 :: Z) (tc t1 *> [S0]^^(hcost p) *> r))|].
  pose proof (woken_round p Hp) as HR. rewrite <- EZ in HR.
  exact (after_gadget _ _ _ _ _ _ r HR).
Qed.
Theorem hand_contact X w1 e1 w2 c2 e2 l n r : ~ In pBp X -> rndc false X = (w1, false, e1) ->
  ~ In pBp w1 -> rndc false w1 = (w2, c2, e2) ->
  cfgR l n (rgw U X) (tc t1 *> [S1]^^7 *> rs (T1 :: Y) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
  cfgR (ls (base l (6 + n)) (3 :: 3 :: 2 :: stk (addLast c2 (1 :: U) ++ dg w2))) 2
       (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> r).
Proof.
  intros Hb E Hb1 E1. destruct Y_split as (Z & -> & EZ).
  eapply progress_trans; [exact (hand_round1 X w1 e1 l n Z _ Hb E)|].
  exact (hand_round2 w1 w2 c2 e2 l (3 + n) Z r Hb1 E1 EZ).
Qed.
End HAND.
