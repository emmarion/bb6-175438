From L3 Require Import b2_to_s3_walk c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition chF (P : nat) (f : fstate) (R : list run) : option (N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := f in
  match R with
  | (S0, G) :: (S1, m) :: (S0, h) :: R' =>
    if ((m =? 6)%N && (8 <? h)%N)%bool then
      match fastStep8 P rho Dv b G with
      | Some (k1, rho2, D2) => Some ((3 * k1)%N, ((4 * LP + 1)%N, xm, rho2, D2, pDp), pushn S0 h R')
      | None => None
      end
    else None
  | _ => None
  end.
Definition FInvE (P : nat) (s : N) (f : option fstate) : Prop :=
  match f with
  | None => True
  | Some (LP, xm, rho, Dv, b) => LP = LpN P /\ s = rho /\ InvB P rho Dv b
  end.
Definition anaE (P : nat) (s : N) : option fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s <? LP)%N then
    let W := lin3e1b_fastphi2.blkW2 P s in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, true, s, sD W, b) else None
  else None.
Lemma anaE_ok P s : FInvE P s (anaE P s).
Proof.
  unfold anaE. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.ltb_spec s (LpN P)) as [Hr|]; [|exact I].
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq.
  destruct (Nat.ltb 0 P && nfb (removelast (blkN P s)) && isDDp (last (blkN P s) pA))%bool eqn:E; [|exact I].
  apply andb_prop in E as [E Hb]. apply andb_prop in E as [HP Hn]. apply Nat.ltb_lt in HP.
  set (W := blkN P s) in *.
  assert (HW : W <> []) by (intro E; pose proof (blkN_length P s) as HL; fold W in HL; rewrite E in HL; cbn in HL; lia).
  pose proof (app_removelast_last pA HW) as EW.
  assert (Hf : fzl W = true) by (rewrite EW; apply fzl_nfb; exact Hn).
  destruct (blk_okW P s Hr Hf) as [Hok Hv]. fold W in Hok, Hv.
  split; [reflexivity|]. split; [reflexivity|].
  exists (removelast W). rewrite <- EW. repeat split; try assumption.
  - exact (nfb_NF _ Hn).
  - pose proof (blkN_length P s) as HL. fold W in HL. rewrite EW, length_app in HL. cbn in HL. lia.
  - destruct (last W pA); cbn in Hb; try discriminate; auto.
Qed.
Definition CInv (F : fam) (s : N) (f : option fstate) : Prop :=
  match f with
  | None => True
  | Some _ => (exists P, F = FO P tE /\ FInv P s f) \/ (exists P, F = FE P tE /\ FInvE P s f)
  end.
Definition anaC (F : fam) (s : N) : option fstate :=
  match F with FO P tE => anaS P s | FE P tE => anaE P s | _ => None end.
Lemma anaC_ok F s : CInv F s (anaC F s).
Proof.
  destruct F as [P T|P T|P|P]; try exact I; destruct T; try exact I; cbn [anaC].
  - pose proof (anaE_ok P s) as H. destruct (anaE P s); [|exact I]. right. exists P. auto.
  - pose proof (anaS_ok P s) as H. destruct (anaS P s); [|exact I]. left. exists P. auto.
Qed.
Definition chO (F : fam) (f : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match F, f with
  | FO P tE, Some f0 =>
    match chF P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FO (S P) tE, sOf xm2 LP2 rho2, f2, R2)
    | None => None
    end
  | FE P tE, Some f0 =>
    match chF P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FE (S P) tE, rho2, f2, R2)
    | None => None
    end
  | _, _ => None
  end.
Lemma chO_sound F s f R inc F2 s2 f2 R2 l0 n : CInv F s f -> chO F f R = Some (inc, F2, s2, f2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\ CInv F2 s2 (Some f2) /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  destruct f as [[[[[LP xm] rho] D] b]|]; [|destruct F as [? []|? []| |]; discriminate].
  intro I.
  assert (View : exists P, (F = FO P tE \/ F = FE P tE) /\
      LP = LpN P /\ s = vOf F xm LP rho /\ InvB P rho D b).
  { destruct I as [(P & -> & H)|(P & -> & H)]; exists P; split; auto. }
  clear I. destruct View as (P & Family & -> & -> & HI).
  assert (Act : chO F (Some (LpN P,xm,rho,D,b)) R =
    match chF P (LpN P,xm,rho,D,b) R with
    | Some (i,(lp,x,y,d,t),r) => Some (i,famS F,vOf (famS F) x lp y,(lp,x,y,d,t),r)
    | None => None end).
  { destruct Family as [-> | ->]; cbn [chO]; destruct (chF _ _ _) as [[[i [[[[lp x] y] d] t]] r]|]; reflexivity. }
  intro Run. apply (eq_trans (eq_sym Act)) in Run. clear Act. revert Run. unfold chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] R']]]; try discriminate.
  destruct ((m =? 6)%N && (8 <? h)%N)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Em _]. apply N.eqb_eq in Em. subst m.
  destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
  change (4 * LpN P + 1)%N with (LpN (S P)).
  intro E. injection E as <- <- <- <- <-.
  destruct (fastStep8_ok P xm rho D b G 0%N k1 rho2 D2 HI Ef) as [_ HI2].
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Ef) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  destruct (okW_blk W Hok) as [HltW HbW]. rewrite HlW, HvW in HbW, HltW.
  destruct (okW_blk W' Hok') as [HltW' HbW']. rewrite HlW' in HbW', HltW'.
  destruct (okW_blk (W' ++ [pDp]) Hok2) as [HltW2 HbW2].
  rewrite length_app, HlW', Ev2 in HbW2, HltW2. cbn [length] in HbW2, HltW2. rewrite Nat.add_1_r in HbW2, HltW2.
  assert (Next : famS F = FO (S P) tE \/ famS F = FE (S P) tE) by (destruct Family as [-> | ->]; auto).
  split; [destruct Family as [-> | ->]; cbn; auto|].
  split; [exact (vOf_max _ _ _ xm _ Next HltW2)|]. split.
  { destruct Family as [-> | ->]; [left|right]; exists (S P); repeat split; exact HI2. }
  set (s := vOf F xm (LpN P) rho).
  assert (Es : (s-k1)%N = vOf F xm (LpN P) (valW W')).
  { replace (valW W') with (rho-k1)%N by lia. apply eq_sym, vOf_sub. lia. }
  pose proof (block_cells _ _ _ xm _ Family HltW) as C1. rewrite HbW in C1. fold s in C1.
  pose proof (block_cells _ _ _ xm _ Family HltW') as C2. rewrite HbW', <-Es in C2.
  assert (Hks : (k1 <= s)%N) by (unfold s; pose proof (vOf_ge F xm (LpN P) rho); lia).
  assert (Hu : usedFN F s k1 = (G-2)%N) by (unfold usedFN; rewrite C1, C2; lia).
  destruct (phi_jump_N F s k1 G l0 n (mk6 *> [S0]^^(N.to_nat h) *> den R' 0inf)
    ltac:(destruct Family as [-> | ->]; cbn; auto) (vOf_max _ _ _ xm _ Family HltW) Hks ltac:(lia)) as (t & _ & Rj).
  rewrite Hu in Rj. replace (G-(G-2))%N with 2%N in Rj by lia.
  rewrite Es, (block_digits _ _ _ xm _ Family HltW'), HbW' in Rj. cbn [fst snd] in Rj.
  rewrite (mark_ident _ tE 2 (dgt 2 ++ [T0]) tE _ _ _ eq_refl) in Rj.
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Rj)|].
  change (phiFN (famS F) _) with (phiFN (famS F) (vOf (famS F) xm (LpN (S P)) rho2)).
  rewrite (block_digits _ _ _ xm _ Next HltW2), HbW2, preD_S, dg_app, pushn_den. cbn [fst snd].
  replace (3 * N.to_nat k1 + n)%nat with (N.to_nat (3 * k1) + n)%nat by lia.
  change (dgt 2 ++ [T0]) with (enc [2%nat;0%nat]). rewrite <- enc_app.
  rewrite <- !app_assoc. apply evstep_refl.
Qed.
