From L3 Require Import c1_to_s8_bor e0_to_e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition bD (b : ps) : N := match b with pD => 4 | _ => 0 end.
Lemma Tv_snocDp w : Tv (w ++ [pDp]) = 4 * Tv w.
Proof. rewrite Tv_app. cbn [Tv tdg length]. change (4 ^ N.of_nat 1) with 4. lia. Qed.
Lemma sD_snocDp w : sD (w ++ [pDp]) = sD w.
Proof. rewrite sD_app. cbn. lia. Qed.
Theorem fastStep8_T P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  D <= 3 * rho /\ D2 <= 3 * rho2 /\ G + 2 <= 3 * rho - D + bD b /\
  3 * rho2 - D2 = 4 * (3 * rho - D + bD b - (G + 2)).
Proof.
  intros HI Hf.
  pose proof HI as (w & Hokw & Hnw & Hlw & Hvw & Hsw & Hb).
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Hf) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  assert (EW : W = w ++ [b]).
  { destruct (okW_blk _ Hok) as [_ E1]. destruct (okW_blk _ Hokw) as [_ E2].
    rewrite length_app in E2. cbn [length] in E2. rewrite Nat.add_1_r, Hlw, Hvw in E2.
    rewrite HlW, HvW in E1. congruence. }
  subst W.
  pose proof (T_rel (w ++ [b])) as T1. rewrite Hvw, Hsw in T1.
  pose proof (T_rel W') as T2. rewrite EsD in T2.
  pose proof (T_rel (W' ++ [pDp])) as T3. rewrite Ev2, Tv_snocDp, sD_snocDp, EsD in T3.
  pose proof (cellsW_nf w Hnw) as C1. pose proof (cellsW_nf W' HnW') as C2. rewrite EsD, HlW' in C2.
  rewrite cellsW_app in Hc. rewrite sD_app in Hsw.
  destruct Hb as [->| ->]; cbn [cellsW ccl sD dlt bD] in *; (clear - C1 C2 EsD Ev2 HG Hc Hlw Hsw HvW' Hvw T2 T3;lia).
Qed.
Fixpoint fsRun (P : nat) (rho D : N) (b : ps) (gs : list N) : option (N * N * N) :=
  match gs with
  | [] => Some (0, rho, D)
  | G :: gs' =>
    match fastStep8 P rho D b G with
    | Some (k1, rho2, D2) =>
      match fsRun (S P) rho2 D2 pDp gs' with
      | Some (k, rho', D') => Some (k1 + k, rho', D')
      | None => None
      end
    | None => None
    end
  end.
Local Open Scope Z_scope.
Fixpoint tFold (T : Z) (gs : list N) : Z :=
  match gs with [] => T | G :: gs' => tFold (4 * (T - Z.of_N G - 2)) gs' end.
Local Close Scope Z_scope.
Definition lastB (b : ps) (gs : list N) : ps := match gs with [] => b | _ => pDp end.
Theorem fsRun_T gs : forall P rho D b k rho' D', InvB P rho D b -> fsRun P rho D b gs = Some (k, rho', D') ->
  InvB (P + length gs) rho' D' (lastB b gs) /\
  Z.of_N (3 * rho' - D' + bD (lastB b gs)) = tFold (Z.of_N (3 * rho - D + bD b)) gs /\ D' <= 3 * rho'.
Proof.
  induction gs as [|G gs IH]; intros P rho D b k rho' D' HI H; cbn [fsRun] in H.
  - injection H as <- <- <-. rewrite Nat.add_0_r. cbn [lastB tFold]. split; [exact HI|]. split; [reflexivity|].
    destruct HI as (w & Hok & _ & _ & Hv & Hs & _). pose proof (T_rel (w ++ [b])). lia.
  - destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
    destruct (fsRun (S P) rho2 D2 pDp gs) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection H as <- <- <-.
    destruct (fastStep8_T _ _ _ _ _ _ _ _ HI Ef) as (H1 & H2 & H3 & H4).
    destruct (fastStep8_ok P true rho D b G 0 k1 rho2 D2 HI Ef) as [_ HI2].
    destruct (IH _ _ _ _ _ _ _ HI2 Er) as (J1 & J2 & J3).
    cbn [length]. rewrite Nat.add_succ_r. replace (lastB b (G :: gs)) with (lastB pDp gs) by (destruct gs; reflexivity).
    split; [exact J1|]. split; [|exact J3].
    rewrite J2. cbn [tFold]. f_equal. cbn [bD]. rewrite N.add_0_r, H4. lia.
Qed.
Local Open Scope Z_scope.
Fixpoint regGaps (p0 m : nat) : list N :=
  match m with O => [] | S m' => (6 * LpN p0)%N :: regGaps (Nat.pred p0) m' end.
Lemma regGaps_length p0 m : length (regGaps p0 m) = m.
Proof. revert p0; induction m; intro p0; cbn; [reflexivity|]. rewrite IHm. reflexivity. Qed.
Fixpoint tSub (p0 m : nat) : Z :=
  match m with O => 0 | S m' => 2 * 4 ^ Z.of_nat (p0 + 1 + S m') + tSub (Nat.pred p0) m' end.
Lemma LpN_Z p : 6 * Z.of_N (LpN p) + 2 = 2 * 4 ^ Z.of_nat (S p).
Proof.
  pose proof (LpN_q p) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow in H.
  rewrite nat_N_Z in H. change (Z.of_N 3) with 3%Z in H. change (Z.of_N 1) with 1%Z in H.
  change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Theorem tFold_reg m : forall p0 T, (m <= S p0)%nat -> tFold T (regGaps p0 m) = 4 ^ Z.of_nat m * T - tSub p0 m.
Proof.
  induction m as [|m IH]; intros p0 T Hm; cbn [regGaps tFold tSub].
  - change (4 ^ Z.of_nat 0) with 1. lia.
  - rewrite IH by lia. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6.
    assert (E : 6 * Z.of_N (LpN p0) = 2 * 4 ^ Z.of_nat (S p0) - 2) by (pose proof (LpN_Z p0); (clear - H;lia)).
    rewrite E.
    assert (E2 : 4 ^ Z.of_nat m * (4 * (2 * 4 ^ Z.of_nat (S p0))) = 2 * 4 ^ Z.of_nat (p0 + 1 + S m)).
    { replace (Z.of_nat (p0 + 1 + S m)) with (Z.of_nat m + (1 + Z.of_nat (S p0))) by lia.
      rewrite (Z.pow_add_r 4 (Z.of_nat m)) by lia. rewrite (Z.pow_add_r 4 1) by lia.
      replace (4 ^ 1) with 4 by reflexivity. ring. }
    assert (E3 : 4 ^ Z.of_nat (S m) = 4 * 4 ^ Z.of_nat m) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
    rewrite E3, <- E2. ring.
Qed.
Theorem tSub_closed m : forall p0, (m <= S p0)%nat -> 15 * tSub p0 m = 2 * 4 ^ Z.of_nat (p0 + 3 - m) * (16 ^ Z.of_nat m - 1).
Proof.
  induction m as [|m IH]; intros p0 Hm; cbn [tSub].
  - change (16 ^ Z.of_nat 0) with 1. lia.
  - destruct p0 as [|p0]; [assert (m = 0%nat) by lia; subst m; reflexivity|].
    rewrite Z.mul_add_distr_l, IH by lia.
    replace (Nat.pred (S p0) + 3 - m)%nat with (S p0 + 3 - S m)%nat by lia.
    replace (Z.of_nat (S p0 + 1 + S m)) with (Z.of_nat (S p0 + 3 - S m) + 2 * Z.of_nat m) by lia.
    rewrite (Z.pow_add_r 4 (Z.of_nat (S p0 + 3 - S m))) by lia. rewrite (Z.pow_mul_r 4 2) by lia.
    replace (4 ^ 2) with 16 by reflexivity.
    assert (E16 : 16 ^ Z.of_nat (S m) = 16 * 16 ^ Z.of_nat m) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
    rewrite E16. ring.
Qed.
Definition tSubC (p0 m : nat) : Z := 2 * 4 ^ Z.of_nat (p0 + 3 - m) * ((16 ^ Z.of_nat m - 1) / 15).
Lemma tSubC_eq p0 m : (m <= S p0)%nat -> tSubC p0 m = tSub p0 m.
Proof.
  intro Hm. pose proof (tSub_closed m p0 Hm) as H. unfold tSubC.
  assert (D : (16 ^ Z.of_nat m - 1) mod 15 = 0).
  { clear. induction m as [|m IH]; [reflexivity|].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (16 * 16 ^ Z.of_nat m - 1) with ((16 ^ Z.of_nat m - 1) + 15 * 16 ^ Z.of_nat m) by ring.
    rewrite Z.add_mod, IH, Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  apply Z.mod_divide in D; [|lia]. destruct D as [q Hq]. rewrite Hq, Z.div_mul by lia.
  rewrite Hq in H. lia.
Qed.
Local Close Scope Z_scope.
Definition wordT (P : nat) (T : N) : list ps := lowW (T / 4) (Nat.pred P) ++ [pDp].
Theorem InvB_word P rho D : InvB P rho D pDp ->
  wordT P (3 * rho - D) = blkN P rho /\ valW (wordT P (3 * rho - D)) = rho /\ sD (wordT P (3 * rho - D)) = D /\
  rho < LpN P.
Proof.
  intros (w & Hok & Hn & Hl & Hv & Hs & _).
  pose proof (T_rel (w ++ [pDp])) as T1. rewrite Hv, Hs, Tv_snocDp in T1.
  assert (E : (3 * rho - D) / 4 = Tv w) by (replace (3 * rho - D) with (Tv w * 4) by lia; apply N.div_mul; lia).
  assert (Ew : wordT P (3 * rho - D) = w ++ [pDp]).
  { unfold wordT. rewrite E. rewrite <- Hl. cbn [Nat.pred]. f_equal.
    exact (lowW_eq (length w) [] w Hn eq_refl). }
  destruct (okW_blk _ Hok) as [Hlt Hb]. rewrite length_app in Hlt, Hb. cbn [length] in Hlt, Hb.
  rewrite Nat.add_1_r, Hl, Hv in Hlt, Hb.
  rewrite Ew. repeat split; auto.
Qed.
Definition regT (P : nat) (rho D : N) (b : ps) (p0 m : nat) : Z :=
  (4 ^ Z.of_nat m * Z.of_N (3 * rho - D + bD b) - tSubC p0 m)%Z.
Theorem regTrain_formula P rho D b p0 m k rho' D' : InvB P rho D b -> (1 <= m)%nat -> (m <= S p0)%nat ->
  fsRun P rho D b (regGaps p0 m) = Some (k, rho', D') ->
  Z.of_N (3 * rho' - D') = regT P rho D b p0 m /\
  InvB (P + m) rho' D' pDp /\
  wordT (P + m) (Z.to_N (regT P rho D b p0 m)) = blkN (P + m) rho' /\
  valW (wordT (P + m) (Z.to_N (regT P rho D b p0 m))) = rho' /\
  sD (wordT (P + m) (Z.to_N (regT P rho D b p0 m))) = D'.
Proof.
  intros HI Hm1 Hm H.
  destruct (fsRun_T _ _ _ _ _ _ _ _ HI H) as (J1 & J2 & _).
  rewrite regGaps_length in J1.
  replace (lastB b (regGaps p0 m)) with pDp in J1, J2 by (destruct m; [lia|reflexivity]).
  cbn [bD] in J2. rewrite N.add_0_r in J2.
  rewrite tFold_reg in J2 by exact Hm.
  assert (E : Z.of_N (3 * rho' - D') = regT P rho D b p0 m) by (unfold regT; rewrite tSubC_eq by exact Hm; exact J2).
  assert (E' : Z.to_N (regT P rho D b p0 m) = 3 * rho' - D') by (rewrite <- E; apply N2Z.id).
  rewrite E'. destruct (InvB_word _ _ _ J1) as (W1 & W2 & W3 & _).
  repeat split; assumption.
Qed.
