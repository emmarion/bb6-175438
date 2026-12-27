From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d20_to_d39_inst d40_to_r20_jumpc.
From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3b2_sim.
Import lin3t_round lin3k_phi lin3b1_jump lin3d25_window lin3d32_dd lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s2_train.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Fixpoint hcm (k : nat) (R : list run) : option (list run) :=
  match R with
  | (S1, m) :: (S0, g) :: R' =>
    if (N.eqb m 6 && N.eqb g (6 * lin3e0_fastphi.LpF k))%bool then
      match k with
      | O => strip lin3m2_rcfg.ddRuns R'
      | S k' => hcm k' R'
      end
    else None
  | _ => None
  end.
Lemma hcN_S q : lin3d40_bridge.hcN (S q) = (6 * LpN (S q))%N :: lin3d40_bridge.hcN q.
Proof.
  unfold lin3d40_bridge.hcN. rewrite (seq_S (S q)), rev_app_distr. reflexivity.
Qed.
Lemma hcm_cons k m g R' : hcm k ((S1, m) :: (S0, g) :: R') =
  if (N.eqb m 6 && N.eqb g (6 * LpN k))%bool then
    match k with O => strip lin3m2_rcfg.ddRuns R' | S k' => hcm k' R' end
  else None.
Proof. destruct k; cbn [hcm]; rewrite lin3e0_fastphi.LpF_eq; reflexivity. Qed.
Lemma hcm_eq q : forall R, hcm q R = strip (lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ lin3m2_rcfg.ddRuns) R.
Proof.
  induction q as [|q IH]; intro R.
  - change (lin3d40_bridge.hcN 0) with [(6 * LpN 0)%N].
    destruct R as [|[[] m] [|[[] g] R']]; try reflexivity;
      try (cbn [hcm lin3d40_bridge.mruns app strip sym_eqb andb]; rewrite N.eqb_sym; destruct (N.eqb m 6); reflexivity).
    rewrite hcm_cons. cbn [lin3d40_bridge.mruns app strip sym_eqb andb].
    rewrite (N.eqb_sym 6 m), (N.eqb_sym (6 * LpN 0) g).
    destruct (N.eqb m 6), (N.eqb g (6 * LpN 0)); reflexivity.
  - rewrite hcN_S. destruct R as [|[[] m] [|[[] g] R']]; try reflexivity;
      try (cbn [hcm lin3d40_bridge.mruns app strip sym_eqb andb]; rewrite N.eqb_sym; destruct (N.eqb m 6); reflexivity).
    rewrite hcm_cons. cbn [lin3d40_bridge.mruns app strip sym_eqb andb].
    rewrite (N.eqb_sym 6 m), (N.eqb_sym (6 * LpN (S q)) g).
    destruct (N.eqb m 6), (N.eqb g (6 * LpN (S q))); try reflexivity. apply IH.
Qed.
Definition try_aend4 (c : rcfg) : option (rcfg * N) :=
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
          let q := (lin3m2_rcfg.nmk Rt - 1)%nat in
          match hcm q Rt with
          | Some ((S0, Gd) :: Rr) =>
            match aendChk P ((Z.of_N G - UoN P) + lin3m2_rcfg.c1F P)%Z q 2 with
            | Some (wb, rb, u) =>
              if (N.of_nat (4 + u) <=? Gd)%N then
                let XB := (2 :: dg wb ++ [0])%nat in
                Some (lm_out L0 (lin3m2_rcfg.nBN Dg XB G q u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
              else None
            | None => None
            end
          | _ => None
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
Lemma try_aend4_eq c : try_aend4 c = lin3m2_rcfg.try_aend c.
Proof.
  unfold try_aend4, lin3m2_rcfg.try_aend.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (N.eqb n 2); [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1); [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|]; try reflexivity.
  rewrite hcm_eq. reflexivity.
Qed.
Theorem try_aend4_sound c c' k : try_aend4 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. rewrite try_aend4_eq. apply lin3m2_rcfg.try_aend_sound. Qed.
