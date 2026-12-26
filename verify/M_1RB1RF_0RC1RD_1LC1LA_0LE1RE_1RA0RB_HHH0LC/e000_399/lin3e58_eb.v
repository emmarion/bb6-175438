From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_entry lin3e0_fastphi lin3w_episodes.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e15_cross lin3e48_abse lin3e49_te lin3e50_sweep lin3e51_wakef lin3e54_wakez.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section EB.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Definition winx (x : ps) : option (ps * ps * nat) :=
  match x with pD => Some (pC, pC, 0) | pB => Some (pA, pC, 0) | pC => Some (pB, pD, 4) | _ => None end.
End EB.
Definition cOvn (Pb : nat) : nat := if snd (rnd (blk Pb 0)) then 4 else 0.
Lemma cOvn_spec Pb : roundT (enc (phiE Pb 0)) t1 = Some (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0]), t1, cOvn Pb).
Proof.
  destruct (rnd_blk Pb 0 (Lp_pos Pb)) as [e He].
  pose proof (bridge [] (blk Pb 0) t1 (Forall_nil _) (or_intror eq_refl)) as HB. rewrite He in HB. cbn [app] in HB.
  unfold cOvn. rewrite He. cbn [snd]. unfold phiE. exact HB.
Qed.
Lemma wov_fzB p r : 1 <= p ->
  [S1;S1;S1;S1;S1;S1;S1] *> rs (enc (dg (blk (S p) (Lp (S p) - 1)) ++ [0])) r = fzB p r.
Proof.
  intro Hp. unfold fzB. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
  unfold phiO in E.
  replace (2 * Lp p - 1 =? 0) with false in E by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false in E by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) in E by lia.
  cbn [enc dt repeat app] in E. injection E as E.
  cbn [Lp]. rewrite (lin3k_phi.blkS_A p (4 * Lp p + 1 - 1)) by lia.
  replace (4 * Lp p + 1 - 1 - 3 * Lp p - 2) with (Lp p - 2) by lia.
  cbn [dg pdig app enc dt repeat]. rewrite E. reflexivity.
Qed.
Local Open Scope N_scope.
Definition cOvN (Pb : nat) : N := if snd (rnd (blkFast Pb 0)) then 4 else 0.
Lemma cOvN_eq Pb : cOvN Pb = N.of_nat (cOvn Pb).
Proof.
  unfold cOvN, cOvn. rewrite blkFast_eq. change 0 with (N.of_nat 0). rewrite blkN_eq.
  destruct (snd (rnd (blk Pb 0))); reflexivity.
Qed.
Theorem ovf1 Pb rho l K n g r : (1 <= Pb)%nat -> rho < LpN (S Pb) ->
  cfgR (ls l K) (N.to_nat n) (enc (fst (phiFN (FE (S Pb) t1) rho)))
       (tc t1 *> [S0]^^(N.to_nat (usedFN (FE (S Pb) t1) rho rho + cOvN (S Pb) + g)) *> r) -[tm]->+
  CHr l K (repeat Tp (N.to_nat (3 * rho + n + 4))) (fzB Pb ([S1] *> [S0]^^(N.to_nat g) *> r)).
Proof.
  intros Hp Hr. set (F := FE (S Pb) t1).
  assert (HF : famOK F) by (right; reflexivity).
  destruct (phi_jump_N F rho rho (usedFN F rho rho + cOvN (S Pb) + g) (ls l K) (N.to_nat n) r HF
              ltac:(cbn [maxSN F]; lia) ltac:(lia) ltac:(lia)) as (t & _ & Rj).
  replace (rho - rho) with (N.of_nat 0) in Rj by lia. rewrite phiFN_eq in Rj. cbn [phiF fst snd] in Rj.
  replace (usedFN F rho rho + cOvN (S Pb) + g - usedFN F rho rho) with (cOvN (S Pb) + g) in Rj by lia.
  eapply evstep_progress_trans; [exact (without_counter _ _ _ _ Rj)|].
  rewrite cOvN_eq. replace (N.to_nat (N.of_nat (cOvn (S Pb)) + g)) with (cOvn (S Pb) + N.to_nat g)%nat by lia.
  rewrite lpow_add, Str_app_assoc.
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ (ls l K) (3 * N.to_nat rho + N.to_nat n)%nat _ (cOvn_spec (S Pb)))|].
  change (enc (3 :: dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat) with (Tp :: Tp :: T1 :: enc (dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat).
  rewrite cfgR_is_cfgr_w.
  pose proof (lin3w_episodes.ovf_pp_wipe l K (3 + (3 * N.to_nat rho + N.to_nat n))%nat
                (enc (dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat) (tc t1 *> [S0]^^(N.to_nat g) *> r)) as R.
  rewrite (wov_fzB Pb _ Hp) in R.
  replace (N.to_nat (3 * rho + n + 4)) with (S (3 + (3 * N.to_nat rho + N.to_nat n)))%nat by lia. exact R.
Qed.
Definition ebF (st : rst) (G h : N) : option (N * N) :=
  let '(Fm, rho, n) := st in
  match Fm with
  | FE q t1 =>
    if (Nat.leb 1 q && (rho <? lin3e0_fastphi.LpF q))%bool then
      let w := blkFast q rho in
      match adv q (Ev w) w G with
      | Some (X, b) =>
        if b =? 1 then
          let n1 := n + cellsW w + (G - b) - cellsW X in
          match trn0 8 X 0 with
          | Some (X1, w1, j0) =>
            match w1 with
            | [] => None
            | _ :: _ =>
              match rndc false (removelast w1), winx (last w1 pA) with
              | (v1, false, true), Some (y, z, c0) =>
                match normG 6 (v1 ++ [y; z]) 0 0 with
                | Some (Zf, j, k) =>
                  match okGS Zf with
                  | Some (l0, sl) =>
                    let rhoF := l0 - sl - 1 in
                    let used := 4 + N.of_nat c0 + 4 * k + usedFN (FE (S q) t1) rhoF rhoF + cOvN (S q) in
                    if used <=? h then Some (3 * rhoF + (n1 + 3 * j0 + 6 + 3 * j) + 4, h - used) else None
                  | None => None
                  end
                | None => None
                end
              | _, _ => None
              end
            end
          | None => None
          end
        else None
      | None => None
      end
    else None
  | _ => None
  end.
