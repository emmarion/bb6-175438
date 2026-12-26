From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3d0_closure lin3m2_ahalf lin3s3_ret lin3s3_walk lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3d38_level0 lin3d31_child lin3e13_turn lin3e15_psi lin3e17_word lin3e23_body.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e49_vc lin3e48_abse lin3e49_te lin3e15_cross lin3e9_unit lin3e50_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stk_spec X : stk (1 :: X ++ [0; 0]) = [2; 2] ++ stk X ++ [3].
Proof.
  unfold stk. rewrite map_cons, map_app. cbn [rev]. rewrite rev_app_distr. reflexivity.
Qed.
Lemma spec_toks s K' X : stk X = s :: K' -> lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) = stk (1 :: X ++ [0; 0]).
Proof. intro H. rewrite stk_spec, H. reflexivity. Qed.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof.
  unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (y & <- & _). lia.
Qed.
Theorem toks_walk l n D Ktop W0 r : Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> D <> [] ->
  lin3w_wipe.CHr (ls l (stk D ++ [0; n])) Ktop W0 r -[tm]->* cfgR l n (enc (inc_head D)) (rs (tl0 (lin3w_episodes.fw Ktop W0)) r).
Proof.
  intros HK HW HD.
  assert (E : lin3w_wipe.CHr (ls l (stk D ++ [0; n])) Ktop W0 r = lin3w_wipe.CHr (lin3r_round.base l n) (Ktop ++ stk D) W0 r).
  { unfold lin3w_wipe.CHr. rewrite lin3s3_ret.ls_app3. rewrite (lin3s3_ret.ls_app3 (lin3r_round.base l n)). reflexivity. }
  rewrite E.
  eapply evstep_trans; [apply lin3w_wipe.walk2_sound; exact HW|].
  rewrite lin3s3_walk.walk2_all by (apply Forall_app; split; [exact HK | apply stk_ge2]).
  cbn [fst snd]. rewrite lin3d0_closure.fw_app.
  assert (EF : lin3w_episodes.fw (stk D) (lin3w_episodes.fw Ktop W0) = enc (inc_head D) ++ tl0 (lin3w_episodes.fw Ktop W0)).
  { apply lin3d0_closure.fw_walk. apply walk_stk; [exact HD|].
    apply startsPO'_nz. apply lin3d38_level0.startsPO'_fw. exact HW. }
  rewrite EF. unfold cfgR, CHr, lin3w_wipe.CHr. rewrite rs_app. apply evstep_refl.
Qed.
Local Open Scope N_scope.
Definition specSt (PE : nat) (wJ : list ps) (cnt : N) : option (rst * N) :=
  match dg wJ with
  | d1 :: D' =>
    match prs (D' ++ [0%nat]) with
    | Some Zz =>
      match normG 6 Zz 0 0 with
      | Some (Zf, j, k) =>
        match okGS Zf with
        | Some (lz, sl) =>
          if (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool
          then Some ((FO PE tE, stOf PE (Nat.eqb d1 0) (lz - sl - 1), cnt + 3 * j), 4 * k) else None
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | [] => None
  end.
Theorem specSt_ok PE wJ cnt st c l r : specSt PE wJ cnt = Some (st, c) ->
  cfgR l (N.to_nat cnt) (enc (2 :: dg wJ ++ [0; 0])%nat) ([S0]^^(N.to_nat c) *> r) -[tm]->* rden st l r.
Proof.
  unfold specSt. destruct (dg wJ) as [|d1 D'] eqn:ED; [discriminate|].
  destruct (prs (D' ++ [0%nat])) as [Zz|] eqn:EP; [|discriminate].
  destruct (normG 6 Zz 0 0) as [[[Zf j] k]|] eqn:EN; [|discriminate].
  destruct (okGS Zf) as [[lz sl]|] eqn:EK; [|discriminate].
  destruct (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2.
  intro E. injection E as <- <-.
  pose proof (prs_dg _ _ EP) as EDg.
  destruct (normG_val _ _ _ _ _ _ _ EN) as (HokZ & I1 & LZ & _).
  destruct (okGS_ok Zf lz sl EK) as (_ & _ & El & Ei).
  set (hb := Nat.eqb d1 0).
  assert (Ehd : hdd hb = d1). { unfold hb, hdd. destruct d1 as [|[|d1]]; cbn; lia. }
  destruct (reg_phi PE hb Zf HokZ H2 I1) as [E1 _].
  replace (lz - sl - 1) with (idx Zf) by lia.
  unfold rden.
  change (fst (phiFN (FO PE tE) (stOf PE hb (idx Zf)))) with (fst (phiFN (FO PE t1) (stOf PE hb (idx Zf)))).
  rewrite E1.
  change (snd (phiFN (FO PE tE) (stOf PE hb (idx Zf)))) with tE.
  assert (HU : Forall (fun x => (x <= 1)%nat) [d1]) by (constructor; [exact H1 | constructor]).
  pose proof (normG_runT [d1] HU 6 Zz 0 0 Zf j k l (N.to_nat cnt) r EN) as R.
  unfold rg in R. rewrite EDg in R.
  replace ((2 :: [d1]) ++ (D' ++ [0]) ++ [0])%nat with (2 :: (d1 :: D') ++ [0; 0])%nat in R
    by (cbn [app]; rewrite <- app_assoc; reflexivity).
  cbn [tc Str_app] in R.
  replace (4 * N.to_nat (k - 0))%nat with (N.to_nat (4 * k)) in R by lia.
  replace (3 * N.to_nat (j - 0) + N.to_nat cnt)%nat with (N.to_nat (cnt + 3 * j)) in R by lia.
  unfold reg. rewrite Ehd. cbn [tc Str_app]. exact R.
Qed.
Lemma specSt_fam PE wJ cnt st c : specSt PE wJ cnt = Some (st, c) -> exists s n, st = (FO PE tE, s, n) /\ dg wJ <> [].
Proof.
  unfold specSt. destruct (dg wJ) as [|d1 D']; [discriminate|].
  destruct (prs (D' ++ [0%nat])) as [Zz|]; [|discriminate].
  destruct (normG 6 Zz 0 0) as [[[Zf j] k]|]; [|discriminate].
  destruct (okGS Zf) as [[lz sl]|]; [|discriminate].
  destruct (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool; [|discriminate].
  intro E. injection E as <- <-. eexists _, _. split; [reflexivity | discriminate].
Qed.
Local Open Scope nat_scope.
Theorem end_turn Pb Wa rhoa na PE wJ s K' cnt st c l Ktop W0 r0 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rhoa < Lp Pb ->
  stk (dg wJ) = s :: K' -> specSt PE wJ cnt = Some (st, c) -> N.to_nat c <= 3 * rhoa + na + 6 ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + lin3m2_ahalf.cOv Pb + g)) *> Z ->
  lin3w_wipe.CHr (resL (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])) na Wa) Ktop W0 r0 -[tm]->+
  rden st l ([S0]^^(3 * rhoa + na + 6 - N.to_nat c) *> lin3m2_ahalf.WOv Pb *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hr Hs HS Hc HZ.
  set (LL := ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])).
  eapply evstep_progress_trans; [apply chunk_walk; assumption|].
  rewrite HZ, zeros_split.
  eapply progress_trans; [exact (chunk_round Pb Wa rhoa _ na _ Ha)|].
  pose proof (lin3m2_ahalf.bc_ovf_x Pb rhoa LL [] (3 + na) g Z Hr) as R3. cbn [tc Str_app ls] in R3.
  eapply progress_evstep_trans; [exact R3|].
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  assert (ELL : LL = ls l (stk (1 :: dg wJ ++ [0; 0]) ++ [0; N.to_nat cnt])).
  { unfold LL. rewrite app_assoc, (spec_toks s K' (dg wJ) Hs). reflexivity. }
  rewrite ELL.
  pose proof (toks_walk l (N.to_nat cnt) (1 :: dg wJ ++ [0; 0]) [] (repeat Tp (S (3 + (3 * rhoa + (3 + na)))))
                (lin3m2_ahalf.WOv Pb *> [S0]^^g *> Z) (Forall_nil _) eq_refl ltac:(discriminate)) as R4.
  change (lin3w_episodes.fw [] ?x) with x in R4. rewrite rs_tl0_rep in R4. cbn [inc_head] in R4.
  eapply evstep_trans; [exact R4|].
  replace (3 + (3 * rhoa + (3 + na))) with (N.to_nat c + (3 * rhoa + na + 6 - N.to_nat c)) by lia.
  rewrite zeros_split.
  exact (specSt_ok PE wJ cnt st c l _ HS).
Qed.
