(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass
 e22_to_e57_ev e28_to_e28_merge e29_to_e55_aoff e50_to_e54_e3end e72_climb_to_climb e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e77_end.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3d38_level0 lin3d31_child lin3e13_turn lin3e15_psi lin3e17_word
 lin3e23_body lin3b2_dec lin3e48_abse lin3e49_te lin3e15_cross lin3e9_unit lin3e50_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stk_spec X : stk (1 :: X ++ [0; 0]) = [2; 2] ++ stk X ++ [3].
Proof.
  unfold stk. rewrite map_cons, map_app. cbn [rev]. rewrite rev_app_distr. reflexivity.
Qed.
Lemma spec_toks s K' X : stk X = s :: K' -> lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) = stk (1 :: X ++ [0; 0]).
Proof. intro H. rewrite stk_spec, H. reflexivity. Qed.
Theorem toks_walk l n D Ktop W0 r : Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> D <> [] ->
  lin3w_wipe.CHr (ls l (stk D ++ [0; n])) Ktop W0 r -[tm]->* cfgR l n (enc (inc_head D)) (rs (tl0 (lin3w_episodes.fw Ktop W0)) r).
Proof. rewrite lin3s3_ret.ls_app3. apply walk_digits. Qed.
Local Open Scope N_scope.
Definition specSt (PE : nat) (wJ : list ps) (cnt : N) : option (rst * N) :=
  match dg wJ with
  | d1 :: D' =>
    match pairs (D' ++ [0%nat]) with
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
  destruct (pairs (D' ++ [0%nat])) as [Zz|] eqn:EP; [|discriminate].
  destruct (normG 6 Zz 0 0) as [[[Zf j] k]|] eqn:EN; [|discriminate].
  destruct (okGS Zf) as [[lz sl]|] eqn:EK; [|discriminate].
  destruct (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2.
  intro E. injection E as <- <-.
  pose proof (dg_pairs _ _ EP) as EDg.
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
  destruct (pairs (D' ++ [0%nat])) as [Zz|]; [|discriminate].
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
End lin3e77_end.

Module lin3e95_spec.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_ddj lin3e29_stop lin3e72_word lin3b2_dec lin3e48_abse
 lin3e15_cross lin3e9_unit lin3e77_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Import lin3e19_head lin3r20_round.
Local Open Scope N_scope.
Lemma rpf_cells W b : (b <= 1)%nat -> NF W ->
  cellsW (rpf f0 b W) = N.of_nat b + cellsW W.
Proof.
  intros B F. rewrite <- !dsum_dg, (dg_rp _ _ F B). cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia.
Qed.
Lemma norm_snoc n u : NF u -> okI (u ++ [pB]) = true ->
  normG (S (S n)) (u ++ [pA]) 0 0 = Some (u ++ [pB], 1, 1).
Proof.
  intros F I. cbn [normG]. unfold okI at 1. rewrite lin3e28_merge.okGS_snocA.
  unfold rnd. rewrite (lin3e17_word.rndc_NF_nc u F [pA] true [pB] true eq_refl), I. reflexivity.
Qed.
Definition returnSpec PE x0 w cnt Y :=
  let Zf := rpu (plo x0) (tl w) ++ [pB] in
  specSt PE w cnt = Some ((FO PE tE, stOf PE (Nat.eqb (phi_ x0) 0) (idx Zf), cnt + 3), 4) /\
  okG Zf /\ 1 <= idx Zf /\ length Zf = PE /\ NF Zf /\
  (Ev Zf + 2 * Y + 8 = (1 + Z.of_nat (phi_ x0)) * 4 ^ Z.of_nat (S PE))%Z /\
  lin3s7_blk.cellsW Zf + N.of_nat (phi_ x0) = lin3s7_blk.cellsW w + 1.
Theorem spec_gen PE x0 W cnt :
  NF (x0 :: W) -> S (length W) = PE -> lastb (plo x0) W = 1%nat ->
  okG (rpu (plo x0) W ++ [pB]) ->
  returnSpec PE x0 (x0 :: W) cnt (Z.of_N (Tv (x0 :: W))).
Proof.
  intros HN HL Hlast Hok. unfold returnSpec. cbn [tl]. set (Zf := rpu (plo x0) W ++ [pB]) in *.
  inversion HN as [|? ? Hx HW]; subst x l.
  assert (HNs : NF (rpu (plo x0) W)) by apply NF_rpu.
  assert (HNZ : NF Zf) by (unfold Zf; apply NF_app; split; [exact HNs | repeat constructor]).
  assert (H1 : 1 <= idx Zf).
  { eapply N.le_trans; [|exact (idx_app_ge _ [pB] HNs)]. discriminate. }
  destruct (okGS_complete _ Hok) as (l & sl & EZ).
  destruct (okGS_ok _ _ _ EZ) as (_ & _ & _ & Es).
  assert (Ei : idx Zf = l - sl - 1) by lia.
  assert (LZ : length Zf = PE) by (unfold Zf; rewrite length_app, rpu_length; cbn [length]; lia).
  split; [|split; [exact Hok|split; [exact H1|split; [exact LZ|split; [exact HNZ|split]]]]].
  - unfold specSt.
    assert (Ed : dg (x0 :: W) = phi_ x0 :: (plo x0 :: dg W)).
    { cbn [dg]. destruct x0; cbn in Hx; try discriminate; reflexivity. }
    rewrite Ed.
    assert (Ep : (plo x0 :: dg W) ++ [0%nat] = dg (rpf f0 (plo x0) W)).
    { rewrite dg_rp by (try assumption; apply plo_le1; assumption). reflexivity. }
    rewrite Ep, pairs_dg, rpf_split, Hlast. change (f0 1) with pA.
    rewrite (norm_snoc 4 _ HNs (lin3e88_norm.okI_complete _ Hok H1)). fold Zf. rewrite EZ.
    assert (Eb : (Nat.leb (phi_ x0) 1 && Nat.eqb (length Zf) PE)%bool = true).
    { rewrite LZ, Nat.eqb_refl. destruct x0; reflexivity. }
    rewrite Eb, <- Ei. reflexivity.
  - pose proof (lin3e19_cert.head_balance x0 W PE HN HL) as ET.
    pose proof (Tv_fK W (plo x0) (plo_le1 _ Hx) HW) as EK.
    rewrite (rpf_split fK), Hlast in EK. change (Tv Zf + 4 = Tv (rpf f0 (plo x0) W)) in EK.
    unfold lin3e19_land.hvO in ET. rewrite (lin3e17_abs.Ev_NF _ HNZ), <- lin3e72_word.p4_NZ.
    destruct x0; try discriminate; cbn [phi_ N.of_nat Z.of_nat Pos.of_succ_nat] in *; lia.
  - pose proof (rpf_cells W _ (plo_le1 x0 Hx) HW) as EC. rewrite rpf_split, Hlast in EC.
    unfold Zf. rewrite cellsW_app in *. cbn [cellsW ccl f0 mk] in *.
    destruct x0; try discriminate; cbn [phi_ plo ccl N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
End lin3e95_spec.
