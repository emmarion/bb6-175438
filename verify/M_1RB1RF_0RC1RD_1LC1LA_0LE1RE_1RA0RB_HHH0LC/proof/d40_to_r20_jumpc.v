(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c5_to_d20_phase c6_to_m1_ucert
 d20_to_d39_inst d28_to_d44_partial d2_to_d9_t1 d31_to_e16_pi m1_to_m2_reent s_collision_to_shed.
From L3 Require lin3s7_blk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d40_bridge.
Import lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3d32_climb.
Local Open Scope nat_scope.
Definition hcN (q : nat) : list N := map (fun k => 6 * LpN k)%N (rev (seq 0 (S q))).
Lemma hc_N q : hc q = map N.to_nat (hcN q).
Proof.
  unfold hcN. induction q as [|q IH].
  - reflexivity.
  - rewrite seq_S, rev_app_distr. cbn [rev app map hc]. rewrite IH. f_equal.
    rewrite N2Nat.inj_mul, LpN_eq, Nat2N.id. reflexivity.
Qed.
Fixpoint mruns (Hs : list N) : list run := match Hs with [] => [] | h :: Hs' => (S1, 6%N) :: (S0, h) :: mruns Hs' end.
Lemma den_mruns Hs L r : den (mruns Hs ++ L) r = trainR (map N.to_nat Hs) (den L r).
Proof. induction Hs as [|h Hs IH]; [reflexivity|]. cbn [mruns app den map trainR]. rewrite IH. reflexivity. Qed.
Lemma den_cons1 b n L r : den ((b, n) :: L) r = [b]^^(N.to_nat n) *> den L r.
Proof. reflexivity. Qed.
Lemma den_Dd r : den [(S1, 12%N); (S0, 1%N); (S1, 2%N)] r = Dd *> r.
Proof. reflexivity. Qed.
End lin3d40_bridge.

Module lin3d40_hp.
Import lin3r_rules lin3r_round lin3c3_marker lin3d25_train lin3d26_debris lin3d26_walk lin3d26_orbit.
Local Open Scope nat_scope.
Lemma fw_app_r K : forall A V, A <> [] -> fw K (A ++ V) = fw K A ++ V.
Proof.
  induction K as [|t K IH]; intros A V HA; [reflexivity|].
  rewrite !fw_cons. unfold wstep. rewrite (tl0_app A V HA).
  replace (repeat Tp (t - 2) ++ T1 :: tl0 A ++ V) with ((repeat Tp (t - 2) ++ T1 :: tl0 A) ++ V)
    by (rewrite <- app_assoc; reflexivity).
  apply IH. intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Theorem walk_dstk_x m Ms K1 K' W l r : lin3w_wipe.startsPO' W = true -> Forall (le 2) K1 ->
  lin3w_wipe.CHr l (dstk (m :: Ms) ++ K1 ++ K') W r -[tm]->*
  ls l K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S m))) ([S0] *> trainR (map S Ms) (mk6 *> rs (tl0 W) r)).
Proof.
  intros HW HK. rewrite app_assoc.
  eapply evstep_trans; [apply walk_stack; [apply Forall_app; split; [apply dstk_ge2 | exact HK] | exact HW]|].
  unfold lin3w_wipe.CHr. rewrite lin3d26_walk.fw_app, fw_dstk, (fw_app_r K1 (repeat Tp (S m)) (T1 :: T0 :: body Ms W)) by discriminate.
  rewrite rs_app. cbn [rs rc]. rewrite <- rs_body.
  apply evstep_refl.
Qed.
Theorem walk_top_dstk_x Ktop m Ms K1 K' W l r : Forall (le 2) Ktop -> Forall (le 2) K1 -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr l (Ktop ++ dstk (m :: Ms) ++ K1 ++ K') W r -[tm]->*
    ls l K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S m))) ([S0] *> trainR (map S Ms) (mk6 *> rs (tl0 (fw Ktop W)) r)).
Proof.
  intros HT HK HW. eapply evstep_trans; [apply walk_stack; [exact HT | exact HW]|].
  exact (walk_dstk_x m Ms K1 K' (fw Ktop W) l r (lin3d26_orbit.startsPO'_fw Ktop W HT HW) HK).
Qed.
Lemma rs_rep m X : rs (repeat Tp m) X = [S0]^^m *> X.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat rs rc]. rewrite IH. reflexivity. Qed.
Lemma zeros_r m X : [S0]^^m *> [S0] *> X = [S0]^^(S m) *> X.
Proof. change ([S0] *> X) with (S0 >> X). rewrite lin3w_episodes.zeros_snoc'. reflexivity. Qed.
End lin3d40_hp.

Module lin3d43_lev0.
Local Open Scope nat_scope.
Lemma lpow_len (n : nat) : length ([S0]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
End lin3d43_lev0.

Module lin3m1_nfbal.
Import lin3c3_marker lin3d25_train lin3d43_lev0.
Local Open Scope nat_scope.
Fixpoint trainL (Hs : list nat) : list Sym := match Hs with [] => [] | h :: Hs' => mk6 ++ [S0]^^h ++ trainL Hs' end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|h Hs IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint sum6N (L : list N) : N := match L with [] => 0%N | x :: L' => (6 + x + sum6N L')%N end.
Lemma len_trainL L : length (trainL (map N.to_nat L)) = N.to_nat (sum6N L).
Proof.
  induction L as [|x L IH]; [reflexivity|].
  change (trainL (map N.to_nat (x :: L))) with (mk6 ++ [S0]^^(N.to_nat x) ++ trainL (map N.to_nat L)).
  rewrite !length_app, lpow_len. change (@length Sym) with (@length sym) in *. rewrite IH.
  cbn [sum6N]. rewrite !N2Nat.inj_add. reflexivity.
Qed.
End lin3m1_nfbal.

Module lin3m1_shed.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp
 lin3d18_lock lin3d20_noexit lin3d25_comp lin3d25_train lin3d26_debris lin3d44_partial lin3c5_res lin3d26_walk lin3d27_death lin3d40_hp.
Local Open Scope nat_scope.
Definition mS (s0 n : nat) : nat := 3 + (3 * s0 + n).
Theorem shed_x P s0 (y : Z) G h l0 n r : 1 <= P -> s0 <= 2 * Lp (S P) ->
  Z.of_nat G = (UO (S P) t1 s0 + y)%Z -> Z.of_nat h = (Uout P + y - Kturn P)%Z ->
  cfgR l0 n (enc (phiO (S P) s0)) (tc t1 *> [S0]^^G *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + mS s0 n]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hs0 HG Hh. unfold fresh, mS. rewrite <- shed_base_ls.
  destruct (shed_margin P t1 h l0 (3 * s0 + n) r (or_intror eq_refl) HP) as (c & Hsh & Hc).
  assert (HF : famOK (FO (S P) t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO (S P) t1) s0 HF ltac:(cbn [maxS]; lia)) as HU. unfold encF in HU. cbn [phiF fst snd] in HU.
  assert (EG : G = usedF (FO (S P) t1) s0 s0 + (c + h)).
  { unfold Uout, UO, Kturn, muZ in *. rewrite HU in HG. lia. }
  subst G.
  destruct (phi_jump (FO (S P) t1) s0 s0 (c + h) l0 n r HF ltac:(cbn [maxS]; lia) (le_n _)) as [t [_ Ht]].
  replace (s0 - s0) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|].
  exact Hsh.
Qed.
Definition mE (P : nat) (e : Z) : Z := (2 ^ muZ P - cA P - 3 * e - 1)%Z.
Lemma UO_mono P s s' : s <= s' -> s' <= 2 * Lp P -> (UO P t1 s <= UO P t1 s')%Z.
Proof.
  intros H. induction H as [|s' H IH]; intro Hs; [lia|].
  destruct (UO_step P t1 (S s') (or_intror eq_refl) ltac:(lia)) as (c & E & Hc & _).
  replace (S s' - 1) with s' in E by lia. specialize (IH ltac:(lia)). lia.
Qed.
Lemma contact_unique P s s' (u : Z) : 1 <= s <= 2 * Lp P -> 1 <= s' <= 2 * Lp P ->
  UO P t1 s = u -> UO P t1 (s - 1) = (u - 4)%Z -> UO P t1 s' = u -> UO P t1 (s' - 1) = (u - 4)%Z -> s = s'.
Proof.
  intros Hs Hs' H1 H2 H3 H4. destruct (Nat.lt_trichotomy s s') as [Hl|[E|Hl]]; [|exact E|].
  - pose proof (UO_mono P s (s' - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (UO_mono P s' (s - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma dstk_app' A B : dstk (A ++ B) = dstk B ++ dstk A.
Proof. induction A as [|a A IH]; cbn [app dstk]; [rewrite app_nil_r; reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
Lemma startsPO_7 : lin3w_wipe.startsPO' (repeat Tp 7) = true.
Proof. reflexivity. Qed.
Lemma Mdeath_cons P n : 1 <= P -> exists m Ms, Mdeath P n = m :: Ms.
Proof. intro HP. destruct P as [|[|p]]; [lia| |]; eexists; eexists; reflexivity. Qed.
Definition wlist (Ms0 : list nat) (P n : nat) : list nat := Ms0 ++ Mdeath P n.
Theorem death_walk P lb K1 K' Ms0 n h' R : 1 <= P -> Forall (le 2) K1 -> (Kd P <= Z.of_nat h' - Uout P)%Z ->
  cfgR (ls (ls lb (K1 ++ K')) (dstk Ms0)) n (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h' *> R) -[tm]->+
  ls lb K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S (hd 0 (wlist Ms0 P n)))))
    ([S0] *> trainR (map S (tl (wlist Ms0 P n)))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (Z.of_nat h' - Uout P - Kd P)) *> R))).
Proof.
  intros HP HK HR.
  destruct (death_casc_exact P HP (ls (ls lb (K1 ++ K')) (dstk Ms0)) n h' R HR) as (g' & Hg' & Hd).
  replace (Z.to_nat (Z.of_nat h' - Uout P - Kd P)) with g' by lia.
  unfold fresh. eapply progress_evstep_trans; [exact Hd|].
  rewrite !CHr_ls, <- dstk_app'. fold (wlist Ms0 P n).
  assert (HW : exists m Ms, wlist Ms0 P n = m :: Ms).
  { unfold wlist. destruct Ms0 as [|m Ms]; [apply Mdeath_cons, HP|]. exists m, (Ms ++ Mdeath P n). reflexivity. }
  destruct HW as (m & Ms & ->). cbn [hd tl].
  change (dstk (m :: Ms) ++ K1 ++ K') with ([] ++ dstk (m :: Ms) ++ K1 ++ K').
  exact (walk_top_dstk_x [] m Ms K1 K' (repeat Tp 7) lb (Ddeath *> [S0]^^g' *> R) (Forall_nil _) HK startsPO_7).
Qed.
Theorem train_free_x Q (y : Z) G lb K1 K' n R : 1 <= Q -> Forall (le 2) K1 ->
  Z.of_nat G = (Uout Q + y)%Z -> (Kd Q <= y)%Z ->
  cfgR (ls lb (K1 ++ K')) n (enc (phiO Q (fresh Q))) (tc t1 *> [S0]^^G *> R) -[tm]->+
  ls lb K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S (hd 0 (wlist [] Q n)))))
    ([S0] *> trainR (map S (tl (wlist [] Q n)))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (y - Kd Q)) *> R))).
Proof.
  intros HQ HK HG Hy. replace (Z.to_nat (y - Kd Q)) with (Z.to_nat (Z.of_nat G - Uout Q - Kd Q)) by (f_equal; lia).
  apply (death_walk Q lb K1 K' [] n G R HQ HK). lia.
Qed.
End lin3m1_shed.

Module lin3m2_aend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d28_dd lin3d32_rho lin3d32_climb lin3d32_dd
 lin3d44_partial lin3m2_ahalf lin3m2_child.
Local Open Scope nat_scope.
Local Notation trainL := lin3m1_nfbal.trainL.
Lemma aendChk_blk P f q k wb rb u : aendChk P f q k = Some (wb, rb, u) -> blk (length wb) (Z.to_nat rb) = wb.
Proof.
  unfold aendChk. destruct (climbChk P f (hcZ q) (0, [])) as [[[Pt ft] [h w]]|]; [|discriminate].
  destruct (andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2)); [|discriminate].
  unfold ddChk. destruct (contactChk Pt ft h w); [|discriminate].
  destruct (ddcontact (enc (2 :: h :: dg w ++ [0]))) as [Y|]; [|discriminate].
  destruct (iterC k Y tE) as [[[Y' T'] u']|]; [|discriminate].
  destruct T'; try discriminate.
  destruct (evenW Y') as [wb'|]; [|discriminate].
  destruct (rhoT wb') as [[rb' lb']|] eqn:Hr; [|discriminate].
  destruct (list_eq_dec rt_eq_dec Y' (enc (2 :: dg wb' ++ [0]))); [|discriminate].
  intro E. inversion E; subst wb' rb' u'. destruct (rhoT_spec wb rb lb' Hr) as (_ & _ & Hb). exact Hb.
Qed.
Lemma phiE_wb P f q k wb rb u : aendChk P f q k = Some (wb, rb, u) -> phiE (length wb) (Z.to_nat rb) = 2 :: dg wb ++ [0].
Proof. intro H. unfold phiE. rewrite (aendChk_blk P f q k wb rb u H). reflexivity. Qed.
Definition nBx (P : nat) (e : Z) (q : nat) (XB : list rt) (u : nat) : nat :=
  (2 + rl (enc (phiO P (fresh P))) + tlen t1 + Z.to_nat (Uout P + e) + length (trainL (hc q)) + 15 + 4 + u)
  - (rl XB + tlen tE).
Theorem aend_x P (e : Z) q wb rb u l K g r : 1 <= P -> (0 <= Uout P + e)%Z ->
  aendChk P (e + c1 P) q 2 = Some (wb, rb, u) ->
  cfgR (ls l K) 2 (enc (phiO P (fresh P)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR (hc q) (Dd *> [S0]^^(4 + u + g) *> r)) -[tm]->+
  cfgR (ls l K) (nBx P e q (enc (2 :: dg wb ++ [0])) u) (enc (2 :: dg wb ++ [0])) (tc tE *> [S0]^^g *> r).
Proof.
  intros HP HU HA. rewrite <- (phiE_wb P _ q 2 wb rb u HA).
  destruct (aend_chk P e q 2 wb rb u HP HA) as (HC & Hneg & Hm & HD & _).
  rewrite hc_len in HD.
  destruct (aend_u P e (hc q) (length wb) (Z.to_nat rb) 2 u HP HU HC Hneg Hm ltac:(rewrite hc_len; exact HD))
    as (nB & Hrun).
  set (XB := enc (phiE (length wb) (Z.to_nat rb))).
  set (G := Z.to_nat (Uout P + e)).
  assert (R : forall l0 r0, cfgR (ls l0 []) 2 (enc (phiO P (fresh P)))
                 ((tc t1 ++ [S0]^^G ++ trainL (hc q) ++ Dd ++ [S0;S0;S0;S0] ++ [S0]^^u) *> r0) -[tm]->+
               cfgR (ls l0 []) nB XB (tc tE *> r0)).
  { intros l0 r0. pose proof (Hrun l0 [] 0 r0) as H. cbn [ls] in H |- *.
    rewrite lin3m1_nfbal.trainR_L, Nat.add_0_r, (zeros_add 4 u) in H. rewrite ?Str_app_assoc in H. rewrite ?(@Str_app_assoc Sym), ?(@Str_app_assoc sym). exact H. }
  pose proof (lin3m1_frame.cfgR_width_p tm [] [] 2 nB (enc (phiO P (fresh P))) XB
                (tc t1 ++ [S0]^^G ++ trainL (hc q) ++ Dd ++ [S0;S0;S0;S0] ++ [S0]^^u) (tc tE) R) as W.
  rewrite !length_app, !lin3m1_frame.lpow_len0, !len_flat in W. cbn [length Dd lin3m1_frame.Lc] in W.
  unfold tlen in *. change (@length Sym) with (@length sym) in *.
  replace (nBx P e q XB u) with nB by (unfold nBx, tlen; fold G; change (@length Sym) with (@length sym) in *; lia). apply Hrun.
Qed.
End lin3m2_aend.

Module lin3s2_train.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp
 lin3d25_train lin3d25_window lin3d26_debris lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7.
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
End lin3s2_train.

Module lin3m2_rcfg.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d25_comp lin3d25_train lin3d25_window lin3d28_dd lin3d32_rho
 lin3d32_climb lin3d32_dd lin3d44_partial lin3d27_death lin3d26_walk lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s2_train.
Definition c1F (P : nat) : Z := (2 * Z.of_nat P + Z.of_nat (dsum (dg (blkFast P (LpN P - 1)))) + 4)%Z.
Lemma c1F_eq P : (1 <= P)%nat -> c1F P = c1 P.
Proof.
  intro HP. rewrite c1_formula by exact HP. unfold c1F. f_equal. f_equal. f_equal.
  unfold SW. rewrite blkFast_eq. pose proof (Lp_pos P) as Hl.
  replace (LpN P - 1)%N with (N.of_nat (Lp P - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Fixpoint nmk (R : list run) : nat :=
  match R with
  | (S1, k) :: (S0, _) :: R' => if N.eqb k 6 then S (nmk R') else 0
  | _ => 0
  end.
Definition ddRuns : list run := [(S1, 12%N); (S0, 1%N); (S1, 2%N)].
Definition nBN (Dg XB : list nat) (G : N) (q u : nat) : N :=
  (2 + N.of_nat (rl (enc Dg)) + N.of_nat (tlen t1) + G + lin3m1_nfbal.sum6N (lin3d40_bridge.hcN q) + 15 + 4
   + N.of_nat u - (N.of_nat (rl (enc XB)) + N.of_nat (tlen tE)))%N.
Definition try_aend (c : rcfg) : option (rcfg * N) :=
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
          let q := (nmk Rt - 1)%nat in
          match strip (lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ ddRuns) Rt with
          | Some ((S0, Gd) :: Rr) =>
            match aendChk P ((Z.of_N G - UoN P) + c1F P)%Z q 2 with
            | Some (wb, rb, u) =>
              if (N.of_nat (4 + u) <=? Gd)%N then
                let XB := (2 :: dg wb ++ [0])%nat in
                Some (lm_out L0 (nBN Dg XB G q u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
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
Lemma den_hcq q Gd Rr :
  den ((lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ ddRuns) ++ (S0, Gd) :: Rr) 0inf =
  trainR (hc q) (Dd *> [S0]^^(N.to_nat Gd) *> den Rr 0inf).
Proof.
  rewrite <- app_assoc, lin3d40_bridge.den_mruns, <- lin3d40_bridge.hc_N. reflexivity.
Qed.
Theorem try_aend_sound c c' k : try_aend c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_aend]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (N.eqb_spec n 2) as [En|]; [|discriminate]. subst n.
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [[|[[] G] Rt]|] eqn:E4; try discriminate.
  set (q := (nmk Rt - 1)%nat).
  destruct (strip (lin3d40_bridge.mruns (lin3d40_bridge.hcN q) ++ ddRuns) Rt) as [[|[[] Gd] Rr]|] eqn:E5;
    try discriminate.
  set (P := memP Dg) in *.
  destruct (aendChk P ((Z.of_N G - UoN P) + c1F P)%Z q 2) as [[[wb rb] u]|] eqn:EA; [|discriminate].
  destruct (N.leb_spec (N.of_nat (4 + u)) Gd) as [HGd|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in E5.
  rewrite c1F_eq in EA by exact HP. rewrite UoN_eq in EA.
  set (e := (Z.of_N G - Uout P)%Z) in EA.
  assert (HU : (0 <= Uout P + e)%Z) by (unfold e; lia).
  pose proof (lin3m2_aend.aend_x P e q wb rb u (den L0 0inf) [] (N.to_nat Gd - (4 + u)) (den Rr 0inf) HP HU EA) as R.
  cbn [ls] in R.
  pose proof (lm_in LL RR 2 L0 (enc Dg) t1 _ E1 E4) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). rewrite lm_out_den, pushn_den. cbn [den]. rewrite E5, den_hcq.
  change (fresh P) with (2 * Lp P - 2)%nat in R. rewrite <- EDg in R.
  replace (Z.to_nat (Uout P + e)) with (N.to_nat G) in R by (unfold e; lia).
  replace (N.to_nat Gd) with (4 + u + (N.to_nat Gd - (4 + u)))%nat by lia.
  replace (N.to_nat (Gd - N.of_nat (4 + u))) with (N.to_nat Gd - (4 + u))%nat by lia.
  replace (N.to_nat (nBN Dg ((2 :: dg wb ++ [0])%nat) G q u))
    with (lin3m2_aend.nBx P e q (enc ((2 :: dg wb ++ [0])%nat)) u).
  - apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
    exists t. split; [lia|]. exact Ht.
  - unfold lin3m2_aend.nBx, nBN. change (fresh P) with (2 * Lp P - 2)%nat. rewrite <- EDg.
    rewrite lin3d40_bridge.hc_N, lin3m1_nfbal.len_trainL.
    replace (Z.to_nat (Uout P + e)) with (N.to_nat G) by (unfold e; lia). lia.
Qed.
Definition SWF (p : nat) : nat := dsum (dg (blkFast p (LpN p - 1))).
Lemma SWF_eq p : SWF p = SW p.
Proof.
  unfold SWF, SW. rewrite blkFast_eq. pose proof (Lp_pos p) as Hl.
  replace (LpN p - 1)%N with (N.of_nat (Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Definition KturnF (p : nat) : Z := (Z.shiftl 1 (Z.of_nat (2 * p + 3)) - (2 + Z.of_nat (SWF (S p)) - Z.of_nat (SWF p)))%Z.
Lemma KturnF_eq p : KturnF p = Kturn p.
Proof. unfold KturnF, Kturn, delta. rewrite !SWF_eq, Z.shiftl_1_l. reflexivity. Qed.
Fixpoint KdF (q : nat) : Z :=
  match q with O => 0%Z | S O => 8%Z | S (S p as q') => (KturnF q' + KdF q')%Z end.
Lemma KdF_eq q : KdF q = Kd q.
Proof.
  induction q as [|q IH]; [reflexivity|]. destruct q as [|p]; [reflexivity|].
  change (KdF (S (S p))) with (KturnF (S p) + KdF (S p))%Z.
  change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z. rewrite KturnF_eq, IH. reflexivity.
Qed.
Fixpoint MdeathN (q : nat) (n : N) : list N :=
  match q with
  | O => []
  | S O => [(3 + (3 * (2 * LpN 1 - 2) + n))%N]
  | S (S p as q') => (3 + (3 * (2 * LpN q - 2) + n))%N :: MdeathN q' 2
  end.
Lemma MdeathN_eq q : forall n, map N.to_nat (MdeathN q n) = Mdeath q (N.to_nat n).
Proof.
  induction q as [|q IH]; intro n; [reflexivity|]. destruct q as [|p].
  - cbn [MdeathN Mdeath map]. f_equal. pose proof (LpN_eq 1). pose proof (Lp_pos 1). lia.
  - change (MdeathN (S (S p)) n) with ((3 + (3 * (2 * LpN (S (S p)) - 2) + n))%N :: MdeathN (S p) 2).
    change (Mdeath (S (S p)) (N.to_nat n)) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + N.to_nat n))%nat :: Mdeath (S p) 2).
    rewrite map_cons, IH. f_equal. pose proof (LpN_eq (S (S p))). pose proof (Lp_pos (S (S p))). lia.
Qed.
Definition deathRuns (y KdP : Z) (n : N) (P : nat) (Rt : list run) : list run :=
  let wl := MdeathN P n in
  (S0, hd 0%N wl + 3)%N :: lin3d40_bridge.mruns (map N.succ (tl wl)) ++
  (S1, 6%N) :: (S0, 6%N) :: (S1, 12%N) :: (S0, 1%N) :: (S1, 2%N) :: pushn S0 (Z.to_N (y - KdP)) Rt.
Definition try_death (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        if memOK P Dg && tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) =>
          let y := (Z.of_N G - UoN P)%Z in
          let KdP := KdF P in
          if Z.leb KdP y then Some ((C, L0, S1, deathRuns y KdP n P Rt), 0%N) else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma map_succ_N L : map N.to_nat (map N.succ L) = map S (map N.to_nat L).
Proof. induction L as [|x L IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. lia. Qed.
Theorem try_death_sound c c' k : try_death c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_death]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (memOK (memP Dg) Dg && tail_eqb T t1) eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E3]. apply tail_eqb_eq in E3. subst T.
  destruct (memOK_eq _ _ E2) as [HP EDg].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [[|[[] G] Rt]|] eqn:E4; try discriminate.
  set (P := memP Dg) in *.
  destruct (Z.leb_spec (KdF P) (Z.of_N G - UoN P)) as [Hy|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite KdF_eq, UoN_eq in *.
  set (y := (Z.of_N G - Uout P)%Z) in *.
  pose proof (lin3m1_shed.train_free_x P y (N.to_nat G) (den L0 0inf) [] [] (N.to_nat n) (den Rt 0inf) HP
                (Forall_nil _) ltac:(unfold y; lia) Hy) as R.
  cbn [app] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) t1 _ E1 E4)).
  change (fresh P) with (2 * Lp P - 2)%nat in R. rewrite <- EDg in R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. rewrite denote_eq. cbn [den] in Ht |- *.
  replace (den (deathRuns y (Kd P) n P Rt) 0inf) with
    ([S0] *> rs (fw [] (repeat Tp (S (hd 0%nat (lin3m1_shed.wlist [] P (N.to_nat n))))))
       ([S0] *> trainR (map S (tl (lin3m1_shed.wlist [] P (N.to_nat n))))
          (mk6 *> rs (tl0 (repeat Tp 7)) (lin3d27_death.Ddeath *> [S0]^^(Z.to_nat (y - Kd P)) *> den Rt 0inf)))).
  { exact Ht. }
  unfold deathRuns, lin3m1_shed.wlist. cbn [app fw].
  destruct (lin3m1_shed.Mdeath_cons P (N.to_nat n) HP) as (m & Ms & EM).
  pose proof (MdeathN_eq P n) as EN. rewrite EM in EN.
  destruct (MdeathN P n) as [|mN MsN] eqn:EMN; [discriminate|]. cbn [map] in EN. injection EN as Em EMs.
  rewrite EM. cbn [hd tl].
  replace (fw [] (repeat Tp (S m))) with (repeat Tp (S m)) by reflexivity.
  rewrite lin3d40_hp.rs_rep. change (tl0 (repeat Tp 7)) with (repeat Tp 6). rewrite lin3d40_hp.rs_rep.
  rewrite lin3d40_bridge.den_cons1, lin3d40_bridge.den_mruns, map_succ_N, EMs. cbn [den]. rewrite pushn_den.
  rewrite <- Em. rewrite lin3d40_hp.zeros_r.
  replace (N.to_nat (Z.to_N (y - Kd P))) with (Z.to_nat (y - Kd P)) by lia.
  replace (N.to_nat (mN + 3)) with (S (S (S (N.to_nat mN)))) by lia.
  reflexivity.
Qed.
End lin3m2_rcfg.

Module lin3m3_reent.
Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d16_comp lin3d25_comp lin3d25_train lin3d25_window lin3d28_climb lin3d32_rho lin3d32_climb
 lin3d44_partial lin3m2_reent lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s2_train.
Definition FcN (Q : nat) : Z :=
  (9 + lin3d39_inst.betaN Q - Z.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 (FO (S Q) t1) 0)))%Z.
Lemma FcN_eq Q : (1 <= Q)%nat -> FcN Q = Fc Q.
Proof.
  intro HQ. unfold FcN, Fc. rewrite <- (lin3d39_inst.betaN_eq Q HQ).
  rewrite lin3e1b_fastphi2.phiFNW2_eq. change 0%N with (N.of_nat 0). rewrite phiFN_eq.
  unfold cellsP, cellsF, encF. reflexivity.
Qed.
Definition cstepN (P : nat) (e : Z) (H0 : N) : Z := (4 * e + Z.of_N H0 - lin3d39_inst.betaN P)%Z.
Lemma cstepN_eq P e H0 : (1 <= P)%nat -> cstepN P e H0 = cstep P e (N.to_nat H0).
Proof. intro HP. unfold cstepN, cstep. rewrite <- (lin3d39_inst.betaN_eq P HP), N_nat_Z. reflexivity. Qed.
Definition mReN (P : nat) (Dg : list nat) (e : Z) (H0 : N) : Z :=
  (Z.of_nat (rl (enc Dg)) + (UoN P + e) + 12 + Z.of_nat (tlen t1) +
   (- 4 * e + lin3d39_inst.betaN P - 4) - 3 * cstepN P e H0 + FcN (S P))%Z.
Lemma mReN_eq P e H0 : (1 <= P)%nat -> mReN P (phiO P (2 * Lp P - 2)) e H0 = mReZ P e (N.to_nat H0).
Proof.
  intro HP. unfold mReN, mReZ. rewrite UoN_eq, cstepN_eq, FcN_eq, <- (lin3d39_inst.betaN_eq P HP) by lia.
  unfold fresh. reflexivity.
Qed.
Definition reentChk (P : nat) (G H0 H1 : N) : option (Z * Z) :=
  let e := (Z.of_N G - UoN P)%Z in
  match climbChk P (e + lin3m2_rcfg.c1F P) [Z.of_N H0] (0%nat, []) with
  | Some _ =>
    let e1 := cstepN P e H0 in
    let st := stepZ (UoN (S P)) (lin3d39_inst.cAN (S P)) (pw2 (S P)) e1 H1 in
    if (Z.leb e1 (- TN (S P)) && Z.even e1 && Z.leb 0 (st + UoN (S P)))%bool then Some (e, st) else None
  | None => None
  end.
Lemma phiONW2_fresh Q : (1 <= Q)%nat ->
  lin3e1b_fastphi2.phiONW2 Q (2 * lin3e0_fastphi.LpF Q - 2) = phiO Q (2 * Lp Q - 2).
Proof.
  intro HQ. pose proof (Lp_ge5 Q HQ) as HL.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (2 * N.of_nat (Lp Q) - 2)%N with (N.of_nat (2 * Lp Q - 2)) by lia.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO Q t1) (N.of_nat (2 * Lp Q - 2))) as E.
  rewrite phiFN_eq in E. unfold phiF, lin3e1b_fastphi2.phiFNW2 in E. injection E as E. exact E.
Qed.
End lin3m3_reent.

Module lin3m3_child.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d27_death lin3d31_child
 lin3m1_ucert lin3b2_fast List Arith Lia ZArith NArith Bool ListNotations.
Definition stepIncN (st : step) : N := let '(k1, gc, k2, P2, s2) := st in (3 * N.of_nat k2 + 3 * k1)%N.
Definition chainIncN (cs : list step) (fin : step) : N := fold_right (fun st acc => (stepIncN st + acc)%N) (stepIncN fin) cs.
Lemma chainIncN_eq cs fin : N.to_nat (chainIncN cs fin) = chainInc cs fin.
Proof.
  assert (E : forall st, N.to_nat (stepIncN st) = stepInc st)
    by (intros [[[[k1 gc] k2] P2] s2]; unfold stepIncN, stepInc; lia).
  induction cs as [|st cs IH]; [apply E|].
  change (chainIncN (st :: cs) fin) with (stepIncN st + chainIncN cs fin)%N.
  rewrite chainInc_cons, N2Nat.inj_add, E, IH. reflexivity.
Qed.
Definition incOf (cs : list step) (fin : step) (kr : nat) (k1 : N) : N := (chainIncN cs fin + 3 * N.of_nat kr + 3 + 3 * k1)%N.
Lemma incOf_eq cs fin kr k1 : N.to_nat (incOf cs fin kr k1) = (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1)%nat.
Proof. unfold incOf. rewrite <- chainIncN_eq. lia. Qed.
Definition VplN (Pb : nat) : list rt := enc (dg (blkFast Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplN_eq Pb : VplN Pb = Vpl Pb.
Proof.
  unfold VplN, Vpl, WP. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. pose proof (Lp_pos Pb).
  replace (LpN Pb - 1)%N with (N.of_nat (Lp Pb - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Definition cert : Type := (N * nat * nat * nat * N * list step * step)%type.
Definition childChk (P : nat) (rho gbc : N) (ct : cert) : option (nat * N * nat * N * nat) :=
  let '(k1, gc, kr, P0, s0, cs, fin) := ct in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiEN (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
          match chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin with
          | Some (P', s', uf) => Some (P', s', uf, incOf cs fin kr k1, c)
          | None => None
          end
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Theorem childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (Kd P + Z.of_nat uf <= Z.of_nat G2 - Uout P)%Z ->
  Z.of_nat g = (Z.of_nat G2 - Uout P - Kd P - Z.of_nat uf)%Z ->
  cfgR (ls lb K0) n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat gbc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^(c + G2) *> r))
  -[tm]->+ cfgR (ls lb K0) (N.to_nat inc + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  destruct ct as [[[[[[k1 gc] kr] P0] s0] cs] fin]. unfold childChk.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool eqn:Eb; [|discriminate].
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with H1 : Nat.leb 2 P = true, H2 : (k1 <=? rho)%N = true, H3 : (rho <=? _)%N = true,
                  H4 : Nat.leb gc 3 = true, H5 : (_ =? gbc)%N = true |- _ =>
    apply Nat.leb_le in H1; apply N.leb_le in H2; apply N.leb_le in H3; apply Nat.leb_le in H4;
    apply N.eqb_eq in H5; rename H1 into HP, H2 into Hk, H3 into Hr, H4 into Hg, H5 into Hgbc end.
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|] eqn:Ed; try discriminate.
  destruct (rts_eqb Yd _) eqn:EY; [|discriminate]. apply rts_eqb_eq in EY.
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]] eqn:EW; try discriminate.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|]]] [|s K]]|] eqn:Ep; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)) eqn:EF; [|discriminate].
  destruct (iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE)
    as [[[Y [| | | |]] ur]|] eqn:Ei; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool eqn:Eb2; [|discriminate].
  apply andb_prop in Eb2 as [EY2 Hu]. apply rts_eqb_eq in EY2. subst Y. apply N.leb_le in Hu.
  destruct (chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin) as [[[P1 s1] u1]|] eqn:Ec;
    [|discriminate].
  intro H. injection H as <- <- <- <- <-. intros HG Hgz.
  rewrite VplN_eq in Ed. rewrite EY in Ed.
  rewrite lin3m3_reent.phiONW2_fresh in Ed by lia.
  pose proof (child_entry_u P rho k1 gc W s K c0 _ kr ur P0 s0 cs fin P1 s1 u1 lb K0 n G2 g r HP Hk Hr Hg EW Ep EF
                Ed eq_refl Ei ltac:(lia) Ec HG Hgz) as R.
  replace (N.to_nat gbc) with (N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) by lia.
  rewrite incOf_eq.
  exact R.
Qed.
Theorem childChk_cert P rho gbc ct P' s' uf inc c :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  ChildCertU (S P) (N.to_nat rho) (N.to_nat gbc) P' (N.to_nat s') c (Uout P + Kd P + Z.of_nat uf)%Z (N.to_nat inc).
Proof.
  intros Hc lb K0 n G2 g r HU Hg.
  rewrite lin3d31_orbit.phiE_N, lin3d31_orbit.phiO_N.
  exact (childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r Hc ltac:(lia) ltac:(lia)).
Qed.
Definition usedW (F : fam) (s k : N) : N :=
  (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) - N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F s)))%N.
Fixpoint bsearchW (fuel : nat) (F : fam) (s G lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if (hi <=? lo)%N then lo else
    let mid := ((lo + hi + 1) / 2)%N in
    if (usedW F s mid <=? G)%N then bsearchW f F s G mid hi else bsearchW f F s G lo (mid - 1)
  end.
Definition jumpKW (F : fam) (s G : N) : N :=
  let c0 := N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F s)) in
  let hi := N.min s ((G + c0) / 3) in
  let lo := (hi - (2 * c0 + 8))%N in
  if N.leb (usedW F s lo) G then bsearchW (2 * N.to_nat (N.size (hi - lo)) + 4) F s G lo hi
  else bsearchW (2 * N.to_nat (N.size s) + 4) F s G 0 s.
Fixpoint rt2dg (X : list rt) (k : nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb k 0 then Some [] else None
  | Tp :: X' => rt2dg X' (S k)
  | T1 :: X' => option_map (cons (S k)) (rt2dg X' 0)
  | T0 :: X' => if Nat.eqb k 0 then option_map (cons 0%nat) (rt2dg X' 0) else None
  end.
End lin3m3_child.

Module lin3m3_ovf.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7.
Definition WOvN (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkFast Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvN_eq Pb : WOvN Pb = WOv Pb.
Proof.
  unfold WOvN, WOv. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. pose proof (Lp_pos Pb).
  replace (LpN Pb - 1)%N with (N.of_nat (Lp Pb - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Lemma phiENW2_eq Pb rho : lin3e1b_fastphi2.phiENW2 Pb (N.of_nat rho) = phiE Pb rho.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE Pb tE) (N.of_nat rho)) as E.
  rewrite phiFN_eq in E. cbn [lin3e1b_fastphi2.phiFNW2 phiF] in E. injection E as E. unfold lin3e1b_fastphi2.phiENW2, phiE. rewrite E. reflexivity.
Qed.
Definition cOvN (Pb : nat) : nat :=
  match roundT (enc (lin3e1b_fastphi2.phiENW2 Pb 0)) tE with Some (_, _, c) => c | None => 0%nat end.
Lemma cOvN_eq Pb : cOvN Pb = cOv Pb.
Proof. unfold cOvN, cOv. change 0%N with (N.of_nat 0). rewrite phiENW2_eq. reflexivity. Qed.
Definition usedOv (Pb : nat) (rho : N) : N := (usedFN (FE Pb tE) rho rho + N.of_nat (cOvN Pb))%N.
Definition blankfix (o : option (list run)) (u : N) : option (list run) :=
  match o with Some [] => Some [(S0, u)] | _ => o end.
Lemma blankfix_den R0 u R1 : blankfix (Some R0) u = Some R1 -> den R0 0inf = den R1 0inf.
Proof.
  destruct R0 as [|x R0]; cbn [blankfix]; intro H; injection H as <-; [|reflexivity].
  cbn [den]. symmetry. apply zeros_inf.
Qed.
Definition try_bcovf (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              N.ltb rho (lin3e0_fastphi.LpF Pb))%bool then
          match blankfix (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) (usedOv Pb rho) with
          | Some ((S0, G0) :: Rt) =>
            let u := usedOv Pb rho in
            if (u <=? G0)%N then
              Some ((C, L0, S1, (S0, 5 + 3 * rho + n)%N :: rle_cells (WOvN Pb) ++ pushn S0 (G0 - u) Rt), 0%N)
            else None
          | _ => None
          end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_bcovf_sound c c' k : try_bcovf c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_bcovf]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try discriminate.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            N.ltb rho (lin3e0_fastphi.LpF Pb))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hr]. apply andb_prop in Eb as [Eb ED]. apply andb_prop in Eb as [ET _].
  apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED. apply N.ltb_lt in Hr.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq in Hr.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc tE)) RR) as [R0|] eqn:E4; [|discriminate].
  destruct (blankfix (Some R0) (usedOv Pb rho)) as [[|[[] G0] Rt]|] eqn:E4b; try discriminate.
  pose proof (blankfix_den R0 (usedOv Pb rho) _ E4b) as ER0. cbn [den] in ER0.
  destruct (N.leb_spec (usedOv Pb rho) G0) as [Hu|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  set (r := N.to_nat rho).
  assert (EDg : Dg = phiE Pb r) by (unfold r; rewrite ED, <- phiENW2_eq, N2Nat.id; reflexivity).
  assert (Hrn : r < Lp Pb) by (unfold r; lia).
  assert (EU : N.to_nat (usedOv Pb rho) = usedF (FE Pb tE) r r + cOv Pb).
  { unfold usedOv. rewrite N2Nat.inj_add, Nat2N.id, cOvN_eq.
    replace rho with (N.of_nat r) by (unfold r; lia). rewrite usedFN_eq, Nat2N.id. reflexivity. }
  pose proof (bc_ovf_x Pb r (den L0 0inf) [] (N.to_nat n) (N.to_nat (G0 - usedOv Pb rho)) (den Rt 0inf) Hrn) as R.
  cbn [ls] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) tE _ E1 E4)).
  rewrite ER0. rewrite EDg.
  replace (N.to_nat G0) with (usedF (FE Pb tE) r r + cOv Pb + N.to_nat (G0 - usedOv Pb rho)) by lia.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. rewrite denote_eq.
  unfold lin3w_wipe.CHr in Ht. cbn [ls] in Ht.
  replace (den ((S0, (5 + 3 * rho + n)%N) :: rle_cells (WOvN Pb) ++ pushn S0 (G0 - usedOv Pb rho) Rt) 0inf)
    with (S0 >> rs (repeat Tp (S (3 + (3 * r + N.to_nat n)))) (WOv Pb *> [S0]^^(N.to_nat (G0 - usedOv Pb rho)) *> den Rt 0inf)).
  { exact Ht. }
  rewrite lin3d40_bridge.den_cons1, den_app, rle_cells_den, pushn_den, lin3d40_hp.rs_rep, WOvN_eq.
  replace (N.to_nat (5 + 3 * rho + n)) with (S (S (3 + (3 * r + N.to_nat n)))) by (unfold r; lia).
  rewrite lpow_S_cons. reflexivity.
Qed.
End lin3m3_ovf.

Module lin3s5_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_window lin3d27_death
 lin3d31_child lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3m3_child List Arith Lia ZArith NArith Bool ListNotations.
Notation phiOW := lin3e1b_fastphi2.phiONW2.
Lemma phiONW2_eq P s : phiOW P s = phiON P s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P tE) s) as E.
  cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. exact E.
Qed.
Fixpoint cellsD (D : list nat) : nat := match D with [] => 0 | d :: D' => d + 3 + cellsD D' end.
Lemma cellsD_eq D : cellsD D = cellsP (D, tE).
Proof.
  unfold cellsP. cbn [tlen tc length fst]. rewrite Nat.add_0_r.
  induction D as [|d D IH]; [reflexivity|]. cbn [cellsD enc]. rewrite rl_app, <- IH.
  destruct d as [|d]; cbn [dt]; [reflexivity|]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
Qed.
Definition usedD (c0 : nat) (k : N) (D : list nat) : N := (3 * k + N.of_nat (cellsD D) - N.of_nat c0)%N.
Lemma usedD_eq P s k : usedD (cellsD (phiOW P s)) k (phiOW P (s - k)) = usedFN (FO P tE) s k.
Proof. unfold usedD, usedFN, cellsFN. rewrite !cellsD_eq. unfold cellsP. cbn [phiFN fst snd]. rewrite !phiONW2_eq. reflexivity. Qed.
Fixpoint kdown (fuel : nat) (P : nat) (s G : N) (c0 : nat) (k : N) : option (N * list nat) :=
  match fuel with
  | O => None
  | S f =>
    let D := phiOW P (s - k) in
    let u := usedD c0 k D in
    if (u <=? G)%N then Some (k, D)
    else if (k =? 0)%N then None else kdown f P s G c0 (k - ((u - G) / 3 + 1))
  end.
Lemma kdown_spec fuel P s G c0 : forall k k' D, kdown fuel P s G c0 k = Some (k', D) -> D = phiOW P (s - k').
Proof.
  induction fuel as [|f IH]; intros k k' D H; cbn [kdown] in H; [discriminate|].
  destruct (usedD c0 k (phiOW P (s - k)) <=? G)%N.
  - injection H as <- <-. reflexivity.
  - destruct (k =? 0)%N; [discriminate|]. exact (IH _ _ _ H).
Qed.
Fixpoint kup (fuel : nat) (P : nat) (s G : N) (c0 : nat) (k : N) (D : list nat) : N * list nat :=
  match fuel with
  | O => (k, D)
  | S f =>
    if (s <=? k)%N then (k, D) else
    let D' := phiOW P (s - (k + 1)) in
    if (usedD c0 (k + 1) D' <=? G)%N then kup f P s G c0 (k + 1) D' else (k, D)
  end.
Lemma kup_spec fuel P s G c0 : forall k D, D = phiOW P (s - k) ->
  forall k' D', kup fuel P s G c0 k D = (k', D') -> D' = phiOW P (s - k').
Proof.
  induction fuel as [|f IH]; intros k D HD k' D' H; cbn [kup] in H.
  - injection H as <- <-. exact HD.
  - destruct (s <=? k)%N; [injection H as <- <-; exact HD|].
    destruct (usedD c0 (k + 1) (phiOW P (s - (k + 1))) <=? G)%N.
    + exact (IH _ _ eq_refl _ _ H).
    + injection H as <- <-. exact HD.
Qed.
Fixpoint rt2dgA (X : list rt) (k : nat) (acc : list nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb k O then Some (List.rev_append acc []) else None
  | Tp :: X' => rt2dgA X' (S k) acc
  | T1 :: X' => rt2dgA X' O (S k :: acc)
  | T0 :: X' => if Nat.eqb k O then rt2dgA X' O (O :: acc) else None
  end.
Definition isCanonO2 (X : list rt) (T : tailT) : option (nat * N * list nat) :=
  match rt2dgA X 0 [] with
  | Some Dl =>
    match decodeW Dl T with
    | Some (FO P0 Tq, s0) =>
      if (tail_eqb Tq T && (s0 <=? 2 * LpN P0)%N)%bool then
        let D := phiOW P0 s0 in if rts_eqb X (enc D) then Some (P0, s0, D) else None
      else None
    | _ => None
    end
  | None => None
  end.
Lemma isCanonO2_spec X T P0 s0 D : isCanonO2 X T = Some (P0, s0, D) -> D = phiOW P0 s0.
Proof.
  unfold isCanonO2. destruct (rt2dgA X 0 []) as [Dl|]; [|discriminate].
  destruct (decodeW Dl T) as [[[a b|a b|a|a] c]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate]. destruct (rts_eqb _ _); [|discriminate].
  intro H. injection H as <- <- <-. reflexivity.
Qed.
Fixpoint canonStride (w fuel : nat) (X : list rt) (T : tailT) (k : nat) : option (nat * nat * N) :=
  match isCanonO2 X T with
  | Some (P0, s0, _) => Some (k, P0, s0)
  | None =>
    match fuel with
    | O => None
    | S f => match iterC w X T with
             | Some (Y, T', _) => canonStride w f Y T' (k + w)
             | None => None
             end
    end
  end.
Definition canonHint (w fc : nat) (X : list rt) (T : tailT) : option (nat * nat * N * list nat) :=
  match isCanonO2 X T with
  | Some (P2, s2, Dd) => Some (0%nat, P2, s2, Dd)
  | None =>
    match canonStride w fc X T 0 with
    | Some (k, P2, s2) => Some (k, P2, s2, phiOW P2 s2)
    | None => None
    end
  end.
Lemma canonHint_spec w fc X T k P2 s2 D2 : canonHint w fc X T = Some (k, P2, s2, D2) -> D2 = phiOW P2 s2.
Proof.
  unfold canonHint. destruct (isCanonO2 X T) as [[[a b] D]|] eqn:E.
  - intro H. injection H as <- <- <- <-. exact (isCanonO2_spec _ _ _ _ _ E).
  - destruct (canonStride w fc X T 0) as [[[a b] c]|]; [|discriminate].
    intro H. injection H as <- <- <- <-. reflexivity.
Qed.
Definition jumpHint (fu : nat) (P : nat) (s G : N) (c0 : nat) : option (N * list nat) :=
  match kdown fu P s G c0 (N.min s ((G + N.of_nat c0) / 3)) with
  | Some (k0, D0) => Some (kup fu P s G c0 k0 D0)
  | None => None
  end.
Lemma jumpHint_spec fu P s G c0 k D : jumpHint fu P s G c0 = Some (k, D) -> D = phiOW P (s - k).
Proof.
  unfold jumpHint. destruct (kdown fu P s G c0 _) as [[k0 D0]|] eqn:E; [|discriminate].
  intro H. injection H as H. exact (kup_spec fu P s G c0 k0 D0 (kdown_spec _ _ _ _ _ _ _ _ E) k D H).
Qed.
Definition guessJ (P : nat) (s G : N) (c0 : nat) (dh : Z) : option (N * list nat) :=
  let k := Z.to_N ((Z.of_N G - 2 - dh) / 3) in
  if (k <=? s)%N then
    let D := phiOW P (s - k) in
    if (usedD c0 k D + 2 =? G)%N then Some (k, D) else None
  else None.
Definition jumpHint2 (fu : nat) (P : nat) (s G : N) (c0 : nat) (dh : Z) : option (N * list nat) :=
  match guessJ P s G c0 dh with
  | Some x => Some x
  | None => jumpHint fu P s G c0
  end.
Lemma jumpHint2_spec fu P s G c0 dh k D : jumpHint2 fu P s G c0 dh = Some (k, D) -> D = phiOW P (s - k).
Proof.
  unfold jumpHint2, guessJ.
  destruct (Z.to_N ((Z.of_N G - 2 - dh) / 3) <=? s)%N; [|apply jumpHint_spec].
  destruct (usedD c0 (Z.to_N ((Z.of_N G - 2 - dh) / 3)) (phiOW P (s - Z.to_N ((Z.of_N G - 2 - dh) / 3))) + 2 =? G)%N;
    [|apply jumpHint_spec].
  intro H. injection H as <- <-. reflexivity.
Qed.
Definition stepOK (P : nat) (s G : N) (c0 : nat) (k1 : N) (Dk : list nat) (gc : nat) : bool :=
  ((k1 <=? s) && (s <=? 2 * LpN P) && (usedD c0 k1 Dk + N.of_nat gc =? G))%N.
Fixpoint chainR (fu fc : nat) (P : nat) (s G : N) (Ds : list nat) (dh : Z) (Hs : list N) {struct Hs}
  : option (list step * step * (nat * N * nat)) :=
  let c0 := cellsD Ds in
  match jumpHint2 fu P s G c0 dh with
  | None => None
  | Some (k1, Dk) =>
    let gc := N.to_nat (G - usedD c0 k1 Dk) in
    if stepOK P s G c0 k1 Dk gc then
    match Hs with
    | H :: Hs' =>
      let X := enc Dk ++ dgt gc ++ [T0] in
      match canonHint 16 fc X tE with
      | Some (k2, P2, s2, D2) =>
        match iterC k2 X tE with
        | Some (Y, tE, u) =>
          if (rts_eqb Y (enc D2) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N)%bool then
            match chainR fu fc P2 s2 (H - N.of_nat u) D2 (Z.of_nat (cellsD Dk) - Z.of_nat c0)%Z Hs' with
            | Some (cs, fin, r) => Some ((k1, gc, k2, P2, s2) :: cs, fin, r)
            | None => None
            end
          else None
        | _ => None
        end
      | None => None
      end
    | [] =>
      let X := enc Dk ++ dgt gc ++ [T0; T1; T0] in
      match canonHint 1 fc X t1 with
      | Some (kf, Pf, sf, Df) =>
        match iterC kf X t1 with
        | Some (Y, t1, u) => if rts_eqb Y (enc Df) then Some ([], (k1, gc, kf, Pf, sf), (Pf, sf, u)) else None
        | _ => None
        end
      | None => None
      end
    end
    else None
  end.
Lemma stepOK_b P s G k1 gc :
  stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1)) gc = true ->
  ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N = true.
Proof. unfold stepOK. rewrite usedD_eq. exact (fun h => h). Qed.
Theorem chainR_sound fu fc Hs : forall P s G dh cs fin r,
  chainR fu fc P s G (phiOW P s) dh Hs = Some (cs, fin, r) -> chainb P s G Hs cs fin = Some r.
Proof.
  induction Hs as [|H Hs IH]; intros P s G dh cs fin r Hc; cbn [chainR] in Hc;
    (destruct (jumpHint2 fu P s G (cellsD (phiOW P s)) dh) as [[k1 Dk]|] eqn:EJ; [|discriminate]);
    pose proof (jumpHint2_spec _ _ _ _ _ _ _ _ EJ) as EDk; subst Dk;
    (destruct (stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1))
                 (N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1))))) eqn:EOK; [|discriminate]);
    apply stepOK_b in EOK;
    set (gc := N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1)))) in *.
  - destruct (canonHint 1 fc (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[[kf Pf] sf] Df]|] eqn:EH;
      [|discriminate].
    pose proof (canonHint_spec _ _ _ _ _ _ _ _ EH) as EDf. subst Df.
    destruct (iterC kf (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[Y [| | | |]] u]|] eqn:EI;
      try discriminate.
    destruct (rts_eqb Y (enc (phiOW Pf sf))) eqn:EY; [|discriminate].
    injection Hc as <- <- <-.
    cbn [chainb]. unfold finalb. rewrite EOK. rewrite <- phiONW2_eq, EI, <- phiONW2_eq, EY. reflexivity.
  - destruct (canonHint 16 fc (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[[k2 P2] s2] D2]|] eqn:EH;
      [|discriminate].
    pose proof (canonHint_spec _ _ _ _ _ _ _ _ EH) as ED2. subst D2.
    destruct (iterC k2 (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[Y [| | | |]] u]|] eqn:EI;
      try discriminate.
    destruct (rts_eqb Y (enc (phiOW P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N)%bool eqn:EY;
      [|discriminate].
    destruct (chainR fu fc P2 s2 (H - N.of_nat u) (phiOW P2 s2) _ Hs) as [[[cs' fin'] r']|] eqn:ER; [|discriminate].
    injection Hc as <- <- <-.
    cbn [chainb]. unfold stepb. rewrite EOK. rewrite <- phiONW2_eq, EI, <- phiONW2_eq, EY.
    exact (IH _ _ _ _ _ _ _ ER).
Qed.
Lemma lin3s5_rts_refl X : rts_eqb X X = true.
Proof. induction X as [|[] X IH]; cbn [rts_eqb rt_eqb andb]; try reflexivity; exact IH. Qed.
Definition childChkHead (P : nat) (rho gbc : N) (hd : N * nat * nat * nat * N) : option (N * nat) :=
  let '(k1, gc, kr, P0, s0) := hd in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiEN (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
            Some ((6 * LpN P - N.of_nat ur)%N, c)
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Lemma childChk_split P rho gbc k1 gc kr P0 s0 cs fin r :
  match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
  | Some (G0, c) =>
    match chainb P0 s0 G0 (gapsN (P - 1) ++ [6%N]) cs fin with
    | Some (P', s', uf) => Some (P', s', uf, incOf cs fin kr k1, c)
    | None => None
    end
  | None => None
  end = Some r ->
  childChk P rho gbc (k1, gc, kr, P0, s0, cs, fin) = Some r.
Proof.
  unfold childChkHead, childChk.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool; [|discriminate].
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c]|]; try discriminate.
  destruct (rts_eqb Yd _); [|discriminate].
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]]; try discriminate.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|]]] [|s K]]|]; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)); [|discriminate].
  destruct (iterC kr _ tE) as [[[Y [| | | |]] ur]|]; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool; [|discriminate].
  exact (fun h => h).
Qed.
Definition genHead (fs : nat) (P : nat) (rho gbc : N) : option (N * nat * nat * nat * N) :=
  let F := FE (S P) tE in
  let k1 := jumpKW F rho gbc in
  let gcN := (gbc - usedW F rho k1)%N in
  if (gcN <=? 3)%N then
  let gc := N.to_nat gcN in
  match enc (phiEN (S P) (rho - k1)) with
  | Tp :: T1 :: W =>
    match lin3s_frame.psweep [3] W with
    | Some (2 :: s :: K) =>
      match canonStride 16 fs (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE 0 with
      | Some (kr, P0, s0) => Some (k1, gc, kr, P0, s0)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.
Definition childRun2 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainR fu fc P0 s0 G0 (phiOW P0 s0) (-2)%Z (gapsN (P - 1) ++ [6%N]) with
      | Some (cs, fin, (P', s', uf)) => Some (P', s', uf, incOf cs fin kr k1, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRun2_spec fs fu fc P rho gbc r :
  childRun2 fs fu fc P rho gbc = Some r -> exists ct, childChk P rho gbc ct = Some r.
Proof.
  unfold childRun2.
  destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|discriminate].
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|] eqn:EH; [|discriminate].
  destruct (chainR fu fc P0 s0 G0 (phiOW P0 s0) (-2)%Z (gapsN (P - 1) ++ [6%N])) as [[[cs fin] [[P' s'] uf]]|] eqn:EC;
    [|discriminate].
  intro H. exists (k1, gc, kr, P0, s0, cs, fin). apply childChk_split. rewrite EH.
  rewrite (chainR_sound _ _ _ _ _ _ _ _ _ _ EC). exact H.
Qed.
Definition try_child2F (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              Nat.leb 3 Pb)%bool then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some ((S0, gbc) :: R1) =>
            match strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1 with
            | Some ((S0, Gr) :: Rt) =>
              match childRun2 fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)%Z in
                if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
                  Some (lm_out L0 (inc + n) (enc (phiON P' s')) t1
                          (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
                else None
              | None => None
              end
            | _ => None
            end
          | _ => None
          end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_child2F_sound fs fu fc c c' k : try_child2F fs fu fc c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] s] RR]. destruct q0, s; cbn [try_child2F]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try discriminate.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            Nat.leb 3 Pb)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb HPb]. apply andb_prop in Eb as [Eb ED]. apply andb_prop in Eb as [ET _].
  apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED. apply Nat.leb_le in HPb.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc tE)) RR) as [[|[[] gbc] R1]|] eqn:E4; try discriminate.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|] eqn:E5; try discriminate.
  destruct (childRun2 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|] eqn:EC; [|discriminate].
  destruct (Z.leb 0 (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf) &&
            Z.leb (Z.of_nat cE + (UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)) (Z.of_N Gr))%bool eqn:EU;
    [|discriminate].
  apply andb_prop in EU as [HU0 HU]. apply Z.leb_le in HU0. apply Z.leb_le in HU.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (childRun2_spec _ _ _ _ _ _ _ EC) as [ct Hc].
  destruct (ex_intro (fun P => Pb = S P) (Pb - 1)%nat ltac:(lia)) as [P EP]. subst Pb.
  replace (S P - 1)%nat with P in * by lia.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HU, HU0.
  apply strip_spec in E5. subst R1.
  set (G2 := (N.to_nat Gr - cE)%nat).
  set (g := Z.to_nat (Z.of_N Gr - Z.of_nat cE - (Uout P + Kd P + Z.of_nat uf))).
  pose proof (childChk_run P rho gbc ct P' s' uf inc cE (den L0 0inf) [] (N.to_nat n) G2 g (den Rt 0inf) Hc
                ltac:(unfold G2; lia) ltac:(unfold g, G2; lia)) as R.
  cbn [ls] in R.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) tE _ E1 E4)).
  rewrite lm_out_den, pushn_den.
  assert (EDg : Dg = phiEN (S P) rho).
  { rewrite ED. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FE (S P) tE) rho) as E.
    cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. injection E as E. unfold lin3e1b_fastphi2.phiENW2, phiEN. rewrite E. reflexivity. }
  rewrite <- EDg in R.
  cbn [den]. rewrite den_app, rle_cells_den, lin3m3_ovf.WOvN_eq. cbn [den].
  replace (N.to_nat Gr) with (cE + G2)%nat by (unfold G2; lia).
  replace (N.to_nat (Z.to_N (Z.of_N Gr - Z.of_nat cE - (UoN P + lin3m2_rcfg.KdF P + Z.of_nat uf)))) with g
    by (unfold g; rewrite UoN_eq, lin3m2_rcfg.KdF_eq; lia).
  assert (EW : forall X, lin3m2_ahalf.WOv (S P) *> X = D7 (Vpl (S P)) (tc tE *> X)).
  { intro X. unfold D7, lin3m2_ahalf.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. }
  rewrite EW.
  replace (N.to_nat (inc + n)) with (N.to_nat inc + N.to_nat n)%nat by lia.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Definition fuS : nat := 4000.
Definition fuU : nat := 64.
Definition fuC : nat := 5000.
Definition try_child2 (c : rcfg) : option (rcfg * N) := try_child2F fuS fuU fuC c.
Theorem try_child2_sound c c' k : try_child2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. exact (try_child2F_sound fuS fuU fuC c c' k). Qed.
End lin3s5_child.

Module lin3s7_cells.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
Local Open Scope N_scope.
Definition sOf (xm : bool) (LP rho : N) : N := if xm then rho + 1 else rho + LP + 1.
Definition xd (xm : bool) : nat := if xm then 1%nat else 0%nat.
Lemma phiON_sOf P xm rho : rho < LpN P ->
  phiON P (sOf xm (LpN P) rho) = (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intro H. pose proof (LpN_pos P). unfold phiON, sOf, xd. rewrite !blkFast_eq.
  destruct xm.
  - destruct (N.eqb_spec (rho + 1) 0); [lia|]. destruct (N.leb_spec (rho + 1) (LpN P)); [|lia].
    replace (rho + 1 - 1) with rho by lia. reflexivity.
  - destruct (N.eqb_spec (rho + LpN P + 1) 0); [lia|].
    destruct (N.leb_spec (rho + LpN P + 1) (LpN P)); [lia|].
    replace (rho + LpN P + 1 - LpN P - 1) with rho by lia. reflexivity.
Qed.
Lemma cellsD_app A B : lin3s5_child.cellsD (A ++ B) = (lin3s5_child.cellsD A + lin3s5_child.cellsD B)%nat.
Proof. induction A as [|d A IH]; cbn [app lin3s5_child.cellsD]; lia. Qed.
Lemma cellsD_dg w : N.of_nat (lin3s5_child.cellsD (dg w)) = 6 * N.of_nat (length w) + cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg length cellsW]. rewrite cellsD_app, Nat2N.inj_add, IH.
  rewrite Nat2N.inj_succ. destruct x; cbn [pdig lin3s5_child.cellsD ccl]; lia.
Qed.
Lemma cellsFN_O P s : cellsFN (FO P tE) s = lin3s5_child.cellsD (phiON P s).
Proof. rewrite lin3s5_child.cellsD_eq. reflexivity. Qed.
Lemma cellsFN_E P rho : cellsFN (FE P tE) rho = lin3s5_child.cellsD (phiEN P rho).
Proof. rewrite lin3s5_child.cellsD_eq. reflexivity. Qed.
Theorem cellsO_blk P xm rho : rho < LpN P ->
  N.of_nat (cellsFN (FO P tE) (sOf xm (LpN P) rho)) = 11 + N.of_nat (xd xm) + 6 * N.of_nat P + cellsW (blkN P rho).
Proof.
  intro H. rewrite cellsFN_O, phiON_sOf by exact H.
  change (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat with ([2; xd xm] ++ dg (blkN P rho) ++ [0])%nat.
  rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length. cbn [lin3s5_child.cellsD]. lia.
Qed.
Theorem cellsE_blk P rho :
  N.of_nat (cellsFN (FE P tE) rho) = 8 + 6 * N.of_nat P + cellsW (blkN P rho).
Proof.
  rewrite cellsFN_E. unfold phiEN. rewrite blkFast_eq.
  change (2 :: dg (blkN P rho) ++ [0])%nat with ([2] ++ dg (blkN P rho) ++ [0])%nat.
  rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length. cbn [lin3s5_child.cellsD]. lia.
Qed.
Fixpoint nfrz (w : list ps) : N := match w with [] => 0 | x :: v => (if nfz x then 0 else 1) + nfrz v end.
Lemma cellsW_sD w : cellsW w + 2 * N.of_nat (length w) = sD w + 4 * nfrz w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [cellsW sD nfrz length]. rewrite Nat2N.inj_succ.
  destruct x; cbn [ccl dlt nfz]; lia.
Qed.
End lin3s7_cells.

Module lin3r20_round.
Import lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3s7_cells lin3r19_jump.
Local Open Scope N_scope.
Definition gB (P : nat) (rho : N) : N := cellsW (blkN P rho).
Section Ranges.
Variable P : nat.
Let l := LpN P.
Lemma blkS_0 : blkN (S P) 0 = pDp :: blkN P (LpN P - 1).
Proof. reflexivity. Qed.
Lemma blkS_D rho : 1 <= rho <= LpN P -> blkN (S P) rho = pD :: blkN P (rho - 1).
Proof.
  intro H. cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|]. destruct (N.leb_spec rho (LpN P)); [reflexivity|lia].
Qed.
Lemma blkS_C rho : LpN P + 1 <= rho <= 2 * LpN P -> blkN (S P) rho = pC :: blkN P (rho - LpN P - 1).
Proof.
  intro H. cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|]. destruct (N.leb_spec rho (LpN P)); [lia|].
  destruct (N.leb_spec rho (2 * LpN P)); [reflexivity|lia].
Qed.
Lemma blkS_Bp : blkN (S P) (2 * LpN P + 1) = pBp :: blkN P (LpN P - 1).
Proof.
  pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec (2 * LpN P + 1) 0); [lia|].
  destruct (N.leb_spec (2 * LpN P + 1) (LpN P)); [lia|]. destruct (N.leb_spec (2 * LpN P + 1) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (2 * LpN P + 1) (2 * LpN P + 1)); [reflexivity|lia].
Qed.
Lemma blkS_B rho : 2 * LpN P + 2 <= rho <= 3 * LpN P + 1 -> blkN (S P) rho = pB :: blkN P (rho - 2 * LpN P - 2).
Proof.
  intro H. pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN P)); [lia|]. destruct (N.leb_spec rho (2 * LpN P)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN P + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN P + 1)); [reflexivity|lia].
Qed.
Lemma blkS_A rho : 3 * LpN P + 2 <= rho -> blkN (S P) rho = pA :: blkN P (rho - 3 * LpN P - 2).
Proof.
  intro H. pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN P)); [lia|]. destruct (N.leb_spec rho (2 * LpN P)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN P + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN P + 1)); [lia|reflexivity].
Qed.
End Ranges.
Lemma dsum_app A B : dsum (A ++ B) = (dsum A + dsum B)%nat.
Proof. induction A as [|d A IH]; cbn [app dsum]; lia. Qed.
Lemma dsum_dg w : N.of_nat (dsum (dg w)) = cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg cellsW]. rewrite dsum_app, Nat2N.inj_add, IH.
  destruct x; cbn; lia.
Qed.
Lemma len_dg w : length (dg w) = (2 * length w)%nat.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg length]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Definition levF (F : fam) : nat := match F with FE P _ | FO P _ | FVE P | FVO P => P end.
Definition baseF (F : fam) : N :=
  match F with
  | FE P T => 8 + 6 * N.of_nat P + N.of_nat (tlen T)
  | FO P T => 11 + 6 * N.of_nat P + N.of_nat (tlen T)
  | FVE P => 4 + 6 * N.of_nat P
  | FVO P => 7 + 6 * N.of_nat P
  end.
Definition isOdd (F : fam) : bool := match F with FO _ _ | FVO _ => true | _ => false end.
Definition hdF (F : fam) (s : N) : N :=
  if isOdd F then (if s =? 0 then 2 else if s <=? LpN (levF F) then 1 else 0) else 0.
Definition rrF (F : fam) (s : N) : N :=
  if isOdd F then (if s =? 0 then LpN (levF F) - 1 else if s <=? LpN (levF F) then s - 1 else s - LpN (levF F) - 1)
  else s.
Lemma tlen_tailOf x : (phi_ x + tlen (tailOf (plo x)))%nat = (N.to_nat (ccl x) + 2)%nat.
Proof. destruct x; reflexivity. Qed.
Lemma vbody_cells H w : w <> [] ->
  N.of_nat (rl (enc (vbody H w)) + tlen (vtail w)) =
  4 + N.of_nat (dsum H) + 3 * N.of_nat (length H) + 6 * N.of_nat (length w) + cellsW w.
Proof.
  intro Hw. destruct (exists_last Hw) as [u [x Ex]]. subst w.
  unfold vbody, vtail. rewrite removelast_last, last_last, rl_enc.
  cbn [dsum length]. rewrite !dsum_app, !length_app, len_dg. cbn [dsum length].
  rewrite cellsW_app. cbn [cellsW length].
  pose proof (dsum_dg u) as E. pose proof (tlen_tailOf x) as E2.
  assert (Ec : N.of_nat (N.to_nat (ccl x)) = ccl x) by apply N2Nat.id.
  lia.
Qed.
Lemma blk_ne P rho : (1 <= P)%nat -> blkN P rho <> [].
Proof. intros HP E. pose proof (blkN_length P rho) as L. rewrite E in L. cbn in L. lia. Qed.
Theorem cells_fam F s : famOK F -> s <= maxSN F ->
  N.of_nat (cellsFN F s) = baseF F + hdF F s + gB (levF F) (rrF F s).
Proof.
  intros HF Hs. unfold cellsFN, gB. destruct F as [P T|P T|P|P]; cbn [phiFN fst snd baseF hdF rrF isOdd levF].
  - unfold phiEN. rewrite blkFast_eq, rl_enc. cbn [dsum length]. rewrite dsum_app, length_app, len_dg, blkN_length.
    cbn [dsum length]. rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg. lia.
  - unfold phiON. rewrite !blkFast_eq.
    destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))];
      rewrite rl_enc; cbn [dsum length]; rewrite dsum_app, length_app, len_dg, blkN_length;
      cbn [dsum length]; rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg; lia.
  - cbn [famOK] in HF. unfold phiVEN. cbn [fst snd]. rewrite blkFast_eq.
    rewrite (vbody_cells [] _ (blk_ne P s HF)), blkN_length. cbn [dsum length]. lia.
  - cbn [famOK] in HF. unfold phiVON, phiVO_hwN. rewrite !blkFast_eq.
    destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))]; cbn [fst snd];
      rewrite vbody_cells by exact (blk_ne P _ HF); rewrite blkN_length; cbn [dsum length]; lia.
Qed.
Definition offF (F : fam) (s : N) : Z := (Z.of_N s - Z.of_N (rrF F s))%Z.
Theorem psi_fam_T F s : famOK F -> s <= maxSN F -> rrF F s < LpN (levF F) -> fzl (blkN (levF F) (rrF F s)) = true ->
  psi F s = (Z.of_N (Tv (blkN (levF F) (rrF F s))) - 4 * Z.of_N (nfrz (blkN (levF F) (rrF F s)))
             + 3 * offF F s - Z.of_N (baseF F) - Z.of_N (hdF F s) + 2 * Z.of_nat (levF F))%Z.
Proof.
  intros HF Hs Hr Hf. unfold psi, offF. rewrite <- nat_N_Z, cells_fam by assumption. unfold gB.
  destruct (blk_okW _ _ Hr Hf) as [_ Hv].
  pose proof (T_rel (blkN (levF F) (rrF F s))) as ET. rewrite Hv in ET.
  pose proof (cellsW_sD (blkN (levF F) (rrF F s))) as EC. rewrite blkN_length in EC.
  apply (f_equal Z.of_N) in ET. apply (f_equal Z.of_N) in EC.
  rewrite !N2Z.inj_add, !N2Z.inj_mul in ET, EC. rewrite nat_N_Z in EC. rewrite !N2Z.inj_add. lia.
Qed.
Fixpoint lastP (w : list ps) : ps := match w with [] => pBp | [x] => x | _ :: v => lastP v end.
Lemma lastP_cons x v : v <> [] -> lastP (x :: v) = lastP v.
Proof. destruct v; [congruence|reflexivity]. Qed.
Lemma fzl_tail x v : v <> [] -> fzl (x :: v) = true -> nfz x = true /\ fzl v = true.
Proof. destruct v; [congruence|]. cbn [fzl]. intros _ H. apply andb_prop in H. exact H. Qed.
Definition notBp (x : ps) : bool := match x with pBp => false | _ => true end.
Definition c4b (P : nat) (rho : N) : bool :=
  implb (fzl (blkN P rho) && notBp (lastP (blkN P rho))) (N.eqb (gB P (rho - 1) + 3) (gB P rho + 4)).
Lemma c4b_ok P : forallb (fun i => c4b P (N.of_nat i)) (seq 1 (N.to_nat (LpN P) - 1)) = true ->
  forall rho, 1 <= rho < LpN P -> fzl (blkN P rho) = true -> lastP (blkN P rho) <> pBp ->
  gB P (rho - 1) + 3 = gB P rho + 4.
Proof.
  intros H rho Hr Hf Hl. rewrite forallb_forall in H.
  assert (Hi : In (N.to_nat rho) (seq 1 (N.to_nat (LpN P) - 1))) by (apply in_seq; lia).
  specialize (H _ Hi). rewrite N2Nat.id in H. unfold c4b in H. rewrite Hf in H.
  destruct (lastP (blkN P rho)) eqn:E; try (cbn in H; apply N.eqb_eq in H; exact H). congruence.
Qed.
Lemma c4b_1 : forallb (fun i => c4b 1 (N.of_nat i)) (seq 1 (N.to_nat (LpN 1) - 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c4b_2 : forallb (fun i => c4b 2 (N.of_nat i)) (seq 1 (N.to_nat (LpN 2) - 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cost4_fzl P : forall rho, 1 <= rho < LpN P -> fzl (blkN P rho) = true -> lastP (blkN P rho) <> pBp ->
  gB P (rho - 1) + 3 = gB P rho + 4.
Proof.
  induction P as [|P IH]; intros rho H Hf Hl; [cbn [LpN] in H; lia|].
  destruct P as [|[|P'']]; [exact (c4b_ok 1 c4b_1 rho H Hf Hl)|exact (c4b_ok 2 c4b_2 rho H Hf Hl)|].
  unfold gB in *. set (P := S (S P'')) in *.
  pose proof (LpN_pos P) as Hp. rewrite LpN_S in H.
  assert (Hne : forall r, blkN P r <> []) by (intro r; apply blk_ne; unfold P; lia).
  assert (Z0 : fzl (blkN P 0) = false).
  { unfold P. rewrite blkS_0. pose proof (blk_ne (S P'') (LpN (S P'') - 1) ltac:(lia)) as Ne.
    destruct (blkN (S P'') (LpN (S P'') - 1)); [congruence|reflexivity]. }
  assert (Ztop : forall x r, fzl (x :: blkN P r) = true -> nfz x = true /\ fzl (blkN P r) = true)
    by (intros x r; apply fzl_tail; apply Hne).
  destruct (N.eq_dec rho 1) as [->|H1].
  { rewrite (blkS_D P 1) in Hf by lia. replace (1 - 1) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (LpN P)) as [H2|H2].
  { rewrite (blkS_D P rho) in Hf, Hl |- * by lia. rewrite (blkS_D P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 1) ltac:(lia) Hf Hl) as E. lia. }
  destruct (N.eq_dec rho ((LpN P) + 1)) as [->|H3].
  { rewrite (blkS_C P ((LpN P) + 1)) in Hf by lia. replace ((LpN P) + 1 - (LpN P) - 1) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (2 * (LpN P))) as [H4|H4].
  { rewrite (blkS_C P rho) in Hf, Hl |- * by lia. rewrite (blkS_C P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - (LpN P) - 1) ltac:(lia) Hf Hl) as E.
    replace (rho - (LpN P) - 1 - 1) with (rho - 1 - (LpN P) - 1) in E by lia; lia. }
  destruct (N.eq_dec rho (2 * (LpN P) + 1)) as [->|H5'].
  { rewrite blkS_Bp in Hf. apply Ztop in Hf as [Hn _]. discriminate. }
  destruct (N.eq_dec rho (2 * (LpN P) + 2)) as [->|H6].
  { rewrite (blkS_B P (2 * (LpN P) + 2)) in Hf by lia. replace (2 * (LpN P) + 2 - 2 * (LpN P) - 2) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (3 * (LpN P) + 1)) as [H7|H7].
  { rewrite (blkS_B P rho) in Hf, Hl |- * by lia. rewrite (blkS_B P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 2 * (LpN P) - 2) ltac:(lia) Hf Hl) as E.
    replace (rho - 2 * (LpN P) - 2 - 1) with (rho - 1 - 2 * (LpN P) - 2) in E by lia; lia. }
  destruct (N.eq_dec rho (3 * (LpN P) + 2)) as [->|H8].
  { rewrite (blkS_A P (3 * (LpN P) + 2)) in Hf by lia. replace (3 * (LpN P) + 2 - 3 * (LpN P) - 2) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  { rewrite (blkS_A P rho) in Hf, Hl |- * by lia. rewrite (blkS_A P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 3 * (LpN P) - 2) ltac:(lia) Hf Hl) as E.
    replace (rho - 3 * (LpN P) - 2 - 1) with (rho - 1 - 3 * (LpN P) - 2) in E by lia; lia. }
Qed.
End lin3r20_round.

Module lin3r20_jumpc.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3r20_round.
Local Open Scope N_scope.
Lemma tdg_pairOf d : d < 4 -> tdg (pairOf d) = d.
Proof. intro H. unfold pairOf. destruct (N.eqb_spec d 0); [subst; reflexivity|].
  destruct (N.eqb_spec d 1); [subst; reflexivity|]. destruct (N.eqb_spec d 2); [subst; reflexivity|].
  cbn. lia. Qed.
Lemma lowW_length T h : length (lowW T h) = h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowW length]. rewrite IH. reflexivity. Qed.
Lemma pow4_pos h : 4 ^ h <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Theorem Tv_lowW T h : Tv (lowW T h) + T mod 4 = T mod 4 ^ N.of_nat (S h).
Proof.
  induction h as [|h IH].
  - cbn [lowW Tv]. rewrite N.add_0_l. cbn. reflexivity.
  - cbn [lowW Tv]. rewrite lowW_length.
    rewrite tdg_pairOf by (apply N.mod_lt; lia).
    rewrite <- N.add_assoc, IH.
    rewrite (pow4_S (S h)).
    rewrite (N.mul_comm 4 (4 ^ N.of_nat (S h))), N.Div0.mod_mul_r. lia.
Qed.
Lemma NF_lowW T h : NF (lowW T h).
Proof.
  induction h as [|h IH]; [constructor|]. cbn [lowW]. constructor; [|exact IH].
  unfold pairOf. repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; reflexivity.
Qed.
Lemma mod_mul_div a b c : b <> 0 -> c <> 0 -> (a mod (b * c)) / b mod c = (a / b) mod c.
Proof.
  intros Hb Hc. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm b), N.div_add by exact Hb.
  rewrite N.div_small by (apply N.mod_lt; exact Hb). rewrite N.add_0_l, N.Div0.mod_mod. reflexivity.
Qed.
Lemma mod_mul_mod a b c : b <> 0 -> c <> 0 -> (a mod (b * c)) mod b = a mod b.
Proof.
  intros Hb Hc. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm b), N.Div0.mod_add, N.Div0.mod_mod. reflexivity.
Qed.
Lemma lowW_mod T h : lowW T h = lowW (T mod 4 ^ N.of_nat (S h)) h.
Proof.
  revert T. induction h as [|h IH]; intro T; [reflexivity|]. cbn [lowW]. f_equal.
  - f_equal. rewrite (pow4_S (S h)), (N.mul_comm 4 (4 ^ N.of_nat (S h))).
    rewrite mod_mul_div by (try apply pow4_pos; lia). reflexivity.
  - rewrite (IH (T mod 4 ^ N.of_nat (S (S h)))), (IH T). f_equal.
    rewrite (pow4_S (S h)), (N.mul_comm 4 (4 ^ N.of_nat (S h))).
    rewrite mod_mul_mod by (try apply pow4_pos; lia). reflexivity.
Qed.
Theorem window_res h (T1 T2 G1 G2 c1 c2 : Z) :
  (T1 mod 4 ^ Z.of_nat (S h) = T2 mod 4 ^ Z.of_nat (S h))%Z ->
  (G1 mod 4 ^ Z.of_nat (S h) = G2 mod 4 ^ Z.of_nat (S h))%Z ->
  (c1 mod 4 ^ Z.of_nat (S h) = c2 mod 4 ^ Z.of_nat (S h))%Z ->
  ((T1 - 4 * (G1 / 4) + c1) mod 4 ^ Z.of_nat (S h) = (T2 - 4 * (G2 / 4) + c2) mod 4 ^ Z.of_nat (S h))%Z.
Proof.
  intros ET EG Ec. remember (4 ^ Z.of_nat (S h))%Z as m eqn:Em.
  assert (Hq : (m = 4 ^ Z.of_nat h * 4)%Z) by (rewrite Em, Nat2Z.inj_succ, Z.pow_succ_r by apply Nat2Z.is_nonneg; ring).
  assert (Hp : (0 < 4 ^ Z.of_nat h)%Z) by (apply Z.pow_pos_nonneg; [reflexivity|apply Nat2Z.is_nonneg]).
  clear Em. generalize dependent (4 ^ Z.of_nat h)%Z. intros q Hq Hp.
  assert (Hm : (0 < m)%Z) by (rewrite Hq; apply Z.mul_pos_pos; [exact Hp|reflexivity]).
  assert (Hm0 : (m <> 0)%Z) by (intro Q; rewrite Q in Hm; discriminate).
  assert (E4 : (G1 mod 4 = G2 mod 4)%Z).
  { assert (M : forall a, ((a mod m) mod 4 = a mod 4)%Z).
    { intro a. rewrite Hq, (Z.mul_comm q 4), Z.rem_mul_r by (discriminate || exact Hp).
      rewrite (Z.mul_comm 4), Z.mod_add by discriminate. apply Z.mod_mod. discriminate. }
    rewrite <- (M G1), <- (M G2), EG. reflexivity. }
  pose proof (Z.div_mod G1 4 ltac:(discriminate)) as D1. pose proof (Z.div_mod G2 4 ltac:(discriminate)) as D2.
  pose proof (Z.div_mod T1 m Hm0) as A1. pose proof (Z.div_mod T2 m Hm0) as A2.
  pose proof (Z.div_mod G1 m Hm0) as B1. pose proof (Z.div_mod G2 m Hm0) as B2.
  pose proof (Z.div_mod c1 m Hm0) as C1. pose proof (Z.div_mod c2 m Hm0) as C2.
  assert (E : (T1 - 4 * (G1 / 4) + c1 = (T2 - 4 * (G2 / 4) + c2) + (T1 / m - T2 / m - G1 / m + G2 / m + c1 / m - c2 / m) * m)%Z).
  { rewrite ET, EG, Ec, E4 in *. clear ET EG Ec E4 Hq Hp Hm Hm0.
    generalize dependent (T1 / m)%Z. generalize dependent (T2 / m)%Z. generalize dependent (G1 / m)%Z.
    generalize dependent (G2 / m)%Z. generalize dependent (c1 / m)%Z. generalize dependent (c2 / m)%Z.
    generalize dependent (G1 / 4)%Z. generalize dependent (G2 / 4)%Z.
    generalize dependent (T2 mod m)%Z. generalize dependent (G2 mod m)%Z. generalize dependent (c2 mod m)%Z.
    generalize dependent (G2 mod 4)%Z.
    intros. lia. }
  rewrite E, Z.mod_add by exact Hm0. reflexivity.
Qed.
Lemma lastP_app u x : lastP (u ++ [x]) = x.
Proof. induction u as [|z u IH]; [reflexivity|]. cbn [app]. rewrite lastP_cons; [exact IH|]. destruct u; discriminate. Qed.
Lemma last_split w : w <> [] -> w = removelast w ++ [lastP w].
Proof.
  intro H. destruct (exists_last H) as [u [x ->]]. rewrite removelast_last, lastP_app. reflexivity.
Qed.
Definition isDb (x : ps) : bool := match x with pD => true | _ => false end.
Fixpoint okS (w : list ps) : option (N * N) :=
  match w with
  | [] => Some (1, 0)
  | x :: v =>
    match okS v with
    | None => None
    | Some (l, sl) =>
      match x with
      | pDp => match v with [] => Some (4 * l + 1, sl + 3 * l + 1) | _ => None end
      | pBp => match v with [] => Some (4 * l + 1, sl + l) | _ => None end
      | pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
      | pD => Some (4 * l + 1, sl + 3 * l)
      | pC => Some (4 * l + 1, sl + 2 * l)
      | pB => Some (4 * l + 1, sl + l - 1)
      end
    end
  end.
Definition okS1 (x : ps) (v : list ps) (r : option (N * N)) : option (N * N) :=
    match r with
    | None => None
    | Some (l, sl) =>
      match x with
      | pDp => match v with [] => Some (4 * l + 1, sl + 3 * l + 1) | _ => None end
      | pBp => match v with [] => Some (4 * l + 1, sl + l) | _ => None end
      | pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
      | pD => Some (4 * l + 1, sl + 3 * l)
      | pC => Some (4 * l + 1, sl + 2 * l)
      | pB => Some (4 * l + 1, sl + l - 1)
      end
    end.
Lemma okS_cons x v : okS (x :: v) = okS1 x v (okS v).
Proof. reflexivity. Qed.
Lemma Some_pair (a b c d : N) : Some (a, b) = Some (c, d) -> c = a /\ d = b.
Proof. intro H. injection H as E1 E2. split; symmetry; assumption. Qed.
Lemma okS_ok w : forall l sl, okS w = Some (l, sl) -> okW w /\ l = LpN (length w) /\ valW w + sl + 1 = l.
Proof.
  induction w as [|x v IH]; intros l sl H.
  - apply Some_pair in H as [-> ->]. split; [exact I|]. split; reflexivity.
  - rewrite okS_cons in H. unfold okS1 in H. destruct (okS v) as [[l0 sl0]|]; [|discriminate].
    destruct (IH l0 sl0 eq_refl) as (Hok & Hl & Hv). pose proof (LpN_pos (length v)).
    cbn [okW valW length]. rewrite LpN_S, <- Hl.
    destruct x.
    + destruct (N.leb_spec 1 sl0); [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp].
      split; [split; [exact Hok|lia]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + destruct v; [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|reflexivity]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + destruct v; [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|reflexivity]|]. split; lia.
Qed.
Lemma Tv_setLast u : Tv (u ++ [pDp]) = Tv (u ++ [pD]).
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app Tv]. rewrite IH, !length_app. reflexivity. Qed.
Lemma nfrz_NF w : NF w -> nfrz w = 0.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [nfrz]. rewrite Hx, IH. reflexivity. Qed.
Lemma nfrz_Dp u : NF u -> nfrz (u ++ [pDp]) = 1.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [app nfrz]. rewrite Hx, IH. reflexivity. Qed.
Lemma fzl_NF w : NF w -> fzl w = true.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. destruct w as [|y w]; [reflexivity|].
  change (nfz x && fzl (y :: w) = true). rewrite Hx, IH. reflexivity. Qed.
Lemma fzl_Dp u : NF u -> fzl (u ++ [pDp]) = true.
Proof. intro H. apply fzl_nfb. induction H as [|x w Hx _ IH]; [reflexivity|]. cbn. rewrite Hx, IH. reflexivity. Qed.
Lemma NF_app_inv u v : NF (u ++ v) -> NF u.
Proof. intro H. apply NF_app in H. exact (proj1 H). Qed.
Definition offR (F : fam) (h : N) : N := if isOdd F then (if h =? 1 then 1 else LpN (levF F) + 1) else 0.
Definition Kc (F : fam) (h : N) : Z :=
  (3 * Z.of_N (offR F h) - Z.of_N (baseF F) - Z.of_N h + 2 * Z.of_nat (levF F))%Z.
Lemma region_ok F h rr : famOK F -> rr < LpN (levF F) -> 1 <= rr ->
  (isOdd F = false -> h = 0) -> (isOdd F = true -> h = 0 \/ h = 1) ->
  hdF F (rr + offR F h) = h /\ rrF F (rr + offR F h) = rr /\ offF F (rr + offR F h) = Z.of_N (offR F h) /\
  rr + offR F h <= maxSN F.
Proof.
  intros HF Hr H1 He Ho. pose proof (LpN_pos (levF F)).
  unfold offF, hdF, rrF, offR. destruct (isOdd F) eqn:Eo.
  - destruct (Ho eq_refl) as [->| ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (rr + (LpN (levF F) + 1)) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN (levF F) + 1)) (LpN (levF F))); [lia|].
      destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
    + destruct (N.eqb_spec (rr + 1) 0); [lia|]. destruct (N.leb_spec (rr + 1) (LpN (levF F))); [|lia].
      destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
  - rewrite (He eq_refl). destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
Qed.
Lemma used_one_4 F s : famOK F -> s <= maxSN F -> 1 <= rrF F s -> rrF F s < LpN (levF F) ->
  rrF F (s - 1) = rrF F s - 1 -> hdF F (s - 1) = hdF F s -> 1 <= s ->
  fzl (blkN (levF F) (rrF F s)) = true -> lastP (blkN (levF F) (rrF F s)) <> pBp -> usedFN F s 1 = 4.
Proof.
  intros HF Hs H1 H2 E1 E2 Hs1 Hf Hl. unfold usedFN.
  rewrite (cells_fam F s HF Hs), (cells_fam F (s - 1) HF ltac:(lia)), E1, E2.
  pose proof (cost4_fzl (levF F) (rrF F s) ltac:(lia) Hf Hl). lia.
Qed.
End lin3r20_jumpc.
