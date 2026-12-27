(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d20_to_d39_inst
 d26_to_e65_const d28_to_d44_partial d40_to_r20_jumpc d42_to_e55_reent e16_to_e16_chk e17_to_e19_step r13_to_r13_tlaw r3_junc_to_macro s5_to_s6_dd
 s9_to_s10_phi.
From L3 Require lin3s4_aend.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r4_win.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3r3_win lin3r3_junc lin3r3_macro.
Fixpoint wfind (f k : nat) (Lc : list Sym) : option nat :=
  let ok := match cparse Lc with Some (Ds, T, _) => canonL Ds T T && (1 <=? k) | None => false end in
  if ok then Some k else
  match f with
  | O => None
  | S f' => match lwin Lc ZR with Some (Lc', _) => wfind f' (S k) Lc' | None => None end
  end.
Definition wres (Ld : list nat) (T : tailT) (W : list Sym) : option (nat * list nat * tailT * nat * N) :=
  let Lc0 := flat (enc Ld) ++ tc T ++ W in
  match wfind KMAX 0 Lc0 with
  | None => None
  | Some K =>
    match lwinK K ZR Lc0 with
    | None => None
    | Some (Lc, k) =>
      match cparse Lc with
      | None => None
      | Some (Ld', T', z) =>
        if syml_eqb (flat (enc Ld') ++ tc T' ++ repeat S0 z) Lc && canonL Ld' T' T'
        then Some (K, Ld', T', z, k) else None
      end
    end
  end.
Theorem wres_sound U Ld T W K Ld' T' z k l0 n r :
  Forall (fun x => x <= 1) U -> wres Ld T W = Some (K, Ld', T', z, k) ->
  LBw (cfgR l0 n (enc (2 :: U ++ Ld)) (tc T *> W *> [S0]^^(K * ZR) *> r))
      (cfgR l0 (3 * K + n) (enc (2 :: U ++ Ld')) (tc T' *> [S0]^^z *> r)) k.
Proof.
  intros HU H. unfold wres in H.
  destruct (wfind KMAX 0 (flat (enc Ld) ++ tc T ++ W)) as [K0|]; [|discriminate].
  destruct (lwinK K0 ZR (flat (enc Ld) ++ tc T ++ W)) as [[Lc k0]|] eqn:HK; [|discriminate].
  destruct (cparse Lc) as [[[Ld0 T0] z0]|]; [|discriminate].
  destruct (syml_eqb (flat (enc Ld0) ++ tc T0 ++ repeat S0 z0) Lc && canonL Ld0 T0 T0) eqn:Hc; [|discriminate].
  injection H as <- <- <- <- <-. apply andb_prop in Hc as [Hc _]. apply syml_eqb_eq in Hc.
  pose proof (win_rounds U K0 ZR _ _ _ l0 n r HU HK) as W0.
  rewrite <- Hc in W0. rewrite <- !app_assoc in W0.
  change (2 :: U ++ Ld) with ((2 :: U) ++ Ld). change (2 :: U ++ Ld0) with ((2 :: U) ++ Ld0).
  rewrite !enc_app, !cfgR_cells_l. rewrite <- !repeat_lpow0, <- !Str_app_assoc.
  rewrite <- !app_assoc. exact W0.
Qed.
Fixpoint wtry (cnt : nat) (Ds : list nat) (L : nat) (T : tailT) (W : list Sym)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := length Ds - L in
    let U := firstn a Ds in
    let Ld := skipn a Ds in
    let next := if L <? length Ds then wtry c Ds (L + 2) T W else None in
    if forallb (fun x => x <=? 1) U then
      match wres Ld T W with Some x => Some (U, Ld, x) | None => next end
    else next
  end.
Lemma wtry_spec cnt : forall Ds L T W U Ld x, wtry cnt Ds L T W = Some (U, Ld, x) ->
  Ds = U ++ Ld /\ Forall (fun d => d <= 1) U /\ wres Ld T W = Some x.
Proof.
  induction cnt as [|c IH]; intros Ds L T W U Ld x H; cbn [wtry] in H; [discriminate|].
  destruct (forallb (fun x => x <=? 1) (firstn (length Ds - L) Ds)) eqn:Hf.
  - destruct (wres (skipn (length Ds - L) Ds) T W) eqn:Hj.
    + injection H as <- <- <-. split; [symmetry; apply firstn_skipn|]. split; [|exact Hj].
      apply Forall_forall. intros d Hd. rewrite forallb_forall in Hf. apply Nat.leb_le, Hf, Hd.
    + destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ H).
  - destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ H).
Qed.
Definition WROOM : N := 64.
Definition WRUNS : nat := 24.
Fixpoint wordW (cnt : nat) (R : list run) : option (list run) :=
  match R with
  | [] => Some []
  | (S0, z) :: R' => if (WROOM <=? z)%N then Some [] else
                     match cnt with O => None | S c => option_map (cons (S0, z)) (wordW c R') end
  | x :: R' => match cnt with O => None | S c => option_map (cons x) (wordW c R') end
  end.
Definition wguard (W : list run) (Dg : list nat) (T : tailT) : bool :=
  match W with
  | [] => match decodeW Dg T with None => true | Some _ => false end
  | _ => true
  end.
Definition try_win (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | None => None
    | Some (n, L0) =>
      match parse7 RR with
      | None => None
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | None => None
        | Some R' =>
          match Dg with
          | 2 :: Ds =>
            match wordW WRUNS R' with
            | None => None
            | Some W =>
              if wguard W Dg T then
              match strip W R' with
              | None => None
              | Some R'' =>
                match wtry JTRIES Ds 7 T (rcells W) with
                | None => None
                | Some (U, Ld, (K, Ld', T', z, k)) =>
                  match rest_take R'' (N.of_nat (K * ZR)) with
                  | None => None
                  | Some R3 => Some (lm_out L0 (n + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
                  end
                end
              end
              else None
            end
          | _ => None
          end
        end
      end
    end
  | _ => None
  end.
Theorem try_win_sound : MSound try_win.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. destruct q; try discriminate. destruct s; try discriminate.
  cbn [try_win] in H.
  destruct (left_split LL) as [[n L0]|] eqn:HL; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:HS; [|discriminate].
  destruct Dg as [|[|[|[|d]]] Ds]; try discriminate.
  destruct (wordW WRUNS R') as [W|]; [|discriminate].
  destruct (wguard W _ T); [|discriminate].
  destruct (strip W R') as [R''|] eqn:HW; [|discriminate].
  destruct (wtry JTRIES Ds 7 T (rcells W)) as [[[U Ld] [[[[K Ld'] T'] z] k0]]|] eqn:HJ; [|discriminate].
  destruct (rest_take R'' (N.of_nat (K * ZR))) as [R3|] eqn:HR; [|discriminate].
  injection H as <- <-.
  apply wtry_spec in HJ as (-> & HU & Hj).
  pose proof (lm_in _ _ _ _ _ _ _ HL HS) as E0.
  match goal with |- LB (denote ?x) _ _ =>
    assert (E1 : denote x = cfgR (den L0 0inf) (N.to_nat n) (enc (2 :: U ++ Ld)) (tc T *> den R' 0inf)) by exact E0;
    rewrite E1 end.
  unfold LB. rewrite lm_out_den.
  rewrite (strip_spec _ _ _ HW), den_app, (den_rcells W), (rest_take_spec _ _ _ HR), pushn_den.
  rewrite !Nat2N.id.
  match goal with |- context [N.to_nat (n + N.of_nat ?x)] => replace (N.to_nat (n + N.of_nat x)) with (3 * K + N.to_nat n) by lia end.
  pose proof (wres_sound U Ld T (rcells W) K Ld' T' z k0 (den L0 0inf) (N.to_nat n) (den R3 0inf) HU Hj) as J.
  destruct J as [t [Ht Hm]]. exists t. split; [exact Ht|exact Hm].
Qed.
End lin3r4_win.

Module lin3s9_tok.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc lin3s7_blk lin3s9_fresh.
Local Open Scope N_scope.
Lemma tok_fresh q : 6 + 3 * (2 * LpN q - 2) + 2 = N.shiftl 1 (N.of_nat (2 * q + 3)).
Proof. rewrite shiftl_LpN. pose proof (LpN_pos q). lia. Qed.
Definition tokT (q : nat) (s n : N) : N :=
  if ((n =? 2) && (s =? 2 * lin3e0_fastphi.LpF q - 2))%bool then N.shiftl 1 (N.of_nat (2 * q + 3)) else 6 + 3 * s + n.
Lemma tokT_eq q s n : tokT q s n = 6 + 3 * s + n.
Proof.
  unfold tokT. destruct (N.eqb_spec n 2); destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)); cbn [andb];
    try reflexivity.
  subst. rewrite lin3e0_fastphi.LpF_eq. rewrite <- tok_fresh. reflexivity.
Qed.
End lin3s9_tok.

Module lin3s9_flev.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc lin3s9_fresh.
Local Open Scope N_scope.
Definition cF (q p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))) then 4 else 0.
Theorem flevel6_fast q T s G p : (T = tE \/ T = t1) -> findp 64 1 q = Some p ->
  lin3s6_fdesc.flevel6 q T s G =
  (let b := lin3s5_vdesc.usedWQ (FO q T) s s + cF q p in if b <=? G then Some b else None).
Proof.
  intros HT Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold lin3s6_fdesc.flevel6.
  destruct (round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & ER). rewrite ER, usedEnd0.
  assert (Eq1 : (q - 1)%nat = ((q - 1 - p) + p)%nat) by lia.
  pose proof (blk_top (q - 1 - p) p 2 ltac:(lia)) as EC. rewrite <- Eq1 in EC.
  rewrite EC, rnd_top_end. unfold cF.
  destruct (snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p)))))); cbv zeta;
    [replace (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat 0 + N.of_nat 4) with (lin3s5_vdesc.usedWQ (FO q T) s s + 4) by lia
    |replace (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat 0 + N.of_nat 0) with (lin3s5_vdesc.usedWQ (FO q T) s s + 0) by lia];
    reflexivity.
Qed.
Definition try_fdesc13 (c : rcfg) : option (rcfg * N) :=
  match lin3s9_fdb.try_fdescB c with Some r => Some r | None => try_fdesc c end.
Theorem try_fdesc13_sound c c' k : try_fdesc13 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold try_fdesc13. destruct (lin3s9_fdb.try_fdescB c) as [r|] eqn:E.
  - intro H. injection H as H. subst r. exact (lin3s9_fdb.try_fdescB_sound c c' k E).
  - apply try_fdesc_sound.
Qed.
End lin3s9_flev.

Module lin3s10_core.
Import lin3t_round lin3k_phi lin3b1_jump lin3s10_phi lin3r_round.
Definition usedWQC (Fm : fam) (s k : N) : N :=
  (3 * k + N.of_nat (lin3s5_absorb.cellsQ (phiFNC Fm (s - k))) - N.of_nat (lin3s5_absorb.cellsQ (phiFNC Fm s)))%N.
Lemma usedWQC_eq Fm s k : usedWQC Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. unfold usedWQC, lin3s5_vdesc.usedWQ. rewrite !phiFNC_eq. reflexivity. Qed.
Definition canonFC (X : list lin3r_round.rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match lin3e0_sim7.decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          rts_eqb X (enc (fst (phiFNC Fm sm))) && tail_eqb T (snd (phiFNC Fm sm)))%bool
      then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
Lemma canonFC_eq X T : canonFC X T = lin3m3_chain.canonF X T.
Proof.
  unfold canonFC, lin3m3_chain.canonF. destruct (lin3m3_child.rt2dg X 0); [|reflexivity].
  destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. rewrite phiFNC_eq. reflexivity.
Qed.
Fixpoint itlC (fuel : nat) (X : list lin3r_round.rt) (T : tailT) (G : N) (k u : nat) {struct fuel}
  : list lin3r_round.rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if (N.of_nat (u + c) <=? G)%N then
        match (if ((k <? 4) || (k mod 32 =? 0))%bool then canonFC Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itlC f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itlC_eq fuel : forall X T G k u, itlC fuel X T G k u = lin3s4_iter.itl fuel X T G k u.
Proof.
  induction fuel as [|f IH]; intros X T G k u; [reflexivity|]. cbn [itlC lin3s4_iter.itl].
  destruct (roundT X T) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.of_nat (u + c) <=? G)%N; [|reflexivity].
  destruct ((k <? 4) || (k mod 32 =? 0))%bool; [rewrite canonFC_eq|];
    [destruct (lin3m3_chain.canonF Y T'); [reflexivity|apply IH]|apply IH].
Qed.
Definition WOvC (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkS Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvC_eq Pb : WOvC Pb = lin3m3_ovf.WOvN Pb.
Proof. unfold WOvC, lin3m3_ovf.WOvN. rewrite blkS_fast. reflexivity. Qed.
Definition cellsFNC (Fm : fam) (s : N) : nat := (rl (enc (fst (phiFNC Fm s))) + tlen (snd (phiFNC Fm s)))%nat.
Lemma cellsFNC_eq Fm s : cellsFNC Fm s = cellsFN Fm s.
Proof. unfold cellsFNC, cellsFN. rewrite phiFNC_eq, lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Definition usedFNC (Fm : fam) (s k : N) : N := (3 * k + N.of_nat (cellsFNC Fm (s - k)) - N.of_nat (cellsFNC Fm s))%N.
Lemma usedFNC_eq Fm s k : usedFNC Fm s k = usedFN Fm s k.
Proof. unfold usedFNC, usedFN. rewrite !cellsFNC_eq. reflexivity. Qed.
Definition cOvNC (Pb : nat) : nat := match roundT (enc (phiENC Pb 0)) tE with Some (_, _, c) => c | None => 0%nat end.
Lemma cOvNC_eq Pb : cOvNC Pb = lin3m3_ovf.cOvN Pb.
Proof. unfold cOvNC, lin3m3_ovf.cOvN. rewrite phiENC_eq. reflexivity. Qed.
Definition usedOvC (Pb : nat) (rho : N) : N := (usedFNC (FE Pb tE) rho rho + N.of_nat (cOvNC Pb))%N.
Lemma usedOvC_eq Pb rho : usedOvC Pb rho = lin3m3_ovf.usedOv Pb rho.
Proof. unfold usedOvC, lin3m3_ovf.usedOv. rewrite usedFNC_eq, cOvNC_eq. reflexivity. Qed.
End lin3s10_core.

Module lin3s3_contact.
Import lin3t_round lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3c3_marker lin3e0_sim7.
Definition try_contact (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, g) :: (S1, m) :: (S0, H) :: Rt) =>
          if (N.eqb m 6 && N.leb g 8)%bool then
            match mcontact (enc Dg) T (N.to_nat g) with
            | Some (Y, T', cc) =>
              if (N.of_nat cc <=? H)%N then Some (lm_out L0 (n + 3) Y T' (pushn S0 (H - N.of_nat cc) Rt), 0%N)
              else None
            | None => None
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
Theorem try_contact_sound c c' k : try_contact c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] sy] RR]. destruct q, sy; cbn [try_contact]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  destruct R' as [|[[] g] [|[[] m] [|[[] H] Rt]]]; try discriminate.
  destruct (N.eqb m 6 && N.leb g 8)%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [Em _]. apply N.eqb_eq in Em. subst m.
  destruct (mcontact (enc Dg) T (N.to_nat g)) as [[[Y T'] cc]|] eqn:EM; [|discriminate].
  destruct (N.leb_spec (N.of_nat cc) H) as [Hc|]; [|discriminate].
  intro Hs. apply Some_pair_inj in Hs. destruct Hs as [<- <-].
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). rewrite lm_out_den, pushn_den. cbn [den].
  pose proof (mcontact_sound (enc Dg) T (N.to_nat g) Y T' cc (den L0 0inf) (N.to_nat n)
                ([S0]^^(N.to_nat (H - N.of_nat cc)) *> den Rt 0inf) EM) as R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|].
  replace (N.to_nat 6) with 6 by reflexivity. change ([S1]^^6) with mk6.
  replace (N.to_nat H) with (cc + N.to_nat (H - N.of_nat cc)) by lia. rewrite <- app_lpow_add.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia. exact Ht.
Qed.
End lin3s3_contact.

Module lin3s6_guard.
Import lin3s4_sim.
Local Open Scope nat_scope.
Definition try_iterV := lin3s4_guard.guardedW lin3s4_iter.try_iter.
Theorem try_iterV_sound : MSound try_iterV.
Proof. exact (lin3s4_guard.guardedW_sound _ lin3s4_iter.try_iter_sound). Qed.
End lin3s6_guard.

Module lin3s9_child.
Import lin3t_round lin3k_phi lin3b1_jump lin3d25_window lin3d31_child lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3m3_child lin3s5_child
 lin3s7_cells lin3s7_child lin3s8_bor.
Local Open Scope N_scope.
Fixpoint gU (k m : nat) (acc : list N) : list N :=
  match k with O => acc | S k' => gU k' (S m) ((N.shiftl 1 (N.of_nat (2 * S m + 3)) - 2) :: acc) end.
Definition gapsC (q : nat) : list N := gU q 0 [].
Lemma gU_eq k : forall m, gU k m (gapsN m) = gapsN (m + k).
Proof.
  induction k as [|k IH]; intro m; cbn [gU]; [rewrite Nat.add_0_r; reflexivity|].
  replace (m + S k)%nat with (S m + k)%nat by lia. rewrite <- IH. f_equal.
  unfold gapsN. rewrite seq_S, rev_app_distr. cbn [rev app map].
  rewrite lin3s9_fresh.shiftl_LpN. replace (1 + m)%nat with (S m) by lia. f_equal. lia.
Qed.
Lemma gapsC_eq q : gapsC q = gapsN q.
Proof. unfold gapsC. exact (gU_eq q 0). Qed.
Fixpoint chainF8A (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) (acc : N) {struct Hs}
  : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match fastOf8 P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      chainF8A fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' (acc + 3 * k1)
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in chainF8A fu fc P2 s2 G' (anaS P2 s2) Hs' (acc + stepIncN st)
      | None => None
      end
    end
  | [] =>
    match finalStep fu fc P s G with
    | Some (fin, r) => Some (r, acc + stepIncN fin)
    | None => None
    end
  end.
Lemma chainF8A_eq fu fc Hs : forall P s G f acc,
  chainF8A fu fc P s G f Hs acc =
  match chainF8 fu fc P s G f Hs with Some (r, i) => Some (r, acc + i) | None => None end.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f acc; cbn [chainF8A chainF8].
  - destruct (finalStep fu fc P s G) as [[fin r]|]; reflexivity.
  - destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|].
    + rewrite IH. destruct (chainF8 fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs) as [[r i]|];
        [f_equal; f_equal; lia | reflexivity].
    + destruct (slowStep fu fc P s G H) as [[st G']|]; [|reflexivity].
      destruct st as [[[[k1 gc] k2] P2] s2]. rewrite IH.
      destruct (chainF8 fu fc P2 s2 G' (anaS P2 s2) Hs) as [[r i]|]; [f_equal; f_equal; lia | reflexivity].
Qed.
Definition childRun9 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainF8A fu fc P0 s0 G0 (anaS P0 s0) (gapsC (P - 1) ++ [6%N]) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRun9_eq fs fu fc P rho gbc : childRun9 fs fu fc P rho gbc = childRun8 fs fu fc P rho gbc.
Proof.
  unfold childRun9, childRun8. destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|]; [|reflexivity].
  rewrite chainF8A_eq, gapsC_eq, <- gapsF_eq.
  destruct (chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsF (P - 1) ++ [6%N])) as [[[[P' s'] uf] i]|]; [|reflexivity].
  rewrite N.add_0_l. reflexivity.
Qed.
Local Close Scope N_scope.
Definition try_child10F (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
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
              match childRun9 fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (UoN (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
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
Lemma try_child10F_eq fs fu fc c : try_child10F fs fu fc c = lin3s6_kd.try_child9F fs fu fc c.
Proof.
  unfold try_child10F, lin3s6_kd.try_child9F. destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] gbc] R1]|]; try reflexivity.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRun9_eq. reflexivity.
Qed.
Definition try_child10 (c : rcfg) : option (rcfg * N) := try_child10F lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC c.
Theorem try_child10_sound c c' k : try_child10 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. unfold try_child10. rewrite try_child10F_eq. exact (lin3s6_kd.try_child9F_sound _ _ _ c c' k). Qed.
End lin3s9_child.

Module lin3s10_lm.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_phi lin3s10_core.
Record lmv := LMV {
  vn : N; vL0 : list run; vDg : list nat; vT : tailT; vR : list run;
  vX : list rt;
  vdec : option (fam * N);
  vphi : option (list nat * tailT);
  vP : nat;
  vmem : bool }.
Definition phiOpt (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNC Fm s) else None
  | None => None
  end.
Definition phiv (o : option (list nat * tailT)) (Fm : fam) (s : N) : list nat * tailT :=
  match o with Some ps => ps | None => phiFNC Fm s end.
Lemma phiv_eq Fm s : phiv (phiOpt (Some (Fm, s))) Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof. unfold phiv, phiOpt. destruct (_ && _)%bool; apply phiFNC_eq. Qed.
Definition mkv (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeW Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOpt dec) P (lin3s9_uo.memOKQ P Dg).
Definition mklmv (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmv_inv c v : mklmv c = Some v -> exists LL RR n L0 Dg T R',
  c = (C, LL, S1, RR) /\ left_split LL = Some (n, L0) /\ parse7 RR = Some (Dg, T) /\
  strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR = Some R' /\ v = mkv n L0 Dg T R'.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmv]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|] eqn:E2; [|discriminate].
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. do 7 eexists. repeat split; eassumption || reflexivity.
Qed.
Theorem mklmv_den c v : mklmv c = Some v ->
  denote c = cfgR (den (vL0 v) 0inf) (N.to_nat (vn v)) (vX v) (tc (vT v) *> den (vR v) 0inf) /\
  denote (lm_out (vL0 v) (vn v) (vX v) (vT v) (vR v)) = denote c.
Proof.
  intro H. destruct (mklmv_inv _ _ H) as (LL & RR & n & L0 & Dg & T & R' & -> & E1 & E2 & E3 & ->).
  cbn [mkv vL0 vn vX vT vR]. pose proof (lm_in LL RR n L0 (enc Dg) T R' E1 E3) as E. split; [exact E|].
  rewrite lm_out_den, E. reflexivity.
Qed.
Ltac lmopen H :=
  let LL := fresh "LL" in let RR := fresh "RR" in let n := fresh "n" in let L0 := fresh "L0" in
  let Dg := fresh "Dg" in let T := fresh "T" in let R' := fresh "R'" in
  let E1 := fresh "E1" in let E2 := fresh "E2" in let E3 := fresh "E3" in
  destruct (mklmv_inv _ _ H) as (LL & RR & n & L0 & Dg & T & R' & -> & E1 & E2 & E3 & ->); clear H.
Ltac lmred := cbv beta iota zeta delta [mkv vn vL0 vDg vT vR vX vdec vphi vP vmem].
Ltac lmrw := repeat match goal with
  | E : left_split _ = _ |- _ => rewrite E; lmred
  | E : parse7 _ = _ |- _ => rewrite E; lmred
  | E : strip _ _ = _ |- _ => rewrite E; lmred
  end.
Ltac lmfast := rewrite ?lin3s9_uo.memOKQ_eq, ?lin3s9_uo.UoQ_eq, ?lin3e0_fastphi.LpF_eq, ?phiONC_eq, ?phiENC_eq,
  ?phiFNC_eq.
Definition try_vdesc_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | [] =>
    match vdec v with
    | Some (FVO P1, s0) =>
      if ((2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
          tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool
      then
        let K := lin3s3_vdesc.vKN lin3s3_vdesc.vfin (P1 - 2) ++ [2%N; (6 + 3 * s0 + vn v)%N] in
        Some (lm_out (lin3s3_ret.stackN K ++ vL0 v) 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], (s0 + 1)%N)
      else None
    | _ => None
    end
  | _ => None
  end.
Lemma try_vdesc_v_eq c v : mklmv c = Some v -> try_vdesc_v v c = lin3s3_vdesc.try_vdesc c.
Proof.
  intro H. lmopen H. unfold try_vdesc_v, lin3s3_vdesc.try_vdesc. lmred. lmrw.
  destruct R' as [|r R']; [|reflexivity].
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq, lin3e0_fastphi.maxSNW_eq. reflexivity.
Qed.
Lemma phiON_W2 P s : lin3e1b_fastphi2.phiONW2 P s = phiON P s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P t1) s) as E.
  cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. congruence.
Qed.
Definition try_child10F_v (fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match lin3s9_child.childRun9 fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (phiONC P' s')) t1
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
  end.
Lemma try_child10F_v_eq fs fu fc c v : mklmv c = Some v -> try_child10F_v fs fu fc v c = lin3s9_child.try_child10F fs fu fc c.
Proof.
  intro H. lmopen H. unfold try_child10F_v, lin3s9_child.try_child10F. lmred. lmrw.
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. lmfast.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct R' as [|[[] gbc] R1]; try reflexivity.
  rewrite WOvC_eq. destruct (strip (rle_cells (lin3m3_ovf.WOvN P)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  destruct (lin3s9_child.childRun9 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; try reflexivity.
  rewrite phiONC_eq, phiON_W2. reflexivity.
Qed.
Definition try_bcovf_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        N.ltb rho (lin3e0_fastphi.LpF Pb))%bool then
    match lin3m3_ovf.blankfix (Some (vR v)) (usedOvC Pb rho) with
    | Some ((S0, G0) :: Rt) =>
      let u := usedOvC Pb rho in
      if (u <=? G0)%N then
        Some ((C, vL0 v, S1, (S0, 5 + 3 * rho + vn v)%N :: rle_cells (WOvC Pb) ++ pushn S0 (G0 - u) Rt), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma try_bcovf_v_eq c v : mklmv c = Some v -> try_bcovf_v v c = lin3m3_ovf.try_bcovf c.
Proof.
  intro H. lmopen H. unfold try_bcovf_v, lin3m3_ovf.try_bcovf. lmred. lmrw.
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. rewrite WOvC_eq, !usedOvC_eq. reflexivity.
Qed.
Definition wordShort_v (v : lmv) : bool := lin3s4_guard.rshort 64 (vR v).
Lemma wordShort_v_eq c v : mklmv c = Some v -> wordShort_v v = lin3s4_guard.wordShort c.
Proof. intro H. lmopen H. unfold wordShort_v, lin3s4_guard.wordShort. lmred. lmrw. reflexivity. Qed.
Definition death_quick_v (v : lmv) : bool :=
  match vR v with
  | (S0, G) :: _ => negb (Z.leb (Z.shiftl 1 (Z.of_nat (2 * vP v))) (Z.of_N G - lin3s9_uo.UoQ (vP v)))
  | _ => true
  end.
Lemma death_quick_v_eq c v : mklmv c = Some v -> death_quick_v v = lin3s6_death.death_quick c.
Proof. intro H. lmopen H. unfold death_quick_v, lin3s6_death.death_quick. lmred. lmrw. lmfast. reflexivity. Qed.
Definition try_deathK_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  let P := vP v in
  if (vmem v && tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt =>
    let y := (Z.of_N G - lin3s9_uo.UoQ P)%Z in
    let KdP := lin3s6_kd.KdC P in
    if Z.leb KdP y then Some ((C, vL0 v, S1, lin3m2_rcfg.deathRuns y KdP (vn v) P Rt), 0%N) else None
  | _ => None
  end
  else None.
Lemma try_deathK_v_eq c v : mklmv c = Some v -> try_deathK_v v c = lin3s6_kd.try_deathK c.
Proof. intro H. lmopen H. unfold try_deathK_v, lin3s6_kd.try_deathK. lmred. lmrw. lmfast. reflexivity. Qed.
Definition try_death3_v (v : lmv) (c : rcfg) : option (rcfg * N) := if death_quick_v v then None else try_deathK_v v c.
Lemma try_death3_v_eq c v : mklmv c = Some v -> try_death3_v v c = lin3s6_kd.try_death3 c.
Proof.
  intro H. unfold try_death3_v, lin3s6_kd.try_death3. rewrite (death_quick_v_eq c v H), (try_deathK_v_eq c v H).
  reflexivity.
Qed.
Definition try_aend4_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match lin3d32_dd.aendChk P ((Z.of_N G - lin3s9_uo.UoQ P) + lin3m2_rcfg.c1F P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (lm_out (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Lemma try_aend4_v_eq c v : mklmv c = Some v -> try_aend4_v v c = lin3s4_aend.try_aend4 c.
Proof.
  intro H. lmopen H. unfold try_aend4_v, lin3s4_aend.try_aend4. lmred. lmrw. lmfast.
  reflexivity.
Qed.
Definition try_train_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let '(T', U, Cc, W) := lin3s2_train.konst P in
      let '(e', acc, R') := lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt [] in
      match acc with
      | [] => None
      | _ => Some (lm_out (lin3s2_train.stkR acc (vL0 v)) 2 (vX v) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
      end
    | _ => None
    end
    else None
  else None.
Lemma try_train_v_eq c v : mklmv c = Some v -> try_train_v v c = lin3s2_train.try_train c.
Proof.
  intro H. lmopen H. unfold try_train_v, lin3s2_train.try_train. lmred. lmrw. lmfast.
  reflexivity.
Qed.
Definition try_fdescB_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | [] =>
    match vdec v with
    | Some (FO q0 Tq, s0) =>
      if ((2 <=? q0)%nat && (s0 <=? 2 * lin3e0_fastphi.LpF q0)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q0 Tq) s0)))%bool then
        Some (lm_out (lin3s3_ret.stackN (lin3s9_fdb.dtrainN q0 ++ [2%N; (6 + 3 * s0 + vn v)%N]) ++ vL0 v) 2%N
                (enc (lin3s3_fdesc.phiOF 1 8%N)) (vT v) [], 0%N)
      else None
    | _ => None
    end
  | _ => None
  end
  else None.
Lemma try_fdescB_v_eq c v : mklmv c = Some v -> try_fdescB_v v c = lin3s9_fdb.try_fdescB c.
Proof.
  intro H. lmopen H. unfold try_fdescB_v, lin3s9_fdb.try_fdescB. lmred. lmrw.
  destruct (_ || _)%bool; [|reflexivity].
  destruct R' as [|r R']; [|reflexivity].
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. reflexivity.
Qed.
Definition try_contact_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, g) :: (S1, m) :: (S0, H) :: Rt =>
    if (N.eqb m 6 && N.leb g 8)%bool then
      match lin3c3_marker.mcontact (vX v) (vT v) (N.to_nat g) with
      | Some (Y, T', cc) =>
        if (N.of_nat cc <=? H)%N then Some (lm_out (vL0 v) (vn v + 3) Y T' (pushn S0 (H - N.of_nat cc) Rt), 0%N)
        else None
      | None => None
      end
    else None
  | _ => None
  end.
Lemma try_contact_v_eq c v : mklmv c = Some v -> try_contact_v v c = lin3s3_contact.try_contact c.
Proof. intro H. lmopen H. unfold try_contact_v, lin3s3_contact.try_contact. lmred. lmrw. reflexivity. Qed.
Definition try_iter_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match itlC lin3s4_iter.maxIter (vX v) (vT v) G 0 0 with
    | (Z, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Lemma try_iter_v_eq c v : mklmv c = Some v -> try_iter_v v c = lin3s4_iter.try_iter c.
Proof. intro H. lmopen H. unfold try_iter_v, lin3s4_iter.try_iter. lmred. lmrw. destruct R' as [|[[] G] Rt]; rewrite ?itlC_eq; reflexivity. Qed.
Definition try_iterV_v (v : lmv) (c : rcfg) : option (rcfg * N) := if wordShort_v v then try_iter_v v c else None.
Lemma try_iterV_v_eq c v : mklmv c = Some v -> try_iterV_v v c = lin3s6_guard.try_iterV c.
Proof.
  intro H. unfold try_iterV_v, lin3s6_guard.try_iterV, lin3s4_guard.guardedW.
  rewrite (wordShort_v_eq c v H), (try_iter_v_eq c v H). reflexivity.
Qed.
Definition try_jump9_v (v : lmv) : option (rcfg * N) :=
  if room_ok (vR v) then
  match vdec v with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? lin3e0_fastphi.maxSNW Fm)%N then
      let PS := phiv (vphi v) Fm s in
      if list_nat_eqb (vDg v) (fst PS) then if tail_eqb (vT v) (snd PS) then
        match lin3e1b_sim8.choose8 Fm s (cellsP PS) (vR v) with
        | Some (k, PSk, u) =>
          if (k <=? s)%N then
            match rest_take (vR v) u with
            | Some R2 => Some (lm_out (vL0 v) (vn v + 3 * k) (enc (fst PSk)) (snd PSk) R2, k)
            | None => None
            end
          else None
        | None => None
        end
      else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump9_v_eq n L0 Dg T R' X : try_jump9_v (mkv n L0 Dg T R') = lin3e1b_sim9.try_jump9 n L0 Dg X T R'.
Proof.
  unfold try_jump9_v, lin3e1b_sim9.try_jump9. lmred. destruct (room_ok R'); [|reflexivity].
  destruct (decodeW Dg T) as [[Fm s]|]; [|reflexivity]. rewrite phiv_eq.
  destruct (0 <? s)%N; [|reflexivity]. destruct (famOKb Fm); [|reflexivity].
  destruct (s <=? lin3e0_fastphi.maxSNW Fm)%N; [|reflexivity].
  destruct (list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 Fm s))); [|reflexivity].
  destruct (tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm s))); [|reflexivity].
  reflexivity.
Qed.
Definition at_lm9_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_jump9_v v with
  | Some r => Some r
  | None => match try_round (vn v) (vL0 v) (vX v) (vT v) (vR v) with
            | Some r => Some r
            | None => lin3e1b_sim8.try_sweep (vn v) (vL0 v) (vX v) (vT v) (vR v)
            end
  end.
Lemma at_lm9_v_eq c v : mklmv c = Some v -> at_lm9_v v c = lin3e1b_sim9.at_lm9 c.
Proof.
  intro H. lmopen H. unfold at_lm9_v, lin3e1b_sim9.at_lm9. rewrite (try_jump9_v_eq n L0 Dg T R' (enc Dg)). lmred. lmrw.
  reflexivity.
Qed.
Definition move9_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match at_lm9_v v c with
  | Some r => Some r
  | None =>
    match lin3b2_walk.walk_move c with
    | Some r => Some r
    | None => if lin3b2_shift.is_wc c then macro c else
              match lin3b2_shift.shift c with Some r => Some r | None => macro c end
    end
  end.
Lemma move9_v_eq c v : mklmv c = Some v -> move9_v v c = lin3e1b_sim9.move9 c.
Proof. intro H. unfold move9_v, lin3e1b_sim9.move9. rewrite (at_lm9_v_eq c v H). reflexivity. Qed.
Definition resumeGuard_v (v : lmv) : bool :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    (tail_eqb (vT v) tE && Nat.leb 3 Pb && negb (list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho))))%bool
  | _ => false
  end.
Definition try_ddj_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if tail_eqb (vT v) t1 then
  match vR v with
  | (S0, g) :: (S1, a) :: (S0, b) :: (S1, d) :: (S0, H) :: Rt =>
    if (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool then
      match lin3d28_dd.ddcontact (vX v) with
      | Some Y => Some (lm_out (vL0 v) (vn v + 3) Y tE (pushn S0 (H - 4) Rt), 0%N)
      | None => None
      end
    else None
  | _ => None
  end
  else None.
Lemma try_ddj_v_eq c v : mklmv c = Some v -> try_ddj_v v c = lin3s6_dd.try_ddj c.
Proof.
  intro H. lmopen H. unfold try_ddj_v, lin3s6_dd.try_ddj. lmred. lmrw.
  destruct (tail_eqb T t1); [|reflexivity]. reflexivity.
Qed.
Definition try_junc_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r3_macro.findW (lin3r3_macro.jtab (vT v)) (vR v) with
    | Some (W, Te, R'') =>
      match lin3r3_macro.jtry lin3r3_macro.JTRIES Ds 7 (vT v) (lin3r3_macro.rcells W) Te with
      | Some (U, _, (K, Ld', T', z, k)) =>
        match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
        | Some R3 => Some (lm_out (vL0 v) (vn v + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_junc_v_eq c v : mklmv c = Some v -> try_junc_v v c = lin3r3_macro.try_junc c.
Proof. intro H. lmopen H. unfold try_junc_v, lin3r3_macro.try_junc. lmred. lmrw. reflexivity. Qed.
End lin3s10_lm.

Module lin3s11_frame.
Import Individual62 lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3s10_lm lin3s11_tape List Arith Lia NArith Bool
 ListNotations.
Definition smac := scfg -> option (scfg * N).
Definition SMSound (f : smac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sden c) (sden c') k.
Lemma strip_app A : forall RR R' X, strip A RR = Some R' -> strip A (RR ++ X) = Some (R' ++ X).
Proof.
  induction A as [|[b n] A IH]; intros RR R' X H; cbn in H |- *.
  - injection H as <-. reflexivity.
  - destruct RR as [|[b' n'] RR]; [discriminate|]. cbn [app].
    destruct (sym_eqb b b' && N.eqb n n')%bool; [|discriminate]. apply IH, H.
Qed.
Lemma pushn_app b n R X : R <> [] -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof.
  intro HR. destruct n as [|p]; [reflexivity|]. destruct R as [|[b' k] R]; [congruence|].
  cbn [app pushn]. destruct (sym_eqb b b'); reflexivity.
Qed.
Lemma parse_go7_app n : forall RR acc Dg T R2 X, (length RR <= n)%nat -> parse_go7 RR acc = Some (Dg, T, R2) ->
  (2 <= length R2)%nat -> parse_go7 (RR ++ X) acc = Some (Dg, T, R2 ++ X).
Proof.
  induction n as [|n IH]; intros RR acc Dg T R2 X Hl H H2.
  - destruct RR; [|cbn in Hl; lia]. cbn in H. injection H as _ _ <-. cbn in H2. lia.
  - destruct RR as [|[[] a] R1].
    + cbn in H. injection H as _ _ <-. cbn in H2. lia.
    + destruct R1 as [|[[] j] R2'].
      * cbn in H. injection H as _ _ <-. cbn in H2. lia.
      * cbn [app]. cbn [parse_go7] in H |- *. injection H as <- <- <-. reflexivity.
      * cbn [app]. cbn [parse_go7] in H |- *.
        destruct (a <=? dmax)%N; [|injection H as <- <- <-; reflexivity].
        destruct (j / 3 =? 0)%N.
        -- destruct (j =? 2)%N; [|discriminate].
           destruct (a =? 1)%N; [injection H as <- <- <-; reflexivity|].
           destruct (a =? 2)%N; [injection H as <- <- <-; reflexivity|discriminate].
        -- destruct (j / 3 <=? qmax)%N; [|discriminate].
           destruct (j mod 3 =? 0)%N.
           ++ apply IH; [cbn in Hl; lia | exact H | exact H2].
           ++ destruct (j mod 3 =? 1)%N; injection H as <- <- <-; reflexivity.
    + cbn [app]. cbn [parse_go7] in H |- *. injection H as <- <- <-. reflexivity.
Qed.
Definition parse7R (RR : list run) : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then parse_go7 ((S0, a - 1)%N :: R1) [] else None
  | _ => None
  end.
Lemma parse7_R RR : parse7 RR = match parse7R RR with Some (Dg, T, _) => Some (Dg, T) | None => None end.
Proof. destruct RR as [|[[] a] R1]; try reflexivity. cbn. destruct (1 <=? a)%N; reflexivity. Qed.
Lemma parse7R_app RR Dg T R2 X : parse7R RR = Some (Dg, T, R2) -> (2 <= length R2)%nat ->
  parse7R (RR ++ X) = Some (Dg, T, R2 ++ X).
Proof.
  destruct RR as [|[[] a] R1]; try discriminate. cbn [parse7R app].
  destruct (1 <=? a)%N; [|discriminate]. intros H H2.
  exact (parse_go7_app (length ((S0, (a - 1)%N) :: R1)) _ [] Dg T R2 X (le_n _) H H2 : parse_go7 ((S0, (a - 1)%N) :: R1 ++ X) [] = _).
Qed.
Definition mklmvS (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Definition vapp (v : lmv) (X : list run) : lmv :=
  LMV (vn v) (vL0 v) (vDg v) (vT v) (vR v ++ X) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Theorem mklmvS_spec c v : mklmvS c = Some v -> mklmv c = Some v /\ forall X, mklmv (appR c X) = Some (vapp v X).
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmvS]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|] eqn:E2; try discriminate.
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. split.
  - cbn [mklmv]. rewrite E1, parse7_R, E2, E3. reflexivity.
  - intro X. cbn [appR mklmv]. rewrite E1, parse7_R, (parse7R_app _ _ _ _ X E2) by (cbn; lia).
    rewrite (strip_app _ _ _ X E3). reflexivity.
Qed.
Lemma lm_out_app L0 n X T R2 Y : appR (lm_out L0 n X T R2) Y = lm_out L0 n X T (R2 ++ Y).
Proof. unfold lm_out. cbn [appR]. rewrite app_assoc. reflexivity. Qed.
Definition LocalV (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : Prop :=
  forall v c c2 c' k X, guard v = true -> g v c = Some (c', k) -> g (vapp v X) c2 = Some (appR c' X, k).
Definition liftV (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : smac :=
  fun sc => let '(c, Z) := sc in
    match mklmvS c with
    | Some v => if guard v then match g v c with Some (c', k) => Some ((c', Z), k) | None => None end else None
    | None => None
    end.
Theorem liftV_sound g guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> g v c = m c) ->
  LocalV g guard -> SMSound (liftV g guard).
Proof.
  intros Hm Heq Hl [c Z] [c' Z'] k. cbn [liftV].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (g v c) as [[c1 k1]|] eqn:Ev; [|discriminate].
  intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  pose proof (Hl v c (appR c (matI Z)) c1 k1 (matI Z) Eg Ev) as H1.
  rewrite (Heq _ _ (HX (matI Z))) in H1.
  exact (Hm _ _ _ H1).
Qed.
Definition ddjG (v : lmv) : bool := match vR v with _ :: _ :: _ :: _ :: _ :: _ :: _ => true | _ => false end.
Theorem ddj_local : LocalV try_ddj_v ddjG.
Proof.
  intros v c c2 c' k X Hg H. unfold ddjG in Hg. unfold try_ddj_v in H |- *. cbn [vapp vT vR vX vL0 vn].
  destruct (tail_eqb (vT v) t1); [|discriminate].
  destruct (vR v) as [|[[] g] [|[[] a] [|[[] b] [|[[] d] [|[[] Hh] [|r Rt]]]]]]; try discriminate.
  cbn [app]. destruct (_ && _)%bool; [|discriminate].
  destruct (lin3d28_dd.ddcontact (vX v)) as [Y|]; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Fixpoint rshortF (n : nat) (R : list run) : bool :=
  match n with
  | O => false
  | S n' => match R with
            | [] => false
            | (S0, g) :: R' => if (8 <? g)%N then true else rshortF n' R'
            | _ :: R' => rshortF n' R'
            end
  end.
Lemma rshortF_app n : forall R X, rshortF n R = true -> lin3s4_guard.rshort n (R ++ X) = true.
Proof.
  induction n as [|n IH]; intros R X H; [discriminate|].
  destruct R as [|[[] g] R]; cbn in H |- *; [discriminate| |apply IH, H].
  destruct (8 <? g)%N; [reflexivity|apply IH, H].
Qed.
Definition len2 (R : list run) : bool := match R with _ :: _ :: _ => true | _ => false end.
Definition iterG (v : lmv) : bool := (rshortF 64 (vR v) && len2 (vR v))%bool.
Lemma iterG_spec v : iterG v = true -> rshortF 64 (vR v) = true /\ len2 (vR v) = true.
Proof.
  unfold iterG. destruct (rshortF 64 (vR v)); [|discriminate]. destruct (len2 (vR v)); [|discriminate]. auto.
Qed.
Definition iterB (mi : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match lin3s10_core.itlC mi (vX v) (vT v) G 0 0 with
    | (Zz, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Zz T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Lemma iterB_local mi v c c2 c' k X : len2 (vR v) = true ->
  iterB mi v c = Some (c', k) -> iterB mi (vapp v X) c2 = Some (appR c' X, k).
Proof.
  intros Hg H. unfold len2 in Hg. unfold iterB in H |- *. cbn [vapp vR vX vT vL0 vn].
  destruct (vR v) as [|[[] G] [|r Rt]]; try discriminate.
  cbn [app]. destruct (lin3s10_core.itlC mi (vX v) (vT v) G 0 0) as [[[Zz T'] kk] u].
  destruct (Nat.leb 2 kk); [|discriminate].
  assert (E : c' = lm_out (vL0 v) (vn v + 3 * N.of_nat kk) Zz T' (pushn S0 (G - N.of_nat u) (r :: Rt)) /\ k = N.of_nat kk)
    by (injection H as E1 E2; split; symmetry; assumption).
  clear H. destruct E as [-> ->].
  rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Lemma ifSome {A : Type} (b : bool) (x : option A) y : (if b then x else None) = Some y -> x = Some y.
Proof. destruct b; [exact (fun h => h)|discriminate]. Qed.
Lemma iterV_eq v c : try_iterV_v v c = if lin3s4_guard.rshort 64 (vR v) then iterB lin3s4_iter.maxIter v c else None.
Proof. reflexivity. Qed.
Theorem iterV_local : LocalV try_iterV_v iterG.
Proof.
  intros v c c2 c' k X Hg H. destruct (iterG_spec v Hg) as [Hs Hl].
  rewrite iterV_eq in H |- *.
  pose proof (ifSome _ _ _ H) as H1. clear H.
  rewrite (rshortF_app _ _ X Hs : lin3s4_guard.rshort 64 (vR (vapp v X)) = true).
  exact (iterB_local _ v c c2 c' k X Hl H1).
Time Qed.
End lin3s11_frame.

Module lin3s12_aend.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d32_rho lin3d32_climb lin3d32_dd lin3s10_lm.
Local Open Scope Z_scope.
Fixpoint bdig (n : nat) (V : Z) : list nat :=
  match n with O => [] | S n' => bdig n' (Z.shiftr V 2) ++ [Z.to_nat (Z.land V 3)] end.
Lemma shiftr2 V : Z.shiftr V 2 = V / 4.
Proof. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma land3 V : Z.land V 3 = V mod 4.
Proof. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma digsZ_spec n : forall V acc,
  digsZ n V acc = if andb (0 <=? V) (V <? 4 ^ Z.of_nat n) then Some (bdig n V ++ acc) else None.
Proof.
  induction n as [|n IH]; intros V acc.
  - cbn [digsZ bdig app]. change (4 ^ Z.of_nat 0) with 1.
    destruct (Z.eqb_spec V 0) as [->|H]; [reflexivity|].
    destruct (Z.leb_spec 0 V); destruct (Z.ltb_spec V 1); cbn; try reflexivity; lia.
  - cbn [digsZ bdig]. rewrite IH. rewrite shiftr2, land3.
    pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n) ltac:(lia) ltac:(lia)) as Hp.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.div_mod V 4 ltac:(lia)) as Hd. pose proof (Z.mod_pos_bound V 4 ltac:(lia)) as Hm.
    set (q := V / 4) in *. set (r := V mod 4) in *. set (M := 4 ^ Z.of_nat n) in *.
    destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q M); destruct (Z.leb_spec 0 V);
      destruct (Z.ltb_spec V (4 * M)); cbn [andb];
      first [reflexivity | (rewrite <- app_assoc; reflexivity) | (exfalso; lia)].
Qed.
Lemma bdig_mod k : forall V, bdig k V = bdig k (V mod 4 ^ Z.of_nat k).
Proof.
  induction k as [|k IH]; intro V; [reflexivity|].
  cbn [bdig]. rewrite !shiftr2, !land3. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as Hp.
  rewrite Z.rem_mul_r by lia.
  set (X := (V / 4) mod 4 ^ Z.of_nat k).
  pose proof (Z.mod_pos_bound V 4 ltac:(lia)).
  replace ((V mod 4 + 4 * X) / 4) with X.
  2:{ rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
  replace ((V mod 4 + 4 * X) mod 4) with (V mod 4).
  2:{ rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity. }
  rewrite (IH (V / 4)). reflexivity.
Qed.
Lemma bdig_split k : forall a V, bdig (a + k) V = bdig a (V / 4 ^ Z.of_nat k) ++ bdig k V.
Proof.
  induction k as [|k IH]; intros a V.
  - rewrite Nat.add_0_r. cbn [bdig]. rewrite app_nil_r. change (4 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [bdig]. rewrite IH. rewrite app_assoc. f_equal. f_equal.
    rewrite shiftr2, Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.
Fixpoint bdigA (n : nat) (V : Z) (acc : list nat) : list nat :=
  match n with O => acc | S n' => bdigA n' (Z.shiftr V 2) (Z.to_nat (Z.land V 3) :: acc) end.
Lemma bdigA_spec n : forall V acc, bdigA n V acc = bdig n V ++ acc.
Proof. induction n as [|n IH]; intros V acc; [reflexivity|]. cbn [bdigA bdig]. rewrite IH, <- app_assoc. reflexivity. Qed.
Fixpoint bdigC (m : nat) (V : Z) (acc : list nat) : list nat :=
  match m with O => acc | S m' => bdigC m' (Z.shiftr V 32) (bdigA 16 (Z.land V 4294967295) acc) end.
Lemma bdigC_spec m : forall V acc, bdigC m V acc = bdig (16 * m) V ++ acc.
Proof.
  induction m as [|m IH]; intros V acc; [reflexivity|].
  cbn [bdigC]. rewrite IH, bdigA_spec. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  replace (2 ^ 32) with (4 ^ Z.of_nat 16) by reflexivity.
  rewrite <- bdig_mod. replace (16 * S m)%nat with (16 * m + 16)%nat by lia.
  rewrite bdig_split, app_assoc. f_equal. f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Definition bdigF (n : nat) (V : Z) : list nat :=
  bdig (n mod 16) (Z.shiftr V (32 * Z.of_nat (n / 16))) ++ bdigC (n / 16) V [].
Lemma bdigF_eq n V : bdigF n V = bdig n V.
Proof.
  unfold bdigF. rewrite bdigC_spec, app_nil_r.
  assert (E : bdig n V = bdig (n mod 16 + 16 * (n / 16)) V)
    by (f_equal; pose proof (Nat.div_mod_eq n 16); lia).
  rewrite E, bdig_split. f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia. rewrite Nat2Z.inj_mul.
  replace (4 ^ (Z.of_nat 16 * Z.of_nat (n / 16))) with (2 ^ (32 * Z.of_nat (n / 16))); [reflexivity|].
  replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Definition digsF (n : nat) (V : Z) (acc : list nat) : option (list nat) :=
  if andb (0 <=? V) (negb (4 ^ Z.of_nat n <=? V)) then Some (bdigF n V ++ acc) else None.
Lemma digsF_eq n V acc : digsF n V acc = digsZ n V acc.
Proof. unfold digsF. rewrite digsZ_spec, bdigF_eq, Z.ltb_antisym. reflexivity. Qed.
Definition candF (P : nat) (f : Z) : list (nat * list ps) :=
  let V := Z.shiftr (f mod 4 - f) 2 in
  (match digsF (S P) V [] with Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, map letter ds)%nat] else [] | _ => [] end) ++
  (match digsF (S P) (V + 1) [] with
   | Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, removelast (map letter ds) ++ [pDp])%nat] else []
   | _ => [] end).
Lemma candF_eq P f : candF P f = cand P f.
Proof. unfold candF, cand. rewrite shiftr2, !digsF_eq. reflexivity. Qed.
Definition LZ (n : nat) : Z := Z.of_nat (Lp n).
Lemma LZ_S n : LZ (S n) = 4 * LZ n + 1.
Proof. unfold LZ. cbn [Lp]. lia. Qed.
Lemma LZ_pos n : 1 <= LZ n.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite LZ_S. lia. Qed.
Lemma LZ_pow n : 3 * LZ n + 1 = 4 ^ (Z.of_nat n + 1).
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite LZ_S, Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat n) + 1) with (Z.succ (Z.of_nat n + 1)) by lia.
  rewrite Z.pow_succ_r by lia. lia.
Qed.
Definition cX (x : ps) : Z := match x with pA => 3 | pB => 2 | pC => 1 | _ => 0 end.
Definition eX (x : ps) : Z := match x with pA | pB => 2 | _ => 1 end.
Definition isRes (x : ps) : bool := match x with pDp | pBp => true | _ => false end.
Fixpoint rval (w : list ps) : Z :=
  match w with
  | [] => 0
  | x :: w' => match x with pDp => 0 | pBp => 2 * LZ (length w') + 1 | _ => cX x * LZ (length w') + eX x + rval w' end
  end.
Fixpoint validE (w : list ps) : option Z :=
  match w with
  | [] => Some 1
  | x :: w' =>
      match validE w' with
      | None => None
      | Some d =>
          let l := LZ (length w') in
          match x with
          | pA => if 2 <=? d then Some (d - 1) else None
          | pB => Some (l - 1 + d)
          | pC => Some (2 * l + d)
          | pD => Some (3 * l + d)
          | pDp => if d =? 1 then Some (4 * l + 1) else None
          | pBp => if d =? 1 then Some (2 * l) else None
          end
      end
  end.
Theorem rhoT_val w :
  rhoT w = match validE w with Some _ => Some (rval w, LZ (length w)) | None => None end /\
  (forall d, validE w = Some d -> d = LZ (length w) - rval w).
Proof.
  induction w as [|x w [IH1 IH2]].
  - split; [reflexivity|]. intros d H. cbn in H. injection H as <-. reflexivity.
  - rewrite rhoT_cons, IH1. cbn [validE length]. rewrite LZ_S.
    destruct (validE w) as [d|] eqn:Ev; [|split; [reflexivity|discriminate]].
    specialize (IH2 d eq_refl).
    destruct x; cbn [rval cX eX]; remember (LZ (length w)) as l eqn:El.
    + destruct (Z.leb_spec (rval w + 2) l); destruct (Z.leb_spec 2 d); try lia.
      * split; [reflexivity|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
      * split; [reflexivity|discriminate].
    + split; [f_equal; f_equal; lia|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
    + destruct (Z.eqb_spec (rval w) (l - 1)); destruct (Z.eqb_spec d 1); try lia.
      * split; [reflexivity|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
      * split; [reflexivity|discriminate].
    + split; [f_equal; f_equal; lia|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
    + split; [f_equal; f_equal; lia|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
    + destruct (Z.eqb_spec (rval w) (l - 1)); destruct (Z.eqb_spec d 1); try lia.
      * split; [reflexivity|]. intros d' Hd. pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) Hd) as Hd2. cbv beta iota in Hd2. lia.
      * split; [reflexivity|discriminate].
Qed.
Lemma validE_pos w d : validE w = Some d -> 1 <= d.
Proof.
  revert d. induction w as [|x w IH]; intros d H; [cbn in H; injection H as <-; lia|].
  cbn [validE] in H. destruct (validE w) as [d0|]; [|discriminate]. specialize (IH d0 eq_refl).
  pose proof (LZ_pos (length w)). remember (LZ (length w)) as l eqn:El.
  pose proof (f_equal (fun o => match o with Some x => x | None => 0 end) H) as H2. cbv beta iota in H2.
  destruct x.
  - destruct (Z.leb_spec 2 d0); [lia|discriminate].
  - lia.
  - destruct (Z.eqb_spec d0 1); [lia|discriminate].
  - lia.
  - lia.
  - destruct (Z.eqb_spec d0 1); [lia|discriminate].
Qed.
Inductive vst := VS1 (l d : Z) | VS2 (d : Z) | VS3.
Definition vnorm (K l d : Z) : vst := if l <=? K then VS1 l d else if d <=? K then VS2 d else VS3.
Definition vstep (K : Z) (x : ps) (s : vst) : option vst :=
  match s with
  | VS1 l d =>
      match x with
      | pA => if 2 <=? d then Some (vnorm K (4 * l + 1) (d - 1)) else None
      | pB => Some (vnorm K (4 * l + 1) (l - 1 + d))
      | pC => Some (vnorm K (4 * l + 1) (2 * l + d))
      | pD => Some (vnorm K (4 * l + 1) (3 * l + d))
      | pDp => if d =? 1 then Some (vnorm K (4 * l + 1) (4 * l + 1)) else None
      | pBp => if d =? 1 then Some (vnorm K (4 * l + 1) (2 * l)) else None
      end
  | VS2 d =>
      match x with
      | pA => if 2 <=? d then Some (VS2 (d - 1)) else None
      | pB | pC | pD => Some VS3
      | pDp | pBp => if d =? 1 then Some VS3 else None
      end
  | VS3 => match x with pDp | pBp => None | _ => Some VS3 end
  end.
Fixpoint vrun (K : Z) (w : list ps) : option vst :=
  match w with [] => Some (vnorm K 1 1) | x :: w' => match vrun K w' with Some s => vstep K x s | None => None end end.
Definition vrel (K : Z) (w : list ps) (s : vst) : Prop :=
  match s with
  | VS1 l d => l = LZ (length w) /\ validE w = Some d
  | VS2 d => K < LZ (length w) /\ validE w = Some d
  | VS3 => K < LZ (length w) /\ exists d, validE w = Some d /\ K - Z.of_nat (length w) <= d
  end.
Lemma vnorm_rel K w l d : l = LZ (length w) -> validE w = Some d -> vrel K w (vnorm K l d) \/ False.
Proof.
  intros El Ev. left. unfold vnorm. destruct (Z.leb_spec l K); [cbn; auto|].
  destruct (Z.leb_spec d K); cbn; [split; [lia|exact Ev]|].
  split; [lia|]. exists d. split; [exact Ev|lia].
Qed.
Lemma vs1_step K x w d : validE w = Some d ->
  match vstep K x (VS1 (LZ (length w)) d) with Some s => vrel K (x :: w) s | None => validE (x :: w) = None end.
Proof.
  intro Ev. pose proof (LZ_S (length w)) as HS.
  assert (G : forall d', validE (x :: w) = Some d' -> vrel K (x :: w) (vnorm K (4 * LZ (length w) + 1) d')).
  { intros d' E'. destruct (vnorm_rel K (x :: w) (4 * LZ (length w) + 1) d' ltac:(cbn [length]; lia) E') as [H|[]].
    exact H. }
  destruct x; cbn [vstep]; [destruct (Z.leb_spec 2 d) | | destruct (Z.eqb_spec d 1) | | | destruct (Z.eqb_spec d 1)];
    try (apply G; cbn [validE]; rewrite Ev; cbv zeta;
         first [rewrite (proj2 (Z.leb_le 2 d)) by lia | rewrite (proj2 (Z.eqb_eq d 1)) by lia | idtac]; reflexivity);
    cbn [validE]; rewrite Ev; cbv zeta;
    first [rewrite (proj2 (Z.leb_gt 2 d)) by lia | rewrite (proj2 (Z.eqb_neq d 1)) by lia]; reflexivity.
Qed.
Ltac vfin Ev := cbn [vrel length validE]; rewrite Ev; cbv zeta.
Lemma vs2_step K x w d : K < LZ (length w) -> validE w = Some d ->
  match vstep K x (VS2 d) with Some s => vrel K (x :: w) s | None => validE (x :: w) = None end.
Proof.
  intros HK Ev. pose proof (LZ_S (length w)). pose proof (LZ_pos (length w)). pose proof (validE_pos _ _ Ev).
  destruct x; cbn [vstep].
  - destruct (Z.leb_spec 2 d).
    + vfin Ev. rewrite (proj2 (Z.leb_le 2 d)) by lia. split; [lia|reflexivity].
    + cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.leb_gt 2 d)) by lia. reflexivity.
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - destruct (Z.eqb_spec d 1).
    + vfin Ev. rewrite (proj2 (Z.eqb_eq d 1)) by lia. split; [lia|]. eexists; split; [reflexivity|lia].
    + cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - destruct (Z.eqb_spec d 1).
    + vfin Ev. rewrite (proj2 (Z.eqb_eq d 1)) by lia. split; [lia|]. eexists; split; [reflexivity|lia].
    + cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
Qed.
Lemma vs3_step K x w d : Z.of_nat (length w) + 3 <= K -> K < LZ (length w) -> validE w = Some d ->
  K - Z.of_nat (length w) <= d ->
  match vstep K x VS3 with Some s => vrel K (x :: w) s | None => validE (x :: w) = None end.
Proof.
  intros HK0 HK Ev Hd. pose proof (LZ_S (length w)). pose proof (LZ_pos (length w)). pose proof (validE_pos _ _ Ev).
  destruct x; cbn [vstep].
  - vfin Ev. rewrite (proj2 (Z.leb_le 2 d)) by lia. split; [lia|]. eexists; split; [reflexivity|lia].
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - vfin Ev. split; [lia|]. eexists; split; [reflexivity|lia].
  - cbn [validE]. rewrite Ev. cbv zeta. rewrite (proj2 (Z.eqb_neq d 1)) by lia. reflexivity.
Qed.
Lemma vrun_rel K w : Z.of_nat (length w) + 2 <= K ->
  match vrun K w with Some s => vrel K w s | None => validE w = None end.
Proof.
  induction w as [|x w IH]; intro HK.
  - cbn [vrun]. destruct (vnorm_rel K [] 1 1 eq_refl eq_refl) as [H|[]]. exact H.
  - cbn [length] in HK. rewrite Nat2Z.inj_succ in HK. specialize (IH ltac:(lia)).
    cbn [vrun].
    destruct (vrun K w) as [s|]; [|cbn [validE]; rewrite IH; reflexivity].
    destruct s as [l d|d|]; cbn [vrel] in IH.
    + destruct IH as [El Ev]. subst l. exact (vs1_step K x w d Ev).
    + destruct IH as [HKl Ev]. exact (vs2_step K x w d HKl Ev).
    + destruct IH as [HKl [d [Ev Hd]]]. exact (vs3_step K x w d ltac:(lia) HKl Ev Hd).
Qed.
Definition validF (w : list ps) : bool :=
  match vrun (Z.of_nat (length w) + 3) w with Some _ => true | None => false end.
Lemma validF_spec w : validF w = match validE w with Some _ => true | None => false end.
Proof.
  unfold validF. pose proof (vrun_rel (Z.of_nat (length w) + 3) w ltac:(lia)) as H.
  destruct (vrun _ w) as [s|]; [|rewrite H; reflexivity].
  destruct s; cbn [vrel] in H; [destruct H as [_ ->]|destruct H as [_ ->]|destruct H as [_ [d [-> _]]]]; reflexivity.
Qed.
Fixpoint sig (b : nat) (u : list ps) : Z :=
  match u with [] => 0 | x :: u' => cX x * LZ (b + length u') + eX x + sig b u' end.
Fixpoint BE (u : list ps) : Z := match u with [] => 0 | x :: u' => cX x * 4 ^ Z.of_nat (length u') + BE u' end.
Fixpoint Cs (u : list ps) : Z := match u with [] => 0 | x :: u' => cX x + Cs u' end.
Fixpoint Es (u : list ps) : Z := match u with [] => 0 | x :: u' => eX x + Es u' end.
Lemma cX_bound x : 0 <= cX x <= 3.
Proof. destruct x; cbn; lia. Qed.
Lemma rval_app u r : forallb (fun x => negb (isRes x)) u = true -> rval (u ++ r) = sig (length r) u + rval r.
Proof.
  induction u as [|x u IH]; intro H; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [Hx H].
  cbn [app sig]. specialize (IH H).
  destruct x; cbn in Hx; try discriminate; cbn [rval]; rewrite IH, length_app, (Nat.add_comm (length u)); ring.
Qed.
Lemma sig_closed b u : 3 * (sig b u - Es u) = 4 ^ (Z.of_nat b + 1) * BE u - Cs u /\ 0 <= sig b u - Es u.
Proof.
  induction u as [|x u [IH1 IH2]]; [cbn; lia|].
  cbn [sig Es BE Cs length]. pose proof (LZ_pow (b + length u)) as HL. pose proof (LZ_pos (b + length u)).
  pose proof (cX_bound x).
  assert (E : 4 ^ (Z.of_nat b + 1) * 4 ^ Z.of_nat (length u) = 4 ^ (Z.of_nat (b + length u) + 1)).
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  split; [|nia].
  rewrite Z.mul_add_distr_l, Z.mul_assoc, (Z.mul_comm (4 ^ (Z.of_nat b + 1)) (cX x)), <- Z.mul_assoc, E.
  rewrite <- HL. nia.
Qed.
Lemma BE_app a b : BE (a ++ b) = BE a * 4 ^ Z.of_nat (length b) + BE b.
Proof.
  induction a as [|x a IH]; [cbn; lia|].
  cbn [app BE length]. rewrite IH, length_app, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Definition hstep (a : Z) (x : ps) : Z := 4 * a + cX x.
Lemma hstep_spec u : forall acc, fold_left hstep u acc = acc * 4 ^ Z.of_nat (length u) + BE u.
Proof.
  induction u as [|x u IH]; intro acc; [cbn; lia|].
  cbn [fold_left length BE]. rewrite IH. unfold hstep. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Fixpoint BEacc (fuel : nat) (acc : Z) (u : list ps) : Z :=
  match fuel with
  | O => acc * 4 ^ Z.of_nat (length u) + BE u
  | S f => match u with
           | [] => acc
           | _ => let c := firstn 16 u in BEacc f (acc * 4 ^ Z.of_nat (length c) + fold_left hstep c 0) (skipn 16 u)
           end
  end.
Lemma BEacc_spec f : forall acc u, BEacc f acc u = acc * 4 ^ Z.of_nat (length u) + BE u.
Proof.
  induction f as [|f IH]; intros acc u; [reflexivity|].
  destruct u as [|x u']; [cbn; lia|].
  cbn [BEacc]. rewrite IH, hstep_spec. set (u := x :: u').
  replace (length u) with (length (firstn 16 u) + length (skipn 16 u))%nat
    by (rewrite <- length_app, firstn_skipn; reflexivity).
  replace (BE u) with (BE (firstn 16 u ++ skipn 16 u)) by (rewrite firstn_skipn; reflexivity).
  rewrite BE_app, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Definition BEc (u : list ps) : Z := BEacc (length u) 0 u.
Lemma BEc_eq u : BEc u = BE u.
Proof. unfold BEc. rewrite BEacc_spec. lia. Qed.
Fixpoint splitR (w : list ps) : list ps * list ps :=
  match w with
  | [] => ([], [])
  | x :: w' => if isRes x then ([], w) else let '(u, r) := splitR w' in (x :: u, r)
  end.
Definition r0 (r : list ps) : Z := match r with pBp :: v => 2 * Z.of_N (LpN (length v)) + 1 | _ => 0 end.
Lemma LpN_LZ n : Z.of_N (LpN n) = LZ n.
Proof. unfold LZ. rewrite LpN_eq. apply nat_N_Z. Qed.
Lemma splitR_spec w : let '(u, r) := splitR w in
  w = u ++ r /\ forallb (fun x => negb (isRes x)) u = true /\ rval r = r0 r.
Proof.
  induction w as [|x w IH]; [cbn; auto|].
  cbn [splitR]. destruct (isRes x) eqn:Hx.
  - split; [reflexivity|]. split; [reflexivity|]. unfold r0. rewrite LpN_LZ.
    destruct x; cbn in Hx; try discriminate; reflexivity.
  - destruct (splitR w) as [u r]. destruct IH as (-> & Hu & Hr).
    split; [reflexivity|]. split; [cbn [forallb]; rewrite Hx, Hu; reflexivity|exact Hr].
Qed.
Definition rvalF (w : list ps) : Z :=
  let '(u, r) := splitR w in
  Z.of_N (N.div (Z.to_N (4 ^ (Z.of_nat (length r) + 1) * BEc u - Cs u)) 3) + Es u + r0 r.
Lemma rvalF_eq w : rvalF w = rval w.
Proof.
  unfold rvalF. pose proof (splitR_spec w) as H. destruct (splitR w) as [u r]. destruct H as (-> & Hu & Hr).
  rewrite rval_app by exact Hu. rewrite Hr, BEc_eq.
  destruct (sig_closed (length r) u) as [E1 E2]. rewrite <- E1.
  rewrite N2Z.inj_div, Z2N.id by lia. change (Z.of_N 3) with 3.
  rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.
Definition rhoTF (w : list ps) : option (Z * Z) :=
  if validF w then Some (rvalF w, Z.of_N (LpN (length w))) else None.
Theorem rhoTF_eq w : rhoTF w = rhoT w.
Proof.
  unfold rhoTF. rewrite validF_spec, rvalF_eq, LpN_LZ. destruct (rhoT_val w) as [H _]. rewrite H.
  destruct (validE w); reflexivity.
Qed.
Definition contactChkF (P : nat) (f : Z) (h : nat) (w : list ps) : bool :=
  match rhoTF w with
  | None => false
  | Some (r, l) =>
      (Nat.eqb (length w) P) && (Nat.leb h 1) && negb (hasBp w) &&
      ((Ud P h w r l + f =? 0) || (Ud P h w r l + f =? 2))
  end.
Lemma contactChkF_eq P f h w : contactChkF P f h w = contactChk P f h w.
Proof. unfold contactChkF, contactChk. rewrite rhoTF_eq. reflexivity. Qed.
Definition gapOfF (P : nat) (f : Z) (h : nat) (w : list ps) : nat :=
  match rhoTF w with None => 0%nat | Some (r, l) => Z.to_nat (Ud P h w r l + f) end.
Lemma gapOfF_eq P f h w : gapOfF P f h w = gapOf P f h w.
Proof. unfold gapOfF, gapOf. rewrite rhoTF_eq. reflexivity. Qed.
Definition outWF (h : nat) (w : list ps) (g : nat) : option (nat * list ps) :=
  let '(w', c, e) := rnd (w ++ [if Nat.eqb g 0 then pC else pDp]) in
  let h' := if c then S h else h in
  match andb e (Nat.leb h' 1), rhoTF w' with
  | true, Some _ => Some (h', w')
  | _, _ => None
  end.
Lemma outWF_eq h w g : outWF h w g = outW h w g.
Proof. unfold outWF, outW. destruct (rnd _) as [[w' c] e]. rewrite rhoTF_eq. reflexivity. Qed.
Fixpoint firstOKF (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      if contactChkF P f h w then
        match outWF h w (gapOfF P f h w) with Some o => Some o | None => firstOKF P f cs' end
      else firstOKF P f cs'
  end.
Lemma firstOKF_eq P f cs : firstOKF P f cs = firstOK P f cs.
Proof.
  induction cs as [|[h w] cs IH]; [reflexivity|]. cbn [firstOKF firstOK].
  rewrite contactChkF_eq, gapOfF_eq, outWF_eq, IH. reflexivity.
Qed.
Definition outWG (h : nat) (w : list ps) (g : nat) : option (nat * list ps) :=
  let '(w', c, e) := rnd (w ++ [if Nat.eqb g 0 then pC else pDp]) in
  let h' := if c then S h else h in
  if andb (andb e (Nat.leb h' 1)) (validF w') then Some (h', w') else None.
Lemma outWG_eq h w g : outWG h w g = outW h w g.
Proof.
  rewrite <- outWF_eq. unfold outWG, outWF. destruct (rnd _) as [[w' c] e]. unfold rhoTF.
  destruct (andb e _), (validF w'); reflexivity.
Qed.
Fixpoint dsw (w : list ps) : nat := match w with [] => 0%nat | x :: w' => (dsum (pdig x) + dsw w')%nat end.
Lemma dsw_eq w : dsum (dg w) = dsw w.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg dsw]. rewrite lin3d14_kappa.dsum_app, IH. reflexivity. Qed.
Definition UdF (P h : nat) (w : list ps) (r l : Z) : Z :=
  (3 * r + (if Nat.eqb h 0 then 3 * l else 0) - 2 * Z.of_nat P + 1 - Z.of_nat h - Z.of_nat (dsw w))%Z.
Lemma UdF_eq P h w r l : UdF P h w r l = Ud P h w r l.
Proof. unfold UdF, Ud. rewrite dsw_eq. reflexivity. Qed.
Fixpoint firstOKG (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      match rhoTF w with
      | None => firstOKG P f cs'
      | Some (r, l) =>
          let g := (UdF P h w r l + f)%Z in
          if (Nat.eqb (length w) P) && (Nat.leb h 1) && negb (hasBp w) && ((g =? 0)%Z || (g =? 2)%Z) then
            match outWG h w (Z.to_nat g) with Some o => Some o | None => firstOKG P f cs' end
          else firstOKG P f cs'
      end
  end.
Lemma firstOKG_eq P f cs : firstOKG P f cs = firstOK P f cs.
Proof.
  rewrite <- firstOKF_eq. induction cs as [|[h w] cs IH]; [reflexivity|]. cbn [firstOKG firstOKF].
  unfold contactChkF, gapOfF. destruct (rhoTF w) as [[r l]|]; [|exact IH]. cbv zeta.
  rewrite UdF_eq, outWG_eq, <- outWF_eq, IH. reflexivity.
Qed.
Lemma firstOKG_app P f a b : firstOKG P f (a ++ b) = match firstOKG P f a with Some o => Some o | None => firstOKG P f b end.
Proof.
  induction a as [|[h w] a IH]; [reflexivity|]. cbn [app firstOKG].
  destruct (rhoTF w) as [[r l]|]; [|exact IH]. cbv zeta.
  destruct (_ && _)%bool; [|exact IH]. destruct (outWG _ _ _); [reflexivity|exact IH].
Qed.
Definition candF1 (P : nat) (f : Z) : list (nat * list ps) :=
  match digsF (S P) (Z.shiftr (f mod 4 - f) 2) [] with
  | Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, map letter ds)%nat] else [] | _ => [] end.
Definition candF2 (P : nat) (f : Z) : list (nat * list ps) :=
  match digsF (S P) (Z.shiftr (f mod 4 - f) 2 + 1) [] with
  | Some (d :: ds) => if (d <=? 1)%nat then [(1 - d, removelast (map letter ds) ++ [pDp])%nat] else []
  | _ => [] end.
Lemma candF_split P f : candF P f = candF1 P f ++ candF2 P f.
Proof. reflexivity. Qed.
Definition firstOKL (P : nat) (f : Z) : option (nat * list ps) :=
  match firstOKG P f (candF1 P f) with Some o => Some o | None => firstOKG P f (candF2 P f) end.
Lemma firstOKL_eq P f : firstOKL P f = firstOK P f (cand P f).
Proof. unfold firstOKL. rewrite <- firstOKG_app, <- candF_split, candF_eq, firstOKG_eq. reflexivity. Qed.
Fixpoint climbChkG (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOKL P f with
        | None => None
        | Some o' => climbChkG (S P) (4 * f + H - 4)%Z Hz' o'
        end
      else None
  end.
Lemma climbChkG_eq Hz : forall P f o, climbChkG P f Hz o = climbChk P f Hz o.
Proof.
  induction Hz as [|H Hz IH]; intros P f o; [reflexivity|]. cbn [climbChkG climbChk].
  destruct (andb _ _); [|reflexivity].
  rewrite firstOKL_eq. destruct (firstOK _ _ _); [apply IH|reflexivity].
Qed.
Definition aendChkG (P : nat) (f : Z) (q k : nat) : option (list ps * Z * nat) :=
  match climbChkG P f (hcZ q) (0%nat, []) with
  | Some (Pt, ft, (h, w)) => if andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) then ddChk Pt ft h w k else None
  | None => None
  end.
Lemma aendChkG_eq P f q k : aendChkG P f q k = aendChk P f q k.
Proof. unfold aendChkG, aendChk. rewrite climbChkG_eq. reflexivity. Qed.
Local Close Scope Z_scope.
Definition try_aend4_vF (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match aendChkG P ((Z.of_N G - lin3s9_uo.UoQ P) + lin3m2_rcfg.c1F P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (lm_out (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Theorem try_aend4_vF_eq v c : try_aend4_vF v c = try_aend4_v v c.
Proof.
  unfold try_aend4_vF, try_aend4_v. destruct (N.eqb (vn v) 2); [|reflexivity]. cbv zeta.
  destruct (vmem v && tail_eqb (vT v) t1)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  destruct (lin3s4_aend.hcm _ Rt) as [[|[[] Gd] Rr]|]; try reflexivity.
  rewrite aendChkG_eq. reflexivity.
Qed.
End lin3s12_aend.

Module lin3s13_fdacc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_phi lin3s10_core lin3s10_lm.
Definition flevelB6 (q : nat) (T : tailT) (s : N) : option N :=
  match roundT (enc (lin3s3_fdesc.phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) => Some (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat (lin3s6_fdesc.usedEndF6 q T) + N.of_nat c)%N
  | None => None
  end.
Definition flevelB10 (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (usedWQC (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Definition lim (G : N) (o : option N) := match o with Some b => if (b <=? G)%N then Some b else None | None => None end.
Lemma flevelB10_ok q T s G : lim G (flevelB10 q T s) = lin3s3_fdesc.flevel q T s G.
Proof.
  assert (E6 : forall G, lin3s6_fdesc.flevel6 q T s G = lin3s3_fdesc.flevel q T s G).
  { intro. unfold lin3s6_fdesc.flevel6, lin3s3_fdesc.flevel. rewrite lin3s6_fdesc.usedEndF6_eq, lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. reflexivity. }
  rewrite <- E6. unfold flevelB10. assert (B : lim G (flevelB6 q T s) = lin3s6_fdesc.flevel6 q T s G)
    by (unfold flevelB6, lin3s6_fdesc.flevel6; destruct (roundT _ _) as [[[? ?] ?]|]; reflexivity).
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|exact B]. destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Hp; [|exact B].
  pose proof (lin3s9_fresh.tail_or T ET) as HT. destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)) as [Es|_].
  - rewrite lin3e0_fastphi.LpF_eq in Es. subst s. symmetry. apply (lin3s9_fresh.freshB_eq q T p G HT Hp).
  - rewrite usedWQC_eq. symmetry. apply (lin3s9_flev.flevel6_fast q T s G p HT Hp).
Qed.
Fixpoint fdescA (fuel q : nat) (T : tailT) (s n G0 A : N) (acc : list N) {struct fuel} : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    fdescA f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                           (2%N :: lin3s9_tok.tokT q s n :: acc)
                  else (q, s, n, A, acc)
      | None => (q, s, n, A, acc)
      end
    else (q, s, n, A, acc)
  end.
Theorem fdescA_ok fuel : forall q T s n G0 A acc, (A <= G0)%N ->
  let '(q', s', n', A', acc') := fdescA fuel q T s n G0 A acc in lin3s3_fdesc.fdesc fuel q T s n (G0 - A)%N acc = (q', s', n', (G0 - A')%N, acc').
Proof.
  induction fuel as [|f IH]; intros q T s n G0 A acc HA; cbn [fdescA lin3s3_fdesc.fdesc]; [reflexivity|]. destruct (Nat.leb 2 q); [|reflexivity].
  rewrite <- flevelB10_ok, lin3s9_tok.tokT_eq. destruct (flevelB10 q T s) as [b|]; [|reflexivity]. cbn [lim]. destruct (N.leb_spec (A + b) G0) as [Hb|Hb].
  - replace (b <=? G0 - A)%N with true by (symmetry; apply N.leb_le; lia). replace (G0 - A - b)%N with (G0 - (A + b))%N by lia. apply IH. lia.
  - replace (b <=? G0 - A)%N with false by (symmetry; apply N.leb_gt; lia). reflexivity.
Qed.
Definition fdesc_out12_vA (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescA q q (vT v) s (vn v) G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (lin3s3_ret.stackN acc' ++ vL0 v) n' (enc (phiONC q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Definition try_fdesc12_vA (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_out12_vA v G (Some Rt)
  | [] => fdesc_out12_vA v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdesc12_vA_ok c v : mklmv c = Some v -> try_fdesc12_vA v c = lin3s3_fdesc.try_fdesc c.
Proof.
  intro H. lmopen H. unfold try_fdesc12_vA, lin3s3_fdesc.try_fdesc. lmred. lmrw. destruct (_ || _)%bool; [|reflexivity].
  assert (K : forall G Rt, fdesc_out12_vA (mkv n L0 Dg T R') G Rt = lin3s3_fdesc.fdesc_out n L0 Dg T G Rt).
  { intros G Rt. unfold fdesc_out12_vA, lin3s3_fdesc.fdesc_out. lmred. destruct (decodeW Dg T) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    rewrite phiv_eq, <- lin3e0_fastphi.LpF_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. unfold lin3s3_fdesc.phiOF. destruct (_ && _)%bool; [|reflexivity].
    pose proof (fdescA_ok q q T s n G 0%N [] ltac:(lia)) as E. destruct (fdescA q q T s n G 0%N []) as [[[[q' s'] n'] A'] acc'].
    rewrite N.sub_0_r in E. rewrite E, phiONC_eq. reflexivity. }
  destruct R' as [|[[] G] Rt]; rewrite ?K; reflexivity.
Qed.
Definition try_fdesc13_vA (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_fdescB_v v c with Some r => Some r | None => try_fdesc12_vA v c end.
Lemma try_fdesc13_vA_ok c v : mklmv c = Some v -> try_fdesc13_vA v c = lin3s9_flev.try_fdesc13 c.
Proof. intro H. unfold try_fdesc13_vA, lin3s9_flev.try_fdesc13. rewrite (try_fdescB_v_eq c v H), (try_fdesc12_vA_ok c v H). reflexivity. Qed.
End lin3s13_fdacc.

Module lin3s13_konst.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_lm.
Local Open Scope nat_scope.
Definition SW13 (p : nat) : nat :=
  match lin3s9_fresh.findp 64 1 p with
  | Some p0 => (p - p0) + dsum (dg (blkN p0 (LpN p0 - (1 + N.of_nat (p - p0)))))
  | None => lin3m2_rcfg.SWF p
  end.
Lemma dsum_dgA j : dsum (dg (repeat pA j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. lia. Qed.
Theorem SW13_eq p : SW13 p = lin3m2_rcfg.SWF p.
Proof.
  unfold SW13. destruct (lin3s9_fresh.findp 64 1 p) as [p0|] eqn:Hp; [|reflexivity].
  destruct (lin3s9_fresh.findp_spec 64 1 p p0 Hp) as (H1 & H2 & HL).
  unfold lin3m2_rcfg.SWF. rewrite blkFast_eq.
  pose proof (lin3s9_fresh.blk_top (p - p0) p0 1 ltac:(lia)) as E.
  replace (p - p0 + p0) with p in E by lia. rewrite E, dg_app, lin3d14_kappa.dsum_app, dsum_dgA.
  replace (1 + N.of_nat (p - p0))%N with (N.of_nat (p - p0) + 1)%N by lia. reflexivity.
Qed.
Local Open Scope Z_scope.
Definition TN13 (P : nat) : Z := 3 * Z.of_nat P + 2 + (Z.of_nat (SW13 P) - Z.of_nat P).
Lemma TN13_eq P : TN13 P = lin3d25_window.TN P.
Proof. unfold TN13, lin3d25_window.TN. rewrite SW13_eq. reflexivity. Qed.
Definition c1N13 (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SW13 P) + 4.
Definition cAN13 (P : nat) : Z :=
  (2 + Z.of_nat (SW13 (S P)) - Z.of_nat (SW13 P)) - (c1N13 (S P) - 4 * c1N13 P + 4).
Lemma cAN13_eq P : cAN13 P = lin3d39_inst.cAN P.
Proof.
  unfold cAN13, c1N13, lin3d39_inst.cAN, lin3d39_inst.betaN, lin3d39_inst.c1N, lin3d25_window.dN.
  rewrite !SW13_eq. reflexivity.
Qed.
Definition KturnF13 (p : nat) : Z :=
  Z.shiftl 1 (Z.of_nat (2 * p + 3)) - (2 + Z.of_nat (SW13 (S p)) - Z.of_nat (SW13 p)).
Lemma KturnF13_eq p : KturnF13 p = lin3m2_rcfg.KturnF p.
Proof. unfold KturnF13, lin3m2_rcfg.KturnF. rewrite !SW13_eq. reflexivity. Qed.
Definition KdF13 (q : nat) : Z :=
  match q with
  | O => 0
  | S _ => 8 + lin3s6_kd.geoK q - 2 * (Z.of_nat q - 1) - Z.of_nat (SW13 q) + Z.of_nat (SW13 1)
  end.
Lemma KdF13_eq q : KdF13 q = lin3m2_rcfg.KdF q.
Proof.
  rewrite <- lin3s6_kd.KdC_eq. unfold KdF13, lin3s6_kd.KdC. destruct q; [reflexivity|].
  rewrite !SW13_eq, <- !lin3s6_kd.SWQ_eq. reflexivity.
Qed.
Definition konst13 (P : nat) : Z * Z * Z * Z := (TN13 P, lin3s9_uo.UoQ P, cAN13 P, lin3s2_train.pw2 P).
Lemma konst13_eq P : konst13 P = lin3s2_train.konst P.
Proof. unfold konst13, lin3s2_train.konst. rewrite TN13_eq, lin3s9_uo.UoQ_eq, cAN13_eq. reflexivity. Qed.
Definition try_train_v13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let '(T', U, Cc, W) := konst13 P in
      let '(e', acc, R') := lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt [] in
      match acc with
      | [] => None
      | _ => Some (lm_out (lin3s2_train.stkR acc (vL0 v)) 2 (vX v) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
      end
    | _ => None
    end
    else None
  else None.
Lemma try_train_v13_eq v c : try_train_v13 v c = try_train_v v c.
Proof.
  unfold try_train_v13, try_train_v. cbv zeta. destruct (N.eqb (vn v) 2); [|reflexivity].
  destruct (_ && _)%bool; [|reflexivity]. destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  rewrite konst13_eq. reflexivity.
Qed.
End lin3s13_konst.

Module lin3s14_fdesc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_lm lin3s13_fdacc lin3s3_ret lin3s11_tape lin3s14_ltape.
Fixpoint fdescS (fuel q : nat) (T : tailT) (s n G0 A : N) {struct fuel} : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    fdescS f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Lemma tokT_fresh q : lin3s9_tok.tokT q (2 * lin3e0_fastphi.LpF q - 2) 2 = tok q.
Proof. unfold lin3s9_tok.tokT. rewrite N.eqb_refl, N.eqb_refl. reflexivity. Qed.
Theorem fdescS_fresh fuel : forall q T G0 A acc q' s' n' A',
  fdescS fuel q T (2 * lin3e0_fastphi.LpF q - 2) 2 G0 A = (q', s', n', A') ->
  fdescA fuel q T (2 * lin3e0_fastphi.LpF q - 2) 2 G0 A acc = (q', s', n', A', toksN (S q') (q - q') ++ acc) /\ (q' <= q)%nat.
Proof.
  induction fuel as [|f IH]; intros q T G0 A acc q' s' n' A' H; cbn [fdescS fdescA] in *.
  - injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
  - destruct (Nat.leb_spec 2 q) as [Hq|Hq].
    + destruct (flevelB10 q T _) as [b|].
      * destruct (A + b <=? G0)%N.
        -- destruct (IH _ _ _ _ (2%N :: lin3s9_tok.tokT q (2 * lin3e0_fastphi.LpF q - 2) 2 :: acc) _ _ _ _ H) as [E Hle].
           rewrite E. split; [|lia]. rewrite tokT_fresh. f_equal.
           replace (q - q')%nat with ((q - 1 - q') + 1)%nat by lia. rewrite toksN_add, <- app_assoc.
           replace (S q' + (q - 1 - q'))%nat with q by lia. reflexivity.
        -- injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
      * injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
    + injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
Qed.
Theorem fdescS_gen f q T s n G0 A acc q' s' n' A' :
  fdescS (S f) q T s n G0 A = (q', s', n', A') -> (q' < q)%nat ->
  fdescA (S f) q T s n G0 A acc = (q', s', n', A', toksN (S q') (q - 1 - q') ++ 2%N :: lin3s9_tok.tokT q s n :: acc).
Proof.
  intros H Hlt. cbn [fdescS fdescA] in *.
  destruct (Nat.leb_spec 2 q) as [Hq|Hq]; [|injection H as <- _ _ _; lia].
  destruct (flevelB10 q T s) as [b|]; [|injection H as <- _ _ _; lia].
  destruct (A + b <=? G0)%N; [|injection H as <- _ _ _; lia].
  destruct (fdescS_fresh f (q - 1) T G0 (A + b) (2%N :: lin3s9_tok.tokT q s n :: acc) _ _ _ _ H) as [E _].
  exact E.
Qed.
Definition fdesc_outS (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescS q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (stackN (toksN (S q') 1)) n' (enc (phiONC q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma lm_out_appL L0 n X T R2 Y : appL (lm_out L0 n X T R2) Y = lm_out (L0 ++ Y) n X T R2.
Proof. reflexivity. Qed.
Theorem fdesc_outS_spec v G Rt c1 ZL : fdesc_outS v G Rt = Some (c1, ZL) ->
  fdesc_out12_vA v G Rt = Some (appL c1 (matL ZL), 0%N).
Proof.
  unfold fdesc_outS, fdesc_out12_vA. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Eq _]. apply Nat.leb_le in Eq.
  destruct (fdescS q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A'] eqn:E.
  destruct (Nat.leb_spec (q' + 3) q) as [Hl|]; [|discriminate].
  intro H. injection H as <- <-.
  destruct q as [|f]; [lia|].
  rewrite (fdescS_gen f (S f) (vT v) s (vn v) G 0%N [] q' s' n' A' E ltac:(lia)).
  replace (Nat.ltb q' (S f)) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite lm_out_appL. f_equal. f_equal. f_equal.
  cbn [matL]. rewrite app_nil_r, !stackN_app.
  replace (S f - 1 - q')%nat with (1 + (S f - 2 - q'))%nat by lia.
  rewrite toksN_add, stackN_app, <- !app_assoc. replace (S q' + 1)%nat with (S (S q')) by lia. reflexivity.
Qed.
Definition try_fdescS (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outS v G (Some Rt)
  | [] => fdesc_outS v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Theorem try_fdescS_spec v c c1 ZL : try_fdescS v c = Some (c1, ZL) -> try_fdesc12_vA v c = Some (appL c1 (matL ZL), 0%N).
Proof.
  unfold try_fdescS, try_fdesc12_vA. destruct (_ || _)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate; apply fdesc_outS_spec.
Qed.
Theorem try_fdescS_sound c v c1 ZL : mklmv c = Some v -> try_fdescS v c = Some (c1, ZL) ->
  LB (denote c) (sdenL ((c1, []), ZL)) 0.
Proof.
  intros Hv H. apply try_fdescS_spec in H.
  rewrite (try_fdesc12_vA_ok c v Hv) in H.
  cbn [sdenL]. rewrite sden_nil. exact (lin3s3_fdesc.try_fdesc_sound _ _ _ H).
Qed.
End lin3s14_fdesc.

Module lin3s14_rmac1.
Import Individual62 lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame
 List Arith Lia NArith ZArith Bool ListNotations.
Fixpoint lenGe (n : nat) (L : list run) : bool :=
  match n with O => true | S n' => match L with [] => false | _ :: L' => lenGe n' L' end end.
Definition contactG (v : lmv) : bool := lenGe 4 (vR v).
Theorem contact_local : LocalV try_contact_v contactG.
Proof.
  intros v c c2 c' k X Hg H. unfold contactG in Hg. unfold try_contact_v in H |- *. cbn [vapp vT vR vX vL0 vn].
  destruct (vR v) as [|[[] g] [|[[] m] [|[[] Hh] [|r Rt]]]]; cbn in Hg; try discriminate.
  cbn [app]. destruct (N.eqb m 6 && N.leb g 8)%bool; [|discriminate].
  destruct (lin3c3_marker.mcontact (vX v) (vT v) (N.to_nat g)) as [[[Y T'] cc]|]; [|discriminate].
  destruct (N.of_nat cc <=? Hh)%N; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Definition bcovfG (v : lmv) : bool := lenGe 2 (vR v).
Theorem bcovf_local : LocalV try_bcovf_v bcovfG.
Proof.
  intros v c c2 c' k X Hg H. unfold bcovfG in Hg. unfold try_bcovf_v in H |- *.
  cbn [vapp vT vR vX vL0 vn vDg vdec vphi].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (vR v) as [|[[] g] [|r Rt]]; cbn in Hg; try discriminate; cbn [app lin3m3_ovf.blankfix] in *.
  destruct (usedOvC Pb rho <=? g)%N; [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite (pushn_app _ _ (r :: Rt) X) by congruence.
  rewrite app_comm_cons, app_assoc. reflexivity.
Qed.
Definition try_bcovf_s : smac := liftV try_bcovf_v bcovfG.
Theorem try_bcovf_s_sound : SMSound try_bcovf_s.
Proof. exact (liftV_sound _ _ _ lin3m3_ovf.try_bcovf_sound try_bcovf_v_eq bcovf_local). Qed.
Lemma wordW_app cnt : forall R W R'' X, lin3r4_win.wordW cnt R = Some W -> strip W R = Some R'' -> R'' <> [] ->
  lin3r4_win.wordW cnt (R ++ X) = Some W.
Proof.
  induction cnt as [|c IH]; intros R W R'' X H Hs HN.
  - destruct R as [|[[] z] R']; cbn in H.
    + injection H as <-. cbn in Hs. injection Hs as <-. congruence.
    + cbn [app lin3r4_win.wordW]. destruct (lin3r4_win.WROOM <=? z)%N; [exact H|discriminate].
    + discriminate.
  - destruct R as [|[b z] R']; cbn in H.
    + injection H as <-. cbn in Hs. injection Hs as <-. congruence.
    + cbn [app lin3r4_win.wordW].
      assert (Hc : forall W', lin3r4_win.wordW c R' = Some W' -> W = (b, z) :: W' ->
                   option_map (cons (b, z)) (lin3r4_win.wordW c (R' ++ X)) = Some W).
      { intros W' E1 E2. subst W. cbn [strip] in Hs.
        replace (sym_eqb b b && N.eqb z z)%bool with true in Hs by (destruct b; cbn; rewrite N.eqb_refl; reflexivity).
        rewrite (IH R' W' R'' X E1 Hs HN). reflexivity. }
      destruct b.
      * destruct (lin3r4_win.WROOM <=? z)%N; [exact H|].
        destruct (lin3r4_win.wordW c R') as [W'|] eqn:E1; cbn in H; [|discriminate]. injection H as <-. apply (Hc W'); reflexivity.
      * destruct (lin3r4_win.wordW c R') as [W'|] eqn:E1; cbn in H; [|discriminate]. injection H as <-. apply (Hc W'); reflexivity.
Qed.
Definition winG (v : lmv) : bool :=
  match lin3r4_win.wordW lin3r4_win.WRUNS (vR v) with
  | Some W => match strip W (vR v) with
              | Some ((S0, z) :: _ :: _) => (lin3r4_win.WROOM <=? z)%N
              | _ => false
              end
  | None => false
  end.
End lin3s14_rmac1.

Module lin3d27_orbit.
Import lin3t_round lin3k_phi lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris.
Local Open Scope nat_scope.
Lemma HyB_const n : 1 <= n -> (0 <= z1k n - Kturn (pk n - 1) + Uout (pk n - 1))%Z.
Proof.
  intro Hn. pose proof (pk_ge n) as Hpk. set (p := pk n - 1).
  assert (Hp : 1 <= p) by (unfold p; lia).
  pose proof (Ul_top p Hp) as U.
  destruct (UO_step p t1 (2 * Lp p - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos p); lia)) as (c & E & Hc & _).
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in E by lia.
  assert (Hz : (4 <= z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  unfold Kturn, Uout. destruct Hc as [-> | ->]; lia.
Qed.
End lin3d27_orbit.

Module lin3e57_fun.
Import lin3r_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3b2_rle lin3e25_sim.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Lemma Uo_eq P : lin3s9_uo.UoQ P = Uout P.
Proof. rewrite lin3s9_uo.UoQ_eq. apply lin3d25_window.UoN_eq. Qed.
Lemma Kt_eq P : KO.KturnF13 P = Kturn P.
Proof. rewrite KO.KturnF13_eq. apply lin3m2_rcfg.KturnF_eq. Qed.
Local Close Scope Z_scope.
Local Open Scope N_scope.
Fixpoint lN_eqb (a b : list N) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (N.eqb x y && lN_eqb a' b')%bool
  | _, _ => false
  end.
Lemma lN_eqb_true a : forall b, lN_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. rewrite H1, (IH _ H2). reflexivity.
Qed.
Lemma LpF_nat P : N.to_nat (lin3e0_fastphi.LpF P) = Lp P.
Proof. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. lia. Qed.
Lemma far_den p Fb X :
  den (trN (hcN p) (DdR ++ (S0, Fb) :: X)) 0inf = trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> den X 0inf).
Proof. rewrite trN_den, hcN_eq, DdR_den. reflexivity. Qed.
Lemma ls_two l (a b : nat) K T : ls l ((a :: b :: K) ++ T) = ls (ls l (K ++ T)) [a; b].
Proof. exact (ls_app' l [a; b] (K ++ T)). Qed.
Local Open Scope Z_scope.
End lin3e57_fun.

Module lin3e65_tail.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris
 lin3d44_partial lin3m1_shed lin3d26_hand lin3d27_levels lin3d27_orbit lin3e57_fun.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Definition tokB3 (s n : N) : nat := 6 + (3 * N.to_nat s + N.to_nat n).
Definition tokB1 (m : nat) : nat := 3 + mS (2 * Lp (pk (S m)) - 2 - wk m) 2.
Definition gapB (m : nat) : Z := Uout (pk (S m) - 1) + z1k (S m) - Kturn (pk (S m) - 1).
Theorem tailB_run m s nn a H l0 r : LateComp (S m) -> (N.to_nat s <= 2 * Lp (pk (S m)))%nat ->
  Z.of_N a = UO (pk (S m)) t1 (N.to_nat s) + (10 - 58 * Z.of_nat (Lp m)) ->
  Z.of_N H = 2 ^ muZ (pk (S m)) + 1200 * Z.of_nat (Lp m) + 676 ->
  cfgR l0 (N.to_nat nn) (enc (phiO (pk (S m)) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat a) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls (ls l0 [2%nat; tokB3 s nn]) [2%nat; tokB1 m]) 2 (enc (phiO (pk (S m) - 1) (fresh (pk (S m) - 1))))
       (tc t1 *> [S0]^^(Z.to_nat (gapB m)) *> r).
Proof.
  intros HLC Hs Ha HH. set (n := S m) in *. set (P := pk n) in *.
  destruct (level_closed m) as (_ & _ & _ & _ & HB & H0 & _). cbv zeta in HB, H0. fold n in HB, H0.
  pose proof (cA_closed m) as HcA. fold n in HcA. fold P in HcA.
  pose proof (pk_ge n) as Hpk. fold P in Hpk.
  destruct (late_entry_level n ltac:(unfold n; lia) HLC (N.to_nat s) l0 (N.to_nat nn) (N.to_nat H) r Hs
              ltac:(fold P; rewrite HB; lia) ltac:(fold P; rewrite H0, HcA; lia)) as (G & h & HG & Hh & R1).
  fold P in HG, Hh, R1. rewrite HB in HG.
  assert (EG : G = N.to_nat a) by lia. subst G.
  replace (n - 1)%nat with m in Hh, R1 by (unfold n; lia).
  rewrite lin3d26_debris.shed_base_ls in R1.
  pose proof (HyB_const n ltac:(unfold n; lia)) as Hy. fold P in Hy.
  assert (ESP : S (P - 1) = P) by lia.
  pose proof (Lp_pos P) as HLp. pose proof (wk_room n ltac:(unfold n; lia)) as Hwr. fold P in Hwr.
  replace (n - 1)%nat with m in Hwr by (unfold n; lia).
  pose proof (shed_x (P - 1) (2 * Lp P - 2 - wk m) (z1k n) h (Z.to_nat (gapB m))
                (ls l0 [2%nat; (3 + (3 + (3 * N.to_nat s + N.to_nat nn)))%nat]) 2 r ltac:(lia)
                ltac:(rewrite ESP; lia) ltac:(rewrite ESP; lia) ltac:(unfold gapB; fold n; fold P; lia)) as R2.
  rewrite ESP in R2.
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma gapB_val m : (lin3s9_uo.UoQ (pk (S m) - 1) - KO.KturnF13 (pk (S m) - 1) =? -4) = true ->
  gapB m = 834 + 1382 * Z.of_nat (Lp m).
Proof.
  intro H. apply Z.eqb_eq in H. rewrite Uo_eq, Kt_eq in H.
  destruct (level_closed m) as (_ & _ & _ & _ & _ & _ & H1 & _). cbv zeta in H1.
  unfold gapB. rewrite H1. lia.
Qed.
End lin3e65_tail.
