From BusyCoq Require BB62.
From L3 Require lin3e4_loc lin3e4_memo lin3m3_chain lin3r17_abs lin3s10_core lin3s16_abs lin3s16_ctrain lin3s4_ident lin3s4_iter scout1_wlift.
From L3 Require Import lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s11_frame lin3s11_sim lin3s14_ltape lin3s14_lmove lin3s14_chain lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s16_sim lin3s18_vdesc lin3s11_chain lin3s13_ms48 lin3s15_sim lin3t_round lin3k_phi.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition try_identC (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some Rt =>
          match lin3s4_ident.wtakeC 64 Rt [] with
          | Some ([], _, _) => None
          | Some (w, h, R') =>
            let cells := tc T ++ w in
            match lin3m3_chain.tokz cells 0 [] with
            | Some (Y, T') =>
              if lin3m3_chain.sym_list_eqb (flat Y ++ tc T') cells then
                match lin3s10_core.itlC lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0 with
                | (Z, T'', k, u) =>
                  if Nat.leb 1 k then
                    Some (lm_out L0 (n + 3 * N.of_nat k) Z T'' (pushn S0 (h - N.of_nat u) R'), N.of_nat k)
                  else None
                end
              else None
            | None => None
            end
          | None => None
          end
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_identC_eq c : try_identC c = lin3s4_ident.try_ident c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_identC lin3s4_ident.try_ident];
    try (match goal with |- None = None => reflexivity end).
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (strip _ RR) as [Rt|]; [|reflexivity].
  destruct (lin3s4_ident.wtakeC 64 Rt []) as [[[w h] R']|]; [|reflexivity].
  destruct w as [|w0 w1]; [reflexivity|]. cbv zeta.
  destruct (lin3m3_chain.tokz _ 0 []) as [[Y T']|]; [|reflexivity].
  destruct (lin3m3_chain.sym_list_eqb _ _); [|reflexivity].
  rewrite lin3s10_core.itlC_eq. reflexivity.
Qed.
Lemma look19 : lin3e4_memo.lookM 19 lin3e4_memo.locTab = lin3e4_loc.ifM lin3e4_loc.identG lin3s4_ident.try_ident.
Proof. cbv [lin3e4_memo.lookM lin3e4_memo.locTab Nat.eqb]. exact eq_refl. Qed.
Definition wl19 : lsmac := liftS (scout1_wlift.liftW (lin3e4_loc.ifM lin3e4_loc.identG try_identC)).
Lemma wl19_eq x : wl19 x = wl 19 x.
Proof.
  unfold wl19, wl. rewrite look19.
  destruct x as [[c Z] ZL]. destruct ZL as [|z ZL]; cbn [liftS scout1_wlift.liftW]; [|exact eq_refl].
  unfold lin3e4_loc.ifM. rewrite try_identC_eq. exact eq_refl.
Qed.
Lemma firstLz_ext x : forall ms ms', Forall2 (fun p q : nat * lsmac => fst p = fst q /\ snd p x = snd q x) ms ms' ->
  firstLz ms x = firstLz ms' x.
Proof.
  induction 1 as [|[i f] [j g] ms ms' [Hi Hf] _ IH]; [reflexivity|].
  cbn [fst snd] in Hi, Hf. subst j. cbn [firstLz]. rewrite Hf, IH. reflexivity.
Qed.
Definition msN25 : list (nat * lsmac) :=
  [ (600, wl 0); (402, walkS); (610, wl 10); (611, wl 11); (612, wl 12); (619, wl19);
    (420, liftS sweepR); (427, locB); (498, liftS fbE); (417, liftS chainUs) ]%nat.
Lemma msN25_eq x : firstLz msN25 x = firstLz msN x.
Proof.
  apply firstLz_ext. unfold msN25, msN.
  repeat (apply Forall2_cons; [cbn [fst snd]; split; [reflexivity|
    match goal with |- wl19 _ = _ => apply wl19_eq | |- ?a = ?a => exact (eq_refl a) end]|]). apply Forall2_nil.
Qed.
Definition msR25z (v : lmv) : list (nat * lsmac) :=
  [ (600, wl 0); (402, walkS); (403, liftS try_child10_s); (404, liftS try_bcovf_s); (605, wlv v 5); (606, wlv v 6);
    (407, liftS try_chainS); (417, if rlen 16 (vR v) then noneL else liftS chainU);
    (408, liftS try_death3_s); (609, wlv v 9); (610, wl 10); (611, wl 11); (612, wl 12); (613, wlv v 13);
    (415, liftS try_fdesc13_s); (416, liftS try_contact_s); (418, liftS try_iterV_s); (619, wl19);
    (420, liftS sweepR); (421, liftS try_absorb_s); (437, liftS lin3r17_abs.try_absorbS); (436, liftS lin3s16_abs.absS);
    (422, liftS try_resume13_s); (424, liftS try_ddj_s); (426, liftS try_win_s); (427, locR); (499, liftS try_m9_s) ]%nat.
Lemma msR25z_eq v x : firstLz (msR25z v) x = firstLz (msR17z v) x.
Proof.
  apply firstLz_ext. unfold msR25z, msR17z.
  repeat (apply Forall2_cons; [cbn [fst snd]; split; [reflexivity|
    match goal with |- wl19 _ = _ => apply wl19_eq | |- ?a = ?a => exact (eq_refl a) end]|]). apply Forall2_nil.
Qed.
Definition pre25z (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match x with
  | ((c, Z), []) =>
    if isBigCH c then None else
    if (match Z with [] => true | _ => smallZ Z end) then None else
    match mklmvS c with
    | Some v => if guardLA lim v then None else firstLz (msR25z v) x
    | None => None
    end
  | _ => None
  end.
Lemma pre25z_eq lim x : pre25z lim x = pre17z lim x.
Proof.
  destruct x as [[c Z] ZL]. unfold pre25z, pre17z. destruct ZL; [|reflexivity].
  destruct (isBigCH c); [reflexivity|]. destruct (match Z with [] => true | _ => smallZ Z end); [reflexivity|].
  destruct (mklmvS c) as [v|]; [|reflexivity]. destruct (guardLA lim v); [reflexivity|apply msR25z_eq].
Qed.
Definition front25 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match vdescS x with
  | Some r => Some (341%nat, r)
  | None =>
    let pg := pg21 x in
    match (if pg then placeMoveSC x else None) with
    | Some (y, k) => Some (ixF 5 k, (y, 0%N))
    | None =>
      match (if cg21 x then crossMoveG x else None) with
      | Some (y, k) => Some (ixF 1 k, (y, 0%N))
      | None =>
      match (if pg then placeMoveC x else None) with
      | Some (y, k) => Some (ixF 2 k, (y, 0%N))
      | None =>
        match (if hasLeftNode x then deathB x else None) with
        | Some r => Some (338%nat, r)
        | None =>
          if danger x then None else
          match lin3s16_ctrain.childLRT 4 x with
          | Some r => Some (336%nat, r)
          | None => pre25z lim x
          end
        end
      end end
    end
  end.
Lemma front25_eq lim x : front25 lim x = front21 lim x.
Proof. unfold front25, front21. rewrite pre25z_eq. reflexivity. Qed.
Definition moveL23i (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match retN x with
  | Some r => Some (628%nat, r)
  | None =>
  match peelV x with
  | Some r => Some (340%nat, r)
  | None =>
  match peelSw x with
  | Some r => Some (340%nat, r)
  | None =>
  if noLM x then
    match firstLz msN25 x with
    | Some r => Some r
    | None =>
      match lin3s16_abs.peelL x with
      | Some r => Some (340%nat, r)
      | None => if bigEx x then None else tail20 lim x
      end
    end
  else
    match liftS juncS x with
    | Some r => Some (425%nat, r)
    | None =>
    match (if bigFE x then firstLz msBig x else None) with
    | Some r => Some r
    | None =>
      match front25 lim x with
      | Some r => Some r
      | None => tail20 lim x
      end
    end end
  end end end.
Theorem moveL23i_eq lim x : moveL23i lim x = moveL23 lim x.
Proof. unfold moveL23i, moveL23. rewrite msN25_eq, front25_eq. reflexivity. Qed.
Definition moveL25 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match peelA x with
  | Some r => Some (340%nat, r)
  | None =>
    match moveL23i lim x with
    | Some (j, (y, k)) => Some (j, (foldL foldMin y, k))
    | None => None
    end
  end.
Theorem moveL25_eq lim x : moveL25 lim x = moveL24 lim x.
Proof. unfold moveL25, moveL24. rewrite moveL23i_eq. reflexivity. Qed.
