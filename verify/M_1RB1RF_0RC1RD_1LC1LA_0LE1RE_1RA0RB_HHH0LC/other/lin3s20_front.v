From BusyCoq Require BB62 TM.
From L3 Require lin3c1_cfdesc lin3e0_fastphi lin3r17_abs lin3s10_core lin3s10_phi lin3s13_konst lin3s16_abs lin3s16_ctrain lin3s17_fast lin3s17_place lin3s18_place lin3s6_kd lin3s9_uo.
From L3 Require Import lin3s14_lmove lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s16_sim lin3s17_sim lin3s18_vdesc lin3s11_chain lin3s19_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s3_fdesc lin3s7_blk lin3e9_unit lin3e15_inst lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s17_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition canonArrC (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmvS c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if (tail_eqb (vT v) t1 && lin3b2_fast.list_nat_eqb (vDg v) (fst (lin3s10_phi.phiFNC (FO q t1) s)))%bool
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrC_eq x : canonArrC x = lin3s17_cross.canonArrS x.
Proof.
  unfold canonArrC, lin3s17_cross.canonArrS. destruct x as [[c Z] ZL]. destruct ZL; [|reflexivity].
  destruct (mklmvS c) as [v|]; [|reflexivity].
  destruct (vdec v) as [[[P T|P T|P|P] s]|]; try reflexivity.
  destruct T; try reflexivity. rewrite lin3s10_phi.phiFNC_eq. reflexivity.
Qed.
Definition kapG (P : nat) : N := cellsW (lin3s10_phi.blkS P (LpN P - 3)).
Lemma kapG_eq P : kapG P = lin3s17_fast.kapF P.
Proof. unfold kapG, lin3s17_fast.kapF. rewrite lin3s10_phi.blkS_eq. reflexivity. Qed.
Definition APg (P : nat) : Z := (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kapG P))%Z.
Lemma APg_eq P : APg P = lin3s17_fast.APf P.
Proof. unfold APg, lin3s17_fast.APf. rewrite kapG_eq. reflexivity. Qed.
Definition KUg (P : nat) : Z := (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapG P))%Z.
Lemma KUg_eq P : KUg P = lin3s17_fast.KUf P.
Proof. unfold KUg, lin3s17_fast.KUf. rewrite kapG_eq. reflexivity. Qed.
Definition usedEndG (q : nat) (T : tailT) : nat :=
  cdiff (enc (lin3s10_phi.phiONC q 0)) T
        (enc (1 :: 0 :: dg (lin3s10_phi.blkS q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndG_eq q T : usedEndG q T = lin3c1_cfdesc.usedEndF4 q T.
Proof.
  unfold usedEndG, lin3c1_cfdesc.usedEndF4, lin3s3_fdesc.phiOF. rewrite lin3s10_phi.phiONC_eq, lin3s10_phi.blkS_eq.
  reflexivity.
Qed.
Definition cQg (q : nat) : nat :=
  match roundT (enc (lin3s10_phi.phiONC (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) t1 with
  | Some (_, _, c) => c | None => 0%nat end.
Lemma cQg_eq q : cQg q = lin3e9_unit.cQ q.
Proof. unfold cQg, lin3e9_unit.cQ, lin3s3_fdesc.phiOF. rewrite lin3s10_phi.phiONC_eq. reflexivity. Qed.
Definition bOfG (q : nat) (s : N) : N :=
  (lin3s10_core.usedFNC (FO q t1) s s + N.of_nat (usedEndG q t1) + N.of_nat (cQg q))%N.
Lemma bOfG_eq q s : bOfG q s = lin3s17_fast.bOfF q s.
Proof. unfold bOfG, lin3s17_fast.bOfF. rewrite usedEndG_eq, cQg_eq. reflexivity. Qed.
Definition placeBg (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOfG (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOfG (S P) s) - lin3s9_uo.UoQ P - lin3s13_konst.KdF13 P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Lemma placeBg_eq P s G : placeBg P s G = lin3s17_place.placeBf P s G.
Proof.
  unfold placeBg, lin3s17_place.placeBf. rewrite bOfG_eq, lin3s13_konst.KdF13_eq, lin3s6_kd.KdC_eq. reflexivity.
Qed.
Definition crossMoveG (x : lscfg) : option (lscfg * nat) :=
  match canonArrC x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && lin3s17_fast.hasMarker Rt && (s <=? 2 * LpN (S P))%N)%bool then
      if (lin3s10_core.usedFNC (FO (S P) t1) s s <=? G)%N then
        let b := bOfG (S P) s in
        if (b <=? G)%N then
          let '(k, L', s', n', G', R'') :=
            lin3s17_fast.crossRf lin3e15_inst.allcls 20 (APg P) (KUg P) P Rt L0 s n G (G - b) in
          match k with O => None | S _ => Some (lin3s17_cross.outCfg P L' s' n' G' R'' Z, k) end
        else None
      else None
    else None
  | _ => None
  end.
Lemma crossMoveG_eq x : crossMoveG x = lin3s17_fast.crossMoveF x.
Proof.
  unfold crossMoveG, lin3s17_fast.crossMoveF. rewrite canonArrC_eq.
  destruct (lin3s17_cross.canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|]; [|reflexivity].
  destruct q as [|P]; [reflexivity|].
  destruct ((1 <=? P)%nat && lin3s17_fast.hasMarker Rt && (s <=? 2 * LpN (S P))%N)%bool; [|reflexivity].
  rewrite bOfG_eq, APg_eq, KUg_eq.
  destruct (N.leb_spec (lin3s10_core.usedFNC (FO (S P) t1) s s) G) as [H|H]; [reflexivity|].
  cbv zeta.
  assert (E : (lin3s17_fast.bOfF (S P) s <=? G)%N = false).
  { apply N.leb_gt. unfold lin3s17_fast.bOfF. lia. }
  rewrite E. reflexivity.
Qed.
Theorem crossMoveG_sound x y k : crossMoveG x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. rewrite crossMoveG_eq. apply lin3s17_fast.crossMoveF_sound. Qed.
Definition placeMoveSC (x : lscfg) : option (lscfg * nat) :=
  match canonArrC x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (lin3s18_place.placeMin <=? P))%nat%bool then
      match placeBg P s G with
      | Some g => Some (lin3s18_place.placeOutS P s n g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveSC_eq x : placeMoveSC x = lin3s18_place.placeMoveS x.
Proof.
  unfold placeMoveSC, lin3s18_place.placeMoveS, lin3s18_place.placeMoveSP. rewrite canonArrC_eq.
  destruct (lin3s17_cross.canonArrS x) as [[[[[[[[|P] s] n] G] L0] Rt] Z]|]; try reflexivity. rewrite placeBg_eq. reflexivity.
Qed.
Definition placeMoveC (x : lscfg) : option (lscfg * nat) :=
  match canonArrC x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000))%nat then
      match placeBg P s G with
      | Some g => Some ((((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, lin3s17_place.placeRuns P g Rt), Z), []), P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveC_eq x : placeMoveC x = lin3s17_place.placeMove x.
Proof.
  unfold placeMoveC, lin3s17_place.placeMove. rewrite canonArrC_eq.
  destruct (lin3s17_cross.canonArrS x) as [[[[[[[[|P] s] n] G] L0] Rt] Z]|]; try reflexivity. rewrite placeBg_eq. reflexivity.
Qed.
Definition arrQ (x : lscfg) : option (nat * N * N * list run) :=
  match x with
  | ((c, Z), []) =>
    match mklmvS c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt => if tail_eqb (vT v) t1 then Some (q, s, G, Rt) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Definition pg21 (x : lscfg) : bool :=
  match arrQ x with
  | Some (S P, _, G, _) => (N.shiftl 1 (N.of_nat (2 * P)) <=? G)%N
  | _ => false
  end.
Definition cg21 (x : lscfg) : bool :=
  match arrQ x with
  | Some (S P, s, G, Rt) =>
      ((1 <=? P)%nat && lin3s17_fast.hasMarker Rt && (s <=? 2 * LpN (S P))%N)%bool
      && (lin3s10_core.usedFNC (FO (S P) t1) s s <=? G)%N
  | _ => false
  end.
Definition ixF (a k : nat) : nat := (1000 * 1000 * a + k)%nat.
Definition front21 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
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
          | None => pre17z lim x
          end
        end
      end end
    end
  end.
Lemma front21_sound lim x j y k : front21 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold front21. destruct (vdescS x) as [[y1 k1]|] eqn:E.
  { intro H. injection H as _ <- <-. exact (vdescS_sound _ _ _ E). }
  destruct (if pg21 x then placeMoveSC x else None) as [[y1 k1]|] eqn:E0.
  { destruct (pg21 x); [|discriminate]. rewrite placeMoveSC_eq in E0.
    generalize (ixF 5 k1). intros j5 H. injection H as _ <- <-. apply ev_LB. exact (lin3s18_place.placeMoveS_sound _ _ _ E0). }
  destruct (if cg21 x then crossMoveG x else None) as [[y1 k1]|] eqn:E1.
  { destruct (cg21 x); [|discriminate].
    generalize (ixF 1 k1). intros j5 H. injection H as _ <- <-. apply ev_LB. exact (crossMoveG_sound _ _ _ E1). }
  destruct (if pg21 x then placeMoveC x else None) as [[y1 k1]|] eqn:E1b.
  { destruct (pg21 x); [|discriminate]. rewrite placeMoveC_eq in E1b.
    generalize (ixF 2 k1). intros j5 H. injection H as _ <- <-. apply ev_LB. exact (lin3s17_place.placeMove_sound _ _ _ E1b). }
  destruct (if hasLeftNode x then deathB x else None) as [[y0 k0]|] eqn:ED.
  { destruct (hasLeftNode x); [|discriminate]. intro H. injection H as _ <- <-. exact (deathB_sound _ _ _ ED). }
  destruct (danger x); [discriminate|].
  destruct (lin3s16_ctrain.childLRT 4 x) as [[y0 k0]|] eqn:E2.
  { intro H. injection H as _ <- <-. exact (lin3s16_ctrain.childLRT_sound 4 _ _ _ E2). }
  apply pre17z_sound.
Qed.
Definition bigFE (x : lscfg) : bool :=
  match x with
  | ((c, _), []) =>
    match mklmvS c with
    | Some v => match vdec v with
                | Some (FE Pb _, _) => (Nat.leb 300000 Pb && tail_eqb (vT v) tE)%bool
                | _ => false
                end
    | None => false
    end
  | _ => false
  end.
Definition msBig : list (nat * lsmac) :=
  [ (402, walkS); (404, liftS try_bcovf_s); (407, liftS try_chainS);
    (408, liftS try_death3_s); (415, liftS try_fdesc13_s); (416, liftS try_contact_s); (418, liftS try_iterV_s);
    (420, liftS sweepR); (421, liftS try_absorb_s); (437, liftS lin3r17_abs.try_absorbS); (436, liftS lin3s16_abs.absS);
    (422, liftS try_resume13_s); (424, liftS try_ddj_s); (426, liftS try_win_s); (427, locR); (499, liftS try_m9_s) ]%nat.
Lemma msBig_sound : Forall (fun p => LSound (snd p)) msBig.
Proof.
  unfold msBig.
  repeat constructor; cbn [snd]; try apply liftS_sound.
  all: first [ exact walkS_sound | exact try_bcovf_s_sound | exact try_chainS_sound
             | exact try_death3_s_sound | exact try_fdesc13_s_sound | exact try_contact_s_sound
             | exact try_iterV_s_sound | exact sweepR_sound | exact try_absorb_s_sound
             | exact lin3r17_abs.try_absorbS_sound | exact lin3s16_abs.absS_sound | exact try_resume13_s_sound
             | exact try_ddj_s_sound | exact try_win_s_sound | exact locR_sound | exact try_m9_s_sound ].
Qed.
