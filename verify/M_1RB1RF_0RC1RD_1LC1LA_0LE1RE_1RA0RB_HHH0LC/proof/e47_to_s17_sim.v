(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi
 e12_to_e12_place e1b_to_e1b_sim8 e4_to_s17_fast m3_to_s6_dd r2_to_r6_sym r3_junc_to_junc r_to_t_count s14_to_zh_engine.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s14_fb.
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove List Arith Lia NArith
 Bool ListNotations.
Fixpoint hasNZ (rs : list run) : bool :=
  match rs with [] => false | (_, N0) :: t => hasNZ t | _ => true end.
End lin3s14_fb.

Module lin3s15_child.
Import lin3b2_sim lin3s10_core lin3s10_lm lin3s8_bor lin3s14_ltape lin3s14_lmove.
Local Open Scope N_scope.
Definition gC (j : nat) : N := N.shiftl 1 (N.of_nat (2 * j + 3)) - 2.
Lemma gapsN_S j : lin3d31_child.gapsN (S j) = gC (S j) :: lin3d31_child.gapsN j.
Proof.
  unfold lin3d31_child.gapsN.
  rewrite seq_S, rev_app_distr. cbn [rev app map]. unfold gC.
  rewrite lin3s9_fresh.shiftl_LpN. replace (1 + j)%nat with (S j) by lia. f_equal. lia.
Qed.
Local Close Scope N_scope.
Lemma lm_out_appL L0 n Xw T R2 Y : lm_out (L0 ++ Y) n Xw T R2 = appL (lm_out L0 n Xw T R2) Y.
Proof. reflexivity. Qed.
End lin3s15_child.

Module lin3s19_end.
Import lin3s11_frame lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove.
Fixpoint splitRuns (Z : list titem) : list run * list titem :=
  match Z with
  | TRun r :: Z' => let '(W, Z2) := splitRuns Z' in (r :: W, Z2)
  | _ => ([], Z)
  end.
Lemma splitRuns_spec Z : matI Z = fst (splitRuns Z) ++ matI (snd (splitRuns Z)).
Proof.
  induction Z as [|[r|p0 M] Z IH]; [reflexivity| |reflexivity].
  cbn [splitRuns]. destruct (splitRuns Z) as [W Z2]. cbn [fst snd] in *. cbn [matI app]. rewrite IH. reflexivity.
Qed.
Definition unfoldB (Z : list titem) : option (list run * list titem) :=
  match Z with
  | TRun _ :: _ => Some (splitRuns Z)
  | _ => unfold1 Z
  end.
Lemma unfoldB_spec Z rs Z' : unfoldB Z = Some (rs, Z') -> matI Z = rs ++ matI Z'.
Proof.
  destruct Z as [|[r|p0 M] Z0].
  - cbn. discriminate.
  - unfold unfoldB. cbv beta iota. pose proof (splitRuns_spec (TRun r :: Z0)) as E. revert E.
    destruct (splitRuns (TRun r :: Z0)) as [W Z2]. cbn [fst snd]. intros E H. injection H as <- <-. exact E.
  - exact (unfold1_spec _ rs Z').
Qed.
(* Expose more of the packed tape if the current state has fewer
   than two visible runs, or if reading a register or completing a
   sweep would leave fewer than two. Inspect the raw remainder. *)
Definition needPeel (c : rcfg) : bool :=
  let '(q, LL, s, RR) := c in
  if len2 RR then
    match q,s with
    | C,S1 => match parse7R RR with Some (_,_,rest) => negb (len2 rest) | None => false end
    | B,S0 => match lin3s4_sweep3.sweepRuns LL RR with
              | Some (_,_,rest,_) => negb (len2 rest)
              | None => false
              end
    | _,_ => false
    end
  else true.
Definition peelV (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if (needPeel c) then
      match unfoldB Z with Some (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N) | None => None end
    else None
  end.
Theorem peelV_sound : LSound peelV.
Proof.
  intros [[c Z] ZL] y k. cbn [peelV].
  destruct (needPeel c); [|discriminate].
  destruct (unfoldB Z) as [[rs Z']|] eqn:E; [|discriminate].
  intro H. injection H as <- <-.
  apply LB_same. destruct c as [[[q LL] s] RR]. cbn [appR].
  rewrite !sdenL_eq, (unfoldB_spec _ _ _ E), !den_app. reflexivity.
Qed.
End lin3s19_end.

Module lin3s20_junc.
Import lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3t_round lin3k_phi.
Definition smallRuns (Z : list titem) : bool :=
  (match skipn 64 Z with [] => true | _ => false end) &&
  forallb (fun t => match t with TRun _ => true | TReg _ _ => false end) Z.
End lin3s20_junc.

Module lin3s21_fold.
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end.
Definition expT (p M : nat) (Z : list titem) : list titem := map TRun (regRuns p M) ++ Z.
Lemma expT_mat p M Z : matI (expT p M Z) = regRuns p M ++ matI Z.
Proof. unfold expT. apply matI_TRun. Qed.
Definition finT (thr : nat) (Z : list titem) : list titem :=
  match Z with
  | TReg p M :: Z' => if Nat.ltb M thr then expT p M Z' else Z
  | _ => Z
  end.
Lemma finT_mat thr Z : matI (finT thr Z) = matI Z.
Proof.
  destruct Z as [|[r|p M] Z]; try reflexivity. cbn [finT]. destruct (Nat.ltb M thr); [|reflexivity].
  rewrite expT_mat. reflexivity.
Qed.
Definition consM (thr : nat) (g : N) (Z : list titem) : list titem :=
  match lin3s8_bor.readGap g with
  | Some q =>
    match Z with
    | TReg p M :: Z' => if Nat.eqb q (S p) then TReg q (S M) :: Z' else TReg q 1 :: finT thr Z
    | _ => TReg q 1 :: Z
    end
  | None => TRun (S0, g) :: TRun (S1, 6%N) :: finT thr Z
  end.
Lemma consM_mat thr g Z : matI (consM thr g Z) = (S0, g) :: (S1, 6%N) :: matI Z.
Proof.
  unfold consM. destruct (lin3s8_bor.readGap g) as [q|] eqn:E.
  - apply lin3s8_bor.readGap_iff in E. subst g.
    assert (H1 : forall Y, matI (TReg q 1 :: Y) = (S0, (6 * LpN q)%N) :: (S1, 6%N) :: matI Y) by reflexivity.
    destruct Z as [|[r|p M] Z]; [apply H1|apply H1|].
    destruct (Nat.eqb q (S p)) eqn:Eq.
    + apply Nat.eqb_eq in Eq. subst q. reflexivity.
    + rewrite H1, finT_mat. reflexivity.
  - cbn [matI]. rewrite finT_mat. reflexivity.
Qed.
Fixpoint foldR (thr : nat) (X : list run) (Z : list titem) {struct X} : list titem :=
  match X with
  | [] => Z
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then consM thr g (foldR thr X2 Z) else TRun r :: finT thr (foldR thr X1 Z)
    | _, _ => TRun r :: finT thr (foldR thr X1 Z)
    end
  end.
Theorem foldR_mat thr : forall X Z, matI (foldR thr X Z) = X ++ matI Z.
Proof.
  fix IH 1. intros [|r X] Z; [reflexivity|].
  assert (D : matI (TRun r :: finT thr (foldR thr X Z)) = (r :: X) ++ matI Z).
  { cbn [matI app]. rewrite finT_mat, IH. reflexivity. }
  destruct r as [[|] g]; cbn [foldR]; [|exact D].
  destruct X as [|[[|] m] X2]; try exact D.
  destruct (N.eqb_spec m 6) as [->|]; [|exact D].
  rewrite consM_mat, IH. reflexivity.
Qed.
(* Only try a fold after seeing enough separators. The fold itself
   checks the gap before each separator and the order of the gaps. *)
Fixpoint separators (thr k : nat) (X : list run) : bool :=
  match X with
  | [] => false
  | (S1, 6%N) :: t => match k with O => true | S n => separators thr n t end
  | (S1, _) :: t => separators thr thr t
  | _ :: t => separators thr k t
  end.
(* Pack the regular trains directly. The expansion of the folded tape
   is the original tape, including where a train meets an earlier fold. *)
Definition foldC (thr : nat) (sc : scfg) : scfg :=
  let '((q, LL, s, RR), Z) := sc in
  if separators (Nat.pred thr) (Nat.pred thr) RR then
    let '(R', Z') := splitRuns (finT thr (foldR thr RR Z)) in ((q, LL, s, R'), Z')
  else sc.
Definition foldL (thr : nat) (x : lscfg) : lscfg := let '(sc, ZL) := x in (foldC thr sc, ZL).
Theorem foldL_den thr x : sdenL (foldL thr x) = sdenL x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold foldL, foldC. destruct (separators _ _ RR); [|reflexivity].
  pose proof (splitRuns_spec (finT thr (foldR thr RR Z))) as E.
  destruct (splitRuns (finT thr (foldR thr RR Z))) as [R' Z']. cbn [fst snd] in E.
  rewrite finT_mat, foldR_mat in E.
  rewrite !sdenL_eq. rewrite <- !den_app, E. reflexivity.
Qed.
Definition naRun : nat := 24.
Definition naReg : nat := 4.
Fixpoint lenUpTo (k : nat) (X : list run) : nat :=
  match k, X with
  | S k', _ :: X' => S (lenUpTo k' X')
  | _, _ => O
  end.
(* Do not expand a whole train merely to inspect a register. Expand
   regular gaps only when fewer than four runs are visible. *)
Definition needRuns Z := match Z with TReg _ _ :: _ => naReg | _ => naRun end.
Fixpoint expose (fuel have : nat) (Z : list titem) : list run * list titem :=
  match fuel with
  | O => ([], Z)
  | S f =>
    if Nat.ltb have (needRuns Z) then
      match unfoldB Z with
      | Some (rs,Z') =>
        let '(rs',Z'') := expose f (have + lenUpTo naRun rs) Z' in
        (rs ++ rs',Z'')
      | None => ([], Z)
      end
    else ([], Z)
  end.
Lemma expose_spec fuel : forall have Z, matI Z = fst (expose fuel have Z) ++ matI (snd (expose fuel have Z)).
Proof.
  induction fuel as [|f IH]; intros have Z; [reflexivity|]. cbn [expose].
  destruct (Nat.ltb have (needRuns Z)); [|reflexivity].
  destruct (unfoldB Z) as [[rs Z']|] eqn:E; [|reflexivity].
  specialize (IH (have + lenUpTo naRun rs) Z').
  destruct (expose f _ Z') as [rs' Z'']. cbn [fst snd] in *.
  rewrite (unfoldB_spec _ _ _ E), IH, app_assoc. reflexivity.
Qed.
Definition peelA (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    match Z with
    | [] => None
    | _ :: _ =>
      match c with
      | (C, _, S1, RR) =>
        match parse7R RR with
        | Some (_, _, rest) =>
          let have := lenUpTo naRun rest in
          if Nat.ltb have naRun then
            match expose naRun have Z with
            | ([], _) => None
            | (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N)
            end
          else None
        | None => None
        end
      | _ => None
      end
    end
  end.
Lemma peelA_den x y k : peelA x = Some (y, k) -> sdenL y = sdenL x /\ k = 0%N.
Proof.
  destruct x as [[c Z] ZL]. unfold peelA. destruct Z as [|z0 Z0]; [discriminate|].
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct (parse7R RR) as [[[a b] rest]|]; [|discriminate].
  destruct (Nat.ltb (lenUpTo naRun rest) naRun); [|discriminate].
  pose proof (expose_spec naRun (lenUpTo naRun rest) (z0 :: Z0)) as E.
  destruct (expose naRun (lenUpTo naRun rest) (z0 :: Z0)) as [rs Z']. cbn [fst snd] in E.
  destruct rs as [|r rs]; [discriminate|].
  intro H. injection H as <- <-. split; [|reflexivity]. cbn [appR].
  rewrite !sdenL_eq. rewrite E, !den_app. reflexivity.
Qed.
Theorem peelA_sound : LSound peelA.
Proof. intros x y k H. destruct (peelA_den _ _ _ H) as [D ->]. apply LB_same. exact D. Qed.
Definition foldMin : nat := 1024.
End lin3s21_fold.

Module lin3e47_frame.
Import lin3s6_dd lin3r3_macro.
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc lin3s21_fold lin3s10_lm
 lin3s14_rfdesc lin3s14_fb lin3b2_fast.
Definition orF (m1 m2 : lsmac) : lsmac := fun x => match m1 x with Some r => Some r | None => m2 x end.
Lemma orF_sound m1 m2 : LSound m1 -> LSound m2 -> LSound (orF m1 m2).
Proof. intros H1 H2 x y k. unfold orF. destruct (m1 x) as [[y1 k1]|] eqn:E; [intro H; injection H as <- <-; exact (H1 _ _ _ E)|apply H2]. Qed.
Definition fo (m : lsmac) : lsmac := fun x => match m x with Some (y, k) => Some (foldL foldMin y, k) | None => None end.
Lemma fo_sound m : LSound m -> LSound (fo m).
Proof. intros H x y k. unfold fo. destruct (m x) as [[y1 k1]|] eqn:E; [|discriminate]. intro H1. injection H1 as <- <-. rewrite foldL_den. exact (H _ _ _ E). Qed.
(* The right-hand tape is blank beyond this register.  Apply vdesc
   directly, leaving the token train packed on the left. *)
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s3_vdesc lin3s10_lm
 lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove.
Definition vdescT (vmin : nat) (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    match mklmv c with
    | Some v =>
      match vR v, vdec v with
      | [], Some (FVO P1, s0) =>
        if ((vmin <=? P1)%nat && (2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
            list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FVO P1) s0)) &&
            tail_eqb (vT v) (snd (lin3e1b_fastphi2.phiFNW2 (FVO P1) s0)))%bool then
          Some (((lm_out [] 2 XVfin TVfin [], []),
                 LTok (S vfin) (P1 - 2) :: LRuns (stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v) :: ZL), (s0 + 1)%N)
        else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma vdescT_sound vmin : LSound (vdescT vmin).
Proof.
  intros [[c [|z Z]] ZL] y k; [|discriminate]. unfold vdescT.
  destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct v as [n L0 Dg T R']. lmred.
  destruct R' as [|r R']; [|discriminate].
  destruct (lin3e0_sim7.decodeW Dg T) as [[[P T'|P T'|P|q] s]|]; try discriminate.
  destruct (_ && _)%bool eqn:H; [|discriminate].
  apply andb_prop in H as [H ET]. apply andb_prop in H as [H ED].
  apply andb_prop in H as [H HS]. apply andb_prop in H as [_ Hq].
  apply Nat.leb_le in Hq. apply N.leb_le in HS. rewrite lin3e0_fastphi.maxSNW_eq, maxSN_eq in HS. cbn [maxS] in HS.
  apply list_nat_eqb_eq in ED. apply tail_eqb_eq in ET.
  rewrite lin3e1b_fastphi2.phiFNW2_eq, <- (N2Nat.id s), phiFN_eq in ED, ET. cbn [phiF] in ED, ET.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  cbn [sdenL matL]. rewrite !sden_nil, <- lin3s15_child.lm_out_appL, app_nil_l. cbn [appL].
  pose proof (readV_frame _ _ (matL ZL) [] Ev) as I. unfold vX in I.
  replace (appR (appL c (matL ZL)) []) with (appL c (matL ZL)) in I by
    (destruct c as [[[q0 LL] h] RR]; cbn [appR appL]; rewrite app_nil_r; reflexivity).
  cbn [vn vL0 vDg vT vR] in I.
  rewrite I, lm_out_den, <- XVfin_eq, <- TVfin_eq, <- app_assoc, !stackN_den.
  set (j := q-2). assert (E : q = S (vfin + j)) by (unfold j, vfin; lia).
  rewrite E in HS, ED, ET.
  destruct (vdesc j vfin (N.to_nat s) (den (L0 ++ matL ZL) 0inf) (N.to_nat n) (le_n 1) ltac:(lia))
    as (t & Ht & Run).
  exists t. split; [lia|].
  unfold XV, TV in Run. rewrite <- ED, <- ET, lin3s3_vdesc.ls_app4 in Run.
  cbn [map]. replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia.
  exact Run.
Qed.
Definition peelT : lsmac := orF lin3s21_fold.peelA (fo peelV).
Definition juncT (x : lscfg) : option (lscfg * N) :=
  let '((c,Z),ZL) := x in
  if smallRuns Z then liftV BlankEnd try_junc_v ((appR c (matI Z),[]),ZL) else None.
Lemma juncT_sound : LSound juncT.
Proof.
  intros [[c Z] ZL] y k. unfold juncT. destruct (smallRuns Z); [|discriminate].
  intro H. apply (liftV_sound _ _ try_junc_sound _ _ _) in H.
  cbn [sdenL] in *. rewrite sden_nil, appL_appR in H. exact H.
Qed.
Definition ddjT := liftV OpenEnd try_ddj_v.
Lemma ddjT_sound : LSound ddjT.
Proof. apply liftV_sound, try_ddj_sound. Qed.
Definition rightEdge (Z : list titem) := match Z with [] => BlankEnd | _ => OpenEnd end.
Definition e_fb : lsmac := fun x =>
  let '((c,Z),ZL) := x in let '(_,LL,_,RR) := c in
  if hasNZ LL && match Z with [] => true | _ => len2 RR && hasNZ RR end then
    match macroAt OpenEnd (rightEdge Z) c with Some (d,k) => Some (((d,Z),ZL),k) | None => None end
  else None.
Lemma e_fb_sound : LSound e_fb.
Proof.
  intros [[[[[q LL] s] RR] Z] ZL] y k. unfold e_fb.
  destruct (_ && _)%bool; [|discriminate].
  destruct (macroAt _ _ _) as [[d j]|] eqn:M; [|discriminate].
  intro H. injection H as <- <-. exists (N.to_nat j). split; [lia|].
  cbn [sdenL sden]. rewrite !display_app.
  pose proof (macroAt_sound _ _ _ _ _ (den (matL ZL) 0inf) (den (matI Z) 0inf) M) as Run.
  destruct Z; exact Run.
Qed.
Definition e_loc : lsmac := framedMove.
Lemma e_loc_sound : LSound e_loc. Proof. exact framedMove_sound. Qed.
Lemma peelT_sound : LSound peelT.
Proof.
  apply orF_sound; [apply peelA_sound|apply fo_sound, peelV_sound].
Qed.
Import lin3s4_sweep3.
(* Behind a cut, check the two visible runs before adding back the
   leftover zero cells. Blank tape has no such restriction. *)
Definition sweep (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((B, leftRuns, S0, rightRuns), Z), ZL) =>
    match sweepRuns leftRuns rightRuns with
    | Some (LL, g, RR, k) =>
        if match Z with [] => true | _ => len2 RR end then
          Some ((((B, LL, S0, pushAt (rightEdge Z) S0 (g-1) RR), Z), ZL), k)
        else None
    | None => None
    end
  | _ => None
  end.
Lemma e_sw_sound : LSound sweep.
Proof.
  intros [[[[[q L] s] R] Z] ZL] y k. destruct q, s; cbn [sweep]; try discriminate.
  destruct (sweepRuns L R) as [[[[LL g] RR] t]|] eqn:E; [|discriminate].
  destruct (match Z with [] => true | _ => len2 RR end); [|discriminate].
  intro H. injection H as <- <-. destruct (sweepRuns_ok _ _ _ _ _ _ E) as [Hg Run].
  exists (N.to_nat t). split; [lia|]. rewrite !sdenL_eq.
  assert (A : edgeTail (rightEdge Z) (den (matI Z) 0inf) = den (matI Z) 0inf) by (destruct Z; reflexivity).
  rewrite <- A, pushAt_den, A.
  replace (N.to_nat g) with (S (N.to_nat (g-1))) in Run by lia. exact (Run _ _).
Qed.
End lin3e47_frame.

Module lin3s17_place.
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3c3_marker lin3d25_train lin3d27_death lin3e12_place lin3s11_tape lin3s14_ltape
 lin3s17_cross.
Lemma dtr_train p : forall w, trainR (dtr (S p)) (mk6 *> w) = mk6 *> trainS p p w.
Proof.
  induction p as [|p IH]; intro w; [reflexivity|].
  rewrite dtr_S. cbn [trainR trainS Nat.pred]. rewrite IH.
  replace (N.to_nat (6 * LpN (S p))) with (6 * Lp (S p))%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
(* Each marker determines the next by removing two binary digits. *)
Definition dn (x:N) : N := match x with Npos (xO (xI (xI r))) => Npos (xO r) | _ => x end.
Lemma dn_ok p : dn (6*LpN p) = (6*LpN (Nat.pred p))%N.
Proof.
 destruct p as [|p];[reflexivity|]. pose proof (lin3s7_blk.LpN_pos p) as H. cbn [Nat.pred LpN]. destruct (LpN p) as [|q];[lia|].
 replace (6*(4*N.pos q+1))%N with (Npos (xO (xI (xI (3*q))))) by lia. cbn [dn]. lia.
Qed.
Fixpoint regF (x:N) (M:nat) : list run := match M with O => [] | S m => (S0,x)::(S1,6%N)::regF (dn x) m end.
Lemma regF_ok M : forall p, regF (6*LpN p) M = regRuns p M.
Proof. induction M as [|M IH];intro p;[reflexivity|]. cbn [regF regRuns]. rewrite dn_ok, IH. reflexivity. Qed.
Definition placeRuns (P : nat) (g : N) (Rt : list run) : list run :=
  (S0, (6 * LpN P + 2)%N) :: (S1, 6%N) ::
  regF (6*LpN (P-1)) (P-1) ++ [(S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma placeRuns_den P g Rt z : (1 <= P)%nat ->
  den (placeRuns P g Rt) z =
  [S0]^^(6 * Lp P + 2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt z).
Proof.
  intro HP. destruct P as [|p]; [lia|]. rewrite dtr_train. unfold placeRuns. rewrite regF_ok.
  replace (S p - 1)%nat with p by lia.
  cbn [den]. rewrite den_app, regRuns_den.
  replace (N.to_nat (6 * LpN (S p) + 2)) with (6 * Lp (S p) + 2)%nat by (rewrite LpN_eq; lia).
  reflexivity.
Qed.
Lemma place_reaches x P s n G L0 Rt Z g :
 canonArrS x=Some (S P,s,n,G,L0,Rt,Z) -> (1<=P)%nat -> placeB P s G=Some g ->
 sdenL x -[tm]->* sdenL (((C,stackN [2;6+3*s+n]%N++L0,S1,placeRuns P g Rt),Z),[]).
Proof.
  intros EA HP EP.
  pose proof (e12_placeB P s n G g (den L0 0inf) (den Rt (den (matI Z) 0inf)) HP EP) as Run.
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA).
  rewrite sdenL_eq. cbn [matL]. rewrite stackN_den, (placeRuns_den P g Rt _ HP). cbn [map den].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  apply progress_evstep. exact Run.
Qed.
End lin3s17_place.

Module lin3s17_sim.
Import lin3r_rules lin3b2_sim.
Lemma ev_LB a b : a -[tm]->* b -> LB a b 0.
Proof. intro H. apply multistep_evstep_iff in H as (t & R). exists t. split; [cbn; lia|exact R]. Qed.
End lin3s17_sim.
