From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e4_loc lin3r17_abs lin3r3_macro lin3r4_win lin3s12_sweep lin3s15_lift lin3s16_abs lin3s3_contact lin3s3_ret lin3s3_vdesc lin3s4_sweep3 lin3s6_dd lin3s6_guard lin3s9_flev.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc lin3s21_fold lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s18_vdesc lin3s11_chain lin3b2_fast lin3s13_fdacc lin3s22_once lin3e46_kern lin3e47_chain lin3s14_ffast.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition addT (x : lscfg) (L : list run) : lscfg := let '(sc, ZL) := x in (sc, ZL ++ [LRuns L]).
Definition omapT (L : list run) (o : option (lscfg * N)) : option (lscfg * N) :=
  match o with Some (y, k) => Some (addT y L, k) | None => None end.
Definition ZFr (m : lsmac) : Prop := forall x y k L, m x = Some (y, k) -> m (addT x L) = Some (addT y L, k).
Definition ZFull (m : lsmac) : Prop := forall x L, m (addT x L) = omapT L (m x).
Lemma ZFull_ZFr m : ZFull m -> ZFr m.
Proof. intros H x y k L E. rewrite H, E. reflexivity. Qed.
Definition FM (m : lsmac) : Prop := LSound m /\ ZFr m.
Definition orF (m1 m2 : lsmac) : lsmac := fun x => match m1 x with Some r => Some r | None => m2 x end.
Lemma orF_sound m1 m2 : LSound m1 -> LSound m2 -> LSound (orF m1 m2).
Proof. intros H1 H2 x y k. unfold orF. destruct (m1 x) as [[y1 k1]|] eqn:E; [intro H; injection H as <- <-; exact (H1 _ _ _ E)|apply H2]. Qed.
Lemma orF_full m1 m2 : ZFull m1 -> ZFull m2 -> ZFull (orF m1 m2).
Proof. intros H1 H2 x L. unfold orF. rewrite H1. destruct (m1 x) as [[y1 k1]|]; [reflexivity|apply H2]. Qed.
Lemma foldL_addT thr y L : foldL thr (addT y L) = addT (foldL thr y) L.
Proof. destruct y as [sc ZL]. reflexivity. Qed.
Definition fo (m : lsmac) : lsmac := fun x => match m x with Some (y, k) => Some (foldL foldMin y, k) | None => None end.
Lemma fo_sound m : LSound m -> LSound (fo m).
Proof. intros H x y k. unfold fo. destruct (m x) as [[y1 k1]|] eqn:E; [|discriminate]. intro H1. injection H1 as <- <-. rewrite foldL_den. exact (H _ _ _ E). Qed.
Lemma fo_full m : ZFull m -> ZFull (fo m).
Proof. intros H x L. unfold fo. rewrite H. destruct (m x) as [[y1 k1]|]; [|reflexivity]. cbn [omapT]. rewrite foldL_addT. reflexivity. Qed.
Lemma fo_zfr m : ZFr m -> ZFr (fo m).
Proof. intros H x y k L. unfold fo. destruct (m x) as [[y1 k1]|] eqn:E; [|discriminate]. intro H1. injection H1 as <- <-. rewrite (H _ _ _ L E), foldL_addT. reflexivity. Qed.
Ltac dm := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
Ltac zfull f := intros [[c Z] ZL] L; destruct c as [[[q LL] s] RR]; cbn [addT omapT]; unfold f; dm; reflexivity.
Lemma m9L_full : ZFull m9L.        Proof. zfull m9L. Qed.
Lemma m9LR_full : ZFull lin3s15_lift.m9LR.   Proof. unfold lin3s15_lift.m9LR. zfull lin3s15_lift.liftLR. Qed.
Lemma fbLR_full : ZFull lin3s15_lift.fbLR.   Proof. zfull lin3s15_lift.fbLR. Qed.
Lemma m9fbL_full : ZFull m9fbL.    Proof. zfull m9fbL. Qed.
Lemma locL_full : ZFull locL.      Proof. zfull locL. Qed.
Lemma locB_full : ZFull locB.      Proof. zfull locB. Qed.
Lemma mklmvS_appL' q LL s RR v X : mklmvS (q, LL, s, RR) = Some v -> len2 LL = true ->
  mklmvS (appL (q, LL, s, RR) X) = Some (setL0 v (vL0 v ++ X)).
Proof.
  intros H HL. apply len2_spec in HL. cbn [appL]. destruct q, s; cbn [mklmvS] in *; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E; [|discriminate]. rewrite (left_split_app _ _ _ X E HL).
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|]; try discriminate.
  destruct (strip _ RR) as [R'|]; [|discriminate]. injection H as <-. reflexivity.
Qed.
Lemma sweep_left c c' k X : lin3s12_sweep.try_sweep3F c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate. cbn [lin3s12_sweep.try_sweep3F].
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
  assert (H : lin3s12_sweep.try_sweep3F (B, LL ++ X, S0, RR) =
              Some ((B, lin3s4_sweep3.pushOuts ms (LL ++ X), S0, pushn S0 (g - 1) R'), N.of_nat (lin3s4_sweep3.cnt ms)))
    by (cbn [lin3s12_sweep.try_sweep3F]; rewrite E; reflexivity).
  pose proof (lin3e4_loc.try_sweep3F_sound _ _ _ H) as R. cbn [appL].
  eapply LB_eq; [reflexivity| |exact R].
  rewrite !denote_eq, den_app, !lin3s4_sweep3.pushOuts_den, den_app. reflexivity.
Qed.
Definition sweepT (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) => match lin3s12_sweep.try_sweep3F c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Lemma sweepT_sound : LSound sweepT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [sweepT].
  destruct (lin3s12_sweep.try_sweep3F c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (sweep_left _ _ _ _ E).
Qed.
Lemma sweepT_full : ZFull sweepT.
Proof. intros [[c Z] ZL] L. cbn [addT omapT]. unfold sweepT. dm; reflexivity. Qed.
Definition walkT (x : lscfg) : option (lscfg * N) := match x with (_, [LTok _ _]) => None | _ => walkSK x end.
Lemma walkT_sound : LSound walkT.
Proof.
  intros x y k. unfold walkT. destruct x as [sc ZL]. destruct ZL as [|[l|a m] [|z ZL']]; try discriminate;
    rewrite walkSK_eq; apply walkS_sound.
Qed.
Lemma walkT_zfr : ZFr walkT.
Proof.
  intros [[c Z] ZL] y k L. destruct c as [[[q LL] s] RR]. unfold walkT.
  destruct ZL as [|[l|a m] [|z ZL']]; cbn [addT app]; try discriminate; unfold walkSK.
  - dm; intro H; try discriminate; injection H as <- <-; reflexivity.
  - dm; intro H; try discriminate; injection H as <- <-; reflexivity.
  - dm; intro H; try discriminate; injection H as <- <-; reflexivity.
  - destruct z as [L2|a2 m2]; [destruct (pTk L2) as [T2 R2]|]; cbv beta iota zeta;
      dm; intro H; try discriminate; injection H as <- <-; reflexivity.
Qed.
Definition vdescT (vmin : nat) (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
    match mklmv c with
    | Some v =>
      match vR v, vdec v with
      | [], Some (FVO P1, s0) =>
        if ((vmin <=? P1)%nat && (2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
            list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
            tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool then
          Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                 LTok (S lin3s3_vdesc.vfin) (P1 - 2) :: LRuns (lin3s3_ret.stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v) :: ZL), (s0 + 1)%N)
        else None
      | _, _ => None
      end
    | None => None
    end
    else None
  | _ => None
  end.
Lemma vdescT_sound vmin : LSound (vdescT vmin).
Proof.
  intros [[c Z] ZL] y k. destruct Z as [|z Z]; [|discriminate]. destruct c as [[[q LL] s] RR]. cbn [vdescT].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (vR v) eqn:ER; [|discriminate].
  destruct (vdec v) as [[[P T'|P T'|P|P1] s0]|] eqn:ED; try discriminate.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:Eb; [|discriminate] end.
  intro H. injection H as <- <-.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  assert (E : vdescSP vmin ((appL (q, LL, s, RR) (matL ZL), []), []) =
              Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                     [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (lin3s3_ret.stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v ++ matL ZL)]), (s0 + 1)%N)).
  { unfold vdescSP. rewrite Ev2. unfold setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. rewrite ER, ED, Eb. reflexivity. }
  pose proof (vdescSP_sound _ _ _ _ E) as R.
  eapply LB_eq; [| |exact R].
  - cbn [sdenL matL appL]. rewrite ?app_nil_r. reflexivity.
  - cbn [sdenL matL]. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
Qed.
Lemma vdescT_full vmin : ZFull (vdescT vmin).
Proof. intros [[c Z] ZL] L. destruct c as [[[q LL] s] RR]. cbn [addT omapT]. unfold vdescT. dm; reflexivity. Qed.
Lemma peelA_full : ZFull lin3s21_fold.peelA.   Proof. zfull lin3s21_fold.peelA. Qed.
Lemma peelV_full : ZFull peelV.   Proof. zfull peelV. Qed.
Lemma peelSw_full : ZFull peelSw. Proof. intros [[c Z] ZL] L; destruct c as [[[q LL] s] RR]; cbn [addT omapT]; unfold peelSw; dm; reflexivity. Qed.
Lemma peelL_full : ZFull lin3s16_abs.peelL. Proof. zfull lin3s16_abs.peelL. Qed.
Definition peelT : lsmac := orF lin3s21_fold.peelA (fo (orF peelV (orF peelSw lin3s16_abs.peelL))).
Lemma iterV_appL : lin3s15_lift.LocalLV try_iterV_v.
Proof.
  intros v c c2 X. unfold try_iterV_v, try_iter_v, wordShort_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; reflexivity.
Qed.
Definition iterT : lsmac := lin3s15_lift.liftLR try_iterV_v iterG.
Lemma iterT_sound : LSound iterT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s6_guard.try_iterV).
  - exact lin3s6_guard.try_iterV_sound.
  - intros c v H. exact (try_iterV_v_eq c v H).
  - exact iterV_local.
  - exact iterV_appL.
Qed.
Lemma liftLR_full g guard : ZFull (lin3s15_lift.liftLR g guard).
Proof. zfull lin3s15_lift.liftLR. Qed.
Lemma win_appL : lin3s15_lift.LocalLV try_win_v.
Proof.
  intros v c c2 X. unfold try_win_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; reflexivity.
Qed.
Definition winT : lsmac := lin3s15_lift.liftLR try_win_v lin3s14_rmac1.winG.
Lemma winT_sound : LSound winT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3r4_win.try_win).
  - exact lin3r4_win.try_win_sound.
  - intros c v H. exact (try_win_v_eq c v H).
  - exact lin3s14_rmac1.win_local.
  - exact win_appL.
Qed.
Definition LocalLS (g : lmv -> smac) : Prop :=
  forall v c c2 Z X, g (setL0 v (vL0 v ++ X)) (c2, Z) =
    match g v (c, Z) with Some ((c', Z'), k) => Some ((appL c' X, Z'), k) | None => None end.
Definition liftSLv (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Theorem liftSLv_sound g (f : smac) : SMSound f -> (forall c Z v, mklmvS c = Some v -> g v (c, Z) = f (c, Z)) ->
  LocalLS g -> LSound (liftSLv g).
Proof.
  intros Hf Heq HL [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [liftSLv].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (g v _) as [[[c1 Z1] k1]|] eqn:Eg; [|discriminate]. intro H. injection H as <- <- <- <-.
  pose proof (mklmvS_appL' _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (HL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) Z (matL ZL)) as E2. rewrite Eg in E2.
  rewrite (Heq _ _ _ Ev2) in E2. exact (Hf _ _ _ E2).
Qed.
Lemma liftSLv_full g : ZFull (liftSLv g).
Proof. zfull liftSLv. Qed.
Lemma absorbSv_appL : LocalLS absorbSv.
Proof.
  intros v c c2 Z X. unfold absorbSv, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition absT : lsmac := liftSLv absorbSv.
Lemma absT_sound : LSound absT.
Proof.
  apply (liftSLv_sound _ lin3r17_abs.try_absorbS).
  - exact lin3r17_abs.try_absorbS_sound.
  - intros c Z v H. exact (absorbSv_eq v c Z H).
  - exact absorbSv_appL.
Qed.
Lemma chainSv_appL : LocalLS chainSv.
Proof.
  intros v c c2 Z X. unfold chainSv, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition chainT : lsmac := liftSLv chainSv.
Lemma chainT_sound : LSound chainT.
Proof.
  apply (liftSLv_sound _ try_chainS).
  - exact try_chainS_sound.
  - intros c Z v H. exact (chainSv_eq v c Z H).
  - exact chainSv_appL.
Qed.
Lemma junc2_appL : lin3s15_lift.LocalLV try_junc_v2.
Proof.
  intros v c c2 X. unfold try_junc_v2, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition juncT (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmv c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncT_sound : LSound juncT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [juncT].
  destruct (smallRuns Z); [|discriminate]. cbv zeta. destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (appR (q, LL, s, RR) (matI Z))) as [v|] eqn:Ev; [|discriminate].
  destruct (try_junc_v2 v (appR (q, LL, s, RR) (matI Z))) as [[c1 k1]|] eqn:EJ; [|discriminate].
  intro H. injection H as <- <- <- <-.
  cbn [appR] in Ev. pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (junc2_appL v (appR (q, LL, s, RR) (matI Z)) (appL (q, LL, s, RR ++ matI Z) (matL ZL)) (matL ZL)) as E2.
  rewrite EJ in E2. cbn [option_map appLk fst snd] in E2.
  rewrite try_junc_v2_eq, (try_junc_v_eq _ _ Ev2) in E2.
  pose proof (lin3r3_macro.try_junc_sound _ _ _ E2) as R.
  cbn [sdenL]. unfold sden. cbn [matI]. rewrite appR_nil. exact R.
Qed.
Lemma juncT_full : ZFull juncT.
Proof. intros [[c Z] ZL] L. destruct c as [[[q LL] s] RR]. cbn [addT omapT]. unfold juncT. dm; reflexivity. Qed.
Lemma fdescLR_full : ZFull lin3s15_lift.fdescLR.
Proof.
  intros [[c Z] ZL] L. destruct c as [[[q LL] s] RR]. cbn [addT omapT]. unfold lin3s15_lift.fdescLR.
  dm; try reflexivity. cbn [addT]. rewrite app_assoc. reflexivity.
Qed.
Definition addLR (ZL1 : list litem) (X : list run) : list litem :=
  match ZL1 with [t; LRuns l] => [t; LRuns (l ++ X)] | _ => ZL1 end.
Lemma fdescF_appL v c c2 X : try_fdescF (setL0 v (vL0 v ++ X)) c2 =
  match try_fdescF v c with Some (c1, ZL1) => Some (c1, addLR ZL1 X) | None => None end.
Proof.
  unfold try_fdescF, fdesc_outF, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; cbn [addLR]; rewrite <- ?app_assoc; reflexivity.
Qed.
Definition fdescBl (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmv c with
      | Some v => match try_fdescF v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBl_sound : LSound fdescBl.
Proof.
  intros [[c Z] ZL] y k. destruct Z as [|z Z]; [|discriminate]. destruct c as [[[q LL] s] RR]. cbn [fdescBl].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (try_fdescF v (q, LL, s, RR)) as [[c1 [|t [|[l|a m] [|z3 ZL3]]]]|] eqn:E; try discriminate.
  intro H. injection H as <- <-.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (fdescF_appL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) (matL ZL)) as E2. rewrite E in E2. cbn [addLR] in E2.
  assert (EF : fdescL (appL (q, LL, s, RR) (matL ZL), []) = Some (((c1, []), [t; LRuns (l ++ matL ZL)]), 0%N)).
  { unfold fdescL. rewrite Ev2, E2. reflexivity. }
  pose proof (fdescL_sound _ _ _ EF) as R.
  eapply LB_eq; [| |exact R].
  - cbn [sdenL matL appL]. rewrite ?app_nil_r. reflexivity.
  - destruct t as [lt|at0 mt]; cbn [sdenL matL]; rewrite ?app_nil_r, <- ?app_assoc; reflexivity.
Qed.
Lemma fdescBl_full : ZFull fdescBl.
Proof. intros [[c Z] ZL] L. destruct c as [[[q LL] s] RR]. cbn [addT omapT]. unfold fdescBl. dm; reflexivity. Qed.
Lemma fdescB_appL v c c2 X : try_fdescB_v (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_fdescB_v v c).
Proof.
  unfold try_fdescB_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; try reflexivity. unfold lm_out, appLk. cbn [option_map fst snd appL app]. rewrite <- ?app_assoc. reflexivity.
Qed.
Lemma fdesc13_appL : lin3s15_lift.LocalLV try_fdesc13_vA.
Proof.
  intros v c c2 X. unfold try_fdesc13_vA. rewrite (lin3s15_lift.fdesc12_appL v c c2 X), (fdescB_appL v c c2 X).
  destruct (try_fdescB_v v c); reflexivity.
Qed.
Definition fd13T : lsmac := lin3s15_lift.liftLR try_fdesc13_vA len3.
Lemma fd13T_sound : LSound fd13T.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s9_flev.try_fdesc13).
  - exact lin3s9_flev.try_fdesc13_sound.
  - intros c v Hv. rewrite try_fdesc13_vA_eq. exact (try_fdesc13_v_eq c v Hv).
  - exact fdesc13_local.
  - exact fdesc13_appL.
Qed.
Lemma contact_appL : lin3s15_lift.LocalLV try_contact_v.
Proof.
  intros v c c2 X. unfold try_contact_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition contactT : lsmac := lin3s15_lift.liftLR try_contact_v contactG.
Lemma contactT_sound : LSound contactT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s3_contact.try_contact).
  - exact lin3s3_contact.try_contact_sound.
  - intros c v H. exact (try_contact_v_eq c v H).
  - exact contact_local.
  - exact contact_appL.
Qed.
Lemma ddj_appL : lin3s15_lift.LocalLV try_ddj_v.
Proof.
  intros v c c2 X. unfold try_ddj_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition ddjT : lsmac := lin3s15_lift.liftLR try_ddj_v ddjG.
Lemma ddjT_sound : LSound ddjT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s6_dd.try_ddj).
  - exact lin3s6_dd.try_ddj_sound.
  - intros c v H. exact (try_ddj_v_eq c v H).
  - exact ddj_local.
  - exact ddj_appL.
Qed.
Lemma absR_appL fu fuel v X : absR fu fuel (setL0 v (vL0 v ++ X)) = option_map (appLk X) (absR fu fuel v).
Proof.
  unfold absR, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. cbv zeta. dm; reflexivity.
Qed.
Lemma absorb_sv_appL : LocalLS absorb_sv.
Proof.
  intros v c c2 Z X. unfold absorb_sv. rewrite absR_appL. destruct (absR _ _ v) as [[c1 k1]|]; reflexivity.
Qed.
Definition absrT : lsmac := liftSLv absorb_sv.
Lemma absrT_sound : LSound absrT.
Proof.
  apply (liftSLv_sound _ try_absorb_s).
  - exact try_absorb_s_sound.
  - intros c Z v H. exact (absorb_sv_eq v c Z H).
  - exact absorb_sv_appL.
Qed.
Definition sweepRT (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match sweepR (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end end.
Lemma sweepRT_sound : LSound sweepRT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [sweepRT]. destruct (sweepR (c, Z)) as [[[c1 Z1] k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate. cbn [sweepR] in E.
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|] eqn:E1; [|discriminate].
  destruct (lin3s14_rmac2.rlen 2 R') eqn:HL; [|discriminate]. injection E as <- <- <-.
  assert (H : sweepR ((B, LL ++ matL ZL, S0, RR), Z) =
              Some (((B, lin3s4_sweep3.pushOuts ms (LL ++ matL ZL), S0, pushn S0 (g - 1) R'), Z), N.of_nat (lin3s4_sweep3.cnt ms)))
    by (cbn [sweepR]; rewrite E1, HL; reflexivity).
  pose proof (sweepR_sound _ _ _ H) as R. cbn [sdenL appL].
  eapply LB_eq; [reflexivity| |exact R].
  unfold sden. cbn [appR]. rewrite !denote_eq. repeat rewrite den_app. rewrite !lin3s4_sweep3.pushOuts_den. repeat rewrite den_app. reflexivity.
Qed.
Lemma sweepRT_full : ZFull sweepRT.
Proof. intros [[c Z] ZL] L. cbn [addT omapT]. unfold sweepRT. dm; reflexivity. Qed.
Lemma chainSvX_appL : LocalLS chainSvX.
Proof.
  intros v c c2 Z X. unfold chainSvX, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition chainXT : lsmac := liftSLv chainSvX.
Lemma chainXT_sound : LSound chainXT.
Proof.
  apply (liftSLv_sound _ try_chainX).
  - exact try_chainX_sound.
  - intros c Z v H. unfold try_chainX. cbn [fst]. rewrite H. reflexivity.
  - exact chainSvX_appL.
Qed.
Definition e_m9 : lsmac := orF m9L (orF lin3s15_lift.m9LR (orF lin3s15_lift.fbLR m9fbL)).
Definition e_fb : lsmac := orF lin3s15_lift.fbLR m9fbL.
Definition e_loc : lsmac := orF locL locB.
Definition ent (vmin : nat) (j : N) : lsmac :=
  if (j =? 99)%N then fo e_m9 else if (j =? 302)%N then fo e_m9 else if (j =? 499)%N then fo e_m9 else if (j =? 332)%N then fo e_m9
  else if (j =? 334)%N then fo e_fb else if (j =? 308)%N then fo e_fb
  else if (j =? 27)%N then fo e_loc else if (j =? 303)%N then fo e_loc else if (j =? 427)%N then fo e_loc else if (j =? 333)%N then fo e_loc
  else if (j =? 20)%N then fo sweepT
  else if (j =? 2)%N then fo walkT else if (j =? 301)%N then fo walkT else if (j =? 402)%N then fo walkT
  else if (j =? 341)%N then fo (vdescT vmin)
  else if (j =? 340)%N then peelT
  else if (j =? 418)%N then fo iterT
  else if (j =? 426)%N then fo winT
  else if (j =? 437)%N then fo absT
  else if (j =? 407)%N then fo chainT else if (j =? 1407)%N then fo chainXT
  else if (j =? 25)%N then fo juncT else if (j =? 425)%N then fo juncT
  else if (j =? 300)%N then fo (orF lin3s15_lift.fdescLR fdescBl)
  else if (j =? 415)%N then fo fd13T else if (j =? 416)%N then fo contactT else if (j =? 424)%N then fo ddjT
  else if (j =? 421)%N then fo absrT else if (j =? 420)%N then fo (orF sweepRT sweepT)
  else noneL.
Lemma e_m9_sound : LSound e_m9.
Proof. repeat apply orF_sound; [exact m9L_sound|exact lin3s15_lift.m9LR_sound|exact lin3s15_lift.fbLR_sound|exact m9fbL_sound]. Qed.
Lemma e_m9_full : ZFull e_m9.
Proof. repeat apply orF_full; [exact m9L_full|exact m9LR_full|exact fbLR_full|exact m9fbL_full]. Qed.
Lemma e_fb_sound : LSound e_fb.   Proof. apply orF_sound; [exact lin3s15_lift.fbLR_sound|exact m9fbL_sound]. Qed.
Lemma e_fb_full : ZFull e_fb.     Proof. apply orF_full; [exact fbLR_full|exact m9fbL_full]. Qed.
Lemma e_loc_sound : LSound e_loc. Proof. apply orF_sound; [exact locL_sound|exact locB_sound]. Qed.
Lemma e_loc_full : ZFull e_loc.   Proof. apply orF_full; [exact locL_full|exact locB_full]. Qed.
Lemma peelT_sound : LSound peelT.
Proof.
  apply orF_sound; [exact lin3s21_fold.peelA_sound|]. apply fo_sound. repeat apply orF_sound;
    [exact peelV_sound|exact peelSw_sound|exact lin3s16_abs.peelL_sound].
Qed.
Lemma peelT_full : ZFull peelT.
Proof. apply orF_full; [exact peelA_full|]. apply fo_full. repeat apply orF_full; [exact peelV_full|exact peelSw_full|exact peelL_full]. Qed.
Lemma e_fd_sound : LSound (orF lin3s15_lift.fdescLR fdescBl).
Proof. apply orF_sound; [exact lin3s15_lift.fdescLR_sound|exact fdescBl_sound]. Qed.
Lemma e_fd_full : ZFull (orF lin3s15_lift.fdescLR fdescBl).
Proof. apply orF_full; [exact fdescLR_full|exact fdescBl_full]. Qed.
Lemma e_sw_sound : LSound (orF sweepRT sweepT).
Proof. apply orF_sound; [exact sweepRT_sound|exact sweepT_sound]. Qed.
Lemma e_sw_full : ZFull (orF sweepRT sweepT).
Proof. apply orF_full; [exact sweepRT_full|exact sweepT_full]. Qed.
Lemma noneL_full : ZFull noneL.   Proof. intros x L. reflexivity. Qed.
Theorem ent_FM vmin j : FM (ent vmin j).
Proof.
  unfold ent.
  repeat match goal with |- FM (if ?b then _ else _) => destruct b end.
  all: split; try apply fo_sound; try apply fo_zfr; first [exact walkT_zfr|apply ZFull_ZFr|idtac].
  all: first [exact e_m9_sound|exact e_m9_full|exact e_fb_sound|exact e_fb_full|exact e_loc_sound|exact e_loc_full
             |exact sweepT_sound|exact sweepT_full|exact walkT_sound|exact walkT_zfr|apply vdescT_sound|apply vdescT_full
             |exact peelT_sound|exact peelT_full|exact iterT_sound|apply liftLR_full|exact winT_sound|exact absT_sound
             |apply liftSLv_full|exact chainT_sound|exact chainXT_sound|exact juncT_sound|exact juncT_full|exact e_fd_sound
             |exact e_fd_full|exact fd13T_sound|exact contactT_sound|exact ddjT_sound|exact absrT_sound|exact e_sw_sound|exact e_sw_full|exact noneL_sound|exact noneL_full].
Qed.
