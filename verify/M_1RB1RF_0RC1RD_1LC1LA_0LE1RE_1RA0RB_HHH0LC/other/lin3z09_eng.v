From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: the engine of level four's scripted run, second round, for L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC.
   Differences to lin3z04_eng (measured, work/lin3z09/NOTES.md):
   (a) the word map has constant work per letter (lin3z09_blk.blkY) and the jump searches count cells without words (lin3z09_kern);
   (b) the fold of regular trains (lin3s21 foldL) is not tried after every move: the script says where (index + 10000000);
   (c) WALK does not measure the left list; the window rules are called directly and not through the dispatcher.
   Every rule is sound; the table falls back to lin3z04_eng.entZ.  The script is untrusted. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_fast.
From L3 Require Import lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_chain lin3s15_child lin3s16_ctrain lin3s11_chain lin3s14_rsim lin3b2_walk lin3b2_shift lin3b2_sim lin3s14_lmove lin3s14_fb.
From L3 Require Import lin3e47_chain lin3e47_frame lin3e47_fast lin3c6_fast lin3c6_eng lin3c7_child.
From L3 Require Import lin3z09_h2 lin3z09_fin lin3z09_iter lin3z09_abs lin3z09_cross lin3z09_crossy lin3z09_child lin3z09_m9 lin3z09_reg lin3z09_aw.
From L3 Require lin3m3_chain lin3m3_ovf lin3c1_cfast2 lin3s9_child lin3s5_child lin3s5_resume lin3s5_chain lin3e0_fastphi lin3c4_cdiv lin3s7_child.
From L3 Require lin3e4_loc lin3b2_walk lin3b2_shift lin3s13_reent lin3s13_konst lin3s2_level0 lin3s2_ax lin3s2_frame lin3s2_f1 lin3s22_ident lin3e46_kern lin3s4_ret2.
From L3 Require Import lin3e11_left.
From L3 Require Import lin3s22_once.
From L3 Require lin3s17_place lin3s17_fast lin3s17_cross lin3s9_uo lin3s6_kd.
From L3 Require lin3z04_vd2 lin3z04_eng.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.

(* ---------- 422 ---------- *)
Definition m9V (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if atG v then
    match at_lmY v c with
    | Some r => Some r
    | None =>
      let '(_, _, _, RR) := c in
      if (rlen 2 RR && hasNZ RR)%bool then
        match lin3b2_walk.walk_move c with
        | Some r => Some r
        | None => if is_wc c then macro c else
                  if shiftOK c then match lin3b2_shift.shift c with Some r => Some r | None => macro c end else None
        end
      else None
    end
  else None.
Lemma m9V_eq v c : m9V v c = m9X v c.
Proof. unfold m9V, m9X. rewrite at_lmY_eq, at_lm9W_eq. reflexivity. Qed.
Definition res13Y (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    match m9V v c with
    | Some (c1, k1) =>
      match mklmvSW2 c1 with
      | Some v1 =>
        if rlen 2 (vR v1) then if childG v1 then
          match lin3c1_cfast2.try_bcovf2 c1 with
          | Some (c2, k2) => Some (c2, (k1 + k2)%N)
          | None =>
            match try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v1 c1 with
            | Some (c2, k2) => Some (c2, (k1 + k2)%N)
            | None => match lin3s5_child.try_child2 c1 with Some (c2, k2) => Some (c2, (k1 + k2)%N) | None => None end
            end
          end
        else None else None
      | None => None
      end
    | None => None
    end
  else None.
Lemma childTD_10 t v c : mklmvS c = Some v ->
  try_childX t lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v c = lin3s9_child.try_child10 c.
Proof.
  intro H. rewrite try_childX_eq, try_childTD_v_eq, try_childTF_v_eq, try_child16F_v_eq.
  exact (try_child10F_v_eq _ _ _ c v (proj1 (mklmvS_spec _ _ H))).
Qed.
Lemma res13Y_eq v c : res13Y v c = res13X v c.
Proof.
  unfold res13Y, res13X. destruct (resumeGuard_v v); [|exact eq_refl].
  rewrite m9V_eq. destruct (m9X v c) as [[c1 k1]|]; [|exact eq_refl]. rewrite mklmvSW2_eq. destruct (mklmvS c1) as [v1|] eqn:Ev; [|exact eq_refl].
  destruct (rlen 2 (vR v1)); [|exact eq_refl]. destruct (childG v1); [|exact eq_refl]. cbn [andb].
  unfold lin3s5_resume.orM. rewrite lin3c1_cfast2.try_bcovf2_eq, (childTD_10 _ _ _ Ev).
  destruct (lin3m3_ovf.try_bcovf c1) as [[c2 k2]|]; [exact eq_refl|].
  destruct (lin3s9_child.try_child10 c1) as [[c2 k2]|]; exact eq_refl.
Qed.
Definition try_resumeY : smac := fun sc => let '(c, Z) := sc in
  match mklmvSW2 c with
  | Some v => match res13Y v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Lemma try_resumeY_eq sc : try_resumeY sc = try_resume13_s sc.
Proof. destruct sc as [c Z]. unfold try_resumeY, try_resume13_s. rewrite mklmvSW2_eq. destruct (mklmvS c) as [v|]; [|exact eq_refl]. rewrite res13Y_eq. exact eq_refl. Qed.
Theorem try_resumeY_sound : SMSound try_resumeY.
Proof. intros a b k H. rewrite try_resumeY_eq in H. exact (try_resume13_s_sound a b k H). Qed.

(* ---------- the rules, none followed by the fold ---------- *)
Definition vY (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac := liftLRW2 g guard.
Lemma vY_sound g guard : LSound (lin3s15_lift.liftLR g guard) -> LSound (vY g guard).
Proof. intros H x y k E. unfold vY in E. rewrite (liftLRW2_eq g g guard x (fun _ _ => eq_refl)) in E. exact (H x y k E). Qed.
Definition childY : lsmac := vY (try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Lemma childY_sound : LSound childY.
Proof.
  intros x y k E.
  exact (childLRD_sound 4 x y k (eq_trans (eq_sym (liftLRW2_eq (try_childTD_v 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC)
    (try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG x (fun v c => try_childX_eq _ _ _ _ v c))) E)).
Qed.
Definition chainY : lsmac := liftSLvW2 chainSvH2.
Lemma chainY_sound : LSound chainY.
Proof.
  intros x y k E. apply (chainT_sound x y k). rewrite <- E. symmetry. apply liftSLvW2_eq. intros v sc. rewrite chainSvH2_eq. apply chainSvW_eq.
Qed.
Definition iterY : lsmac := liftLRW2 try_iterVH iterG.
Lemma iterY_sound : LSound iterY.
Proof.
  intros x y k E. apply (iterT_sound x y k). rewrite <- E. symmetry. apply liftLRW2_eq. intros v c. rewrite try_iterVH_eq. apply try_iterVW_eq.
Qed.
Definition absY : lsmac := liftSLvW2 absorbSvH.
Lemma absY_sound : LSound absY.
Proof. intros x y k E. apply (absT_sound x y k). rewrite <- E. symmetry. apply liftSLvW2_eq. exact absorbSvH_eq. Qed.
Definition absrY : lsmac := liftSLvW2 absorb_sv.
Lemma absrY_sound : LSound absrY.
Proof. intros x y k E. unfold absrY in E. rewrite (liftSLvW2_eq absorb_sv absorb_sv x (fun _ _ => eq_refl)) in E. exact (absrT_sound x y k E). Qed.
Lemma ret2K_wloc : lin3e4_loc.WLoc lin3e46_kern.try_ret2K.
Proof. intros c c' k H. rewrite lin3e46_kern.try_ret2K_eq in H. exact (lin3e4_loc.ret2_wloc c c' k H). Qed.

Definition aendY : lsmac := wY (gVY try_aendY lin3e4_loc.aendG).
Lemma aendY_sound : LSound aendY.
Proof.
  apply wY_sound. intros c c' k H. apply (lin3e4_loc.aend_wloc c c' k). rewrite <- H. unfold gVY, lin3e4_loc.gV. rewrite mklmvSW2_eq.
  destruct (mklmvS c) as [v|]; [|reflexivity]. rewrite try_aendY_eq. reflexivity.
Qed.
Lemma winY_sound : LSound (vY try_winY winG).
Proof.
  intros x y k E. apply (vY_sound _ _ winT_sound x y k). rewrite <- E. unfold vY. rewrite (liftLRW2_eq try_win_v try_winY winG x try_winY_eq).
  exact (liftLRW2_eq try_win_v try_win_v winG x (fun _ _ => eq_refl)).
Qed.
(* the rules without a faster copy, called without the fold (lin3z04_eng.entZ folds the whole right side after each of them) *)
Definition restY (j : N) : lsmac :=
  (if j =? 498 then liftS fbS else if j =? 420 then orF sweepRT sweepT else if j =? 20 then sweepT
   else if (j =? 27) || (j =? 303) || (j =? 333) then e_loc
   else if (2000000 <=? j) && (j <? 3000000) then evm lin3s17_place.placeMove
   else noneL)%N.
Lemma restY_sound j : LSound (restY j).
Proof.
  unfold restY. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end.
  - apply liftS_sound. exact fbS_sound.
  - exact e_sw_sound.
  - exact sweepT_sound.
  - exact e_loc_sound.
  - apply evm_sound. exact lin3s17_place.placeMove_sound.
  - exact noneL_sound.
Qed.

Local Open Scope N_scope.
(* PLACE with the word-free budget *)
Definition placeBY (P : nat) (s G : N) : option N :=
  if s <=? 2 * lin3b1_jump.LpN (S P) then
    let b := bOfY (S P) s in
    if b <=? G then
      let y := (Z.of_N (G - b) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
      if (0 <=? y)%Z then Some (Z.to_N y) else None
    else None
  else None.
Lemma placeBY_eq P s G : placeBY P s G = lin3s17_place.placeBf P s G.
Proof.
  unfold placeBY, lin3s17_place.placeBf. rewrite lin3s17_fast.bOfF_eq, bOfY_eq. cbv zeta. destruct (s <=? _); [|reflexivity]. reflexivity.
Qed.
Definition placeMoveY (x : lscfg) : option (lscfg * nat) :=
  match canonArrY x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000) && (foldMin <=? P - 1))%nat then
      match placeBY P s G with
      | Some g => Some (placeOutT P (6 + 3 * s + n) g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveY_eq x : placeMoveY x = placeMoveT x.
Proof.
  unfold placeMoveY, placeMoveT. rewrite canonArrY_eq. destruct (lin3s17_cross.canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|]; [|reflexivity].
  destruct q as [|P]; [reflexivity|]. rewrite placeBY_eq. reflexivity.
Qed.
Lemma placeMoveY_sound x y k : placeMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. rewrite placeMoveY_eq. apply placeMoveT_sound. Qed.
Definition ruleY (j : N) : lsmac :=
  if j =? 402 then walkY else if j =? 340 then peelA
  else if (j =? 499) || (j =? 99) || (j =? 302) || (j =? 332) then e_m9Y
  else if j =? 422 then liftS try_resumeY
  else if (1000000 <=? j) && (j <? 2000000) then evm crossMoveY
  else if (2000000 <=? j) && (j <? 3000000) then evm placeMoveY
  else if j =? 336 then childY
  else if j =? 407 then chainY
  else if j =? 418 then iterY
  else if j =? 437 then absY
  else if j =? 416 then vY try_contact_v contactG
  else if j =? 424 then vY try_ddj_v ddjG
  else if j =? 426 then vY try_winY winG
  else if j =? 415 then lin3z04_vd2.fd13S
  else if j =? 421 then absrY
  else if j =? 404 then lVY try_bcovf_v bcovfG
  else if j =? 609 then aendY
  else if j =? 610 then wY (lin3e4_loc.orM lin3s2_level0.try_L0B lin3s2_level0.try_L0A)
  else if j =? 611 then wY lin3s2_ax.try_AX
  else if j =? 612 then wY (lin3s2_frame.try_frame lin3s2_f1.tbl1)
  else if j =? 613 then wY (gVY lin3s13_konst.try_train_v13 lin3e4_loc.trainG)
  else if j =? 600 then wY lin3e46_kern.try_ret2K
  else if j =? 427 then e_loc
  else if (j =? 2) || (j =? 301) then walkY
  else restY j.
Lemma ruleY_sound j : LSound (ruleY j).
Proof.
  unfold ruleY. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end.
  - exact walkY_sound.
  - exact peelA_sound.
  - exact e_m9Y_sound.
  - exact (liftS_sound _ try_resumeY_sound).
  - exact (evm_sound _ crossMoveY_sound).
  - exact (evm_sound _ placeMoveY_sound).
  - exact childY_sound.
  - exact chainY_sound.
  - exact iterY_sound.
  - exact absY_sound.
  - apply vY_sound. exact contactT_sound.
  - apply vY_sound. exact ddjT_sound.
  - exact winY_sound.
  - exact lin3z04_vd2.fd13S_sound.
  - exact absrY_sound.
  - apply lVY_sound. exact try_bcovf_s_sound.
  - exact aendY_sound.
  - apply wY_sound. exact lin3e4_loc.L0_wloc.
  - apply wY_sound. exact lin3e4_loc.AX_wloc.
  - apply wY_sound. exact (lin3e4_loc.frame_wloc _ lin3s2_f1.tbl1_ok).
  - apply wY_sound, gVY_wloc. exact lin3e4_loc.train_wloc.
  - apply wY_sound. exact ret2K_wloc.
  - exact e_loc_sound.
  - exact walkY_sound.
  - apply restY_sound.
Qed.
Definition entY (e : N) : lsmac :=
  if e <? 10000000 then orF (ruleY e) (lin3z04_eng.entZ e)
  else let j := e - 10000000 in orF (fo (ruleY j)) (lin3z04_eng.entZ j).
Lemma entY_sound e : LSound (entY e).
Proof.
  unfold entY. cbv zeta. destruct (e <? 10000000); apply orF_sound; try apply lin3z04_eng.entZ_sound; [|apply fo_sound]; apply ruleY_sound.
Qed.

(* the scripted run; the script is untrusted *)
Fixpoint runY (sc : list N) (x : lscfg) : lscfg :=
  match sc with [] => x | j :: sc' => match entY j x with Some (y, _) => runY sc' y | None => x end end.
Theorem runY_ok sc : forall x, sdenL x -[tm]->* sdenL (runY sc x).
Proof.
  induction sc as [|j sc IH]; intro x; cbn [runY]; [apply evstep_refl|].
  destruct (entY j x) as [[y k]|] eqn:Eo; [|apply evstep_refl].
  exact (evstep_trans _ _ _ _ (LB_ev _ _ _ (entY_sound j _ _ _ Eo)) (IH y)).
Qed.
Fixpoint cntY (sc : list N) (x : lscfg) (i : N) : N :=
  match sc with [] => i | j :: sc' => match entY j x with Some (y, _) => cntY sc' y (i + 1) | None => i end end.
