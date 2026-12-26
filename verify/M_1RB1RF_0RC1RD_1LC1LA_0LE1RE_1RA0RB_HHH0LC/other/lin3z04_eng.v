From BusyCoq Require BB62 TM.
From L3 Require lin3c1_cfast2 lin3m3_ovf lin3s15_lift lin3s5_child lin3s5_resume lin3s9_child.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc lin3r_rules lin3t_round lin3k_phi lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s15_child lin3s16_ctrain lin3s14_rsim lin3e47_frame lin3e47_fast lin3c6_eng lin3c7_child lin3z04_h2 lin3z04_fin lin3z04_iter lin3z04_abs lin3z04_cross lin3z04_child lin3e11_left lin3s22_once lin3z04_vdstruct.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Definition res13Z (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    match m9X v c with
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
Lemma res13Z_eq v c : res13Z v c = res13X v c.
Proof.
  unfold res13Z, res13X. destruct (resumeGuard_v v); [|exact eq_refl].
  destruct (m9X v c) as [[c1 k1]|]; [|exact eq_refl]. rewrite mklmvSW2_eq. destruct (mklmvS c1) as [v1|] eqn:Ev; [|exact eq_refl].
  destruct (rlen 2 (vR v1)); [|exact eq_refl]. destruct (childG v1); [|exact eq_refl]. cbn [andb].
  unfold lin3s5_resume.orM. rewrite lin3c1_cfast2.try_bcovf2_eq, (childTD_10 _ _ _ Ev).
  destruct (lin3m3_ovf.try_bcovf c1) as [[c2 k2]|]; [exact eq_refl|].
  destruct (lin3s9_child.try_child10 c1) as [[c2 k2]|]; exact eq_refl.
Qed.
Definition try_resumeZ : smac := fun sc => let '(c, Z) := sc in
  match mklmvSW2 c with
  | Some v => match res13Z v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Lemma try_resumeZ_eq sc : try_resumeZ sc = try_resume13_s sc.
Proof. destruct sc as [c Z]. unfold try_resumeZ, try_resume13_s. rewrite mklmvSW2_eq. destruct (mklmvS c) as [v|]; [|exact eq_refl]. rewrite res13Z_eq. exact eq_refl. Qed.
Theorem try_resumeZ_sound : SMSound try_resumeZ.
Proof. intros a b k H. rewrite try_resumeZ_eq in H. exact (try_resume13_s_sound a b k H). Qed.
Definition viewR (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac := fo (liftLRW2 g guard).
Lemma viewR_sound g guard : LSound (lin3s15_lift.liftLR g guard) -> LSound (viewR g guard).
Proof. intro H. apply fo_sound. intros x y k E. rewrite (liftLRW2_eq g g guard x (fun _ _ => eq_refl)) in E. exact (H x y k E). Qed.
Definition absrX : lsmac := fo (liftSLvW2 absorb_sv).
Lemma absrX_sound : LSound absrX.
Proof. apply fo_sound. intros x y k E. rewrite (liftSLvW2_eq absorb_sv absorb_sv x (fun _ _ => eq_refl)) in E. exact (absrT_sound x y k E). Qed.
Definition mklmvX (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvX_eq c : mklmvX c = mklmv c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvX, mklmv. dmw ltac:(rewrite ?mkvW2_eq). Qed.
Definition juncX (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmvX c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncX_eq x : juncX x = juncT x.
Proof. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold juncX, juncT. rewrite mklmvX_eq. exact eq_refl. Qed.
Lemma juncX_sound : LSound juncX.
Proof. intros x y k H. rewrite juncX_eq in H. exact (juncT_sound x y k H). Qed.
Definition childX : lsmac := viewR (try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Lemma childX_sound : LSound childX.
Proof.
  apply fo_sound. intros x y k E.
  exact (childLRD_sound 4 x y k (eq_trans (eq_sym (liftLRW2_eq (try_childTD_v 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC)
    (try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG x (fun v c => try_childX_eq _ _ _ _ v c))) E)).
Qed.
Local Open Scope N_scope.
Definition ruleZ (j : N) : lsmac :=
  if j =? 422 then fo (liftS try_resumeZ)
  else if (1000000 <=? j) && (j <? 2000000) then fo (evm crossMoveZ)
  else if j =? 336 then childX
  else if j =? 407 then e407H2
  else if j =? 418 then e418H
  else if j =? 437 then e437H
  else if j =? 416 then viewR try_contact_v contactG
  else if j =? 424 then viewR try_ddj_v ddjG
  else if j =? 426 then viewR try_win_v winG
  else if j =? 421 then absrX
  else if j =? 425 then fo juncX
  else noneL.
Lemma ruleZ_sound j : LSound (ruleZ j).
Proof.
  unfold ruleZ. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end.
  - exact (fo_sound _ (liftS_sound _ try_resumeZ_sound)).
  - exact (fo_sound _ (evm_sound _ crossMoveZ_sound)).
  - exact childX_sound.
  - exact e407H2_sound.
  - exact e418H_sound.
  - exact e437H_sound.
  - apply viewR_sound. exact contactT_sound.
  - apply viewR_sound. exact ddjT_sound.
  - apply viewR_sound. exact winT_sound.
  - exact absrX_sound.
  - exact (fo_sound _ juncX_sound).
  - exact noneL_sound.
Qed.
Definition entZ (j : N) : lsmac := orF (ruleZ j) (if j =? 407 then entF 1407 else entF j).
Lemma entZ_sound j : LSound (entZ j).
Proof. apply orF_sound; [apply ruleZ_sound|]. destruct (j =? 407); apply entF_sound. Qed.
Fixpoint runZ (sc : list N) (x : lscfg) : lscfg :=
  match sc with [] => x | j :: sc' => match entZ j x with Some (y, _) => runZ sc' y | None => x end end.
Theorem runZ_ok sc : forall x, sdenL x -[tm]->* sdenL (runZ sc x).
Proof.
  induction sc as [|j sc IH]; intro x; cbn [runZ]; [apply evstep_refl|].
  destruct (entZ j x) as [[y k]|] eqn:Eo; [|apply evstep_refl].
  exact (evstep_trans _ _ _ _ (LB_ev _ _ _ (entZ_sound j _ _ _ Eo)) (IH y)).
Qed.
